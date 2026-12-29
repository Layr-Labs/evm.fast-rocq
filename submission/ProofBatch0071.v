From Candidate Require Import ProofBatch0070 ProofBatch0043 ProofBatch0051 ProofBatch0047 ProofBatch0054 ProofBatch0055 ProofBatch0013 ProofBatch0004 ProofBatch0000 ProofBatch0042 ProofBatch0005 ProofBatch0024 ProofBatch0044 ProofBatch0014 ProofBatch0015 ProofBatch0069 ProofBatch0057 ProofBatch0067 ProofBatch0053 ProofBatch0059 ProofBatch0065 ProofBatch0046 ProofBatch0023 ProofBatch0009 ProofBatch0012 ProofBatch0045 ProofBatch0037 ProofBatch0030 ProofBatch0003 ProofBatch0007 ProofBatch0011 ProofBatch0006 ProofBatch0001 ProofBatch0038 ProofBatch0041 ProofBatch0060 ProofBatch0068 ProofBatch0022 ProofBatch0029 ProofBatch0018 ProofBatch0028 ProofBatch0034 ProofBatch0039 ProofBatch0036 ProofBatch0026 ProofBatch0020 ProofBatch0008 ProofBatch0058 ProofBatch0063 ProofBatch0056 ProofBatch0066 ProofBatch0033 ProofBatch0035 ProofBatch0052 ProofBatch0016 ProofBatch0049 ProofBatch0050 ProofBatch0040 ProofBatch0019 ProofBatch0027 ProofBatch0010.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.

Module QayN.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QH4.
Theorem YjEU {F}(s t:state 64 F)hp owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->
YcS s hp owns peers ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
evaluate(YVt,s)=(None,t) ->
exists top dst,Yo t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\
Ya t(strlit "binner")hp /\Yv dst=hp /\Yas dst=32 /\table_stride dst=32 /\
Yay t top dst /\(forall r,List.In r peers ->Yv r<>hp) /\
YcS t top owns(dst::peers).
Proof. intros M H B Fit A Gr Bounds Run;exact(proj2(proj2(proj2(Yakj s t(strlit "binner")hp owns peers M H B Fit A Gr Bounds Run)))). Qed.
End QayN.

Module Qapc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.
Import QacU QAH Qara QbtV Qbs QaG Qae.
Import QaoN QY QaI QZ.
Import Qasw Qs5 QdF Qd9.

Definition miss_arm:prog 64:=Seq YVt YaJx.
Definition Yaf2:prog 64:=Dec(strlit "binner")One(panLang.Const(n2w 0))
(Seq(If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm
(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))
(Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])).
Definition YKE:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]Yaf2.
Lemma YjyY {F}(s t:state 64 F)site args:
code s=Yi ->lreach YKE s site t ->YJ site(strlit "htab_set")args ->
exists mid,Yl mid=Yl s /\
(forall k,k<>strlit "m" ->k<>strlit "binner" ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k) /\
lreach miss_arm mid site t.
Proof.
intros C At Call;unfold YKE in At.
destruct(lreach_first _ _ _ _ At)as[(EQ & _)|(q & u & E & Tail)];[subst site;destruct Call as[Bad _];discriminate Bad|].
inversion E;subst.
match goal with H:QJ.entry_call s _ _ _ _ _|-_=>destruct H as(vs & Args & Lookup & Tick)end.
rewrite C in Lookup;lookup_merge_table_body Lookup(Yh guestFn_htab_get).
match goal with B:evaluate(Yh guestFn_htab_get,?en)=(Some(panSem.Return _),?z)|-_=>pose proof(YAJ en z _ C B)as Frame end.
unfold Yaf2 in Tail;destruct(lreach_first _ _ _ _ Tail)as[(EQ & _)|(q & d & Edge & From)];[subst site;contradiction|].
inversion Edge;subst.
destruct(lreach_first _ _ _ _ From)as[(EQ & _)|(q & w & Branch & Last)];[subst site;contradiction|].
inversion Branch;subst.
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Last Call)as Bad;change(List.In args[])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Last)as[(EQ & _)|(q & v & Step & End)];[subst site;contradiction|].
inversion Step;subst;destruct(negb _)in End.
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ End Call)as Bad;change(List.In args[])in Bad;exact Bad. }
lazymatch type of End with lreach _ ?mid _ _=>exists mid end;split;[exact Frame|split;[|exact End]].
intros k N1 N2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qapc.

Module Qav8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.
Import QacU QAH Qara QbtV Qbs QaG Qae.
Import QaoN Qd9 QY QaI QZ.
Import Qapc Qasw Qk2.
Lemma YeJe {F}(s t:state 64 F)hp r:
Yl t=Yl s ->Ybb s hp r ->Ybb t hp r.
Proof.
intros Frame(Base & Width & Wide & Rep);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl
(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame));intros b n cell Seg W;exact(f_equal(fun m=>m cell)(f_equal(@memory 64 F)Frame)).
Qed.
Theorem YjFf {F}(s t:state 64 F)hp r key value bs tx dst site args:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ybb s hp r ->
w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->Yj s bs 32=Word dst ->Yj s tx 32=Word(Yv r) ->
Ya s(strlit "bouter")dst ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) ->
YhJ s(Yv r)key ->
lreach YKE s site t ->YJ site(strlit "htab_set")args ->
Ya t(strlit "bouter")dst /\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\
Yj t bs 32=Word dst /\Yj t tx 32=Word(Yv r) /\YhJ t(Yv r)key.
Proof.
intros M H Fit R B T D S Bind Item Key At Call.
destruct(YjyY s t site args(proj1 M)At Call)as(mid & Frame & Loc & Reach).
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact M).
assert(Hm:Yo mid hp)by(change(Yo(Yl mid)hp);rewrite Frame;exact H).
assert(Dm:Yj mid bs 32=Word dst)by(change(Yj(Yl mid)bs 32=Word dst);rewrite Frame;exact D).
assert(Sm:Yj mid tx 32=Word(Yv r))by(change(Yj(Yl mid)tx 32=Word(Yv r));rewrite Frame;exact S).
assert(Row:YhJ mid(Yv r)key)by(change(YhJ(Yl mid)(Yv r)key);rewrite Frame;exact Key).
refine(YjFm mid t hp r key value bs tx dst site args Mm Hm Fit(YeJe s mid hp r Frame R)B T Dm Sm _ _ Row Reach Call).
all:unfold Ya in *;rewrite Loc by discriminate;assumption.
Qed.
End Qav8.

Module Qchv.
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
Import QaI QY Qd0.
Import QAH.
Lemma Yh2d {F}(s:state 64 F)tab P:
YbcB s tab P ->YbcB s tab(YhJ s tab).
Proof.
intros(c & C & Rows);exists c;split;[exact C|intros i I].
destruct(Rows i I)as(ks & str & ord & j & K & S & O & L & _).
exists ks,str,ord,j;split;[exact K|split;[exact S|split;[exact O|split;[exact L|]]]].
exists i,c,ks,str,ord,j;auto 8.
Qed.
End Qchv.

Module QapD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.
Import QacU QAH Qara QbtV Qbs QaG Qae.
Import QaoN QY QaI QZ.
Import Qasw Qs5 QdF Qd9.

Import Qapc Qav8 Qchv Qlw Qajq Qazi Qaad QbD QmM QAH.
Import list.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Definition YaW9:exp 64:=Cmp asm.NotEqual(RField 0(Var Local(strlit "s")))(panLang.Const(n2w 0)).
Definition YaPr:prog 64:=Seq(If YaW9 YKE Skip)
(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])).
Definition YX2:prog 64:=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "outer");Var Local(strlit "i")]YaPr.


Lemma Ycsx {F}(x:state 64 F)body ls rt:
code x=Yi ->QJ.entry_call x(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]body ls rt ->
body=item_body /\exists aw i,Ya x(strlit "outer")aw /\FLOOKUP ls(strlit "t")=Some(ValWord aw) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "outer"))as[a|]eqn:A in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)(strlit "i"))as[i|]eqn:I in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a |- _=>destruct(Ye4 a(eq_sym H))as[aw ->]end.
match goal with H:snd(_,One)=shape_of i |- _=>destruct(Ye4 i(eq_sym H))as[ord ->]end.
split;[reflexivity|exists aw,ord;exact(conj A(conj eq_refl eq_refl))].
Qed.
Lemma YjjG {F}(s t:state 64 F)site args:
lreach YaPr s site t ->YJ site(strlit "htab_set")args ->
(exists w,eval s YaW9=Some(ValWord w) /\w<>n2w 0) /\lreach YKE s site t.
Proof.
intros R Call;unfold YaPr in R.
destruct(lreach_first _ _ _ _ R)as[(EQ & _)|(q & u & E & Tail)];[subst site;contradiction|].
inversion E;subst.
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Tail Call)as Bad;change(List.In args[])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Tail)as[(EQ & _)|(q & v & Step & End)];[subst site;contradiction|].
inversion Step;subst;destruct(bool_decide(w=n2w 0))eqn:B in End;cbn[negb]in End.
- exfalso;pose proof(Yfo _ _ _ _ _ _ End Call)as Bad;change(List.In args[])in Bad;exact Bad.
- split;[exists w;split;[assumption|intro Eq;unfold bool_decide in B;destruct(decide _);congruence]|exact End].
Qed.
End QapD.

Module Qav9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.
Import QacU QAH Qara QbtV Qbs QaG Qae.
Import QaoN QY QaI QZ.
Import Qasw Qs5 QdF Qd9.

Import Qapc Qav8 Qchv Qlw Qajq Qazi Qaad QbD QmM QAH.
Import list.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import QapD Qchv.
Import Qea Qd0 Qa4 Qcw.
Lemma YhlC {F}(s t:state 64 F)site args:
lreach YaPr s site t ->YJ site(strlit "htab_union_into")args ->
(exists w,eval s YaW9=Some(ValWord w) /\w<>n2w 0) /\lreach YKE s site t.
Proof.
intros R Call;unfold YaPr in R.
destruct(lreach_first _ _ _ _ R)as[(EQ & _)|(q & u & E & Tail)];[subst site;contradiction|].
inversion E;subst.
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Tail Call)as Bad;change(List.In args[])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Tail)as[(EQ & _)|(q & v & Step & End)];[subst site;contradiction|].
inversion Step;subst;destruct(bool_decide(w=n2w 0))eqn:B in End;cbn[negb]in End.
- exfalso;pose proof(Yfo _ _ _ _ _ _ End Call)as Bad;change(List.In args[])in Bad;exact Bad.
- split;[exists w;split;[assumption|intro Eq;unfold bool_decide in B;destruct(decide _);congruence]|exact End].
Qed.
End Qav9.

Module QaiB.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Definition YTl {F}(s:state 64 F)r sources:=
forall i count leaf v,Yaj s(Yv r)24 count ->w2n i<w2n count ->
memory s(Ye8(array_order(table_arrays_at r))i)=Word leaf ->
memory s(YbJ(array_nodes(table_arrays_at r))leaf(n2w 8))=Word v ->
exists src,List.In src sources /\Yv src=v /\Yas src=32.
End QaiB.

Module QBY.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Definition Ybls:prog 64:=Call(Some(None,None))(strlit "jset")[Var Local(strlit "outer");Var Local(strlit "addr");Var Local(strlit "inner")].


Definition YabH:prog 64:=Call(Some(Some(Local,strlit "inner"),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Definition Yo3:=Seq YabH Ybls.
End QBY.

Module QcXd.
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
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX QMs Qbyx QgP.
Import Q2i QwH QOV QajA.
Import QQp Qal4 Qq8 QnO Qbd Qmx.

 
Theorem YkAW {F}(s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab free next cap stride ->free<>n2w 0 ->Ykm s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(YbJ nodes free(n2w 8))=value.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
destruct(Head 72 free(or_introl eq_refl))as(Fd & Fv).
destruct(Ycfv entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz & Changed).
destruct(YbB6 entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yaj s tab off w ->Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(YZS pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
exact(YfGv pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail).
Qed.

 
Theorem YgPT {F}(s t:state 64 F)tab free successor next size stride keys nodes order pos cap(w:word 64)ret owns:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
Ydj s tab free next cap stride ->free<>n2w 0 ->Ykm s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->
w2n next<=cap+1 ->YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Ys5 s nodes(n2w(size*8))next owns ->Ys5 t nodes(n2w(size*8))next owns.
Proof.
intros M T V Own Head Nonzero Link Ix P Nx Layout0 Run Alloc i v I Tag Val.
destruct(classical_dec(i=free))as[->|Ne].
- unfold Yfa in Val;rewrite(YkAW s t tab free successor next size stride keys nodes order pos cap _ ret M T V Head Nonzero Link Ix P Layout0 Run)in Val.
injection Val as <-;exact Own.
- destruct(YbNE s t tab free successor next size stride keys nodes order pos cap _ ret M T V Head Nonzero Link Ix P Layout0 Run)as(Old & _).
unfold Yfa in Tag,Val;rewrite Old in Tag,Val by(first[lia|exact Ne]).
exact(Alloc i v I Tag Val).
Qed.
End QcXd.

Module Qchw.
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
Import QN QT QU QY QZ Qae Qad.
Import Qea Qd0 Qcf7 QLr Qav3 Qawh QazX QbA Qaz1 QayK Q80 QaCe Qavi QaEv.

Open Scope N_scope.

 



Lemma YbKB nodes(x y:word 64)o1 o2:
o1<32 ->o2<32 ->o1<>o2 ->YbJ nodes x(n2w o1)<>YbJ nodes y(n2w o2).
Proof.
intros A B D Hit;apply(f_equal Ybg2)in Hit;unfold YbJ in Hit.
rewrite !YjzW,!YjzX,!YeHT in Hit.
rewrite N.add_0_l,!(N.mod_small _ 32)in Hit by lia.
set(c:=Ybg2 nodes)in *;assert(c<32)by(unfold c,Ybg2;apply N.mod_lt;lia).
pose proof(N.div_mod(c+o1)32 ltac:(lia));pose proof(N.div_mod(c+o2)32 ltac:(lia)).
assert((c+o1)/32<=1)by(apply N.div_le_upper_bound;lia).
assert((c+o2)/32<=1)by(apply N.div_le_upper_bound;lia).
lia.
Qed.

Lemma YcYZ nodes(x y:word 64)o cap:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n x<=cap ->w2n y<=cap ->o<32 ->
YbJ nodes x(n2w o)=YbJ nodes y(n2w o) ->x=y.
Proof.
intros Room X Y O E;apply(f_equal w2n)in E.
assert(Ow:w2n(n2w o:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]).
rewrite !(YqO nodes _ _ cap)in E by assumption.
apply word_eq_w2n;lia.
Qed.

Lemma Yb0o tab nodes order cap off(x:word 64)o:
YlR tab nodes order cap ->off<88 ->w2n x<=cap ->o<32 ->(tab+n2w off)%w<>YbJ nodes x(n2w o).
Proof.
intros(TR & NR & OR)Off X O E;apply(f_equal w2n)in E.
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia).
rewrite(YqO nodes _ _ cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia|rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]]).
lia.
Qed.

Lemma YjTp order(i:word 64)cap:
w2n order+(cap+1)*8<=dimword 64 ->w2n i<=cap ->w2n(Ye8 order i)=w2n order+w2n i*8.
Proof.
intros Room I;unfold Ye8,word_add,word_mul;rewrite !w2n_n2w.
change(w2n(n2w 8:word 64))with 8.
change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;reflexivity.
Qed.

Lemma YguZ tab nodes order cap(j x:word 64)o:
YlR tab nodes order cap ->w2n j<=cap ->w2n x<=cap ->o<32 ->Ye8 order j<>YbJ nodes x(n2w o).
Proof.
intros(TR & NR & OR)J X O E;apply(f_equal w2n)in E.
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
rewrite(YjTp order j cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia]).
rewrite(YqO nodes _ _ cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia|rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]]).
rewrite w2n_n2w,N.mod_small in E by(change(o<18446744073709551616);lia).
lia.
Qed.

Lemma YgFY m tab leaf nodes order cap(x:word 64):
Y8 m tab 40=nodes ->Y8 m tab 48=order ->YlR tab nodes order cap ->w2n x<=cap ->
w2n(Yfz m nodes leaf 16)<=cap ->
YSl m tab leaf(YbJ nodes x(n2w 0))=m(YbJ nodes x(n2w 0)).
Proof.
intros N40 N48 R X Pos.
unfold YSl;cbv zeta;rewrite N40.
rewrite Yxe by(intro E;exact(Yb0o tab nodes order cap 24 x 0 R ltac:(lia)X ltac:(lia)(eq_sym E))).
unfold Ya9B,YaKZ;cbv zeta;rewrite N48.
destruct(bool_decide _);[reflexivity|].
rewrite Yxe by(intro E;exact(YbKB nodes x _ 0 16 ltac:(lia)ltac:(lia)ltac:(lia)E)).
rewrite Yxe by(intro E;exact(YguZ tab nodes order cap _ x 0 R Pos X ltac:(lia)(eq_sym E))).
reflexivity.
Qed.

 
End Qchw.

Module Q7F.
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
Import QcXd Qmx QlE Qchw Q5m QabX.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Lemma Ykke {F}(s t:state 64 F)tab ks ns ord pos size stride cap idx bits next owns ret:
Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->YdP s tab ks ns ord pos size stride cap ->w2n next<=cap+1 ->
evaluate(Ybwx,s)=(Some(panSem.Return ret),t) ->
Ys5 s ns bits next owns ->Ys5 t ns bits next owns.
Proof.
intros T I Lay Max E Alloc;pose proof Lay as(R & _).
destruct(YcM _ _ _ _ _ _ E)as(u & Put & End).
destruct(YbE _ _ _(Var Local(strlit "nl"))_ _(Ybc _ _ _(n2w 56)T)I Put)as(_ & _ & Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ Eu;subst t|discriminate End].
intros i v Ii Tag Val;unfold Yfa in Tag,Val;change(memory(empty_locals u))with(memory u)in Tag,Val.
assert(Ic:w2n i<=cap)by lia.
rewrite Other in Tag by(intro Eq;exact(Yb0o tab ns ord cap 56 i 24 R ltac:(lia)Ic ltac:(lia)(eq_sym Eq))).
rewrite Other in Val by(intro Eq;exact(Yb0o tab ns ord cap 56 i 8 R ltac:(lia)Ic ltac:(lia)(eq_sym Eq))).
exact(Alloc i v Ii Tag Val).
Qed.

 
Theorem YkAK {F}(s t:state 64 F)r next i rest w ret owns:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord(n2w 0)size stride cap ->
Ydj s tab i next cap stride ->YuG s tab ns next(fun _=>False)(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) ->
Ys5 s ns(n2w(size*8))next owns ->Ys5 t ns(n2w(size*8))next owns.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Max M T V Own Run Alloc.
pose proof Pool as(_ & _ & All & Link & _);inversion All as[|? ? [Inside _]_];subst.
pose proof Layout as(R & _).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Inside;change(0<0<w2n next)in Inside;lia).
assert(B:w2n i<=cap)by lia.
assert(Acc:Ykm s ns i 0(Yri rest))by(split;[exact Link|exact(YaQh s r i M Low Align R B)]).
assert(Cap:2<=cap)by lia.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as <- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yb8s entry z tab i(Yri rest)next size stride ks ns ord(n2w 0)cap(Word w)val M eq_refl eq_refl Head Nz Acc B ltac:(change(0<cap);lia)Layout Call)
as(-> & _ & _ & Layz).
pose proof(YgPT entry z tab i(Yri rest)next size stride ks ns ord(n2w 0)cap w _ owns M eq_refl eq_refl Own Head Nz Acc B ltac:(change(0<cap);lia)ltac:(lia)Layout Call Alloc)as Leafed.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
exact(Ykke pre u tab ks ns ord _ size stride cap i _ next owns ret(Yav s(strlit "nl")(ValWord i)(strlit "t")tab ltac:(discriminate)T)(YaS _ _ _)Layz ltac:(lia)Tail Leafed).
Qed.

 
Theorem YkAO {F}(s t:state 64 F)r next i rest w ret owns:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord(n2w 0)size stride cap ->
Ydj s tab i next cap stride ->YuG s tab ns next(fun _=>False)(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
Yd5 s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ys5 s ns(n2w(size*8))next owns ->Ys5 t ns(n2w(size*8))next owns.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Max M T V Own Empty Run Alloc.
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
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(ValWord w))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[res|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab i next cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdP st0 tab ks ns ord(n2w 0)size stride cap)by(change(YdP z tab ks ns ord(n2w 0)size stride cap);unfold YdP,Yaj,Yj;rewrite Dom,Mem;exact Layout).
assert(Pool0:YuG st0 tab ns next(fun _=>False)(i::rest))by(exact(YadQ s st0 _ _ _ _ _ Mem Dom Pool)).
assert(Alloc0:Ys5 st0 ns(n2w(size*8))next owns)by(unfold Ys5,Yfa;change(memory st0)with(memory z);rewrite Mem;exact Alloc).
exact(YkAK st0 fin r next i rest w ret owns Low Align Layout0 Head0 Pool0 Max(YP _ entry _ _ Call M)T0 V0 Own R Alloc0).
Qed.

 
Theorem Yeqy {F}(s t:state 64 F)hp r w ret owns:
let tab:=Yv r in let bits:=(n2w(Yas r)*n2w 8)%w in
Ybb s hp r ->Yd5 s tab ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->YgQ s tab bits owns ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YgQ t tab bits owns.
Proof.
intros tab bits(Base & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape)Empty M T V Own Owned Run.
unfold tab in *.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z & _)|(_ & root & tag & Index & _)];[exact Z|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Top & _) & _);unfold Yd5 in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite <-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct Owned as(ns0 & next0 & S40 & S64 & Rows).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as H64.
destruct Ns as[_ N40];destruct S40 as[_ A40];rewrite N40 in A40;injection A40 as <-.
destruct H64 as[_ N64];destruct S64 as[_ A64];rewrite N64 in A64;injection A64 as <-.
unfold bits in Rows|-*;rewrite word_mul_n2w in Rows|-*.
destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold YsZ in Bal;change(w2n next=1)in Bal;rewrite <-(n2w_w2n next),Bal;reflexivity);subst next.
assert(Fresh:Y2r s hp tab(Yas r)(table_stride r)(table_arrays_at r)).
{ split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;exact(conj Lay(conj Head Empty))]]]]]. }
destruct(YdwP s t r hp(Word w)ret Fresh Empty M T V Run)as(_ & Lt & Ht & _).
pose proof(Ydtz s t tab(n2w 1)(Yas r)(table_stride r)_ _ _(n2w 0)(YcT(table_arrays_at r))(Word w)ret M T V Empty Head
ltac:(change(1<=YcT(table_arrays_at r));lia)ltac:(change(0<YcT(table_arrays_at r));lia)Lay Run)as Stored.
exists(array_nodes(table_arrays_at r)),(n2w 2).
pose proof Lt as(_ & _ & _ & _ & _ & _ & _ & _ & Nt & _).
split;[exact Nt|split;[exact(Ht 64 _(or_intror(or_introl eq_refl)))|]].
intros j v J Tag Val;change(0<w2n j<2)in J;assert(Ej:j=n2w 1)by(apply word_eq_w2n;change(w2n j=1);lia).
subst j;unfold Yfa in Val;rewrite Stored in Val;injection Val as <-;exact Own.
- assert(Pool':YuG s tab(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H & U & A & Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j[B _];split;[exact B|tauto]. }
destruct(YgPO s t r next i rest(Word w)ret Base An Lay Head Pool' Bal(proj2 Nx)M T V Empty Run)as(_ & Lt & Ht & _).
exists(array_nodes(table_arrays_at r)),next.
pose proof Lt as(_ & _ & _ & _ & _ & _ & _ & _ & Nt & _).
split;[exact Nt|split;[exact(Ht 64 _(or_intror(or_introl eq_refl)))|]].
exact(YkAO s t r next i rest w ret owns Base An Lay Head Pool'(proj2 Nx)M T V Own Empty Run Rows).
Qed.
End Q7F.

Module QamJ.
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
Import QVn QaZL QbfH QbhG Qlx Qli.
Definition relocated_row r keys nodes order:=
Build_table_instance(Yv r)(Yas r)(table_lanes r)
(Build_table_arrays keys nodes order(YcT(table_arrays_at r))).
Import Qmx QlE Qapy QVn QaZL QfJ Qa5h.

 
Lemma YjtU {F}(s:state 64 F)tab keys nodes order size stride cap pos next:
Yaj7 s tab keys nodes order size stride cap pos next ->YxL s tab keys nodes order size stride cap pos next.
Proof. intros(LH & root & live & tag & (Routed & _) & Before);split;[exact LH|exists root,live,tag;exact(conj Routed Before)]. Qed.

Theorem Yf4n {F}(s t:state 64 F)hp r pos frontier live tag root key w ret owns:
let a:=table_arrays_at r in let tab:=Yv r in let cap:=YcT a in let size:=Yas r in
Ybb s hp r ->0<w2n pos ->YqJ s r pos frontier live tag[]root ->w2n frontier=cap ->
Yo s hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")w ->owns w ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ys5 s(array_nodes a)(n2w size*n2w 8)%w frontier owns ->
YgQ t tab(n2w size*n2w 8)%w owns.
Proof.
intros a tab cap size(Base & Width & Wide & Min & Ak & An & Ao & End & Rep)Pos Row AtCap Heap Limit M T K V Own Run Alloc.
pose proof(YbJm s r pos frontier live tag root Row)as LR.
pose proof(YjtU _ _ _ _ _ _ _ _ _ _ LR)as Ready.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold YsZ in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,YcT,a;lia).
assert(Nz:0<w2n frontier)by(destruct Nx;lia).
assert(Le:w2n frontier<=cap)by lia.
exact(Ye6L s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap frontier w key ret owns
Ready Nz Le Room Cap Heap Limit KBase An Ao End M T V K Width Alloc Own Run).
Qed.
End QamJ.

Module Qanh.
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
Import QN QT QU QY QZ Qae Qad.
Import Qea Qd0 Qcf7 QLr Qav3 Qawh QazX QbA Qaz1 QayK Q80 QaCe Qavi QaEv.
Import Qbd QgP Qja Qmx Qchw.

Open Scope N_scope.

 
Lemma Ygr1 m tab leaf nodes order cap root bits live tag(j:word 64)o:
Y8 m tab 40=nodes ->Y8 m tab 48=order ->YlR tab nodes order cap ->
(forall i,live i ->w2n i<=cap) ->w2n(Yfz m nodes leaf 16)<=cap ->
journal_parent_links m nodes root bits live tag ->
(forall i,live i ->m(YbJ nodes i(n2w 24))=Word(tag i)) ->
live leaf ->leaf<>root ->w2n j<=cap ->o<32 ->o<>0 ->o<>16 ->
(o=8 ->m(YbJ nodes j(n2w 24))=Word bits) ->
~List.In(YbJ nodes j(n2w o))(YbXC m tab leaf).
Proof.
intros N40 N48 R Bound Pos Links Tags Ll Nr Ij O O0 O16 LeafTag.
pose proof Links as[NZ RP Back Dist Parent].
destruct(Parent leaf Ll Nr)as(Lp & Tp & _).
set(p:=Yfz m nodes leaf 0)in *.
pose proof(Bound p Lp)as Ip;pose proof(Bound leaf Ll)as Il.
pose proof R as(TR & NR & OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Hdr:forall off,off<88 ->(tab+n2w off)%w<>YbJ nodes j(n2w o))
by(intros off Off;exact(Yb0o tab nodes order cap off j o R Off Ij O)).
assert(Off:forall(x:word 64)o',o'<32 ->o'<>o ->YbJ nodes x(n2w o')<>YbJ nodes j(n2w o))
by(intros x o' O' D;exact(YbKB nodes x j o' o O' O D)).
unfold YbXC;cbv zeta;rewrite N40,N48.
unfold YcyM,YdRy,YaoJ;cbv zeta.
rewrite(YgFY m tab leaf nodes order cap leaf N40 N48 R Il Pos).
change(theWord(m(YbJ nodes leaf(n2w 0))))with p.
rewrite(YgFY m tab leaf nodes order cap p N40 N48 R Ip Pos).
set(g:=theWord(m(YbJ nodes p(n2w 0))))in *.
cbn[List.In app].
intros H;destruct H as[H|H];[exact(Hdr 24 ltac:(lia)H)|].
apply List.in_app_or in H;destruct H as[H|H].
{ destruct(bool_decide _)in H;[contradiction|cbn[List.In]in H].
destruct H as[H|[H|[]]];[exact(YguZ tab nodes order cap _ j o R Pos Ij O H)|exact(Off _ 16 ltac:(lia)ltac:(lia)H)]. }
cbn[List.In]in H;destruct H as[H|[H|H]];[exact(Off _ 0 ltac:(lia)ltac:(lia)H)|exact(Hdr 72 ltac:(lia)H)|].
destruct(bool_decide _)in H;cbn[List.In]in H.
- destruct H as[H|[]];exact(Hdr 56 ltac:(lia)H).
- destruct H as[H|[H|[H|[H|[]]]]].
+ exact(Off _ 0 ltac:(lia)ltac:(lia)H).
+ unfold YaJ6 in H;destruct(bool_decide(g=n2w 0))eqn:G0 in H;[exact(Hdr 56 ltac:(lia)H)|].
assert(G1:g<>n2w 0)by(intro Z;apply(proj2(bool_decide_spec(g=n2w 0)))in Z;congruence).
destruct(bool_decide _)in H;[|exact(Off _ 16 ltac:(lia)ltac:(lia)H)].
destruct(N.eq_dec o 8)as[->|Ne];[|exact(Off _ 8 ltac:(lia)ltac:(lia)H)].
destruct(classical_dec(p=root))as[Pr|Pn].
* apply G1;unfold g;rewrite Pr;exact RP.
* destruct(Parent p Lp Pn)as(Lg & Tg & _).
pose proof(YcYZ nodes g j 8 cap Room(Bound g Lg)Ij ltac:(lia)H)as Eg.
apply Tg;change(tag g=bits).
pose proof(Tags g Lg)as Tgw;change(Yfz m nodes p 0)with g in Tgw;rewrite Eg,(LeafTag eq_refl)in Tgw.
injection Tgw as E;rewrite Eg;exact(eq_sym E).
+ exact(Off _ 0 ltac:(lia)ltac:(lia)H).
+ exact(Hdr 72 ltac:(lia)H).
Qed.

Theorem Yipu {F}(s t:state 64 F)tab leaf nodes order cap root bits live tag next owns:
Y8(memory s)tab 40=nodes ->Y8(memory s)tab 48=order ->YlR tab nodes order cap ->
(forall i,live i ->w2n i<=cap) ->w2n(Yfz(memory s)nodes leaf 16)<=cap ->
journal_parent_links(memory s)nodes root bits live tag ->
(forall i,live i ->memory s(YbJ nodes i(n2w 24))=Word(tag i)) ->
live leaf ->leaf<>root ->w2n next<=cap+1 ->
memory t=YGM(memory s)tab leaf ->
Ys5 s nodes bits next owns ->Ys5 t nodes bits next owns.
Proof.
intros N40 N48 R Bound Pos Links Tags Ll Nr Nx M Alloc i v I Tag Val.
assert(Ij:w2n i<=cap)by lia.
unfold Yfa in Tag,Val;rewrite M in Tag,Val.
rewrite Ydrm in Tag
by exact(Ygr1 _ tab leaf nodes order cap root bits live tag i 24 N40 N48 R Bound Pos Links Tags Ll Nr Ij ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intro E;discriminate E)).
rewrite Ydrm in Val
by exact(Ygr1 _ tab leaf nodes order cap root bits live tag i 8 N40 N48 R Bound Pos Links Tags Ll Nr Ij ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros _;exact Tag)).
exact(Alloc i v I Tag Val).
Qed.

 



Import Qgn Qbfy QKv Qak QaF Q8E.
 
Lemma YlGC {F}(s t:state 64 F)nodes idx(w:word 64)ret:
eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(ValWord w) ->
evaluate(YPV,s)=(Some(panSem.Return ret),t) ->memory t(YbJ nodes idx(n2w 8))=Word w.
Proof.
intros Nodes Leaf V Run.
change(evaluate(Seq(Store Yajy(Var Local(strlit "value")))
(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Write & Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;
destruct(_<=?_)in Done;[injection Done as _ <-|discriminate Done].
assert(A:eval s Yajy=Some(ValWord(YbJ nodes idx(n2w 8)))).
{ unfold Yajy;cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
exact(proj1(proj2(YbE s u _ _ _ _ A V Write))).
Qed.

Theorem YjZi {F}(s t:state 64 F)tab nodes order cap idx(w:word 64)bits next owns ret:
YlR tab nodes order cap ->w2n idx<=cap ->w2n next<=cap+1 ->
eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(ValWord w) ->owns w ->
evaluate(YPV,s)=(Some(panSem.Return ret),t) ->
Ys5 s nodes bits next owns ->Ys5 t nodes bits next owns.
Proof.
intros R Ix Nx Nodes Leaf V Own Run Alloc i v I Tag Val.
destruct(Ya09 s t nodes idx(Word w)ret Nodes Leaf V Run)as(_ & Mem).
pose proof R as(TR & NR & OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
unfold Yfa in Tag,Val.
rewrite Mem in Tag by exact(YbKB nodes i idx 24 8 ltac:(lia)ltac:(lia)ltac:(lia)).
destruct(classical_dec(i=idx))as[->|Ne].
- rewrite(YlGC s t nodes idx w ret Nodes Leaf V Run)in Val;injection Val as <-;exact Own.
- rewrite Mem in Val by(intro E;exact(Ne(YcYZ nodes i idx 8 cap Room ltac:(lia)Ix ltac:(lia)E))).
exact(Alloc i v I Tag Val).
Qed.
End Qanh.

Module QdoF.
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
Import QN QT QU QY QZ Qae Qad.
Import Qea Qd0 Qcf7 QLr Qav3 Qawh QazX QbA Qaz1 QayK Q80 QaCe Qavi QaEv.
Import Qbd QgP Qmx Qchw QLC Qaar QwH QaI Qgn Qalq QZa Q1g QsR.

Open Scope N_scope.

 
Lemma YjhZ nodes idx bit:
initialized_word Yade nodes idx bit(YbJ nodes idx(n2w 24))=fun old=>Word bit.
Proof.
apply functional_extensionality;intro old;cbn[initialized_word Yade].
match goal with|-context[decide(?a = ?a)]=>destruct(decide(a=a))as[_|Nq];[reflexivity|contradiction(Nq eq_refl)]end.
Qed.

 
Theorem Yka3 {F}(s t:state 64 F)tab nodes order cap free successor bit bits next owns ret:
YlR tab nodes order cap ->w2n free<=cap ->w2n next<=cap+1 ->bit<>bits ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Yaj s tab 72 free ->free<>n2w 0 ->Ykm s nodes free 0 successor ->Yaj s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
Ys5 s nodes bits next owns ->Ys5 t nodes bits next owns /\
memory t(YbJ nodes free(n2w 24))=Word bit /\
(forall i o,w2n i<=cap ->i<>free ->o<32 ->memory t(YbJ nodes i(n2w o))=memory s(YbJ nodes i(n2w o))) /\
(forall off,off<72 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
Proof.
intros R Ix Nx NB C T Bit Head NZ Link Ns Run Alloc.
destruct(Ybxk s t tab nodes free successor bit ret C T Bit Head NZ Link Ns Run)as(_ & _ & Mem).
pose proof R as(TR & NR & OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Tag24:memory t(YbJ nodes free(n2w 24))=Word bit)by(rewrite Mem,YjhZ;reflexivity).
assert(Keep:forall a,~YTo nodes free a ->a<>(tab+n2w 72)%w ->memory t a=memory s a).
{ intros a Na Nh;rewrite Mem,YUG by exact Na;destruct(decide(a=(tab+n2w 72)%w));[contradiction|reflexivity]. }
assert(Others:forall i o,w2n i<=cap ->i<>free ->o<32 ->memory t(YbJ nodes i(n2w o))=memory s(YbJ nodes i(n2w o))).
{ intros i o Ib Ne O;apply Keep.
- intros(k & In & E);cbn in In.
assert(Kb:k<32)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct(N.eq_dec o k)as[->|D].
+ exact(Ne(YcYZ nodes i free k cap Room Ib Ix Kb E)).
+ exact(YbKB nodes i free o k O Kb D E).
- intro E;exact(Yb0o tab nodes order cap 72 i o R ltac:(lia)Ib O(eq_sym E)). }
assert(Hdr:forall off,off<72 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Off;apply Keep.
- intros(k & In & E);cbn in In.
assert(Kb:k<32)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
exact(Yb0o tab nodes order cap off free k R ltac:(lia)Ix Kb E).
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|exact(conj Tag24(conj Others Hdr))].
intros i v I Tag Val.
destruct(classical_dec(i=free))as[->|Ne].
- exfalso;unfold Yfa in Tag;rewrite Tag24 in Tag;injection Tag as E;exact(NB E).
- unfold Yfa in Tag,Val;rewrite Others in Tag,Val by(first[lia|exact Ne]).
exact(Alloc i v I Tag Val).
Qed.

 
Lemma YgR2 tab nodes order cap ni nl n p(i w:word 64)o:
YlR tab nodes order cap ->w2n i<=cap ->o<32 ->o<>0 ->o<>16 ->
List.In(YbJ nodes i(n2w o),w)(YOz tab nodes ni nl n p) ->
o=8 /\(YbJ nodes ni(n2w 8)=YbJ nodes i(n2w 8) \/YbJ nodes p(n2w 8)=YbJ nodes i(n2w 8)).
Proof.
intros R Ib O O0 O16 H;unfold YOz in H;cbn[List.In]in H.
assert(D0:forall x,YbJ nodes x(n2w 0)<>YbJ nodes i(n2w o))
by(intros x;exact(YbKB nodes x i 0 o ltac:(lia)O ltac:(lia))).
assert(D16:forall x,YbJ nodes x(n2w 16)<>YbJ nodes i(n2w o))
by(intros x;exact(YbKB nodes x i 16 o ltac:(lia)O ltac:(lia))).
assert(D8:forall x,o<>8 ->YbJ nodes x(n2w 8)<>YbJ nodes i(n2w o))
by(intros x Ne;exact(YbKB nodes x i 8 o ltac:(lia)O ltac:(lia))).
assert(H56:(tab+n2w 56)%w<>YbJ nodes i(n2w o))
by exact(Yb0o tab nodes order cap 56 i o R ltac:(lia)Ib O).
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

Theorem YkF8 {F}(s t:state 64 F)tab nodes order cap ni nl n p bits next owns ret:
YlR tab nodes order cap ->w2n next<=cap+1 ->w2n ni<=cap ->w2n p<=cap ->
memory s(YbJ nodes ni(n2w 24))<>Word bits ->
(p=n2w 0 \/memory s(YbJ nodes p(n2w 24))<>Word bits) ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
Ys5 s nodes bits next owns ->Ys5 t nodes bits next owns.
Proof.
intros R Nx Bi Bp Ni Pp T Read I L N P Run Alloc i v Iv Tag Val.
pose proof(YaOL s t tab nodes ni nl n p ret T Read I L N P Run)as Foot.
pose proof R as(TR & NR & OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Ib:w2n i<=cap)by lia.
unfold Yfa in Tag,Val.
assert(T24:memory s(YbJ nodes i(n2w 24))=Word bits).
{ destruct(Foot(YbJ nodes i(n2w 24)))as[Same|(w & _ & In)];[rewrite <-Same;exact Tag|].
destruct(YgR2 tab nodes order cap ni nl n p i w 24 R Ib ltac:(lia)ltac:(lia)ltac:(lia)In)as(E & _);discriminate E. }
apply(Alloc i v Iv T24);unfold Yfa.
destruct(Foot(YbJ nodes i(n2w 8)))as[Same|(w & _ & In)];[rewrite <-Same;exact Val|].
destruct(YgR2 tab nodes order cap ni nl n p i w 8 R Ib ltac:(lia)ltac:(lia)ltac:(lia)In)as(_ & [E|E]).
- pose proof(YcYZ nodes ni i 8 cap Room Bi Ib ltac:(lia)E)as <-;contradiction(Ni T24).
- pose proof(YcYZ nodes p i 8 cap Room Bp Ib ltac:(lia)E)as <-.
destruct Pp as[->|Pp];[change(w2n(n2w 0:word 64))with 0 in Iv;lia|contradiction(Pp T24)].
Qed.
End QdoF.

Module QdoG.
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
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ Qa7 QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX QMs Qbyx.
Import Q2i QOV QajA.
Import Qbd QgP QmG Qmx QbWb QwH Qra QabX QsR Qalq Qchw QdoF.

 
Theorem YgcG {F}(s t:state 64 F)tab nodes order cap stride frontier rest nl n p d bits owns ret:
let ni:=YPQ frontier rest in
YlR tab nodes order cap ->Yaj s tab 40 nodes ->
Ydj s tab(Yri rest)frontier cap stride ->
Forall(fun j:word 64=>0<w2n j<w2n frontier)rest ->pool_links s nodes rest ->
(forall j,w2n j<=cap ->memaddrs s(YbJ nodes j(n2w 0))) ->
w2n frontier<=cap ->w2n(YP2 frontier rest)<=cap+1 ->w2n ni<=cap ->w2n p<=cap ->d<>bits ->
(p=n2w 0 \/(p<>ni /\memory s(YbJ nodes p(n2w 24))<>Word bits)) ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
Ys5 s nodes bits frontier owns ->Ys5 t nodes bits(YP2 frontier rest)owns.
Proof.
intros ni R Ns Head Inside Links NodeDom Max Max' Bi Bp NB Pc C T D L N P Run Alloc.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,D in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Te:Ya entry(strlit "t")tab)by reflexivity.
assert(Be:Ya entry(strlit "bit")d)by reflexivity.
assert(Ce:code entry=Yi)by exact C.
assert(Ae:Ys5 entry nodes bits frontier owns)by exact Alloc.
assert(Ne:Yaj entry tab 40 nodes)by exact Ns.
pose proof R as(TR & NR & OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Step:id=ValWord ni /\Ys5 z nodes bits(YP2 frontier rest)owns /\
memory z(YbJ nodes ni(n2w 24))=Word d /\
(forall i o,w2n i<=cap ->i<>ni ->o<32 ->memory z(YbJ nodes i(n2w o))=memory s(YbJ nodes i(n2w o))) /\
Yaj z tab 40 nodes).
{ destruct(evaluate_invariants _ _ _ _ Call)as(Dz & _).
destruct rest as[|j tail].
- assert(UH:YC0 entry tab frontier(n2w cap)).
{ intros off w Case;apply Head;destruct Case as[E|[E|E]];[left|right;left|right;right;left];exact E. }
destruct(Ycdj entry z tab nodes order frontier cap d id R Max Ce Te Be UH Ne Call)as(-> & TagL & HK & Old & _).
split;[reflexivity|split;[exact(YgcB entry z tab nodes order frontier cap d bits _ owns R Max Ce Te Be UH Ne Ae NB Call)|]].
split;[exact TagL|split;[intros i o Ib Nei O;exact(Old i o Ib Nei O)|]].
destruct Ns as(Nd & Nv);split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact Nd|rewrite(HK 40 ltac:(lia));exact Nv].
- inversion Inside as[|? ? Jb _];subst.
destruct Links as(Jl & _).
assert(Jnz:j<>n2w 0)by(intro E;rewrite E in Jb;change(0<0<w2n frontier)in Jb;lia).
assert(Vf:Ykm entry nodes j 0(Yri tail))by(split;[exact Jl|exact(NodeDom j ltac:(lia))]).
assert(S72:Yaj entry tab 72 j)by exact(Head 72 j(or_introl eq_refl)).
destruct(Ybxk entry z tab nodes j(Yri tail)d id Ce Te Be S72 Jnz Vf Ne Call)as(-> & _ & _).
destruct(Yka3 entry z tab nodes order cap j(Yri tail)d bits frontier owns _ R ltac:(lia)ltac:(cbn in Max';lia)NB Ce Te Be S72 Jnz Vf Ne Call Ae)
as(Az & Tz & Oz & Hz).
split;[reflexivity|split;[exact Az|split;[exact Tz|split;[exact Oz|]]]].
destruct Ns as(Nd & Nv);split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact Nd|unfold Yj;rewrite(Hz 40 ltac:(lia));exact Nv]. }
destruct Step as(-> & Az & Tz & Oz & Sz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "ni")ni)by apply YaS.
assert(Lp:Ya pre(strlit "nl")nl)by(apply Yav;[discriminate|exact L]).
assert(Np:Ya pre(strlit "n")n)by(apply Yav;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yav;[discriminate|exact P]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes))by exact(Ydn pre tab 40 nodes Tp(proj1 Sz)(proj2 Sz)).
assert(NiT:memory pre(YbJ nodes ni(n2w 24))<>Word bits)by(change(memory z(YbJ nodes ni(n2w 24))<>Word bits);rewrite Tz;intro E;injection E as E;exact(NB E)).
assert(PT:p=n2w 0 \/memory pre(YbJ nodes p(n2w 24))<>Word bits).
{ destruct Pc as[Z|(Pn & Pt)];[left;exact Z|right].
change(memory z(YbJ nodes p(n2w 24))<>Word bits);rewrite Oz by(first[exact Bp|exact Pn|lia]);exact Pt. }
exact(YkF8 pre fin tab nodes order cap ni nl n p bits(YP2 frontier rest)owns ret R Max' Bi Bp NiT PT Tp Read Ip Lp Np Pp Tail Az).
Qed.

Import QQF Qal4 QcXd QFL QVm QYM Qar Qa4 QalM QQ Qja QYB.
Import Parameters.
Import alignment.

 
Theorem YkA0 {F}(s t:state 64 F)r pos frontier live tag i rest root n p d w ret owns:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
Ys5 s ns bits frontier owns ->Ys5 t ns bits(YP2 frontier rest)owns.
Proof.
intros a ns tab size ord cap bits Low Al Pos Row Sub Path Cut M T D V Own N P Run Alloc.
pose proof Row as(Lay & Head & (Free & ND & All & Links) & Bal & Nx & Bound & (Index & _) & _).
inversion All as[|? ? [Ix Dead]Others];subst;change(0<w2n frontier<=cap)in Nx.
destruct Links as(Link & RestLinks).
pose proof Index as(R & _ & _ & _ & _ & _ & _ & (Ord & _) & _).
pose proof R as(TR & NR & OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Room:w2n pos<cap)by(unfold YsZ in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(Bi:w2n i<=cap)by lia.
assert(Inz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(Tn:w2n(tag n)<=w2n bits)by exact(proj1(proj2(Ord n Sub))).
assert(NB:d<>bits)by(intro E;rewrite E in Cut;lia).
assert(Bp:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
assert(Vf:Ykm s ns i 0(Yri rest))by(split;[exact Link|exact(YaQh s r i M Low Al R Bi)]).
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Me:mapped entry)by exact M.
assert(Te:Ya entry(strlit "t")tab)by reflexivity.
assert(Ve:FLOOKUP(locals entry)(strlit "value")=Some(ValWord w))by reflexivity.
destruct(Yb8s entry z tab i(Yri rest)frontier size(Qar.table_stride r)(array_keys a)ns ord pos cap(Word w)id Me Te Ve Head Inz Vf Bi Room Lay Call)
as(-> & _ & Hz & Layz).
destruct(YbNE entry z tab i(Yri rest)frontier size(Qar.table_stride r)(array_keys a)ns ord pos cap(Word w)_ Me Te Ve Head Inz Vf Bi Room Lay Call)as(Old & _).
pose proof(YgPT entry z tab i(Yri rest)frontier size(Qar.table_stride r)(array_keys a)ns ord pos cap w _ owns Me Te Ve Own Head Inz Vf Bi Room ltac:(lia)Lay Call)as Leafed.
rewrite <-word_mul_n2w in Leafed;specialize(Leafed Alloc).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Mp:mapped pre)by exact(YP _ entry _ _ Call Me).
assert(Low1:forall j,w2n j<=cap ->j<>i ->forall o,o<32 ->memory pre(YbJ ns j(n2w o))=memory s(YbJ ns j(n2w o)))
by(intros j Jb Jn o O;exact(Old j o Jb Jn O)).
assert(Ins:Forall(fun j:word 64=>0<w2n j<w2n frontier)rest)by(eapply Forall_impl;[|exact Others];intros j(J & _);exact J).
assert(LinksP:pool_links pre ns rest).
{ apply(YakF s pre ns rest RestLinks);intros j J;rewrite Forall_forall in Others;destruct(Others j J)as(Jb & JD).
assert(Jn:j<>i)by(intro E;subst j;inversion ND as[|? ? Fresh _];subst;exact(Fresh J)).
assert(Jc:w2n j<=cap)by lia.
exact(Low1 j Jc Jn 0 ltac:(lia)). }
assert(Max':w2n(YP2 frontier rest)<=cap+1).
{ destruct rest as[|j tail];unfold YP2.
- assert(F1:w2n frontier<=cap)by(destruct Nx;lia).
assert(F2:w2n frontier+1<dimword 64)by(unfold cap,a in *;change(dimword 64)with 18446744073709551616;lia).
rewrite(Yq frontier 1 F2);lia.
- destruct Nx as(_ & Nx2);lia. }
assert(Bni:w2n(YPQ frontier rest)<=cap)by(destruct rest as[|j tail];[unfold YPQ;destruct Nx;lia|inversion Ins as[|? ? Jb _];subst;unfold YPQ;destruct Nx;lia]).
assert(NotLiveNi:~live(YPQ frontier rest)).
{ destruct rest as[|j tail];cbn[YPQ];[intro J;pose proof(Bound _ J);lia|inversion Others as[|? ? [_ JD]_];subst;exact JD]. }
assert(Pc:p=n2w 0 \/(p<>YPQ frontier rest /\memory pre(YbJ ns p(n2w 24))<>Word bits)).
{ destruct Path as[(-> & _)|(Alive & Less & _)];[left;reflexivity|right].
split;[intro E;apply NotLiveNi;rewrite <-E;exact Alive|].
assert(Pi:p<>i)by(intro E;apply Dead;rewrite <-E;exact Alive).
assert(E1:memory pre(YbJ ns p(n2w 24))=memory s(YbJ ns p(n2w 24)))by exact(Low1 p Bp Pi 24 ltac:(lia)).
destruct(Ord p Alive)as((Tp & _) & _);unfold Yfa in Tp.
assert(E2:memory s(YbJ ns p(n2w 24))=Word(tag p))by exact Tp.
rewrite E1,E2.
intro E;injection E as E;rewrite E in Less;lia. }
assert(Np:Yaj pre tab 40 ns)by exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layz))))))))).
assert(NodeDom:forall j,w2n j<=cap ->memaddrs pre(YbJ ns j(n2w 0)))by(intros j Jb;exact(YaQh pre r j Mp Low Al R Jb)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yav;[discriminate|exact D]).
assert(Lp:Ya pre(strlit "nl")i)by apply YaS.
assert(Nq:Ya pre(strlit "n")n)by(apply Yav;[discriminate|exact N]).
assert(Pq:Ya pre(strlit "p")p)by(apply Yav;[discriminate|exact P]).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
assert(Cp:code pre=Yi)by exact(proj1 Mp).
exact(YgcG pre fin tab ns ord cap(Qar.table_stride r)frontier rest i n p d bits owns ret R Np Hz Ins LinksP NodeDom
Fc Max' Bni Bp NB Pc Cp Tp Dp Lp Nq Pq Tail Leafed).
Qed.

Import QwX Q54.
 
Theorem YiSk {F}(s t:state 64 F)r pos frontier live tag root n p d w ret owns:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag[]root ->w2n frontier+1<=cap ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
Ys5 s ns bits frontier owns ->Ys5 t ns bits((frontier+n2w 1)+n2w 1)%w owns.
Proof.
intros a ns tab size ord cap bits Low Al Pos Row Pair Sub Path Cut M T D V Own N P Run Alloc.
pose proof Row as(Lay & Head & _ & Bal & Nx & Bound & (Index & _) & _).
change(0<w2n frontier<=cap)in Nx.
pose proof Index as(R & _ & _ & _ & _ & _ & _ & (Ord & _) & _).
pose proof R as(TR & NR & OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Room:w2n pos<cap)by(unfold YsZ in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
assert(Tn:w2n(tag n)<=w2n bits)by exact(proj1(proj2(Ord n Sub))).
assert(NB:d<>bits)by(intro E;rewrite E in Cut;lia).
assert(Bp:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
assert(F1:w2n(frontier+n2w 1)%w=w2n frontier+1)by(apply Yq;unfold cap,a in *;change(dimword 64)with 18446744073709551616;lia).
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Me:mapped entry)by exact M.
assert(Te:Ya entry(strlit "t")tab)by reflexivity.
assert(Ve:FLOOKUP(locals entry)(strlit "value")=Some(ValWord w))by reflexivity.
assert(We:Ya entry(strlit "value")w)by reflexivity.
destruct(Y7U entry z tab frontier size(Qar.table_stride r)(array_keys a)ns ord pos cap(Word w)id Me Te Ve Head Fc Room Lay Call)
as(-> & _ & Hz & Layz).
destruct(YaSu entry z tab frontier size(Qar.table_stride r)(array_keys a)ns ord pos cap(Word w)_ Me Te Ve Head Fc Room Lay Call)as(Old & _).
pose proof(Yghp entry z tab frontier size(Qar.table_stride r)(array_keys a)ns ord pos cap w(ValWord frontier)owns Me Te We Head Fc Room Lay)as Leafed.
rewrite <-word_mul_n2w in Leafed;specialize(Leafed Alloc Own Call).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Mp:mapped pre)by exact(YP _ entry _ _ Call Me).
assert(Max':w2n(YP2(frontier+n2w 1)%w[])<=cap+1)
by(unfold YP2;rewrite Yq by(rewrite F1;unfold cap,a in *;change(dimword 64)with 18446744073709551616;lia);rewrite F1;lia).
assert(Bni:w2n(YPQ(frontier+n2w 1)%w[])<=cap)by(unfold YPQ;lia).
assert(Pc:p=n2w 0 \/(p<>YPQ(frontier+n2w 1)%w[] /\memory pre(YbJ ns p(n2w 24))<>Word bits)).
{ destruct Path as[(-> & _)|(Alive & Less & _)];[left;reflexivity|right].
pose proof(Bound _ Alive)as Pb.
split;[unfold YPQ;intro E;rewrite E,F1 in Pb;lia|].
assert(Pf:p<>frontier)by(intro E;rewrite E in Pb;lia).
assert(E1:memory pre(YbJ ns p(n2w 24))=memory s(YbJ ns p(n2w 24)))by exact(Old p 24 Bp Pf ltac:(lia)).
destruct(Ord p Alive)as((Tp & _) & _);unfold Yfa in Tp.
assert(E2:memory s(YbJ ns p(n2w 24))=Word(tag p))by exact Tp.
rewrite E1,E2;intro E;injection E as E;rewrite E in Less;lia. }
assert(Np:Yaj pre tab 40 ns)by exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layz))))))))).
assert(NodeDom:forall j,w2n j<=cap ->memaddrs pre(YbJ ns j(n2w 0)))by(intros j Jb;exact(YaQh pre r j Mp Low Al R Jb)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yav;[discriminate|exact D]).
assert(Lp:Ya pre(strlit "nl")frontier)by apply YaS.
assert(Nq:Ya pre(strlit "n")n)by(apply Yav;[discriminate|exact N]).
assert(Pq:Ya pre(strlit "p")p)by(apply Yav;[discriminate|exact P]).
assert(Fc1:w2n(frontier+n2w 1)%w<=cap)by lia.
assert(Cp:code pre=Yi)by exact(proj1 Mp).
exact(YgcG pre fin tab ns ord cap(Qar.table_stride r)(frontier+n2w 1)%w[]frontier n p d bits owns ret R Np Hz
(Forall_nil _)I NodeDom Fc1 Max' Bni Bp NB Pc Cp Tp Dp Lp Nq Pq Tail Leafed).
Qed.
End QdoG.

Module QanX.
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

Import Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import Q0N.
Import QFL Qal6 QAu Qar Qa4.
Import Qmx Qbd Qanh QdoG QTH QamU Qabc Qdk QYB QYM QabX.

 
Theorem Ylhq {F}(s t:state 64 F)r pos frontier live tag slots root n p d w ret owns:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in
let cap:=YcT a in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
Ys5 s ns bits frontier owns ->Ys5 t ns bits(Ya13 frontier slots)owns.
Proof.
intros a ns tab size cap bits Low Al Pos Row Room Sub Path Cut M T D V Own N P Run Alloc.
destruct slots as[|i rest].
- assert(Pair:w2n frontier+1<=cap)by(pose proof(Room eq_refl)as R2;lia).
exact(YiSk s t r pos frontier live tag root n p d w ret owns Low Al Pos Row Pair Sub Path Cut M T D V Own N P Run Alloc).
- exact(YkA0 s t r pos frontier live tag i rest root n p d w ret owns Low Al Pos Row Sub Path Cut M T D V Own N P Run Alloc).
Qed.

 
End QanX.

Module Qani.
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

Import Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QUH Qdk QFL QabX QAu Qar Qa4.
Import Qmx QanX QTH QQ.
Import QlE Qal6 QamU Qanh Qabc.

Definition Yd33 {F}(s:state 64 F)r pos frontier live tag slots root owns:=
Yb4v s r pos frontier live tag slots root /\YgQ s(Yv r)(n2w(Yas r)*n2w 8)%w owns.

Lemma YlH7 {F}(s t:state 64 F)r pos frontier live tag slots root owns:
Yl t=Yl s ->Yd33 s r pos frontier live tag slots root owns ->Yd33 t r pos frontier live tag slots root owns.
Proof.
intros Fr[N O];split;[destruct N as[Old|(p & d & New)]|].
- left;exact(YIx s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Old).
- right;exists p,d;exact(YIx s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)New).
- change(YgQ(Yl t)(Yv r)(n2w(Yas r)*n2w 8)%w owns);rewrite Fr;exact O.
Qed.

Lemma Ye3w {F}(s:state 64 F)r pos next live tag slots root bits owns:
YqJ s r pos next live tag slots root ->Ys5 s(array_nodes(table_arrays_at r))bits next owns ->
YgQ s(Yv r)bits owns.
Proof.
intros Row A;pose proof Row as(Lay & Head & _);pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
exists(array_nodes(table_arrays_at r)),next;split;[exact Ns|split;[exact(Head 64 next(or_intror(or_introl eq_refl)))|exact A]].
Qed.

 



 
End Qani.

Module Q4D.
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
Import Qoi QUQ QTH QUH Qfp QbT Qli Qbf.
Import QrC.
Import Qmx QlE Q7F QamJ Qani.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Yc7m {F}(s:state 64 F)r pos next live tag slots root bits owns:
YqJ s r pos next live tag slots root ->YgQ s(Yv r)bits owns ->
Ys5 s(array_nodes(table_arrays_at r))bits next owns.
Proof.
intros Row(ns0 & next0 & [_ A40] & [_ A64] & Rows);pose proof Row as(Lay & Head & _);pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & [_ N40] & _).
destruct(Head 64 next(or_intror(or_introl eq_refl)))as[_ N64].
rewrite N40 in A40;rewrite N64 in A64;injection A40 as <-;injection A64 as <-;exact Rows.
Qed.

 
End Q4D.

Module Qr3.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Definition YfM(sources:list table_instance) (v:word64):=exists src,List.In src sources /\Yv src=v /\Yas src=32.
Lemma YaBL {F}(s:state 64 F)hp r sources:
YaM s hp r ->
YgQ s(Yv r)(n2w(Yas r)*n2w 8)%w(YfM sources) ->
YTl s r sources.
Proof.
intros(Ready & Shape)Owned i count leaf v Count Lt Slot Value.
destruct Shape as[Empty|(pos & next & live & tag & slots & root & Pos & Row)].
- destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & _ & _ & _ & _ & Bound & Rows).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & C) & _);rewrite(proj2 Count)in C;injection C as <-.
destruct Rows as[(E & _)|(Pos & root & tag & Index & _)];[rewrite E in Lt;change(w2n i<0)in Lt;lia|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Live & _) & _).
unfold Yd5 in Empty;rewrite Empty in Root;injection Root as <-;specialize(Bound _ Live);change(0<0<w2n next)in Bound;lia.
- pose proof(Yc7m s r pos next live tag slots root _ _ Row Owned)as Records.
destruct Row as(_ & _ & _ & _ & _ & Bound & (Index & _ & Entries) & _).
destruct Index as(_ & _ & _ & (_ & C) & _ & _ & _ & (Tree & _) & _).
rewrite(proj2 Count)in C;injection C as <-.
destruct(Entries i Lt)as(j & Select & Live & Tag & _);rewrite Slot in Select;injection Select as <-.
apply(Records leaf v(Bound _ Live));[rewrite <-Tag;exact(proj1(proj1(Tree _ Live)))|exact Value].
Qed.
End Qr3.

Module QTJ.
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
Import QN QT QU QY QZ Qae QJ Qaf QbJ QG Qac.
Import Qg0 QaL QiA Qzl QbI Qco QfL Qh6 Qaq Qe2 Qdk Qs5 QlE Qo0 QbT QcD.
Import QDS QrA QfB QYj QQ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition storage_table_state {F}(s:state 64 F)heap tab(regions:word 64->N->Prop):=
YyJ s heap tab 32 32 regions \/
(YHO s heap tab 32 32(Yvl regions tab 32) /\
YgQ s tab(n2w 32*n2w 8)%w(fun l=>regions l 24)).
Definition YbNP(regions:word 64->N->Prop)(heap:word 64):=
forall base bytes,regions base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap.
Definition YbJo {F}(s:state 64 F)out(regions:word 64->N->Prop):=
forall l data used slots,regions l 24 ->Y86 s out l data used slots 40 ->regions data(slots*40).







 






 
End QTJ.

Module QakA.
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
Import QN QT QU QY QZ Qae Qea Qbd.
Import QbI Qco QfL Qh6 Qaq Qe2 Qdk QlE Qmx Qo0 QkA Qc9 QfJ QBA QTJ.

Open Scope N_scope.
Local Opaque evaluate Yi.

 

Lemma Yhpv {F}(s:state 64 F)tab ks ns ord pos size stride cap(heap:word 64)(R R':word 64->N->Prop):
YdP s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
Yvl R tab stride ks ns ord cap ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->
Yvl R' tab stride ks ns ord cap.
Proof.
intros L E S W b len Rb;destruct(W b len Rb)as[Old|High];[exact(S b len Old)|].
pose proof(table_segments_fit s tab ks ns ord pos size stride cap heap L E)as Fit.
unfold Ynz,YS.
pose proof(Fit tab 88(or_introl(conj eq_refl eq_refl))).
pose proof(Fit ks((cap+1)*stride)(or_intror(or_introl(conj eq_refl eq_refl)))).
pose proof(Fit ns((cap+1)*32)(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
pose proof(Fit ord((cap+1)*8)(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))).
repeat split;right;lia.
Qed.
End QakA.

Module QakQ.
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
Import QN QT QU QY QZ Qae QQ Qad.
Import QaL QfB QrJ QQq Qti QDS QrA QwR QTJ QakA.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition Y8f(R:word 64->N->Prop)(l data:word 64):word 64->N->Prop:=
fun b len=>R b len \/(b=l /\len=24) \/(b=data /\len=2*40).

Lemma YlIy {F}(s t:state 64 F)l data used slots:
w2n l+24<=dimword 64 ->(forall a,w2n a+8<=w2n l+24 ->memory t a=memory s a) ->
YfF t l data used slots ->YfF s l data used slots.
Proof.
intros Room Same(V0 & V8 & V16);unfold YfF,Yj in *.
rewrite !Same in V0,V8,V16 by(rewrite Yq by lia;lia);auto.
Qed.
End QakQ.

Module QTU.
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
Import QN QT QU QY QZ Qae QQ Qad Qea Qbd.
Import QaL QfB QrJ Q23 Qala QDS QrA QaiQ.
Import QbI Qco QfL Qh6 Qaq Qe2 Qdk QlE Qmx Qo0 QkA Qc9 QfJ QBA QcD Qds QaI QTJ QakA QakQ.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition regions_disjoint(R:word 64->N->Prop):=forall b len b' len',R b len ->R b' len' ->
(b=b' /\len=len') \/YS b len b' len'.
Definition outside_regions(R:word 64->N->Prop)(a:word 64):=forall b len,R b len ->outside_bytes a b len.

Lemma YhCD b len seg sl(a:word 64):
YS b len seg sl ->w2n seg<=w2n a ->w2n a+8<=w2n seg+sl ->outside_bytes a b len.
Proof. unfold YS,outside_bytes;lia. Qed.

Lemma YiAr {F}(s t:state 64 F)(hp stop tab:word 64)size stride owns:
YyJ s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n tab+88 ->memory t a=memory s a) ->YyJ t stop tab size stride owns.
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

 



Ltac hcw In:=first[cbn in In;lia|change(dimword 64)with 18446744073709551616;lia].
Lemma Ya4L(l:word 64)off:off<=16 ->w2n l+24<=dimword 64 ->w2n(l+n2w off)%w=w2n l+off.
Proof. intros O R;apply Yq;lia. Qed.

Lemma Yd4a {F}(s t:state 64 F)l data used slots:
w2n l+24<=dimword 64 ->(forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->
YfF t l data used slots ->YfF s l data used slots.
Proof.
intros Room Same(V0 & V8 & V16);unfold YfF,Yj in *.
rewrite !Same in V0,V8,V16 by(cbn;auto);auto.
Qed.

Lemma YcE5 {F}(t:state 64 F)l data used slots data' used' slots':
YfF t l data used slots ->YfF t l data' used' slots' ->w2n data'+slots'*40<=dimword 64 ->
slots<dimword 64 ->data'=data /\slots'=slots.
Proof.
intros(A0 & _ & A16)(B0 & _ & B16)Fit Small;rewrite A0 in B0;rewrite A16 in B16.
injection B0 as ->;split;[reflexivity|].
apply(f_equal(fun w=>match w with panSem.Word x=>w2n x end))in B16;cbn beta iota in B16.
rewrite !w2n_n2w in B16;rewrite !N.mod_small in B16 by lia;lia.
Qed.

 
Definition YaSv(R:word 64->N->Prop)(heap base:word 64)slots:word 64->N->Prop:=
fun b len=>R b len \/(b=base /\len=slots*40 /\w2n heap<=w2n base).



Lemma Ygrn R heap data:
regions_disjoint R ->YbNP R heap ->w2n heap+24<=w2n data ->regions_disjoint(Y8f R heap data).
Proof.
intros Disj Below Head b len b' len' Hb Hb'.
destruct Hb as[Hb|[(-> & ->)|(-> & ->)]];destruct Hb' as[Hb'|[(-> & ->)|(-> & ->)]];
try(left;split;reflexivity);try exact(Disj _ _ _ _ Hb Hb');unfold YS.
all:try(destruct(Below _ _ Hb));try(destruct(Below _ _ Hb'));lia.
Qed.

 
Lemma YjfW {F}(s t:state 64 F)out R heap:
YbNP R heap ->YbJo s out R ->
(forall base bytes a,R base bytes ->YA base bytes a ->memory t a=memory s a) ->YbJo t out R.
Proof.
intros Below Data Keep l data used slots Rl(V & Rest).
destruct(Below l 24 Rl)as(_ & _ & L3);pose proof(w2n_lt heap)as Hh.
apply(Data l data used slots Rl);split;[|exact Rest].
assert(B3:w2n l+24<=dimword 64)by lia.
apply(Yd4a s t l data used slots B3);[|exact V].
intros off In;apply(Keep l 24 _ Rl);unfold YA;rewrite Ya4L by hcw In;cbn in In;lia.
Qed.
End QTU.

Module QT4.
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
Import QN QT QU QY QZ Qae QQ Qad.
Import QaL QfB QrJ QDS QrA Qti QajT QbT Qaq.
Import QTJ QakA QakQ QTU.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition Ycrs {F}(s:state 64 F)out(R:word 64->N->Prop):=
forall l,R l 24 ->exists data used slots,Y86 s out l data used slots 40.
Definition YfaP {F}(s:state 64 F)heap tab R out:=
storage_table_state s heap tab R /\YbNP R heap /\YbJo s out R /\regions_disjoint R /\
Ycrs s out R /\R out 96 /\Yo s heap /\aligned 3 heap /\w2n heap<=w2n Yy.

Lemma Ya9n {F}(s t:state 64 F)out l data used slots:
w2n l+24<=dimword 64 ->(forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->
Y86 s out l data used slots 40 ->Y86 t out l data used slots 40.
Proof.
intros Room Same(V & Rest);split;[|exact Rest].
apply(Yd4a t s l data used slots Room);[intros off In;symmetry;exact(Same off In)|exact V].
Qed.

Lemma YcSB(l:word 64)off:List.In off[0;8;16] ->w2n l+24<=dimword 64 ->YA l 24(l+n2w off)%w.
Proof. intros In Room;unfold YA;rewrite Ya4L by hcw In;cbn in In;lia. Qed.













 
End QT4.

Module QUC.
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
Import QN QT QU QY QZ Qae QQ Qad QJ.
Import QaL Qaq Qe2 QbI Qco Qc9 QRU QDS.
Import QTJ QTU QT4.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition Y4x {F}(s:state 64 F)heap R out:=
YbNP R heap /\YbJo s out R /\regions_disjoint R /\Ycrs s out R /\R out 96 /\
Yo s heap /\aligned 3 heap /\w2n heap<=w2n Yy.




 



 
End QUC.

Module Qals.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QrJ QfB QDS QrA QakP.
Import QTJ QTU QT4.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition YeZM f:=bool_decide(f=strlit "memcpy").
Example remove_keeps_heap:
forallb(Qah.entry_ok(strlit "heap_ptr")YeZM)(functions guestAst)=true /\
keeps_key(strlit "heap_ptr")YeZM(Yh guestFn_bal_list_remove_idx)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
End Qals.

Module QF6.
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
Import QQz QkQ QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT.
Import QBo Qfu.
Import QUQ QTH QUH Qfp QbT Qli Qbf.

Import Qmx Q7F QamJ Qani.
Import Qar Qa4 Qe0 QaG Qcd QnD Qk2 QrC Qoi QlE Q4D Qmy QhU Qaq Qh6 QdK QaS.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Yqf {F}(s:state 64 F)hp next r:
YaM s hp r ->w2n hp<=w2n next ->YaM s next r.
Proof.
intros((Base & Wi & Str & Rep) & Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Wi|split;[exact Str|]]].
exact(Ylh s s hp next _ _ _(table_lanes r)_ Rep Le Wi eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.

 
End QF6.

Module QXu.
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
Import QQz QkQ QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL.
Import QTo QTp QQ7.
Import QTG QcD QeQ.
Import QT1 QTT.
Import QBo Qfu.
Import QUQ QTH QUH Qfp QbT Qli Qbf.

Import Qmx Q7F QamJ.
Import Qar Qa4 Qe0 QaG Qcd QnD Qk2 QrC Qoi QlE Q4D Qmy QhU Qaq Qh6 QdK QaS.

Import Qani.
Import QaK6 QAu QPp QaPP Qanh QmM QaIe QaO2 Qvx Qa7 QbA Qavi Qbd Q80 Qea Qchw Qja QVm.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YdX0 {F}(s:state 64 F)tab off v:Yaj s tab off v ->Y8(memory s)tab off=v.
Proof. intros[_ G];unfold Y8;unfold Yj in G;rewrite G;reflexivity. Qed.

 
Theorem Yfhj {F}(s t:state 64 F)hp r ret owns:
let tab:=Yv r in let bits:=(n2w(Yas r)*n2w 8)%w in
YaM s hp r ->YgQ s tab bits owns ->code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
YaM t hp r /\YgQ t tab bits owns.
Proof.
intros tab bits(Ready & Shape)Owned C T Run;unfold tab in *.
destruct(Yadt s t hp r ret Ready Shape C T Run)as(Rep' & Shape').
split;[pose proof Ready as(Base & Width & Wide & _);exact(conj(conj Base(conj Width(conj Wide Rep')))Shape')|].
destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
2:{ pose proof(Ya07 s t ret C Run Miss)as Eq.
change(YgQ(Yl t)tab bits owns);rewrite Eq;exact Owned. }
subst ret;destruct Shape as[Empty|(pos & next & live & tag & slots & root & P & Row)].
{ pose proof(Ydtn s t _ _ C T Empty Run)as Z;discriminate Z. }
pose proof(Yc7m s r pos next live tag slots root bits owns Row Owned)as Alloc.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & (Index & Links & Entries) & _).
set(ns:=array_nodes(table_arrays_at r))in *;set(ord:=array_order(table_arrays_at r))in *;set(cap:=YcT(table_arrays_at r))in *.
change(0<w2n next<=cap)in Nx.
pose proof Lay as(R & _ & _ & _ & _ & Len & _ & _ & Ns & Count & Ord48).
pose proof R as(TR & NR & OR);pose proof(w2n_lt Yy)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(Sep:YuJ tab ns cap)by(unfold YuJ,tab;change(dimword 64)with 18446744073709551616;lia).
assert(S64:Yaj s tab 64 next)by exact(Head 64 next(or_intror(or_introl eq_refl))).
destruct(classical_dec(w2n pos=1))as[One|Many].
- assert(E:pos=n2w 1)by(rewrite <-(n2w_w2n pos),One;reflexivity);subst pos.
destruct(Ygi9 s r next live tag slots root Row)as(root' & next' & slots' & Layout' & Head' & Pool' & Bal' & Rg & Lim & Root' & Tree & Back).
pose proof Layout' as(_ & _ & _ & _ & _ & Len' & _ & _ & Ns' & Count' & _).
destruct(YeT2 s t tab ns root'(n2w(Yas r))(Yri slots')cap C T Sep ltac:(lia)Len' Ns' Root' Count'(proj1 Pool')Tree Back Run)
as(_ & _ & _ & _ & Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Rb:w2n root'<=cap)by lia.
assert(KeepSlot:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yaj s tab off v ->Yaj t tab off v).
{ intros off v Low D24 D56 D72[Valid Old];split;[rewrite Dom;exact Valid|unfold Yj;rewrite Frame;[exact Old| | | |]].
1-3:intro Eq;apply Ydg in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia].
exact(Yyl tab ns cap root'(n2w 0)off Sep Rb ltac:(reflexivity)Low). }
exists ns,next;split;[exact(KeepSlot 40 ns ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ns)|split;[exact(KeepSlot 64 next ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)S64)|]].
intros i v I Tag Val;assert(Ib:w2n i<=cap)by lia.
assert(Away:forall o,o<32 ->o<>0 ->memory t(YbJ ns i(n2w o))=memory s(YbJ ns i(n2w o))).
{ intros o O O0;apply Frame.
- intro E;exact(Yyl tab ns cap i(n2w o)24 Sep Ib ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia])ltac:(lia)(eq_sym E)).
- intro E;exact(Yyl tab ns cap i(n2w o)56 Sep Ib ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia])ltac:(lia)(eq_sym E)).
- intro E;exact(Yyl tab ns cap i(n2w o)72 Sep Ib ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia])ltac:(lia)(eq_sym E)).
- intro E;exact(YbKB ns i root' o 0 O ltac:(lia)O0 E). }
unfold Yfa in Tag,Val;rewrite Away in Tag,Val by lia.
exact(Alloc i v I Tag Val).
- assert(Many':1<w2n pos)by lia.
destruct(Yez5 s t tab ns ord root(n2w(Yas r))pos cap live tag Index C T Run)as(leaf & L & Tg & _ & M).
assert(D:leaf<>root)by(intro E;apply(YgqP _ _ _ _ _ _ _ _ _ _(conj Index(conj Links Entries))Many');now rewrite <-E).
pose proof Index as(_ & _ & _ & _ & _ & _ & _ & (Ordered & _ & BoundLive & Leaves) & _).
assert(Pos16:w2n(Yfz(memory s)ns leaf 16)<=cap)by exact(proj1(Leaves leaf L Tg)).
assert(Tags:forall i,live i ->memory s(YbJ ns i(n2w 24))=Word(tag i))by(intros i Li;exact(proj1(proj1(Ordered i Li)))).
pose proof(Yipu s t tab leaf ns ord cap root bits live tag next owns(YdX0 s tab 40 ns Ns)(YdX0 s tab 48 ord Ord48)R
BoundLive Pos16 Links Tags L D ltac:(lia)M Alloc)as At.
pose proof Ready as(_ & _ & _ & _ & Ak & _).
destruct(YgWU s t r pos next live tag slots root Ak Many' Row C T Run)as(leaf' & _ & _ & _ & Post).
exact(Ye3w t r _ _ _ _ _ _ _ owns Post At).
Qed.
End QXu.

Module Qim.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QlE QrC Q4D QF6 QXu Qjo QkQ QeE Qs5 Qe0 Qh6 Qa4 Qaq Qbd Qea QZ Qmx QFL QgP Qja QaI Qc9 Qds QT QU QQ.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition Yahw {F}(s:state 64 F)heap r(R:word 64->N->Prop):=
Yas r=32 /\YaM s heap r /\Yat R r /\YgQ s(Yv r)(n2w 32*n2w 8)%w(fun l=>R l 24).



Lemma Yg3e b len b' len'(a a':word 64):
YS b len b' len' ->YA b len a ->YA b' len' a' ->a<>a'.
Proof. unfold YS,YA;intros Ap C C' ->;lia. Qed.

Lemma regions_kept {F}(s t:state 64 F)heap stop R out:
Y4x s heap R out ->Yo t stop ->aligned 3 stop ->w2n heap<=w2n stop<=w2n Yy ->
(forall b len a,R b len ->YA b len a ->memory t a=memory s a) ->Y4x t stop R out.
Proof.
intros(Below & Data & Disj & Formed & Ro & _ & _ & _)Ht At Bound Keep.
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
split;[intros b len H;destruct(Below b len H);lia|split;[exact(YjfW s t out R heap Below Data Keep)|]].
split;[exact Disj|split;[|split;[exact Ro|split;[exact Ht|split;[exact At|lia]]]]].
intros l Rl;destruct(Formed l Rl)as(d & u & c & Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_ & _ & L3).
assert(Room:w2n l+24<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
apply(Ya9n s t out l d u c Room);[|exact Sl].
intros off In;exact(Keep l 24 _ Rl(YcSB l off In Room)).
Qed.

 
Lemma YaCd {F}(s:state 64 F)hp r bits owns:
bits=(n2w(Yas r)*n2w 8)%w ->YaM s hp r ->YgQ s(Yv r)bits owns ->Ywi s(Yv r)owns.
Proof.
intros -> (Ready & [Empty|(pos & next & live & tag & slots & root & P & Row)])Owned;[left;exact Empty|right].
pose proof(Yc7m s r pos next live tag slots root _ owns Row Owned)as Alloc.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & (Index & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & Len & _ & _ & Ns & _).
pose proof Index as(_ & _ & _ & _ & _ & _ & Root & (Ordered & Top & _) & _).
exists(n2w(Yas r)),(array_nodes(table_arrays_at r)),root,live,tag.
split;[exact Len|split;[exact Ns|split;[exact Root|split;[exact Ordered|split;[exact Top|split]]]]].
- intros i Li E;pose proof(Bound i Li)as B;rewrite E in B;change(0<0<w2n next)in B;lia.
- intros i v Li Ti Val;apply(Alloc i v(Bound i Li));[|exact Val].
destruct(Ordered i Li)as((Tg & _) & _);unfold Yfa in *;rewrite Tg,Ti;reflexivity.
Qed.

 
Lemma YUS {F}(s t:state 64 F)hp r bits owns:
YaM s hp r ->memaddrs t=memaddrs s ->
(forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->
YgQ s(Yv r)bits owns ->YgQ t(Yv r)bits owns.
Proof.
intros((_ & _ & _ & (_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _ & _ & Nx & _)) & _)Dom Same(ns0 & nx0 & S40 & S64 & Rows).
pose proof Lay as((TR & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as H64.
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR.
assert(E40:ns0=array_nodes(table_arrays_at r))by(destruct Ns as[_ N];destruct S40 as[_ A];unfold Yj in *;rewrite N in A;injection A as <-;reflexivity).
assert(E64:nx0=next)by(destruct H64 as[_ N];destruct S64 as[_ A];unfold Yj in *;rewrite N in A;injection A as <-;reflexivity).
subst ns0 nx0.
assert(Hdr:forall off(x:word 64),off+8<=88 ->Yaj s(Yv r)off x ->Yaj t(Yv r)off x).
{ intros off x O[D G];split;[rewrite Dom;exact D|unfold Yj in *;rewrite Same with(b:=Yv r)(len:=88);[exact G|unfold YV,YJE,Ytq;left;split;reflexivity|]].
unfold YA;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists(array_nodes(table_arrays_at r)),next;split;[exact(Hdr 40 _ ltac:(lia)Ns)|split;[exact(Hdr 64 next ltac:(lia)H64)|]].
intros i v I Tag Val;change(0<w2n next<=YcT(table_arrays_at r))in Nx.
set(ns:=array_nodes(table_arrays_at r))in *;set(cap:=YcT(table_arrays_at r))in *.
assert(Ib:w2n i<=cap)by lia.
assert(Room:w2n ns+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Cell:forall o,o+8<=32 ->memory t(YbJ ns i(n2w o))=memory s(YbJ ns i(n2w o))).
{ intros o O8;assert(Ow:w2n(n2w o:word 64)=o)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(o<18446744073709551616);lia]).
apply Same with(b:=ns)(len:=(cap+1)*32);[unfold YV,YJE,Ytq;right;right;left;split;reflexivity|].
unfold YA;rewrite(YqO ns i(n2w o)cap Room Ib)by lia;rewrite Ow;lia. }
unfold Yfa in Tag,Val;rewrite Cell in Tag,Val by lia;exact(Rows i v I Tag Val).
Qed.

Lemma YaIZ {F}(s:state 64 F)tab bits(owns owns':word 64->Prop):
(forall v,owns v ->owns' v) ->YgQ s tab bits owns ->YgQ s tab bits owns'.
Proof. intros W(ns & nx & A & B & Rows);exists ns,nx;split;[exact A|split;[exact B|intros i v I T V;exact(W _(Rows i v I T V))]]. Qed.

 
Lemma Yil {F}(s:state 64 F)hp r c k:YaM s hp r ->YV r c k ->w2n c+k<=w2n hp.
Proof.
intros((_ & _ & Wide & (_ & _ & _ & _ & End & pos & next & live & slots & Lay & _)) & _)Seg.
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold YV,YJE,Ytq in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
unfold Qar.table_stride in *;lia.
Qed.

 
Lemma YkSl {F}(s t:state 64 F)heap stop r(R R':word 64->N->Prop):
Yahw s heap r R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_regions R a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->(forall l,R l 24 ->R' l 24) ->
Yahw t stop r R'.
Proof.
intros(B32 & Row & Apart & Owned)Le Dom Be Keep Ext Mono.
assert(Same:forall c k a,YV r c k ->YA c k a ->memory t a=memory s a).
{ intros c k a Seg Ca;pose proof(Yil s heap r c k Row Seg)as Below.
apply Keep;[|unfold YA in Ca;lia].
intros b len Rb;exact(YhCD b len c k a(Apart b len c k Rb Seg)(proj1 Ca)(proj2 Ca)). }
split;[exact B32|split;[exact(Yqf t heap stop r(Yed s t heap r Row Dom Be Same)Le)|split]].
- intros b len c k R'b Seg;destruct(Ext b len R'b)as[Rb|High];[exact(Apart b len c k Rb Seg)|].
pose proof(Yil s heap r c k Row Seg);right;lia.
- exact(YaIZ t _ _ _ _ Mono(YUS s t heap r _ _ Row Dom Same Owned)).
Qed.

 



 



 
End Qim.

Module QapY.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import QyX QG4 QrK.
Import QaHU Qar Qr3 Qbx Qa9.
Definition YwZ {F}(s:state 64 F)log count outer prior:=
forall i,w2n i<count ->Yj s(YgA log i)0=Word(Yv outer) ->
Yj s(YgA log i)16<>Word(n2w 0) ->
exists ptr,Yj s(YgA log i)24=Word ptr /\YfM prior ptr.


Lemma YgVg {F}(s:state 64 F)log count outer prior row sources:
YwZ s log count outer prior ->Yv row=Yv outer ->
(forall ptr,YfM prior ptr ->YfM sources ptr) ->
YwZ s log count row sources.
Proof.
intros Old Id Grow i In T Flag;rewrite Id in T;destruct(Old i In T Flag)as(ptr & V & Own);exists ptr;auto.
Qed.
Theorem YhCS {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret outer prior:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->w2n log+YH<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
YwZ s log(w2n n)outer prior ->
(table=Word(Yv outer) ->YaxT deleting flag<>Word(n2w 0) ->exists ptr,old=Word ptr /\YfM prior ptr) ->
reached root start(YaHX deleting tail)s ->evaluate(YaHX deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\
YwZ z log(w2n n+1)outer prior.
Proof.
intros J N Room Fit T K O Past New At Run.
destruct(YeUf root start s t deleting tail log n table copy flag old ret J N Room Fit T K O At Run)
as(z & fin & Next & Eval & Exit & _ & (Target & _ & Present & Value) & Keep).
exists z,fin;refine(conj Next(conj Eval(conj Exit _))).
intros i Below Tab Has;destruct(N.lt_ge_cases(w2n i)(w2n n))as[L|H].
- rewrite(Keep i 0 L ltac:(lia))in Tab;rewrite(Keep i 16 L ltac:(lia))in Has;rewrite(Keep i 24 L ltac:(lia)).
exact(Past i L Tab Has).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i.
destruct(New ltac:(congruence)ltac:(congruence))as(ptr & V & Own);exists ptr;split;[congruence|exact Own].
Qed.
Import Qs5 QlE QFe Qim Qcd.
Theorem YeCQ {F}(en z:state 64 F)hp outer prior tab addr oldflag oldvalue deleting:
code en=Yi ->Ya en(strlit "t")tab ->Ya en(strlit "key")addr ->
YaM en hp outer ->YgQ en(Yv outer)(n2w(Yas outer)*n2w 8)%w(YfM prior) ->
evaluate(Yh guestFn_htab_get,en)=(Some(panSem.Return(panSem.RStruct[ValWord oldflag;ValWord oldvalue])),z) ->
(deleting=true ->oldflag<>n2w 0) ->
Word tab=Word(Yv outer) ->YaxT deleting(Word oldflag)<>Word(n2w 0) ->
exists ptr,Word oldvalue=Word ptr /\YfM prior ptr.
Proof.
intros C T K Row Owned Get Guard Id Nonzero;injection Id as ->.
destruct(YOj en z _ Get)as[Missing|(u & x & _ & _ & Found)].
- injection Missing as F0 V0;subst oldflag;destruct deleting;[exfalso;exact(Guard eq_refl eq_refl)|exfalso;exact(Nonzero eq_refl)].
- injection Found as F1 V1;subst oldflag;exists oldvalue;split;[reflexivity|].
exact(YQM en z(Yv outer)addr oldvalue _ C T K(YaCd en hp outer _ _ eq_refl Row Owned)Get).
Qed.
End QapY.

Module QLn.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ya04 off:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "r");Const(n2w off)]).
Definition Ycdf:=Cmp asm.NotEqual(Ya04 16)(Const(n2w 0)).
Definition YbAy:=[Var Local(strlit "t");Var Local(strlit "key");Ya04 24].
Definition Ycdg:=Call(Some(None,None))(strlit "htab_set")YbAy.


Lemma YbR6 {F}(s:state 64 F)r off x:
Ya s(strlit "r")r ->eval s(Ya04 off)=Some x ->x=Val(Yj s r off).
Proof.
intros R E;cbn[Ya04 eval extra.OPT_MMAP]in E;rewrite R in E.
change(mem_load One(r+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some x)in E.
rewrite(proj1 WORD_ADD_0)in E;cbn[mem_load mem_load_f]in E;destruct(classical_dec _)in E;[now injection E|discriminate E].
Qed.
Theorem YlFp {F}(s:state 64 F)log count i outer prior test bd ls rt:
code s=Yi ->w2n i<count ->YwZ s log count outer prior ->
Ya s(strlit "r")(YgA log i) ->Ya s(strlit "t")(Yv outer) ->
Yj s(YgA log i)0=Word(Yv outer) ->
eval s Ycdf=Some(ValWord test) ->test<>n2w 0 ->
QJ.entry_call s(strlit "htab_set")YbAy bd ls rt ->
let en:=set_locals ls(dec_clock s)in bd=Yh guestFn_htab_set /\Ya en(strlit "t")(Yv outer) /\
exists ptr,Ya en(strlit "value")ptr /\YfM prior ptr.
Proof.
intros C Below Hist R T Target Guard Live(vs & Args & Lookup & Clock).
assert(Flag:Yj s(YgA log i)16<>Word(n2w 0)).
{ intro Zero;change(eval s(Cmp asm.NotEqual(Ya04 16)(Const(n2w 0)))=Some(ValWord test))in Guard.
cbn[eval]in Guard;fold(eval s(Ya04 16))in Guard.
destruct(eval s(Ya04 16))as[x|]eqn:E in Guard;[|discriminate Guard].
rewrite(YbR6 s _ _ x R E),Zero in Guard;injection Guard as <-;apply Live;reflexivity. }
destruct(Hist i Below Target Flag)as(ptr & Old & Own).
unfold YbAy in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "t")))with(FLOOKUP(locals s)(strlit "t"))in Args;rewrite T in Args.
destruct(eval s(Var Local(strlit "key")))as[k|]eqn:K in Args;destruct(eval s(Ya04 24))as[v|]eqn:E in Args;try discriminate Args.
rewrite(YbR6 s _ _ v R E),Old in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
split;[reflexivity|split;[reflexivity|exists ptr;split;[reflexivity|exact Own]]].
Qed.
End QLn.

Module QG5.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QLn Qj8 QaC QaY Qac.
Definition YcEE:=Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]:prog 64.
Definition YbaK:=If Ycdf Ycdg YcEE.
Definition undo_key:=Dec(strlit "key")One(Ya04 8)YbaK.
Definition YlFq:=Dec(strlit "t")One(panLang.Load One(Var Local(strlit "r")))undo_key.
Definition Yhlv:=Dec(strlit "r")One YaWs YlFq.
Lemma YddM:journal_body=Seq(Assign Global journal_key(Op asm.Sub[Var Global journal_key;Const(n2w 1)]))Yhlv.
Proof. reflexivity. Qed.
Theorem Yg3A {F}(s t:state 64 F)log n:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->evaluate(journal_body,s)=(None,t) ->
let i:=(n-n2w 1)%w in let slot:=YgA log i in
exists en fin,w2n i+1=w2n n /\Ya en(strlit "r")slot /\
FLOOKUP(locals en)(strlit "t")=Some(Val(Yj s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(Yj s slot 8)) /\
memory en=memory s /\code en=code s /\Yl en=Yl(set_global journal_key(ValWord i)s) /\globals en=globals s |+(journal_key,ValWord i) /\
reached journal_body s YbaK en /\evaluate(YbaK,en)=(None,fin) /\Yl t=Yl fin.
Proof.
intros J N Pos Run;cbn zeta;rewrite YddM in Run.
destruct(Ya3 _ _ _ _ Run)as(mid & Dec & Tail).
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
pose proof Dec as Step;rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as <-|discriminate Dec].
set(i:=(n-n2w 1)%w)in *;set(u:=set_global journal_key(ValWord i)s)in *.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact J).
assert(Nu:FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord i))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdH _ _ _ _ _ _ Tail)as(r & after & Er & Tr & ->);rewrite(YaHY u log i Ju Nu)in Er;injection Er as <-.
set(slot:=YgA log i)in *;set(a:=set_var(strlit "r")(ValWord slot)u)in *.
destruct(YdH _ _ _ _ _ _ Tr)as(tab & endtab & Et & Tt & ->).
assert(R:Ya a(strlit "r")slot)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof Et as LoadTable;cbn[eval]in Et;rewrite R in Et;change(mem_load One slot(memaddrs a)(memory a)(structs a)=Some tab)in Et.
cbn[mem_load mem_load_f]in Et;destruct(classical_dec _)in Et;[injection Et as <-|discriminate Et].
set(b:=set_var(strlit "t")(Val(memory a slot))a)in *.
destruct(YdH _ _ _ _ _ _ Tt)as(key & fin & Ek & Tk & ->).
assert(Rb:Ya b(strlit "r")slot)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
rewrite(YbR6 b slot 8 key Rb Ek)in Tk.
exists(set_var(strlit "key")(Val(Yj b slot 8))b),fin.
split;[unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1+1=w2n n);lia|].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Rb|split;[unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold Yj;rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|exact(conj Tk eq_refl)]]]]]].
rewrite YddM;eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Step]|apply dec_run;[exact(YaHY u log i Ju Nu)|reflexivity]]|apply dec_run;[exact LoadTable|reflexivity]]|].
apply dec_run;[rewrite <-(YbR6 b slot 8 key Rb Ek);exact Ek|reflexivity].
Qed.
End QG5.

Module QaAh.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QG5 QLn Qj8 Qac Qav Qc0.
Theorem YgUJ {F}(s t:state 64 F)log n outer prior key:
code s=Yi ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->YwZ s log(w2n n)outer prior ->
let slot:=YgA log(n-n2w 1)%w in
Yj s slot 0=Word(Yv outer) ->Yj s slot 8=Word key ->
evaluate(journal_body,s)=(None,t) ->
exists en fin rv,Ya en(strlit "t")(Yv outer) /\Ya en(strlit "key")key /\Yl en=Yl(set_global journal_key(ValWord(n-n2w 1)%w)s) /\Yl t=Yl fin /\
((reached journal_body s(Yh guestFn_htab_del)en /\evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) \/
(reached journal_body s(Yh guestFn_htab_set)en /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\
exists ptr,Yj s slot 24=Word ptr /\Ya en(strlit "value")ptr /\YfM prior ptr)).
Proof.
intros C J N Pos Past slot Tab Key Run.
destruct(Yg3A s t log n J N Pos Run)as(st & last & Below & R & T & K & Mem & Code & Initial & G & At & Choice & Exit).
fold slot in R,T,K;rewrite Tab in T;rewrite Key in K.
rewrite evaluate_eqn in Choice;cbn[YbaK evaluate_body]in Choice;destruct(eval st Ycdf)as[[[test]| |]|]eqn:Guard in Choice;try discriminate Choice.
pose proof(branch_run Ycdf Ycdg YcEE st test Guard)as Branch.
destruct(negb(bool_decide(test=n2w 0)))eqn:Flag in Branch,Choice.
- destruct(YbI _ _ _ _ _ Choice Logic.I)as(vs & body & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(Enter:QJ.entry_call st(strlit "htab_set")YbAy body ls rt)by(exists vs;exact(conj Args(conj Look(YkY _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
assert(History:YwZ st log(w2n n)outer prior)by(unfold YwZ,Yj;rewrite Mem;exact Past).
assert(Tgt:Yj st slot 0=Word(Yv outer))by(unfold Yj;rewrite Mem;exact Tab).
apply Bool.negb_true_iff in Flag;assert(Live:test<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(YlFp st log(w2n n)(n-n2w 1)%w outer prior test body ls rt ltac:(congruence)ltac:(lia)History R T Tgt Guard Live Enter)as(-> & Targ & ptr & V & Own).
unfold YbAy in Args;cbn[extra.OPT_MMAP]in Args;change(eval st(Var Local(strlit "t")))with(FLOOKUP(locals st)(strlit "t"))in Args;
change(eval st(Var Local(strlit "key")))with(FLOOKUP(locals st)(strlit "key"))in Args;rewrite T,K in Args.
destruct(eval st(Ya04 24))as[v|]eqn:Loaded in Args;[|discriminate Args];rewrite(YbR6 st slot 24 v R Loaded)in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;refine(conj Targ(conj _(conj Initial(conj Exit(or_intror(conj Site(conj Ev(ex_intro _ ptr(conj _(conj V Own))))))))));[reflexivity|].
change(Some(Val(Yj st slot 24))=Some(ValWord ptr))in V;unfold Yj in V;rewrite Mem in V;now injection V.
- destruct(YbI _ _ _ _ _ Choice Logic.I)as(vs & body & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(Enter:QJ.entry_call st(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]body ls rt)by(exists vs;exact(conj Args(conj Look(YkY _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;refine(conj _(conj _(conj Initial(conj Exit(or_introl(conj Site Ev))))));reflexivity.
Qed.
End QaAh.

Module QXE.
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
Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX Qat QaB Qfe QgM QJ.
Import QaL Qaq QbT Qs5 QUh QFe QcD QWF Qo0 Qco.
Import Qpi QTJ QakQ QTU QT4.

Import QrJ QaOA QakA QDS QajT QfB QrA Qti.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition Ycek:prog 64:=Seq(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")[Const(n2w 40);Const(n2w 2)])
(Call(Some(None,None))(strlit "htab_set")[loc "t";loc "slot";loc "l"]).
Definition YlSB:prog 64:=Assign Local(strlit "l")(RField 1(loc "m")).
Definition Ycei:prog 64:=If(Cmp Equal(RField 0(loc "m"))(Const(n2w 0)))Ycek YlSB.
Definition YcF3:prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[loc "l";Const(n2w 40);loc "idx"]
(Seq(Store(Op Add[loc "e";Const(n2w 8)])(loc "new_value"))(panLang.Return(Const(n2w 0)))).
Definition YSR:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[loc "t";loc "slot"]
(Dec(strlit "l")One(Const(n2w 0))(Seq Ycei YcF3)).
Example write_body_shape:Yh guestFn_add_storage_write=
DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](Dec(strlit "t")One(panLang.Load One(Op Add[loc "ad";Const(n2w 0)]))YSR).
Proof. vm_compute;reflexivity. Qed.

Lemma inv_frame {F}(s t:state 64 F)heap tab R out:
Yl t=Yl s ->YfaP s heap tab R out ->YfaP t heap tab R out.
Proof. intros Fr I;change(YfaP(Yl t)heap tab R out);rewrite Fr;exact I. Qed.

Lemma Yrf {F}(s:state 64 F)x v k:k<>x ->FLOOKUP(locals(set_var x v s))k=FLOOKUP(locals s)k.
Proof. intro N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YD1 {F}(s:state 64 F)x v:FLOOKUP(locals(set_var x v s))x=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.

Example new_decl:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)).
Proof. vm_compute;reflexivity. Qed.
Example YaKO:FLOOKUP Yi(strlit "htab_set")=
Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Example upsert_decl:FLOOKUP Yi(strlit "lst_upsert_idx")=
Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)).
Proof. vm_compute;reflexivity. Qed.




 






 



 
End QXE.

Module QakB.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Open Scope N_scope.
Local Opaque evaluate Yi.


 
Definition remove_guard:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))panLang.Skip.
Definition Yb8S:prog 64:=If(Cmp Equal(panLang.Load One(Op Add[RField 1(Var Local(strlit "sl"));Const(n2w 8)]))(Const(n2w 0)))
(Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "slot")])panLang.Skip.
Definition Yb8R:prog 64:=Call(Some(None,None))(strlit "bal_list_remove_idx")[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")].
Definition YcyK:prog 64:=DecCall(strlit "sl")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "slot")]
(Seq remove_guard(Seq Yb8R(Seq Yb8S(panLang.Return(Const(n2w 0)))))).


Example remove_decl:FLOOKUP Yi(strlit "bal_list_remove_idx")=
Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_list_remove_idx,One)).
Proof. vm_compute;reflexivity. Qed.
Example del_decl:exists ps,FLOOKUP Yi(strlit "htab_del")=Some(ps,(Yh guestFn_htab_del,One)) /\
ps=[(strlit "t",One);(strlit "key",One)].
Proof. eexists;split;[vm_compute;reflexivity|reflexivity]. Qed.

Lemma YbxW {F}(s t:state 64 F)e:evaluate(panLang.Return e,s)<>(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[destruct(_<=?_)|];discriminate. Qed.
Lemma YbOu {F}(s t:state 64 F)e r:evaluate(panLang.Return e,s)=(r,t) ->Yl t=Yl s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[destruct(_<=?_)|];intro E;injection E as _ <-;reflexivity. Qed.
End QakB.

Module QNM.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition YavW {F}(s:state 64 F)heap(rows:word 64->table_instance->Prop)(R:word 64->N->Prop):=
(forall rec r,rows rec r ->memory s rec=Word(Yv r) /\memaddrs s rec /\Yahw s heap r R /\
outside_regions R rec /\88<=w2n rec /\w2n rec+24<=w2n heap) /\
(forall rec r rec' r',rows rec r ->rows rec' r' ->(forall c k,YV r c k ->YS rec' 24 c k) /\
(Yv r=Yv r' ->rec=rec' /\r=r') /\(Yv r<>Yv r' ->Yat(YV r')r)).
Definition YdxF {F}(s:state 64 F)heap rows R out:=YavW s heap rows R /\Y4x s heap R out.
Definition Y1V(rows:word 64->table_instance->Prop)rec0 r1:word 64->table_instance->Prop:=
fun rec r=>(rec<>rec0 /\rows rec r) \/(rec=rec0 /\r=r1).

Lemma YAV {F}(s:state 64 F)hp r c k:
YaM s hp r ->YV r c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(Yil s hp r c k Row Seg)as B.
destruct Row as((Base & _ & Wide & (Min & _ & _ & _ & End & pos & next & live & slots & Lay & _)) & _).
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold YV,YJE,Ytq in Seg;unfold sourceBase in Base;
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcT,Qar.table_stride in *;nia.
Qed.

Lemma Yewt {F}(s t:state 64 F)heap stop rows(R R':word 64->N->Prop):
YavW s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_regions R a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->(forall l,R l 24 ->R' l 24) ->
YavW t stop rows R'.
Proof.
intros(Rows & Pairs)Le Dom Be Keep Ext Mono;split;[|exact Pairs].
intros rec r H;destruct(Rows rec r H)as(G & Ma & St & Out & B1 & B2).
split;[rewrite Keep by(first[exact Out|lia]);exact G|split;[rewrite Dom;exact Ma|split;[exact(YkSl s t heap stop r R R' St Le Dom Be Keep Ext Mono)|]]].
split;[|lia].
intros b len R'b;destruct(Ext b len R'b)as[Rb|High];[exact(Out b len Rb)|left;lia].
Qed.

 
Lemma YiWN {F}(s t:state 64 F)heap stop rows R rec0 r0 r1:
let a0:=table_arrays_at r0 in
YavW s heap rows R ->rows rec0 r0 ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall base bytes x,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->
Ynz base bytes(Yv r0)(array_keys a0)(array_nodes a0)(array_order a0)(YcT a0)(Qar.table_stride r0) ->
YA base bytes x ->memory t x=memory s x) ->
Yahw t stop r1 R ->Yv r1=Yv r0 ->
(forall c k,YV r1 c k ->YV r0 c k \/w2n heap<=w2n c) ->
YavW t stop(Y1V rows rec0 r1)R.
Proof.
intros a0(Rows & Pairs)H0 Le Dom Be Frame St1 Addr Segs.
destruct(Rows rec0 r0 H0)as(G0 & M0 & (_ & Row0 & _) & _ & _ & _).
assert(RecKeep:forall rec r,rows rec r ->memory t rec=memory s rec).
{ intros rec r H;destruct(Rows rec r H)as(_ & _ & _ & _ & B1 & B2).
apply(Frame rec 24 rec B1 ltac:(lia)B2);[|unfold YA;lia].
apply(proj1(YeZ(fun b n=>b=rec /\n=24)r0));[|split;reflexivity].
intros b n c k(-> & ->)Seg;exact(proj1(Pairs rec0 r0 rec r H0 H)c k Seg). }
split.
- intros rec r[(Ne & H)|(-> & ->)].
+ destruct(Rows rec r H)as(G & Ma & (B32 & Row & Ap & Ow) & Out & B1 & B2).
assert(Na:Yv r0<>Yv r)by(intro E;destruct(proj1(proj2(Pairs rec0 r0 rec r H0 H))E)as(E1 & _);exact(Ne(eq_sym E1))).
assert(Same:forall c k x,YV r c k ->YA c k x ->memory t x=memory s x).
{ intros c k x Seg Cx;destruct(YAV s heap r c k Row Seg)as(C1 & C2 & C3).
apply(Frame c k x C1 C2 C3);[|exact Cx].
exact(proj1(YeZ(YV r)r0)(proj2(proj2(Pairs rec0 r0 rec r H0 H))Na)c k Seg). }
split;[rewrite(RecKeep rec r H);exact G|split;[rewrite Dom;exact Ma|split;[|split;[exact Out|lia]]]].
split;[exact B32|split;[exact(Yqf t heap stop r(Yed s t heap r Row Dom Be Same)Le)|split;[exact Ap|]]].
exact(YUS s t heap r _ _ Row Dom Same Ow).
+ destruct(Rows rec0 r0 H0)as(_ & _ & _ & Out & B1 & B2).
split;[rewrite(RecKeep rec0 r0 H0),G0,Addr;reflexivity|split;[rewrite Dom;exact M0|split;[exact St1|split;[exact Out|lia]]]].
- assert(Hi:forall rec r c k,rows rec r ->YV r c k ->w2n c+k<=w2n heap).
{ intros rec r c k H Seg;destruct(Rows rec r H)as(_ & _ & (_ & Row & _) & _);exact(proj2(proj2(YAV s heap r c k Row Seg))). }
assert(Rb:forall rec r,rows rec r ->w2n rec+24<=w2n heap)by(intros rec r H;destruct(Rows rec r H)as(_ & _ & _ & _ & _ & B);exact B).
intros rec r rec' r'[(Ne & H)|(-> & ->)][(Ne' & H')|(-> & ->)].
+ exact(Pairs rec r rec' r' H H').
+ destruct(Pairs rec r rec0 r0 H H0)as(P1 & P2 & P3).
split;[exact P1|split;[intro E;rewrite Addr in E;destruct(P2 E)as(E1 & _);contradiction|]].
intros Na b n c k Sb Sc;rewrite Addr in Na;destruct(Segs b n Sb)as[S0|High];[exact(P3 Na b n c k S0 Sc)|].
pose proof(Hi rec r c k H Sc);right;lia.
+ destruct(Pairs rec0 r0 rec' r' H0 H')as(P1 & P2 & P3).
split;[intros c k Sc;destruct(Segs c k Sc)as[S0|High];[exact(P1 c k S0)|pose proof(Rb rec' r' H');left;lia]|].
split;[intro E;rewrite Addr in E;destruct(P2 E)as(E1 & _);exfalso;exact(Ne'(eq_sym E1))|].
intros Na b n c k Sb Sc;rewrite Addr in Na;destruct(Segs c k Sc)as[S0|High];[exact(P3 Na b n c k Sb S0)|].
pose proof(Hi rec' r' b n H' Sb);left;lia.
+ destruct(Pairs rec0 r0 rec0 r0 H0 H0)as(P1 & _ & _).
split;[intros c k Sc;destruct(Segs c k Sc)as[S0|High];[exact(P1 c k S0)|pose proof(Rb rec0 r0 H0);left;lia]|].
split;[intros _;split;reflexivity|intros Na;contradiction].
Qed.

Lemma Yf36 {F}(s:state 64 F)heap rows R rec r r':
YavW s heap rows R ->rows rec r ->rows rec r' ->r=r'.
Proof.
intros(Rows & Pairs)H H';destruct(Rows rec r H)as(G & _);destruct(Rows rec r' H')as(G' & _).
rewrite G in G';injection G' as E;exact(proj2(proj1(proj2(Pairs rec r rec r' H H'))E)).
Qed.
Lemma YiWM {F}(s:state 64 F)heap rows rows' R:
(forall rec r,rows' rec r ->rows rec r) ->(forall rec r,rows rec r ->rows' rec r) ->YavW s heap rows R ->YavW s heap rows' R.
Proof.
intros A B(Rows & Pairs);split;[intros rec r H;exact(Rows rec r(A _ _ H))|intros rec r rec' r' H H';exact(Pairs rec r rec' r'(A _ _ H)(A _ _ H'))].
Qed.


Lemma YiWc {F}(s t:state 64 F)heap rows R out:
Yl t=Yl s ->YdxF s heap rows R out ->YdxF t heap rows R out.
Proof.
intros Fr((Rows & Pairs) & Reg);split;[split;[|exact Pairs]|change(Y4x(Yl t)heap R out);rewrite Fr;exact Reg].
intros rec r H;destruct(Rows rec r H)as(G & Ma & (B & Row & Ap & Ow) & Rest).
split;[change(memory(Yl t)rec=Word(Yv r));rewrite Fr;exact G|split;[change(memaddrs(Yl t)rec);rewrite Fr;exact Ma|split;[|exact Rest]]].
split;[exact B|split;[exact(YhL s t heap r Fr Row)|split;[exact Ap|]]].
change(YgQ(Yl t)(Yv r)(n2w 32*n2w 8)%w(fun l=>R l 24));rewrite Fr;exact Ow.
Qed.

 









Example remove_body_exact:Yh guestFn_remove_storage_write=
DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]
(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))panLang.Skip)
(Dec(strlit "t")One(panLang.Load One(Op Add[RField 1(Var Local(strlit "m"));Const(n2w 0)]))YcyK)).
Proof. vm_compute;reflexivity. Qed.

 
End QNM.

Module Qaoc.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import QNM Qmy QhU QdK QaS Qoi QrC.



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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE.
Import Qgn QY Qak Qad QgV QZ Qae QaF QaJ QaX Qav QaC.
Import QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc Qk9 Qgk Qds.
Import QkN Qid QlN QsR QuM Qea Qd0 QaI QnO QwW Qc9 QHY.
Import QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC Q2w Qjd.
Import Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx Qja Q1D.
Import QHa Q1g QgP QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QcD QmM Qac QPv.
Import QOV QPI Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp Qe0 QP0.
Import Qra QPK Qa4 Qar QQz QaG QkQ QQo Qgr QaA Qa9.
Import QNQ QQW QQb QAb Qjo QFL Qahm QVm QabX QalM Qamk.
Import Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qfp.
Import Qzl Qli.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YbZM tab keys nodes order cap stride key size:
YlR tab nodes order cap ->YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
forall j,j<size ->let a:=byte_align(byte_offset key j)in(Yu4 a keys((cap+1)*stride) /\Yu4 a tab 88) /\
YaiJ tab nodes cap a /\forall pos,w2n pos<=cap ->a<>Ye8 order pos.
Proof.
intros(Header & Room & Lim)(_ & Q)Fit j J a.
destruct(Q a(ex_intro _ j(conj J eq_refl)))as(OH & OK & ON & OO).
split;[exact(conj OK OH)|split;[split|]].
- intros off O Eq;rewrite Eq in OH;unfold Yu4 in OH;rewrite Yq in OH by(pose proof(w2n_lt nodes);lia);lia.
- intros idx off Bd O Eq;rewrite Eq in ON;unfold Yu4 in ON.
assert(Ow:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(YqO nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia)Bd ltac:(lia))in ON;lia.
- intros pos Pos Eq;rewrite Eq in OO;unfold Yu4 in OO;rewrite(YMs _ _ _ Lim Pos)in OO;lia.
Qed.
Lemma Yf2N(a keys idx:word 64)stride size cap:
Yu4 a keys((cap+1)*stride) ->w2n idx<=cap ->size<=stride ->
w2n a+8<=w2n keys+w2n idx*stride \/w2n keys+w2n idx*stride+size<=w2n a.
Proof. unfold Yu4;intros[L|H]I W;[left;nia|right;nia]. Qed.

Lemma YiUK {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size :
code s=Yi -> Ya s(strlit "t")tab ->
memaddrs s(tab+n2w 32)%w -> Yj s tab 32=panSem.Word keys ->
Ya s(strlit "n") (n2w idx) -> Ya s(strlit "stride") (n2w stride) -> Ya s(strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(Y5R,s)=(None,t) ->
locals t=locals s /\ (forall off,off+8<=88 -> Yj t tab off=Yj s tab off) /\
(forall a,w2n a+8<=w2n keys+idx*stride \/ w2n keys+idx*stride+size<=w2n a -> memory t a=memory s a) /\
Qdx.YbV s Y5R(49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s YXU=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold YXU;cbn[eval extra.OPT_MMAP];rewrite(Ydn _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yq keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t YXU(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc & O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,Yq by(pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;rewrite Address;lia.
- pose proof(Ycjk s YXU(Var Local(strlit "key")) (Var Local(strlit "klen"))size C Len Fit)as Price.
replace(49+96*(size/8+size mod 8))with(11+(38+96*(size/8+size mod 8)))by lia;exact Price.
Qed.
Lemma YiUH {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzb s tab idx size stride keys nodes order pos cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n keys+w2n idx*stride \/ w2n keys+w2n idx*stride+size<=w2n a ->~YTo nodes idx a ->a<>Ye8 order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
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
destruct(YiUK two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu & Hu & Upper & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 -> Yaj s tab f x -> Yaj u tab f x).
{ intros f x B(D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact(YcqY u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.
Lemma YiUU {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n keys+w2n next*stride \/ w2n keys+w2n next*stride+size<=w2n a ->~YTo nodes next a ->a<>Ye8 order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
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
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(YiUH pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp
(YZS pre tab keys nodes order pos size stride cap next LayoutP Ix)Tail a Above Out Entry CountDist).
Qed.
Theorem YiUT {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value key ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall d,w2n d<size*8 ->Yc6 t key d=Yc6 s key d.
Proof.
intros M T V Head Next Pos Layout Above Fit Run d Width.
set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YbZM _ _ _ _ _ _ _ _(proj1 Layout)Above Fit j J)as((KO & _) & (Header & Nodes) & Ord).
pose proof Layout as(_ & _ & _ & _ & Wd & _).
pose proof(Yf2N _ keys next stride size cap KO Next Wd)as Lo.
pose proof(YiUU _ _ _ _ _ _ _ _ _ _ _ _ _ M T V Head Next Pos Layout Run)as Frame.
unfold Yc6;fold j;f_equal;apply(YaN1 _ _ _ _ _ Run);apply Frame;[exact Lo| |apply Ord;lia|apply Header;lia|apply Header;lia].
intros(off & In & Eq);apply(Nodes next off Next ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
Lemma YiUM tab keys nodes order cap stride key size j:
YlR tab nodes order cap ->YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->j<size ->
YdiB tab nodes cap(byte_align(byte_offset key j)).
Proof.
intros R S Fit J;destruct(YbZM tab keys nodes order cap stride key size R S Fit j J)as((_ & Loc) & Away & _).
split;[exact Away|intro E;rewrite E in Loc;unfold Yu4 in Loc;rewrite Yq in Loc by(destruct R as(Floor & _);pose proof(w2n_lt nodes);lia);lia].
Qed.

Theorem YiUO {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl successor frontier n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->Ydj s tab nl frontier cap stride ->nl<>n2w 0 ->Ykm s nodes nl 0 successor ->
YIN s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
YEY s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Y2k t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head NZ NextLink Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges & Low & Room & _ & Width & _);pose proof Ranges as(_ & NR & OR);change(w2n Yy)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite Yzo by(pose proof(w2n_lt nodes);nia);pose proof(proj1 Above)as KR;nia. }
assert(H72:forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w).
{ intros j J Eq;pose proof(proj2(proj1(YbZM tab keys nodes order cap stride key size Ranges Above SR j J)))as Where.
rewrite Eq in Where;unfold Yu4 in Where;rewrite Yq in Where by(pose proof(w2n_lt keys);destruct Ranges as(Floor & _);lia);lia. }
pose proof(YgPR s t tab nl frontier size stride keys nodes order pos cap value key ret K SR Sep
H72
M T V Head NZ B Pos Lay Run)as Copy.
destruct(YbNE s t tab nl successor frontier size stride keys nodes order pos cap value ret M T V Head NZ NextLink B Pos Lay Run)as(Keep & _).
pose proof Tree as(O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:YIN t nodes root bits cap live tag).
{ apply(Y0j s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold YjY;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->Yc6 t(stored i)q=Yc6 s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(Ya6t s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
assert(Qsame:Yc6 t key d=Yc6 s key d).
{ set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YbZM tab keys nodes order cap stride key size Ranges Above SR j J)as((Loc & _) & (Hdr & Node) & Ord).
unfold Yc6;fold j;f_equal;apply(YaN1 _ _ _ _ _ Run).
apply(YdQE s t tab nl frontier size stride keys nodes order pos cap value ret M T V Head NZ B Pos Lay Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n nl*stride \/w2n keys+w2n nl*stride+size<=w2n(byte_align(byte_offset key j))).
exact(Yf2N _ keys nl stride size cap Loc B Width).
- intros(off & In & Eq);apply(Node nl off B ltac:(cbn[List.In]in In;lia));exact Eq.
- apply Ord;lia.
- apply Hdr;lia.
- apply H72;exact J. }
split;[now rewrite Qsame|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path & Leaf & _);destruct(Yay6 s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.

Theorem YiUS {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:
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
{ unfold slot_address;rewrite Yzo by(pose proof(w2n_lt nodes);nia);pose proof(proj1 Above)as KR;nia. }
pose proof(YfgN s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(YbZM tab keys nodes order cap stride key size Ranges Above SR j J)))64);lia)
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
split;[rewrite(YiUT s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above SR Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path & Leaf & _);destruct(Yay6 s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.

Theorem Yf2M {F} (s t:state 64 F)tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:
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
exact(proj1(proj2(YbZM tab keys nodes order cap stride key size Ranges Above SR(w2n d/8)B))). }
split;[exact Done|rewrite <-word_mul_n2w;exact(YeZA s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T(Ydn _ _ _ _ T(proj1 Ns)(proj2 Ns))I L N P K D Run)].
Qed.

Theorem Yf2K {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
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
apply(Yf2M pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(Yc6 z key d=Some side);unfold Yc6;rewrite Bytes;[exact Query|apply(proj1(proj2(YbZM tab keys nodes order cap stride key size Ranges Above SR(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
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

Theorem YiUN {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side successor ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
Yzb s tab ni size stride keys nodes order count cap ->YMK s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
Y2k s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
Yaj s tab 72 ni ->Ykm s nodes ni 0 successor ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
YyW t tab nodes order(Yr2 p ni root)size count cap(YkM live ni nl)(Ymu tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root & Tree & TL & Back & Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts & Query & NewBit & Earlier)Room Width Above SR Head Link Code Bit T L N P K Run.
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
{ intros off Test;destruct(Ybxk entry z tab nodes ni successor d id Code eq_refl eq_refl Head IZ Link Ns Call)as(_ & Dom & _);apply Dom;cbn[List.In];intuition congruence. }
destruct(Yc4P entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl Head IZ Link Ns Call)as(-> & Internal & Header & Other & Order).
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
pose proof(YgPQ entry z tab nodes ni successor cap d _ BI Code eq_refl eq_refl Head IZ Link Ns Call)as Bytes.
pose proof Ranges as(_ & NR & OR);change(w2n Yy)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->Yc6 pre(stored i)q=Yc6 s(stored i)q).
{ intros i q B Q;change(Yc6 pre)with(Yc6 z);unfold Yc6;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzo;pose proof(w2n_lt nodes);nia).
apply(YhdP _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite Yzo by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold YjY;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(Ya6t s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness)by(exact(proj1(Yay6 pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(YyW fin tab nodes order(Yr2 p ni root)size count cap(YkM live ni nl)(Ymu tag ni nl d bits)stored).
apply(Yf2M pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(Yc6 z key d=Some side);unfold Yc6;rewrite Bytes;[exact Query|apply(YiUM tab keys nodes order cap stride key size(w2n d/8)Ranges Above SR ltac:(apply N.Div0.div_lt_upper_bound;lia))].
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

Theorem YiUF {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
Yzb s tab ni size stride keys nodes order count cap ->YMK s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
Y2k s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
(YC0 s tab ni(n2w cap) \/(Yaj s tab 72 ni /\exists successor,Ykm s nodes ni 0 successor)) ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
YyW t tab nodes order(Yr2 p ni root)size count cap(YkM live ni nl)(Ymu tag ni nl d bits)stored.
Proof.
intros bits stored count Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Mode Code Bit T L N P K Run.
destruct Mode as[Head|(Head & succ & Next)].
- exact(Yf2K s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Code Bit T L N P K Run).
- exact(YiUN s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side succ ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Next Code Bit T L N P K Run).
Qed.

Theorem YiUI {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:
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
pose proof(YiUS entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_ & _ & KeyRoom & _ & Width & _).
change(YyW fin tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored).
exact(Yf2K pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(YZS pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)
ltac:(intro Eq;rewrite Eq in IS;lia)ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1)in IS;lia)LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yav;[discriminate|exact Bit])ltac:(apply Yav;[discriminate|exact T])
(YaS _ _ _)ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])ltac:(apply Yav;[discriminate|exact K])Tail).
Qed.

Theorem YiUP {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag key witness side value ret:
let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab next frontier cap stride ->Ykm s nodes next 0 successor ->
((successor=n2w 0 /\ni=frontier) \/(successor=ni /\exists tail,Ykm s nodes ni 0 tail)) ->
w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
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
intros count bits stored Lay(Ranges & _ & _ & _ & _ & _ & Root & Tree & Index)Head Link Mode B BI Dist IZ Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Ranges as(_ & _ & OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Yb8s entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(-> & Gl & Next & Layout).
destruct(Yc4Q entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Tag & E1 & Back & KeepHeader & _).
destruct(YbNE entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YC0 pre tab ni(n2w cap) \/ (Yaj pre tab 72 ni /\ exists tail,Ykm pre nodes ni 0 tail)).
{ destruct Mode as[(-> & ->)|(-> & tail & Val)].
- left;intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as(Read & D);split;[unfold Yfa;change(memory pre)with(memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as(_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YMK pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(KeepHeader 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf & E & Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(YiUO entry z tab keys nodes order pos size stride cap root next successor frontier n witness d key side live tag value(ValWord next)Lay Head LZ Link Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_ & _ & KeyRoom & _ & Width & _).
change(YyW fin tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored).
exact(YiUF pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(YZS pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)
Dist IZ LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yav;[discriminate|exact Bit])ltac:(apply Yav;[discriminate|exact T])
(YaS _ _ _)ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])ltac:(apply Yav;[discriminate|exact K])Tail).
Qed.

Theorem YiUJ {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>QkU.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag[]root ->w2n frontier+2<=cap ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
YEY s ns bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YNU tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YqJ t r(pos+n2w 1)%w((ni+n2w 1)%w)(YkM live ni frontier)(Ymu tag ni frontier d bits)[](Yr2 p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix)Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_ & NR & OR) & _);change(w2n Yy)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite Yq by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite Yq by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold YsZ in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> & _)|(J & _)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(YcnC s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret(conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt & Ht).
pose proof(YeFI s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(YiUI s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_ & Pt & St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(YbHf t tab ns(ni+n2w 1)%w cap(table_stride r)_ Ht)|split]]].
- unfold YsZ;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.

Theorem YiUQ {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let ni:=YPQ frontier rest in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>QkU.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
YEY s ns bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YNU tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YqJ t r(pos+n2w 1)%w(YP2 frontier rest)(YkM live ni i)(Ymu tag ni i d bits)(tl rest)(Yr2 p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct(YgPV s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(LayT & HT & PoolT & LinkedT & BalanceT & MaxT).
destruct(YgbW s r pos frontier live tag i rest root Row)as(NxT & BoundT).
destruct Row as(Lay & Head & (Free & ND & All & Link & More) & Bal & Nx & Bound & Linked & Part & Prefix).
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead]Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:YlR tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_ & Nodes & End);change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:Ykm s ns i 0(Yri rest))by(split;[exact Link|exact(YaQh s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold YsZ in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((Yri rest=n2w 0 /\ni=frontier) \/ (Yri rest=ni /\exists tail,Ykm s ns ni 0 tail)) /\
w2n ni<=cap /\ni<>i /\ni<>n2w 0 /\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap /\frontier<>i /\frontier<>n2w 0 /\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ]Later];subst;destruct More as(JLink & Links);unfold ni,YPQ;split.
+ right;split;[reflexivity|exists(Yri rest);split;[exact JLink|exact(YaQh s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+ split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode & IB & Dist & IZ & NotLive).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct(YiUP s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(Yri rest)frontier ni n p d live tag key witness side value ret Lay(proj1 Linked)Head L Mode ltac:(lia)IB Dist IZ Room Nz NZ NotLive Dead Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run)as(_ & PT & ST).
split;[exact LayT|split;[exact HT|split;[exact PoolT|split;[exact BalanceT|split;[exact(conj NxT MaxT)|split;[exact BoundT|exact(conj LinkedT(conj PT ST))]]]]]].
Qed.

Theorem YiUL {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let i:=Ybnv frontier slots in let ni:=Ybbi frontier slots in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>QkU.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
YEY s ns bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YNU tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YqJ t r(pos+n2w 1)%w(Ya13 frontier slots)(YkM live ni i)(Ymu tag ni i d bits)(tl(tl slots))(Yr2 p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(YiUJ s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row(Room eq_refl)Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(YiUQ s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.

Theorem YiUR {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let i:=Ybnv frontier slots in let ni:=Ybbi frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
YNU tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->
lookup_path(YwD s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
exists p,YqJ t r(pos+n2w 1)%w(Ya13 frontier slots)(YkM live ni i)(Ymu tag ni i d bits)(tl(tl slots))(Yr2 p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(YMv s ns live tag stored(n2w(size*8)))in Parts;change(YRa s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(Yawj s t Yka ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 ns T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEY s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:YqJ u r pos frontier live tag slots root).
{ apply(YIx s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YEY u ns bits live tag stored n leaf d side)by(change(YEY(Yl u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(YlN u ns)root d p n)by(change(insertion_parent live tag(YlN(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:Yc6 u key d=Some side)by(change(Yc6(Yl u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->Yc6 u key q=Yc6 u(stored leaf)q)by(change(forall q,w2n q<w2n d ->Yc6(Yl u)key q=Yc6(Yl u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
pose proof(YiUL u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(YIx fin t);[exact(eq_sym(f_equal(@memory 64 F)Final))|exact(eq_sym(f_equal(@memaddrs 64 F)Final))|exact(eq_sym(f_equal(@be 64 F)Final))|exact Post].
Qed.
End Qaoc.

Module Q6e.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import QNM Qmy QhU QdK QaS Qoi QrC.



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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE.
Import Qgn QY Qak Qad QgV QZ Qae QaF QaJ QaX Qav QaC.
Import QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc Qk9 Qgk Qds.
Import QkN Qid QlN QsR QuM Qea Qd0 QaI QnO QwW Qc9 QHY.
Import QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC Q2w Qjd.
Import Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx Qja Q1D.
Import QHa Q1g QgP QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QcD QmM Qac QPv.
Import QOV QPI Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp Qe0 QP0.
Import Qra QPK Qa4 Qar QQz QaG QkQ QQo Qgr QaA Qa9.
Import QNQ QQW QQb QAb Qjo QFL Qahm QVm QabX QalM Qamk.
Import Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qfp.
Import Qzl Qli.

Import Qaoc Qani Q4D.

Import Qaec QGK QKv Qad1 QabT QOt QUH.
Import QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QnD QBo.
Import QUQ Qbf Q7F QamJ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YiUG {F}(s t:state 64 F)r pos frontier live tag slots root w key leaf ret owns:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yv r in let size:=Yas r in let order:=array_order a in
let cap:=YcT a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
YNU tab(array_keys a)nodes order cap(table_stride r)key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->
Ys5 s nodes bits frontier owns ->Yd33 t r pos frontier live tag slots root owns.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Own Key Len Width Leaf Live Tag A Path Run Alloc.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & Links & Orders) & Parts & Prefix).
change(0<w2n frontier<=cap)in Nx.
pose proof Index as(R & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w' & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:YqJ pre r pos frontier live tag slots root)by(exact(YIx s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(ValWord w))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes))by exact(Ydn pre tab 40 nodes Tu ND NV).
assert(Lb:w2n leaf<=cap)by(pose proof(Before leaf Live);lia).
assert(Nb:w2n frontier<=cap+1)by lia.
pose proof(YjZi pre fin tab nodes order cap leaf w bits frontier owns ret R Lb Nb Read Iu Vu Own Up Alloc)as Af.
pose proof(proj1(Yc0v pre fin r pos frontier live tag slots root leaf(Word w)ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Post.
assert(Lt:YqJ t r pos frontier live tag slots root).
{ apply(YIx fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post]. }
assert(At:Ys5 t nodes bits frontier owns)by(change(Ys5(Yl t)nodes bits frontier owns);rewrite Frame;exact Af).
split;[left;exact Lt|exact(Ye3w t r _ _ _ _ _ _ _ owns Lt At)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Kp:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(ValWord w))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Dp:Ya pre(strlit "d")d)by apply YaS.
assert(Ru:YqJ pre r pos frontier live tag slots root)by(exact(YIx s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
destruct(YiUR pre fin r pos frontier live tag slots root d(Word w)key side leaf ret Low Al Pos Ru Room Above SR M Tp Dp Vp Kp Cut Tag Side Opp Earlier Path New)as(p0 & PostL).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
change(YMv s nodes live tag stored(n2w(size*8)))in Parts;rewrite <-word_mul_n2w in Parts;fold bits in Parts.
assert(Dist:Yc6 pre key d<>Yc6 pre(stored leaf)d)by(change(Yc6 s key d<>Yc6 s(stored leaf)d);rewrite Side,Opp;destruct side;discriminate).
destruct(Yawj pre fin Yka nodes root bits live tag d key stored leaf ret NZ Tree Top Dp Cut Kp Tag Parts
Dist Path(Ydn pre tab 40 nodes Tp ND NV)(Ydn pre tab 56 root Tp RD RV)New)
as(u & fin2 & (n & p & I & L & P & Par & Strict & _) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Tp).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Dp).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(ValWord w))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Vp).
assert(Ru2:YqJ u r pos frontier live tag slots root).
{ apply(YIx s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(YlN u nodes)root d p n)by(change(insertion_parent live tag(YlN(Yl u)nodes)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Au:Ys5 u nodes bits frontier owns)by(change(Ys5(Yl u)nodes bits frontier owns);rewrite Fr;exact Alloc).
pose proof(Ylhq u fin2 r pos frontier live tag slots root n p d w ret owns Low Al Pos Ru2 Room L Ju Strict Mu Tu Du Vu Own I P Tail Au)as Af.
assert(At:Ys5 t nodes bits(Ya13 frontier slots)owns).
{ change(Ys5(Yl t)nodes bits(Ya13 frontier slots)owns);rewrite Frame,<-Final;exact Af. }
assert(Lt:YqJ t r(pos+n2w 1)%w(Ya13 frontier slots)(YkM live(Ybbi frontier slots)(Ybnv frontier slots))
(Ymu tag(Ybbi frontier slots)(Ybnv frontier slots)d bits)(tl(tl slots))(Yr2 p0(Ybbi frontier slots)root)).
{ apply(YIx fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact PostL]. }
split;[right;exists p0,d;exact Lt|exact(Ye3w t r _ _ _ _ _ _ _ owns Lt At)].
Qed.

Theorem Yf2L {F}(s t:state 64 F)r pos frontier live tag slots root w key ret owns:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yv r in let size:=Yas r in let order:=array_order a in
let cap:=YcT a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
YNU tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ys5 s nodes(n2w size*n2w 8)%w frontier owns ->
Yd33 t r pos frontier live tag slots root owns.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V Own K Width Run Alloc.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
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
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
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
assert(Rst:YqJ st0 r pos frontier live tag slots root)
by(apply(YIx s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row]).
assert(Mst:mapped st0)by exact(YP _ entry _ _ Call M).
assert(Tst:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl).
assert(Vst:FLOOKUP(locals st0)(strlit "value")=Some(ValWord w))by(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Kst:Ya st0(strlit "key")key)by(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
assert(Lst:Ya st0(strlit "klen")(n2w size))by(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Pst:lookup_path(YwD st0 nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf)
by(change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path).
assert(Ast:Ys5 st0 nodes(n2w size*n2w 8)%w frontier owns)
by(change(Ys5(Yl st0)nodes(n2w size*n2w 8)%w frontier owns);rewrite F0;exact Alloc).
apply(YlH7 last);[reflexivity|].
exact(YiUG st0 last r pos frontier live tag slots root w key leaf ret owns Low Al Pos Rst Room Above SR Mst Tst Vst Own Kst Lst Width L Valid Tag Adr Pst End Ast).
Qed.

Theorem YcE1 {F}(s t:state 64 F)hp r key w ret owns:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in let bits:=(n2w size*n2w 8)%w in
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yoi tab hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(Qar.table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->YgQ s tab bits owns ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(YaM t hp r \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(Qoi.relocated_row r hp nodes order)) /\
YgQ t tab bits owns.
Proof.
intros a tab size bits(Ready & Shape)Heap Al Lim Q M T K V Own Owned Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
pose proof(proj2(proj2 Q))as Sep.
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_ & Bound & _);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{ split;[left;exact(proj2(YaGV s t hp r(Word w)ret Ready Empty M T V Run))|].
exact(Yeqy s t hp r w ret owns Ready Empty M T V Own Owned Run). }
set(cap:=YcT a).
pose proof(Yc7m s r pos frontier live tag slots root bits owns Row Owned)as Alloc.
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- split;[exact(YewE s t hp r pos frontier live tag root key(Word w)ret Ready Pos Row Full Heap Al Lim Q M T K V Run)|].
exact(Yf4n s t hp r pos frontier live tag root key w ret owns Ready Pos Row Full Heap Lim M T K V Own Run Alloc).
- pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Y9K frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YsZ in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcT in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(Yf2L s t r pos frontier live tag slots root w key ret owns Base An Pos Row Room Sep KeyFit M T V Own K Width Run Alloc)as([Old|(p & d & New)] & Out).
+ split;[left|exact Out].
split;[exact(conj Base(conj Width(conj Step(YaaD t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+ split;[left|exact Out].
pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(YaaD t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Q6e.

Module QaqN.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Theorem YdN2 {F}(s t:state 64 F)hp outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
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
destruct Key as[Empty|Key].
{ destruct(YaGV s t hp outer(Word(Yv src))ret(proj1 Ready)Empty M T V Run)as(_ & R).
pose proof(Yeqy s t hp outer _ ret _(proj1 Ready)Empty M T V New Old Run)as Post.
exists hp,outer;exact(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post(YaBL t hp outer _ R Post)))). }
destruct(YcE1 s t hp outer key(Yv src)ret(YfM(src::prior))
Ready H Al Fit Key M T K V New Old Run)as([R|(nodes & order & top & P & A & R)] & Post).
- exists hp,outer;refine(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post _)));exact(YaBL t hp outer _ R Post).
- exists top,(relocated_row outer hp nodes order);split;[right;exists nodes,order;auto|].
refine(conj R(conj Post _));exact(YaBL t top _ _ R Post).
Qed.
Theorem YkGO {F}(s t:state 64 F)hp outer sources ret:
let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->YgQ s(Yv outer)bits(YfM sources) ->
code s=Yi ->Ya s(strlit "t")(Yv outer) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
YaM t hp outer /\YgQ t(Yv outer)bits(YfM sources) /\YTl t outer sources.
Proof.
intros bits Row Values C T Run;destruct(Yfhj s t hp outer ret _ Row Values C T Run)as(R & V).
exact(conj R(conj V(YaBL t hp outer sources R V))).
Qed.
End QaqN.

Module QD5.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Definition YcsU target query val:prog 64:=Call(Some(None,None))(strlit "jset")[Var Local target;Var Local query;Var Local val].
Lemma YaCy {F}(s t:state 64 F)r value key target query val:
mapped s ->Ya s target(Yv r) ->Ya s query key ->Ya s val value ->
evaluate(YcsU target query val,s)=(None,t) ->
exists en fin rv,Yl en=Yl s /\Yl t=Yl fin /\
Ya en(strlit "t")(Yv r) /\Ya en(strlit "key")key /\Ya en(strlit "value")value /\
evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin).
Proof.
intros M T K V Run.
destruct(YcW s t None _ _ Run)as(body & ls & rt & rv & fin & Entry & Body & Frame & _).
pose proof Entry as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T,K,V;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin,rv;exact(conj eq_refl(conj Frame(conj eq_refl(conj eq_refl(conj eq_refl Body))))).
Qed.
End QD5.

Module QGf.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QanS Qbk3 QD5 Qc7 QaJ QaB Qat.
Definition Yazg:=YcsU(strlit "inner")(strlit "key")(strlit "v").
Definition value_store:prog 64:=Store(Var Local(strlit "v"))(Var Local(strlit "value")).
Definition YGT:prog 64:=DecCall(strlit "v")One(strlit "alloc")[panLang.Const(n2w 32)]
(Seq value_store(Seq Yazg(panLang.Return(panLang.Const(n2w 0))))).


Lemma YhmD {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
exists en fin,mapped en /\locals en=locals s |+(strlit "v",ValWord hp) /\globals en=globals s |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
w2n hp+32<=w2n(Yaa hp(n2w 32))<=w2n Yy /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(Yazg,en)=(None,fin) /\Yl t=Yl fin.
Proof.
intros M H Fit Run;unfold YGT in Run.
destruct(YPO _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs & body & ls & rt & val & z & last & [= <-] & Look & _ & Call & _ & Body & ->).
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(YdK entry z(n2w 32)val(proj1 M)eq_refl Call)as(p & P & Room & Limit & -> & Mem & G).
change(Yo s p)in P;unfold Yo in H,P;rewrite H in P;injection P as <-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaB value_store _ _ _ _ eq_refl Body)as(en & Store & Rest).
destruct(YaB Yazg _ _ _ _ eq_refl Rest)as(fin & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybi _ _ _ _ Store)as(L & Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Call)as(D' & _ & Byte' & _).
exists en,fin;split;[exact(YP _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(Ysh b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|auto].
Qed.
End QGf.

Module QaSq.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QwO Qk2.
Theorem Yjld {F}(s t:state 64 F)hp log outer inner prior key value ret:
let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->Ybb s hp inner ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->Yat(fun b n=>b=log /\n=YH)inner ->
Yat(YV outer)inner ->mapped s ->Ya s(strlit "t")(Yv inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
YgQ s(Yv outer)bits(YfM prior) ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\YaM t top outer /\
YgQ t(Yv outer)bits(YfM prior) /\YTl t outer prior.
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K V Owned Run.
destruct(YWF _ s s t hp log _ key value ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall r,Ybb s hp r ->Yat(fun b n=>b=log /\n=YH)r ->
forall b len x,YV r b len ->YA b len x ->memory en x=memory s x).
{ intros r(B & W & Wide & Rep)Away b len x Seg Cell;pose proof(Ycu s hp _ _ _ _ Rep B Wide b len Seg);
pose proof(Away log YH b len(conj eq_refl eq_refl)Seg);apply Mem;unfold YA in Cell;unfold YS in *;lia. }
assert(Ready:Ybb en next inner).
{ pose proof Inner as(B & W & Wide & Rep);refine(conj B(conj W(conj Wide _)));exact(Ylh s en hp next _ _ _(table_lanes inner)_ Rep(proj1 Grow)W eq_refl Dom Byte(Old inner Inner Inside)). }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Keep:forall b n x,YV outer b n ->YA b n x ->memory t x=memory s x).
{ intros b len x Seg Cell;change(memory(Yl t)x=memory s x);rewrite Frame;transitivity(memory en x);[|exact(Old outer(proj1 Row)Outside b len x Seg Cell)].
apply(YF4 en fin next inner key value rv x Ready P(proj2 Grow)Me Te Ke Ve SetRun).
pose proof(proj1 Row)as(Base & Width & Wide & Rep);destruct(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)as(L & Size & High);exists b,len.
refine(conj L(conj Size(conj _(conj(proj1(YeZ _ _)Apart b len Seg)Cell))));lia. }
destruct(YF6(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(YYJ en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq);rewrite Pt in Pq;injection Pq as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(Yqf t hp top outer(Yed s t hp outer Row D B Keep)ltac:(lia))as R.
pose proof(YUS s t hp outer bits _ Row D Keep Owned)as O.
exists top;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|].
assert(Span:w2n hp<=w2n top<=w2n Yy)by lia;exact(conj Aq(conj Span(conj R(conj O(YaBL t top outer prior R O))))).
Qed.
End QaSq.

Module QDl.
Import Base.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import QT Q6e QlE Qmx Qcd Qoi QY QaI Qc9 Qds Qar Qli QQ Qae Qad Qe0 Qa4 QaG QU.
Open Scope N_scope.
Theorem Y8U {F}(s t:state 64 F)hp row key value ret:
let a:=table_arrays_at row in let tab:=Yv row in let bytes:=Yas row in
YaM s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yoi tab hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride row)key bytes ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaM t hp row \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row row hp nodes order).
Proof.
intros a tab bytes R H Al Hi Q M T K V Run.
assert(Values:YgQ s tab(n2w bytes*n2w 8)%w(fun _=>True)).
{ destruct(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
exists(array_nodes a),next;split;[exact Nodes|split;[apply Head;right;left;reflexivity|intros i v Low Tag Val;exact Logic.I]]. }
exact(proj1(YcE1 s t hp row key value ret(fun _=>True)R H Al Hi Q M T K V Logic.I Values Run)).
Qed.
End QDl.

Module QdoH.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QDl.
Theorem Yjk4 {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yv row=Yv outer /\
Yas row=Yas outer /\YaM t top row.
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(YWF _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yil s hp outer b len Row Seg);pose proof(Away log YH b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YS in *;lia. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yd5 en(Yv outer) \/Yoi(Yv outer)next(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Empty|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:YaM en next outer)by exact(Yqf en hp next outer(Yed s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YF6(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(YYJ en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(After:exists r,Yv r=Yv outer /\Yas r=Yas outer /\YaM fin top r).
{ destruct Q as[Z|Res].
- exists outer;split;[reflexivity|split;[reflexivity|]];apply(Yqf fin next top outer);[exact(proj2(YaGV en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia].
- destruct(Y8U en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Same|(ns & ord & ht & Ht & _ & Moved)].
+ exists outer;exact(conj eq_refl(conj eq_refl(Yqf fin next top outer Same More))).
+ unfold Yo in Ht,Pt;rewrite Pt in Ht;injection Ht as <-.
exists(relocated_row outer next ns ord);exact(conj eq_refl(conj eq_refl Moved)). }
destruct After as(r & Id & Width & Done);exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(YhL fin t top r Frame Done)))));lia.
Qed.
End QdoH.

Module QcXe.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QwO Qk2.
Import QaSq QdoH.
Theorem Yjlw {F}(s t:state 64 F)hp log outer inner pre post key value ret:
let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->YaM s hp inner ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->Yat(fun b n=>b=log /\n=YH)inner ->
Yat(YV outer)inner ->mapped s ->Ya s(strlit "t")(Yv inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(Yd5 s(Yv inner) \/Yoi(Yv inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(YcT(table_arrays_at inner))(table_stride inner)key(Yas inner)) ->
YgQ s(Yv outer)bits(YfM(List.app pre(inner::post))) ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top updated,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\YaM t top outer /\
Yv updated=Yv inner /\Yas updated=Yas inner /\YaM t top updated /\
YgQ t(Yv outer)bits(YfM(List.app pre(updated::post))) /\YTl t outer(List.app pre(updated::post)).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K V Q Owned Run.
destruct(Yjld s t hp log outer inner(List.app pre(inner::post))key value ret Row(proj1 Inner)H Fit Bound J Cap Outside Inside Apart M T K V Owned Run)
as(top & Pt & Al & Size & R & O & I).
destruct(Yjk4 s t hp log inner key value ret Inner H Fit Bound J Cap Inside Q M T K V Run)as(endp & updated & P & _ & _ & Addr & Width & Done).
unfold Yo in P,Pt;rewrite Pt in P;injection P as <-.
assert(Change:forall v,YfM(List.app pre(inner::post))v ->YfM(List.app pre(updated::post))v).
{ intros v(src & In & Id & W);apply List.in_app_iff in In as[L|[E|Rest]].
- exists src;split;[apply List.in_or_app;left;exact L|auto].
- subst src;exists updated;split;[apply List.in_or_app;right;left;reflexivity|split;congruence].
- exists src;split;[apply List.in_or_app;right;right;exact Rest|auto]. }
pose proof(YaIZ t(Yv outer)bits _ _ Change O)as Registry.
exists top,updated;exact(conj Pt(conj Al(conj Size(conj R(conj Addr(conj Width(conj Done(conj Registry(YaBL t top outer _ R Registry))))))))).
Qed.
End QcXe.

Module QbNR.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QDl.
Import QV0 QwO.
Theorem Yb1U {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yv row=Yv outer /\
Yas row=Yas outer /\YaM t top row /\(forall b n,w2n b+n<=w2n hp ->Yat(fun c len=>c=b /\len=n)outer ->Yat(fun c len=>c=b /\len=n)row) /\
(forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YS b n log YH ->
Yat(fun c len=>c=b /\len=n)outer ->YA b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(YWF _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yil s hp outer b len Row Seg);pose proof(Away log YH b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YS in *;lia. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yd5 en(Yv outer) \/Yoi(Yv outer)next(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Empty|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:YaM en next outer)by exact(Yqf en hp next outer(Yed s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YF6(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(YYJ en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(After:exists r,Yv r=Yv outer /\Yas r=Yas outer /\YaM fin top r /\(forall b n,w2n b+n<=w2n hp ->Yat(fun c len=>c=b /\len=n)outer ->Yat(fun c len=>c=b /\len=n)r)).
{ destruct Q as[Z|Res].
- exists outer;split;[reflexivity|split;[reflexivity|split;[|auto]]];apply(Yqf fin next top outer);[exact(proj2(YaGV en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia].
- destruct(Y8U en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Same|(ns & ord & ht & Ht & _ & Moved)].
+ exists outer;exact(conj eq_refl(conj eq_refl(conj(Yqf fin next top outer Same More)(fun b n _ D=>D)))).
+ unfold Yo in Ht,Pt;rewrite Pt in Ht;injection Ht as <-.
exists(relocated_row outer next ns ord);refine(conj eq_refl(conj eq_refl(conj Moved _)));intros b len Below D.
apply(Yc5i fin outer next ns ord top b len(proj1 Moved));[lia|exact(D _ _ _ _(conj eq_refl eq_refl)(or_introl(conj eq_refl eq_refl)))]. }
destruct After as(r & Id & Width & Done & Disjoint);exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(conj(YhL fin t top r Frame Done)(conj Disjoint _))))));[lia|].
intros b len x Low Size Top ApartLog Outer Cell.
change(memory(Yl t)x=memory s x);rewrite Frame;transitivity(memory en x).
- apply(YF4 en fin next outer key value rv x(proj1 R)P(proj2 Grow)Me Te Ke Ve SetRun).
exists b,len;refine(conj Low(conj Size(conj _(conj _ Cell))));[lia|].
exact(proj1(YeZ _ _)Outer b len(conj eq_refl eq_refl)).
- apply Mem;unfold YA in Cell;unfold YS in ApartLog;lia.
Qed.
End QbNR.

Module Qchx.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QDl.
Import QV0 QwO.
Import QbNR Qk2.
Theorem YeCP {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yv row=Yv outer /\
Yas row=Yas outer /\YaM t top row /\
(forall peer,YaM s hp peer ->Yat(fun b n=>b=log /\n=YH)peer ->Yat(YV peer)outer ->
YaM t top peer /\Yat(YV peer)row).
Proof.
intros a R H Fit Bound J Cap Outside Q M T K V Run.
destruct(Yb1U s t hp log outer key value ret R H Fit Bound J Cap Outside Q M T K V Run)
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
End Qchx.

Module QaIl.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QcXe.
Import Qchx QaYG.
Import QbNR.
Lemma YafM {F}(s:state 64 F)hp r(b:word64)n:
YaM s hp r ->w2n b+n<=w2n(Yv r) ->Yat(fun c len=>c=b /\len=n)r.
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)Bound c len d k[-> ->]Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia.
Qed.
Theorem YlnL {F}(s t:state 64 F)hp log inner key ret b n:
YaM s hp inner ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun c len=>c=log /\len=YH)inner ->mapped s ->Ya s(strlit "inner")(Yv inner) ->Ya s(strlit "key")key ->
(Yd5 s(Yv inner) \/Yoi(Yv inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(YcT(table_arrays_at inner))(table_stride inner)key(Yas inner)) ->
88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yv inner) ->YS b n log YH ->
evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
forall x,YA b n x ->memory t x=memory s x.
Proof.
intros Inner H Fit Bound J Cap Inside M T K Q Low Len Prefix LogApart Run.
destruct(YhmD s t hp ret M H Fit Run)as(u & last & Mu & Loc & Gl & Span & Dom & Byte & Old & Write & End).
set(next:=Yaa hp(n2w 32))in *.
destruct(YaCy u last inner hp key(strlit "inner")(strlit "key")(strlit "v")Mu
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Words:forall r,Ybb s hp r ->forall b len x,YV r b len ->YA b len x ->memory en x=memory s x).
{ intros r(Base & W & Wide & Rep)c len x S Cell.
change(memory(Yl en)x=memory s x);rewrite Entry;apply Old;pose proof(Ycu s hp _ _ _ _ Rep Base Wide c len S);unfold YA in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
assert(Names:globals en=globals s |+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal(@globals 64 F)Entry)Gl).
assert(Ri:YaM en next inner)by exact(Yqf en hp next inner(Yed s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:Yd5 en(Yv inner) \/Yoi(Yv inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(YcT(table_arrays_at inner))(table_stride inner)key(Yas inner)).
{ destruct Q as[Z|Res].
- left;unfold Yd5,Yj in *;rewrite(Words inner(proj1 Inner)(Yv inner)88);[exact Z|left;auto|].
pose proof(Yil s hp inner(Yv inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc & Fit' & Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(Yb1U en fin next log inner key hp rv Ri
ltac:(unfold Yo;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe
ltac:(change(mapped(Yl en));rewrite Entry;exact Mu)Te Ke Ve Body)
as(stop & target & _ & _ & _ & _ & _ & _ & _ & Keep).
pose proof(Yil s hp inner(Yv inner)88 Inner(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(Yl t)x=memory s x);rewrite End,Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(YafM en next inner b n Ri Prefix)Cell).
- change(memory(Yl en)x=memory s x);rewrite Entry;apply Old;unfold YA in Cell;lia.
Qed.
End QaIl.

Module QLc.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qah Qgt.
Import QH4 QeQ QY.
Lemma YcsT {F}(s t:state 64 F)name hp:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->
evaluate(Yb34 name,s)=(None,t) ->Yaj t hp 24(n2w 0).
Proof.
intros M H Base Fit Al Run.
destruct(YcW s t(Some name)_ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
destruct(Y4k en mid hp 32 32 4 rv M H Base Fit Al ltac:(vm_compute;reflexivity)eq_refl eq_refl Body)as(-> & top & New).
assert(After:Yyf t hp top 32 32)by(change(Yyf(Yl t)hp top 32 32);rewrite Frame;exact New).
destruct After as(Ptr & A & Span & Empty).
destruct Empty as(ks & ns & ord & half & (_ & _ & _ & _ & _ & _ & _ & _ & _ & Count & _) & _);exact Count.
Qed.
End QLc.

Module QCw.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.


Import QanS Qbk3 QD5 Qc7 QaJ QaB Qat.
Import QGf QLc.
Import QBY QH4 Qah QeH Qba.
Definition YCp:exp 64:=Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)).
Definition YzI:prog 64:=If YCp Yo3(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m")))).
Definition Yqn:=Seq YzI YGT.


Import QlE Qr3 Qcd QeE QF6 Qim.
End QCw.

Module QaDn.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.


Import QanS Qbk3 QD5 Qc7 QaJ QaB Qat.
Import QGf QLc.
Import QBY QH4 Qah QeH Qba.
Import QT9 Qgh QCw QaX QuG.
Definition Yawd:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]
(Dec(strlit "inner")One(panLang.Const(n2w 0))Yqn).
End QaDn.

Module QaLc.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.


Import QanS Qbk3 QD5 Qc7 QaJ QaB Qat.
Import QGf QLc.
Import QBY QH4 Qah QeH Qba.
Import QT9 Qgh QCw QaX QuG.
Import QaDn Qr3 Qcd Qim QlE QFe QbD.
Lemma YgRf {F}(s t:state 64 F)hp outer prior addr ret:
mapped s ->YaM s hp outer ->YgQ s(Yv outer)(n2w(Yas outer)*n2w 8)%w(YfM prior) ->
Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")addr ->
evaluate(Yawd,s)=(Some(panSem.Return ret),t) ->
exists en fin,Yl en=Yl s /\Yl t=Yl fin /\
(forall k,k<>strlit "inner" ->k<>strlit "m" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(Yqn,en)=(Some(panSem.Return ret),fin) /\
(eval en YCp=Some(ValWord(n2w 1)) \/exists src,List.In src prior /\Yas src=32 /\
FLOOKUP(locals en)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yv src)])).
Proof.
intros M Row Owned T Addr Run;unfold Yawd in Run.
destruct(YI4 _ s s t _ _ _ _ _ ret(reached_root _ s)Run)
as(vs & b & ls & rt & val & z & last & Args & Look & _ & Get & _ & Rest & Exit).
assert(Sh:shape_of val=Comb[One;One]).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run;destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate,Get in Run;destruct(_ && _)%bool eqn:G in Run;[|discriminate Run];apply Bool.andb_true_iff in G as[G1 G2];apply bool_decide_spec in G1,G2;congruence. }
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T,Addr;rewrite T,Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(start:=x)in Get end.
pose proof(YAJ start z _(proj1 M)Get)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v & fin & V & Body & ->);injection V as <-.
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin;refine(conj Frame(conj Exit(conj _(conj Body _)))).
- intros k N1 N2;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- assert(Name:FLOOKUP(locals en)(strlit "m")=Some val)by(unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YOj start z val Get)as[E|(u & x & _ & _ & E)].
+ left;cbn[YCp eval];rewrite Name,E;reflexivity.
+ right;destruct(YKh val Sh)as(flag & value & Pair);pose proof E as Both;rewrite Pair in Both;injection Both as Flag Value;subst x.
assert(Found:evaluate(Yh guestFn_htab_get,start)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),z))by(rewrite <-E;exact Get).
destruct(YQM start z(Yv outer)addr value _(proj1 M)eq_refl eq_refl
(YaCd s hp outer _ _ eq_refl Row Owned)Found)as(src & I & Id & Width).
exists src;split;[exact I|split;[exact Width|rewrite Name,Id;congruence]].
Qed.
End QaLc.

Module QaSr.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.


Import QanS Qbk3 QD5 Qc7 QaJ QaB Qat.
Import QGf QLc.
Import QBY QH4 Qah QeH Qba.
Import QT9 Qgh QCw QaX QuG.
Import QaDn Qr3 Qcd Qim QlE QFe QbD.
Definition Yhck:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]).
Definition Yhbg:exp 64:=Cmp asm.Equal(Var Local(strlit "a"))(panLang.Const(n2w 1)).
Definition YfCI:prog 64:=Seq(If Yhbg(Raise(strlit "StateErr")(panLang.Const(n2w 3)))Skip)
(Dec(strlit "outer")One Yhck Yawd).
End QaSr.

Module QaAO.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Definition YKX {F}(s:state 64 F)hp r key:=
Yd5 s(Yv r) \/Yoi(Yv r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(table_stride r)key(Yas r).
Lemma Yfbc {F}(s t:state 64 F)hp r key:Yl t=Yl s ->YKX s hp r key ->YKX t hp r key.
Proof. intros E[Z|Q];[left;change(Yd5(Yl t)(Yv r));rewrite E;exact Z|right;exact Q]. Qed.
Definition YhcP {F}(s:state 64 F)ts hp log outer prior addr key owns peers:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\Yaj s ts 32(Yv outer) /\
sourceBase<=w2n hp /\aligned 3 hp /\YcS s hp owns(outer::peers) /\(forall b n,owns b n ->w2n b+n<=w2n hp) /\owns log YH /\
YKX s hp outer addr /\YaM s hp outer /\Yo s hp /\w2n hp<=w2n Yy /\w2n log+YH<=dimword 64 /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
(forall src,List.In src prior ->YaM s hp src /\Yat(fun b n=>b=log /\n=YH)src /\Yat(YV outer)src /\YKX s hp src key) /\
YgQ s(Yv outer)(n2w(Yas outer)*n2w 8)%w(YfM prior).
End QaAO.

Module Qb9l.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhj QaP.
Open Scope N_scope.

Import QaM Qdf.
Fixpoint normal_tail_target(mark:prog 64->bool) (keys:list mlstring) (p:prog 64) : option(prog 64) :=
if mark p then Some p else match p with
| Dec k _ _ b | DecCall k _ _ _ b =>
if existsb(fun x=>bool_decide(x=k))keys then None else normal_tail_target mark keys b
| Seq a b=>if ordinary_with_bytes a && forallb(fun x=>framed x a)keys
then normal_tail_target mark keys b else None
| _=>None end.
Lemma YeLU {F} mark keys p target : normal_tail_target mark keys p=Some target ->
forall(root:prog 64) (start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path mark target u p s /\ reached root start target u /\ YAr keys s u /\
evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Q root start st t ret Reach E;cbn[normal_tail_target]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption || reflexivity]];try discriminate Q.
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> _.
pose proof(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ _ R Tail)as(u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H);exact(unshadowed keys m st st val Keys k H).
- destruct(_ && _)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+ injection E as -> ->;exfalso;exact(YfQ p1 No _ _ _ A).
+ pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ _ R E)as(u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_seq;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H).
apply forallb_forall with(x:=k)in Fr;[exact(Ybl _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> _.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ _ R Tail)as(u & last & Path & Target & Slots & Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite(Slots k H);eapply unshadowed;eassumption.
Qed.
End Qb9l.

Module QR6.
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
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qac Qaf Qci Qag QLM Qb9l QBh QjN Qbu QY.
Definition Yd2:=strlit "evm_key_buf".
Definition YfUZ(p:prog 64):=match p with Seq(Call(Some(Some(Global,g),None))_ _)_=>bool_decide(g=Yd2)|_=>false end.
Definition YiD4:=Seq(Yk2 Yd2 32)(Seq(Yk2(strlit "pre_hdr_buf")96)(panLang.Return(panLang.Const(n2w 0)))).
Lemma Yeru:normal_tail_target YfUZ[](Yh guestFn_evm_init)=Some YiD4 /\marked_check Yye[](before_mark YfUZ(Yh guestFn_evm_init))=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiDX {F}(s t:state 64 F)ret:
mapped s ->Y7 s ->evaluate(Yh guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->
exists key hp,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals t)Yd2=Some(ValWord key) /\Yo t hp /\
w2n key+32+96<=w2n hp<=w2n Yy.
Proof.
intros M A Run;destruct Yeru as(Checked & Good).
destruct(YeLU _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u & last & Path & At & _ & Tail).
destruct(Yjy _ _ _ _ _ Path _ _ Tail)as(z & Same & Exit);rewrite Run in Same;injection Same as <-.
destruct(YfW _ _ _ _ _ Path)as(c & Prefix & SameGlobals).
destruct(YdFL Yye YHz _[]Good s c None M A(fun k I=>False_rect _ I)Prefix Logic.I)
as(key & fp & sp & (H & _) & Base & Limit & _ & _ & _ & Al & _).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YaB(Yk2 Yd2 32)_ u last ret eq_refl Tail)as(b & Key & Rest).
destruct(Yr6 u b Yd2 32 key C H Limit eq_refl Key)as(Grow & High & _ & G).
set(next:=Yaa key(n2w 32))in *.
destruct(YaB(Yk2(strlit "pre_hdr_buf")96)_ b last ret eq_refl Rest)as(y & Header & End).
assert(P:Yo b next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Yr6 b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' & High' & _ & G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
exists key,(Yaa next(n2w 96));refine(conj Base(conj Al(conj _(conj _ _))));[| |lia].
- change(FLOOKUP(globals(Yl t))Yd2=Some(ValWord key));rewrite Exit;change(FLOOKUP(globals y)Yd2=Some(ValWord key));rewrite G',G,!FLOOKUP_UPDATE;reflexivity.
- change(Yo(Yl t)(Yaa next(n2w 96)));rewrite Exit;change(Yo y(Yaa next(n2w 96)));unfold Yo;rewrite G',!FLOOKUP_UPDATE;reflexivity.
Qed.
End QR6.

Module Q6C.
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
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QFQ.
Import QR6 Qac.
Definition YbIZ(f:funname):=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "evm_init")).
Definition YbzG(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")||bool_decide(f=strlit "htab_new")|Call _ f _=>bool_decide(f=strlit "state_fresh_tx")||bool_decide(f=strlit "htab_new")|_=>false end.
Definition YZF(f:funname):=existsb(fun k=>bool_decide(f=k))(List.map strlit["alloc";"blake2_init";"bls_consts_init";"bls_g1_accel_init";"bls_lib_init";"bls_precompiles_init";"bn254_accel_init";"bn254_accel_modmul";"bn254_init";"evm_init";"fp2_accel_init";"fp_accel_init";"fq_mul";"fq_neg";"header_init";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"keccak_init";"mem_init";"memcpy";"memzero";"mpt_init";"ripemd160_init";"secp256k1_init";"secp_accel_init_block";"sha256_init";"ssz_init";"trap_with";"u256_lt";"u256_is_zero";"u256_sub";"u256_ws_init"]).
Fixpoint past_calls(n:nat)(p:prog 64):prog 64:=match n,p with S j,Seq _ b=>past_calls j b|_,_=>p end.
Definition YC8:=past_calls 13(Yh guestFn_main).
Definition YO7:=discard "evm_init" [].
Example evm_startup_checks:
forallb(YaE YbzG YZF)(functions guestAst)=true /\
forallb(YaE YbzG writer_family)(functions guestAst)=true /\
forallb(entry_ok Yd2 YbIZ)(functions guestAst)=true /\keeps_key Yd2 YbIZ YC8=true /\
excludes_site Ychw Yctd YC8=true /\YjK[]YC8=true /\YhO YC8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YbYB {F}(s t:state 64 F):
mapped s ->Y7 s ->evaluate(YO7,s)=(None,t) ->
exists key hp,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals t)Yd2=Some(ValWord key) /\Yo t hp /\w2n key+128<=w2n hp<=w2n Yy.
Proof.
intros M A Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & z & Args & Look & Ev & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "evm_init")=Some([],(Yh guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YiDX(set_locals ls(dec_clock s))z v M A Ev)as(key & hp & B & Al & K & P & Range);exists key,hp;refine(conj B(conj Al(conj K(conj P _))));lia.
Qed.
Theorem YiDZ {F}(s t u:state 64 F)p:
mapped s ->Y7 s ->evaluate(YO7,s)=(None,t) ->
reached YC8 t p u ->YbzG p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)Yd2=Some(ValWord key) /\YaG(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YbYB s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yam _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Ym0 YC8 t(w2n key+128)Ct _ YbzG Obs Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(YaT _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.
End Q6C.

Module QacC.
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
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QFQ.
Import QR6 Qac.
Import Q6C QoM.
Definition Y5M:=List.map(fun f=>discard f[])["sha256_init";"keccak_init";"ssz_init";"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init"].
Definition YOi(xs:list(prog 64)):=List.fold_right(@Seq 64)(Seq YO7 YC8)xs.
Lemma YeDu {F} p q(e u:state 64 F)target:
code e=Yi ->excludes_site YbzG YZF p=true ->YbzG target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[discriminate|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 evm_startup_checks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Definition YQC {F}(en:state 64 F)xs:=List.fold_left(fun(s:state 64 F)(p:prog 64)=>snd(evaluate(p,s)))xs en.
Lemma Yjm9 {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site YbzG YZF a && arena_check Yye a)xs=true ->
mapped e ->Y7 e ->YbzG p=true ->reached(YOi xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(YQC e(List.app xs[YO7])))Yd2=Some(ValWord key) /\
FLOOKUP(globals u)Yd2=Some(ValWord key) /\YaG(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YeDu YO7 YC8 e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(YiDZ e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YQC;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(Yam _ _ Closed _ _ _ _(proj1(YP _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YeDu a(YOi rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(YP _ _ _ _ Run M)(YvL Yye YHz _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YQC;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Definition Y3C {F}(start:state 64 F):=YQC(set_locals FEMPTY(dec_clock start))(Yf2::List.app Y5M[YO7]).
Theorem YFL {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YbzG p=true ->reached QG.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(Y3C start))Yd2=Some(ValWord key) /\
FLOOKUP(globals u)Yd2=Some(ValWord key) /\YaG(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf2(YOi Y5M))en p u)in Tail.
destruct(YeDu Yf2 _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(Yjm9 Y5M mid u p ltac:(vm_compute;reflexivity)(YP _ _ _ _ Mem M)(Yyi en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y3C,YQC;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End QacC.

Module QbXj.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Theorem Yjle {F}(s t:state 64 F)hp log outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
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
assert(Q:Yd5 en(Yv outer) \/Yoi(Yv outer)next(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Empty|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(YdN2 en fin next outer src prior key rv(Yqf en hp next outer(Yed s en hp outer Row Dom Byte Old)(proj1 Grow))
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
End QbXj.

Module QaMR.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli.
Import QBo Q7F Qcb.
Lemma YbqZ {F}(s:state 64 F)hp r:
Yay s hp r ->Yaj s(Yv r)24(n2w 0) ->
YaM s hp r /\Yd5 s(Yv r) /\
YgQ s(Yv r)(n2w(Yas r)*n2w 8)%w(YfM[]).
Proof.
intros R Z;pose proof R as(B & W & Wide & Min & Ak & An & Ao & End & Shape).
destruct Shape as[(Lay & Head & Empty)|(pos & next & ((Lay & _) & _) & Range & Twice)].
2:{ destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _);rewrite(proj2 Z)in Count;injection Count as <-;change(w2n next=2*0)in Twice;lia. }
split;[exact(conj(YaO s hp r R)(or_introl Empty))|split;[exact Empty|]].
exists(array_nodes(table_arrays_at r)),(n2w 1).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Nodes & _);refine(conj Nodes(conj(Head 64 _(or_intror(or_introl eq_refl)))_)).
intros i v Bound;change(0<w2n i<1)in Bound;lia.
Qed.
End QaMR.

Module Qb2E.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QbXj QD5.
Import QbNR QaYG.
Theorem YgQ4 {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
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
assert(Q:Yd5 en(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)).
{ destruct Query as[Z|Q];[left;change(Yd5(Yl en)(Yv outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(Yjle en fin hp log outer src prior key rv(YhL s en hp outer Entry Row)
ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve W
ltac:(change(YgQ(Yl en)(Yv outer)bits(YfM prior));rewrite Entry;exact Owned)Body)
as(top & row & P & A & Size & Id & R & O & I).
destruct(Yb1U en fin hp log outer key(Yv src)rv(YhL s en hp outer Entry Row)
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
End Qb2E.

Module QaWM.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Definition YdZE key r:=Yas r=32 /\w2n(key:word 64)+128<=w2n(Yv r).
Lemma YaqY {F}(s:state 64 F)hp key r:
aligned 3 hp ->YaM s hp r ->YdZE key r ->YKX s hp r key.
Proof.
intros Al(Ready & _) (Width & Low).
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & End & pos & z & ls & free & Lay & _).
right;eapply YaQ1;[exact Lay|exact End|exact Al|left;lia].
Qed.
End QaWM.

Module Qx2.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QbXj QD5.
Import QH4.
Import QaMR QLc Qb2E QeH Qah Qba.
Import QaWM.
Definition Ya0x {F}(s:state 64 F)hp(log key:word64)outer prior:=
YaM s hp outer /\w2n log+YH<=w2n(Yv outer) /\
(forall r,List.In r prior ->YaM s hp r /\YdZE key r /\w2n log+YH<=w2n(Yv r) /\Yat(YV outer)r) /\
(forall r q,List.In r prior ->List.In q prior ->Yv r<>Yv q ->Yat(YV r)q).
Lemma YHK {F}(s:state 64 F)hp(log:word64)r:
YaM s hp r ->w2n log+YH<=w2n(Yv r) ->Yat(fun b n=>b=log /\n=YH)r.
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)Bound b n c k[-> ->]Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia.
Qed.
Definition YaB2 updated(prior:list table_instance):=
List.filter(fun r=>negb(N.eqb(w2n(Yv r))(w2n(Yv updated))))prior.
Lemma Yb5c updated prior r:List.In r(YaB2 updated prior) <->
List.In r prior /\Yv r<>Yv updated.
Proof.
unfold YaB2;rewrite List.filter_In,negb_true_iff,N.eqb_neq;split;intros(I & D);split;try assumption.
- congruence.
- intro E;apply D;rewrite <-(n2w_w2n(Yv r)),<-(n2w_w2n(Yv updated));rewrite E;reflexivity.
Qed.
Theorem YhbF {F}(s t:state 64 F)hp top log key outer prior src updated:
Ya0x s hp log key outer prior ->List.In src prior ->Yv updated=Yv src ->Yas updated=32 ->
YaM t top outer ->YaM t top updated ->
(forall peer,YaM s hp peer ->Yat(fun b n=>b=log /\n=YH)peer ->Yat(YV peer)src ->
YaM t top peer /\Yat(YV peer)updated) ->
Ya0x t top log key outer(updated::YaB2 updated prior).
Proof.
intros(R & OL & Old & Pair)In Id Width Row Done Frame.
destruct(Old src In)as(Src & (_ & KL) & JL & Sep).
assert(Each:forall q,List.In q(YaB2 updated prior) ->
YaM t top q /\YdZE key q /\w2n log+YH<=w2n(Yv q) /\Yat(YV outer)q /\Yat(YV q)updated).
{ intros q I;apply Yb5c in I as(I & Neq);destruct(Old q I)as(Q & K & L & D).
destruct(Frame q Q(YHK s hp log q Q L)(Pair q src I In ltac:(congruence)))as(Qf & Df);auto. }
refine(conj Row(conj OL(conj _ _))).
- intros r[<-|I].
+ refine(conj Done(conj(conj Width _)(conj _ _)));[congruence|congruence|exact(proj2(Frame outer R(YHK s hp log outer R OL)Sep))].
+ destruct(Each r I)as(Q & K & L & D & _);auto.
- intros r q[<-|I][<-|J]Neq;[congruence|exact(YCx _ _(proj2(proj2(proj2(proj2(Each q J))))))|exact(proj2(proj2(proj2(proj2(Each r I)))))|].
apply Yb5c in I,J;exact(Pair r q(proj1 I)(proj1 J)Neq).
Qed.
End Qx2.

Module QaLd.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QbXj QD5.
Import QH4.
Import QaMR QLc Qb2E QeH Qah Qba.
Import QaWM.
Import Qx2.
Lemma YllN {F}(s t:state 64 F)hp log key outer prior:Yl t=Yl s ->
Ya0x s hp log key outer prior ->Ya0x t hp log key outer prior.
Proof.
intros Frame(R & L & Old & Apart);refine(conj(YhL s t hp outer Frame R)(conj L(conj _ Apart))).
intros q In;destruct(Old q In)as(Q & Tail);exact(conj(YhL s t hp q Frame Q)Tail).
Qed.
Lemma YkED pre src post updated v:
Yas updated=32 ->YfM(List.app pre(updated::post))v ->
YfM(updated::YaB2 updated(List.app pre(src::post)))v.
Proof.
intros Width(q & In & Ptr & Wide);destruct(classic(Yv q=Yv updated))as[E|D].
- exists updated;repeat split;[left;reflexivity|congruence|exact Width].
- exists q;split;[right;apply Yb5c;split;[|exact D]|auto].
apply List.in_app_iff in In as[I|[<-|I]];[apply List.in_or_app;left;exact I|congruence|apply List.in_or_app;right;right;exact I].
Qed.
Theorem YhbG {F}(s t:state 64 F)hp top log key outer prior row src:
Ya0x s hp log key outer prior ->w2n key+128<=w2n hp ->Yv src=hp ->Yas src=32 ->Yv row=Yv outer ->
YaM t top row ->YaM t top src ->Yat(YV row)src ->
(forall peer,YaM s hp peer ->Yat(fun b n=>b=log /\n=YH)peer ->Yat(YV peer)outer ->
YaM t top peer /\Yat(YV peer)row /\Yat(YV peer)src) ->
Ya0x t top log key row(src::prior).
Proof.
intros(R & OL & Old & Pair)Low Id Width RowPtr RR Fresh Sep Frame.
pose proof(Yil s hp outer(Yv outer)88 R(or_introl(conj eq_refl eq_refl)))as OuterEnd.
assert(Each:forall peer,List.In peer prior ->YaM t top peer /\YdZE key peer /\w2n log+YH<=w2n(Yv peer) /\Yat(YV row)peer /\Yat(YV peer)src).
{ intros q I;destruct(Old q I)as(Q & K & L & D).
destruct(Frame q Q(YHK s hp log q Q L)(YCx _ _ D))as(Qf & D1 & D2).
exact(conj Qf(conj K(conj L(conj(YCx _ _ D1)D2)))). }
refine(conj RR(conj _(conj _ _)));[congruence| |].
- intros r[<-|I].
+ refine(conj Fresh(conj(conj Width _)(conj _ Sep)));rewrite Id;lia.
+ destruct(Each r I)as(Q & K & L & D & _);auto.
- intros r q[<-|I][<-|J]Neq;[congruence|exact(YCx _ _(proj2(proj2(proj2(proj2(Each q J))))))|exact(proj2(proj2(proj2(proj2(Each r I)))))|exact(Pair r q I J Neq)].
Qed.
End QaLd.

Module Qu7.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Definition Ym1 {F}(s:state 64 F)tx hp log key outer prior:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Yaj s tx 32(Yv outer) /\
sourceBase<=w2n hp /\aligned 3 hp /\Yo s hp /\w2n hp<=w2n Yy /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
Ya0x s hp log key outer prior /\YgQ s(Yv outer)(n2w(Yas outer)*n2w 8)%w(YfM prior).
End Qu7.

Module QGG.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH Qah Qba.
Definition YdZy tx outer prior b n:=
(b=tx /\n=72) \/YV outer b n \/exists r,List.In r prior /\YV r b n.
Theorem Ybaz {F}(s t:state 64 F)tx hp top log key outer prior:
Ym1 s tx hp log key outer prior ->w2n tx+72<=w2n hp ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,YdZy tx outer prior b n ->YA b n a ->memory t a=memory s a) ->
Ym1 t tx top log key outer prior.
Proof.
intros(Ts & (Slot & Tab) & Base & Align & H & Fit & J & Cap & Dir & Owned)Tx Pt A Range G Dom Byte Keep.
destruct Dir as(Row & L & Old & Pair).
assert(Word:forall b n x,YV outer b n ->YA b n x ->memory t x=memory s x)by(intros;apply(Keep b n);[right;left;assumption|assumption]).
assert(New:Ya0x t top log key outer prior).
{ refine(conj(Yqf t hp top outer(Yed s t hp outer Row Dom Byte Word)(proj1 Range))(conj L(conj _ Pair))).
intros r I;destruct(Old r I)as(Q & Tail);split;[|exact Tail].
apply(Yqf t hp top r);[|lia];apply(Yed s t hp r Q Dom Byte);intros b n x Seg Cell.
apply(Keep b n x);[right;right;exists r;auto|exact Cell]. }
assert(Field:Yaj t tx 32(Yv outer)).
{ split;[rewrite Dom;exact Slot|unfold Yj in *;rewrite(Keep tx 72);[exact Tab|left;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Range)(conj _(conj _(conj New(YUS s t hp outer _ _ Row Dom Word Owned))))))))));try lia;
rewrite G by(cbn;tauto);assumption.
Qed.
Theorem Yg5d {F}(s t:state 64 F)tx hp log key outer prior target addr value rv:
Ym1 s tx hp log key outer prior ->88<=w2n tx ->w2n tx+72<=w2n hp ->
Ybb s hp target ->Yat(YdZy tx outer prior)target ->
mapped s ->Ya s(strlit "t")(Yv target) ->Ya s(strlit "key")addr ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
exists top,w2n hp<=w2n top /\Ym1 t tx top log key outer prior.
Proof.
intros Dir Base Tx Target Apart M T K V Run;pose proof Dir as(_ & _ & _ & Align & H & Fit & _ & _ & (R & _ & Rows & _) & _).
destruct(Yoy s t hp rv M H Align Fit Run)as(Names & top & Pt & Al & Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exists top;split;[lia|].
apply(Ybaz s t tx hp top log key outer prior Dir Tx Pt Al Size);[|exact D|exact B|].
- intros k[<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];
[exact(Yao _ _ Jt(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _ Ct(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)].
- intros b n x Seg Cell;apply(YF4 s t hp target addr value rv x Target H Fit M T K V Run).
exists b,n;assert(Sz:88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ destruct Seg as[(-> & ->)|[O|(r & I & S)]];[lia| |].
- destruct(proj1 R)as(L & W & Wide & Rep);exact(Ycu s hp _ _ _ _ Rep L Wide b n O).
- destruct(proj1(proj1(Rows r I)))as(L & W & Wide & Rep);exact(Ycu s hp _ _ _ _ Rep L Wide b n S). }
destruct Sz as(L & N & End);exact(conj L(conj N(conj End(conj(proj1(YeZ _ _)Apart b n Seg)Cell)))).
Qed.
End QGG.

Module QaO7.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaAh Qj8 QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qaq Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Definition YbhK {F}(s t:state 64 F)(hp:word 64)outer:=forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->
Yat(fun c len=>c=b /\len=n)outer ->YA b n x ->memory t x=memory s x.
Definition Ya6R outer row(hp:word 64):=row=outer \/exists ns ord,row=Qoi.relocated_row outer hp ns ord.
Theorem Yhmd {F}(s t:state 64 F)tx hp top log buf outer row prior:
Ym1 s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yv outer) ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->YbhK s t hp outer ->
Ya6R outer row hp ->YaM t top row ->
YgQ t(Yv row)(n2w(Yas row)*n2w 8)%w(YfM prior) ->
Ym1 t tx top log buf row prior.
Proof.
intros(Ts & (Slot & Tab) & Base & Align & H & Fit & J & Cap & (R & L & Old & Pair) & Owned)Tx Order Pt A Size G Dom Byte Keep Form New Values.
assert(Id:Yv row=Yv outer)by(destruct Form as[->|(ns & ord & ->)];reflexivity).
assert(TxEnd:w2n tx+72<=w2n hp)by(pose proof(Yil s hp outer _ _ R(or_introl(conj eq_refl eq_refl)));lia).
assert(Field:Yaj t tx 32(Yv row)).
{ split;[rewrite Dom;exact Slot|unfold Yj in *;rewrite Id,(Keep tx 72);[exact Tab|exact Tx|lia|exact TxEnd|exact(YafM s hp outer tx 72 R Order)|]].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Dir:Ya0x t top log buf row prior).
{ refine(conj New(conj _(conj _ Pair)));[rewrite Id;exact L|].
intros peer I;destruct(Old peer I)as(P & K & Before & Apart).
assert(Other:Yat(YV peer)outer)by(exact(YCx _ _ Apart)).
assert(Fr:YaM t top peer).
{ apply(Yqf t hp top peer);[|lia];apply(Yed s t hp peer P Dom Byte);intros b n x Seg Cell.
destruct(proj1 P)as(Low & Width & Wide & Rep);destruct(Ycu s hp _ _ _ _ Rep Low Wide b n Seg)as(B & N & End).
apply(Keep b n x B N End);[intros c len d k[-> ->]D;exact(Other b n d k Seg D)|exact Cell]. }
refine(conj Fr(conj K(conj Before _)));destruct Form as[->|(ns & ord & ->)];[exact Apart|].
apply YCx;intros b n c k Seg Sg.
pose proof(Yil s hp peer b n P Seg)as Below.
exact(Yc5i t outer hp ns ord top b n(proj1 New)Below(Other b n _ _ Seg(or_introl(conj eq_refl eq_refl)))b n c k(conj eq_refl eq_refl)Sg). }
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Size)(conj _(conj _(conj Dir Values)))))))));try lia;rewrite G by(cbn;tauto);assumption.
Qed.
End QaO7.

Module QFW.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaAh Qj8 QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qzl QbT Qfp QrC Qaq QaIl Qh6 QbNR.
Definition YV5(hp:word 64)r(key:word 64):=exists stop:word 64,
aligned 3 key /\aligned 3 stop /\w2n key+Yas r<=w2n stop /\w2n stop<=w2n hp /\
forall b len,YV r b len ->w2n stop<=w2n b \/ w2n b+len<=w2n key.
Lemma YbIP hp r key:YV5 hp r key ->
let a:=table_arrays_at r in Yoi(Yv r)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride r)key(Yas r).
Proof.
intros(stop & Ak & Az & End & Top & Apart)a.
assert(Cells:forall x,Yct key(Yas r)x ->w2n key<=w2n x /\w2n x+8<=w2n stop).
{ apply aligned_iff in Ak,Az;change(w2n key mod 8=0)in Ak;change(w2n stop mod 8=0)in Az.
intros x(j & Size & ->);rewrite(Ynn key(Yas r)j ltac:(pose proof(w2n_lt hp);lia)Size);lia. }
assert(Outside:forall x b len,Yct key(Yas r)x ->YV r b len ->Yu4 x b len).
{ intros x b len Read Seg;destruct(Cells x Read);destruct(Apart b len Seg);unfold Yu4;[left|right];lia. }
assert(Header:YV r(Yv r)88)by(left;auto).
split;[intros x Read;split;[destruct(Cells x Read);lia|exact(Outside x _ _ Read Header)]|split;[lia|]].
assert(Keys:YV r(array_keys a)((YcT a+1)*table_stride r))by(right;left;auto).
split;[destruct(Apart _ _ Keys);[left|right];lia|].
intros x Read;repeat split;apply(Outside x _ _ Read);[exact Header|exact Keys|right;right;left;auto|right;right;right;auto].
Qed.
Lemma YeK6 {F}(s:state 64 F)hp row top:
YaM s hp row ->aligned 3 hp ->aligned 3 top ->w2n hp+Yas row<=w2n top ->YV5 top row hp.
Proof.
intros R A B End;exists top;refine(conj A(conj B(conj End(conj(N.le_refl _)_)))).
intros b len Seg;right;exact(Yil s hp row b len R Seg).
Qed.
Lemma Y5L hp row key next:YV5 hp row key ->w2n hp<=w2n next ->YV5 next row key.
Proof. intros(stop & A & B & End & Top & Apart)Grow;exists stop;repeat first[assumption|split|lia]. Qed.
Lemma YdB0 {F}(s:state 64 F)hp row key next nodes order:
YV5 hp row key ->YaM s next(Qoi.relocated_row row hp nodes order) ->w2n hp<=w2n next ->
YV5 next(Qoi.relocated_row row hp nodes order)key.
Proof.
intros(stop & Ak & Az & End & Top & Apart)((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)Grow.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
exists stop;refine(conj Ak(conj Az(conj End(conj(N.le_trans _ _ _ Top Grow)_)))).
intros b len Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply Apart;left;auto.
- left;exact Top.
- left;cbn[Qoi.relocated_row Yv table_arrays_at array_keys array_nodes array_order]in *;lia.
- left;cbn[Qoi.relocated_row Yv table_arrays_at array_keys array_nodes array_order]in *;lia.
Qed.
End QFW.

Module QEF.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaAh Qj8 QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qzl QbT Qfp QrC Qaq QaIl Qh6 QbNR.
Import QFW.
Definition Ykv {F}(s:state 64 F)log count hp outer:=forall i,w2n i<count ->
Yj s(YgA log i)0=Word(Yv outer) ->exists key,
Yj s(YgA log i)8=Word key /\YV5 hp outer key.
Lemma YgVh {F}(s:state 64 F)log hp outer:Ykv s log 0 hp outer.
Proof. intros i Below;lia. Qed.
Lemma YJ7 {F}(s t:state 64 F)log count oldcount hp next outer row:
count<=oldcount ->Yv row=Yv outer ->
(forall i off,w2n i<count ->(off=0 \/off=8) ->Yj t(YgA log i)off=Yj s(YgA log i)off) ->
(forall key,YV5 hp outer key ->YV5 next row key) ->
Ykv s log oldcount hp outer ->Ykv t log count next row.
Proof.
intros Bound Id Frame Move Hist i I Target;rewrite Id,(Frame i 0 I(or_introl eq_refl))in Target.
destruct(Hist i ltac:(lia)Target)as(key & K & Region);exists key;split;[rewrite(Frame i 8 I(or_intror eq_refl));exact K|exact(Move key Region)].
Qed.
End QEF.

Module QaLe.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH Qah Qba.
Import QGG QC5 Qx8 Qav.
Lemma Ybay {F}(s t:state 64 F)tx hp log key outer prior:Yl t=Yl s ->
Ym1 s tx hp log key outer prior ->Ym1 t tx hp log key outer prior.
Proof.
intros Frame(Ts & Slot & Base & A & H & Fit & J & Cap & Dir & Owned).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)Frame).
refine(conj _(conj _(conj Base(conj A(conj _(conj Fit(conj _(conj _(conj(YllN s t _ _ _ _ _ Frame Dir)_))))))))).
- rewrite G;exact Ts.
- change(Yaj(Yl t)tx 32(Yv outer));rewrite Frame;exact Slot.
- unfold Yo;rewrite G;exact H.
- rewrite G;exact J.
- rewrite G;exact Cap.
- change(YgQ(Yl t)(Yv outer)(n2w(Yas outer)*n2w 8)%w(YfM prior));rewrite Frame;exact Owned.
Qed.
End QaLe.

Module QIc.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaAh QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qaq Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Lemma Ydq5 {F}(s en:state 64 F)tx hp log buf outer prior i:
Ym1 s tx hp log buf outer prior ->w2n tx+72<=w2n hp ->
Yl en=Yl(set_global journal_key(ValWord i)s) ->Ym1 en tx hp log buf outer prior.
Proof.
intros Dir Tx Frame;pose proof Dir as(_ & _ & _ & Al & H & Fit & _).
apply(Ybay(set_global journal_key(ValWord i)s)en _ _ _ _ _ _ Frame).
refine(Ybaz s(set_global journal_key(ValWord i)s)tx hp hp log buf outer prior Dir Tx _ Al(conj(N.le_refl _)Fit)_ eq_refl eq_refl _).
- unfold Yo,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k[<-|[<-|[<-|[]]]];unfold journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros;reflexivity.
Qed.
Lemma YkTg {F}(s t:state 64 F)log count newcount hp top outer row prior:
88<=w2n log ->w2n log+YH<=w2n(Yv outer) ->count<=YbC ->newcount<=count ->
YaM s hp outer ->YaM t top row ->w2n hp<=w2n top ->Ya6R outer row hp ->
YbhK s t hp outer ->Ykv s log count hp outer ->YwZ s log count outer prior ->
Ykv t log newcount top row /\YwZ t log newcount row prior.
Proof.
intros Low End Cap Fewer Row New Grow Form Keep Keys Ptrs.
pose proof(Yil s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
assert(Id:Yv row=Yv outer)by(destruct Form as[->|(ns & ord & ->)];reflexivity).
assert(Word:forall i off,w2n i<newcount ->off+8<=32 ->Yj t(YgA log i)off=Yj s(YgA log i)off).
{ intros i off In Size;destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Pos & Last).
unfold Yj;apply(Keep log YH _ Low ltac:(change(24<=16777216);lia)ltac:(lia)(YafM s hp outer log YH Row End)).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YJ7 s t log newcount count hp top outer row Fewer Id _ _ Keys).
+ intros i off In[->| ->];apply Word;lia.
+ intros key K;destruct Form as[->|(ns & ord & ->)];[exact(Y5L hp outer key top K Grow)|exact(YdB0 t hp outer key top ns ord K New Grow)].
- intros i In Target Flag;rewrite Id,(Word i 0 In ltac:(lia))in Target;rewrite(Word i 16 In ltac:(lia))in Flag;rewrite(Word i 24 In ltac:(lia));exact(Ptrs i ltac:(lia)Target Flag).
Qed.
End QIc.

Module QaS3.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaAh QQ QaqN QXu Qcd Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import QaIl QGG Qaq Qx2 Qu7 QaI Qk2 Ql2 QV0 QeH Qba QF6 QeE.
Import QaO7 QFW Qjo QwO Qmx QlE Qah QkQ Qj8.
Theorem YkTh {F}(s t:state 64 F)tx hp log buf outer prior key ptr rv:
Ym1 s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yv outer) ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")ptr ->
YfM prior ptr ->YV5 hp outer key ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
exists top row,w2n hp<=w2n top /\Ya6R outer row hp /\YbhK s t hp outer /\
Ym1 t tx top log buf row prior.
Proof.
intros Dir Tx Ord M T K V(src & In & Id & Width)Region Run.
pose proof Dir as(_ & _ & _ & A & H & Fit & _ & _ & (R & _) & O).
destruct(Yoy s t hp rv M H A Fit Run)as(Names & top & Pt & Al & Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Keep:YbhK s t hp outer).
{ intros b n x Low Len End Apart Cell;apply(YF4 s t hp outer key ptr rv x(proj1 R)H Fit M T K V Run).
exists b,n;exact(conj Low(conj Len(conj End(conj(proj1(YeZ _ _)Apart b n(conj eq_refl eq_refl))Cell)))). }
rewrite <-Id in V;destruct(YdN2 s t hp outer src prior key rv R H A Fit(or_intror(YbIP hp outer key Region))M T K V Width O Run)
as(stop & row & Mode & New & Values & _).
assert(Shape:Ya6R outer row hp /\Yas row=Yas outer /\w2n stop<=w2n top).
{ destruct Mode as[(-> & ->)|(ns & ord & -> & Ptr & _)].
- split;[left;reflexivity|auto;split;[reflexivity|lia]].
- unfold Yo in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as <-.
split;[right;exists ns,ord;reflexivity|split;[reflexivity|lia]]. }
destruct Shape as(Form & W & Bound).
exists top,row;refine(conj(proj1 Size)(conj Form(conj Keep _))).
refine(Yhmd s t tx hp top log buf outer row prior Dir Tx Ord Pt Al Size _ D B Keep Form(Yqf t stop top row New Bound)_).
- intros k[<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];
[exact(Yao _ _ Jt(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _ Ct(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)].
- rewrite W;destruct Values as(ns & nx & S1 & S2 & Rows).
exists ns,nx;refine(conj S1(conj S2 _));intros i value L Tg Vl.
destruct(Rows i value L Tg Vl)as(q & [Eq|I] & Addr & Sz);[subst q;exists src;auto|exists q;auto].
Qed.
Theorem YkTf {F}(s t:state 64 F)tx hp log buf outer prior rv:
Ym1 s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yv outer) ->
code s=Yi ->Ya s(strlit "t")(Yv outer) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) ->
YbhK s t hp outer /\Ym1 t tx hp log buf outer prior.
Proof.
intros Dir Tx Ord C T Run;pose proof Dir as(_ & _ & _ & A & H & Fit & _ & _ & (R & _) & O).
destruct(Yfhj s t hp outer rv _ R O C T Run)as(New & Values).
assert(Keep:YbhK s t hp outer).
{ intros b n x Low Len End Apart Cell;apply(Yu7 s t outer hp rv(proj1 R)C T Run).
intros(c & k & Sg & Start & Finish);pose proof(Apart b n c k(conj eq_refl eq_refl)Sg)as Sep.
unfold YA in Cell;unfold YS in Sep;destruct Sep;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Pt:Yo t hp)by(unfold Yo;rewrite(QkQ.delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;tauto)C Run);exact H).
split;[exact Keep|];refine(Yhmd s t tx hp hp log buf outer outer prior Dir Tx Ord Pt A(conj(N.le_refl _)Fit)_ D B Keep(or_introl eq_refl)New Values).
intros k[<-|[<-|[<-|[]]]];[apply(QkQ.delete_global_read s t(strlit "ts")rv ltac:(cbn;tauto)C Run)| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];
[exact(Yao _ _ Jt(Yh guestFn_htab_del,s)C eq_refl _ _ Run)|exact(Yao _ _ Ct(Yh guestFn_htab_del,s)C eq_refl _ _ Run)].
Qed.
End QaS3.

Module QIv.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qaq Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 Qaf QaY ProtectedGlobal Qik.
Lemma Ye0Q {F}(s t:state 64 F)n:
mapped s ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(journal_body,s)=(None,t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n-n2w 1)%w).
Proof.
intros M N Run;rewrite YddM in Run;destruct(Ya3 _ _ _ _ Run)as(mid & Dec & Tail).
pose proof(evaluate_code_invariant _ _ _ _ Dec)as C;rewrite(proj1 M)in C.
rewrite(ProtectedGlobal.globals_check_sound journal_key _(@Yvk F journal_key 16)journal_tail(f_equal fst YdBT)mid t _ C Tail).
rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as <-|discriminate Dec].
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QIv.

Module QHP.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QG5 QLn Qj8 Qac Qav Qc0.
Theorem YbxS {F}(s t:state 64 F)log n:
code s=Yi ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->evaluate(journal_body,s)=(None,t) ->
let i:=(n-n2w 1)%w in let slot:=YgA log i in exists en fin rv,
FLOOKUP(locals en)(strlit "t")=Some(Val(Yj s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(Yj s slot 8)) /\
Yl en=Yl(set_global journal_key(ValWord i)s) /\Yl t=Yl fin /\
((reached journal_body s(Yh guestFn_htab_del)en /\evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) \/
(reached journal_body s(Yh guestFn_htab_set)en /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\
FLOOKUP(locals en)(strlit "value")=Some(Val(Yj s slot 24)))).
Proof.
intros C J N Pos Run i slot.
destruct(Yg3A s t log n J N Pos Run)as(st & last & Below & R & T & K & Mem & Code & Initial & Names & At & Choice & Exit).
fold i slot in R,T,K,Initial;rewrite evaluate_eqn in Choice;cbn[YbaK evaluate_body]in Choice;destruct(eval st Ycdf)as[[[test]| |]|]eqn:G in Choice;try discriminate Choice.
pose proof(branch_run Ycdf Ycdg YcEE st test G)as Branch;destruct(negb(bool_decide(test=n2w 0)))eqn:Flag in Branch,Choice.
- destruct(YbI _ _ _ _ _ Choice Logic.I)as(vs & body & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(Enter:QJ.entry_call st(strlit "htab_set")YbAy body ls rt)by(exists vs;exact(conj Args(conj Look(YkY _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
unfold YbAy in Args;cbn[extra.OPT_MMAP]in Args;change(eval st(Var Local(strlit "t")))with(FLOOKUP(locals st)(strlit "t"))in Args;
change(eval st(Var Local(strlit "key")))with(FLOOKUP(locals st)(strlit "key"))in Args;rewrite T,K in Args.
destruct(eval st(Ya04 24))as[v|]eqn:E in Args;[|discriminate Args];rewrite(YbR6 st slot 24 v R E)in Args;unfold Yj in Args;rewrite Mem in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;exact(conj eq_refl(conj eq_refl(conj Initial(conj Exit(or_intror(conj Site(conj Ev eq_refl))))))).
- destruct(YbI _ _ _ _ _ Choice Logic.I)as(vs & body & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(Enter:QJ.entry_call st(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]body ls rt)by(exists vs;exact(conj Args(conj Look(YkY _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;exact(conj eq_refl(conj eq_refl(conj Initial(conj Exit(or_introl(conj Site Ev)))))).
Qed.
End QHP.

Module QaDo.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QapY Qaq Qak QrK QyX QaD QaIl QwO Qar Qad QaL QaG QZ Qcd Qim Qjo QQ QN QT QU Qae QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ye07 {F}(s t:state 64 F)log count outer prior:
count<=YbC ->w2n log+YH<=dimword 64 ->
(forall x,YA log YH x ->memory t x=memory s x) ->
YwZ s log count outer prior ->YwZ t log count outer prior.
Proof.
intros Cap Fit Keep Past i Below.
assert(Cells:forall off,off+8<=32 ->Yj t(YgA log i)off=Yj s(YgA log i)off).
{ intros off Size;destruct(Yxp log i ltac:(lia)Fit)as(Pos & End).
unfold Yj;apply Keep;unfold YA;rewrite Yq by lia;lia. }
rewrite(Cells 0 ltac:(lia)),(Cells 16 ltac:(lia)),(Cells 24 ltac:(lia));apply Past;exact Below.
Qed.
Theorem Yk9f {F}(s t:state 64 F)hp row log count outer prior key value ret:
YaM s hp row ->Yo s hp ->w2n hp<=w2n Yy ->mapped s ->
Ya s(strlit "t")(Yv row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
88<=w2n log ->w2n log+YH<=w2n(Yv row) ->w2n log+YH<=w2n hp ->count<=YbC ->
YwZ s log count outer prior ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YwZ t log count outer prior.
Proof.
intros Row H Lim M T K V Low Before Top Cap Past Run;pose proof(w2n_lt hp).
apply(Ye07 s t log count outer prior Cap ltac:(lia));[|exact Past].
intros x Cell;apply(YF4 s t hp row key value ret x(proj1 Row)H Lim M T K V Run).
exists log,YH;refine(conj Low(conj _(conj Top(conj _ Cell)))).
- change(24<=16777216);lia.
- exact(proj1(YeZ _ row)(YafM s hp row log YH Row Before)_ _(conj eq_refl eq_refl)).
Qed.
Theorem Yip5 {F}(s t:state 64 F)hp row log count outer prior ret:
YaM s hp row ->code s=Yi ->Ya s(strlit "t")(Yv row) ->
w2n log+YH<=w2n(Yv row) ->count<=YbC ->
YwZ s log count outer prior ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
YwZ t log count outer prior.
Proof.
intros Row C T Before Cap Past Run;pose proof(w2n_lt(Yv row)).
apply(Ye07 s t log count outer prior Cap ltac:(lia));[|exact Past].
intros x Cell;apply(Yu7 s t row hp ret(proj1 Row)C T Run);intros(b & n & Seg & Start & End).
pose proof(YafM s hp row log YH Row Before log YH b n(conj eq_refl eq_refl)Seg)as Apart.
unfold YA in Cell;unfold YS in Apart;destruct Apart;lia.
Qed.
End QaDo.

Module QGZ.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaAh QQ QaqN QXu Qcd Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import QaIl QGG Qaq Qx2 Qu7 QaI Qk2 Ql2 QV0 QeH Qba QF6 QeE.
Import QaO7 QFW Qjo QwO Qmx QlE Qah QkQ Qj8.
Import QaG QaD QaDo.
Definition YgXW tx log outer prior b n:=YdZy tx outer prior b n \/(b=log /\n=YH).
Definition YbeD {F}(en:state 64 F)tx hp log outer prior:=
exists r,Ya en(strlit "t")(Yv r) /\Ybb en hp r /\Yat(YgXW tx log outer prior)r.
Theorem YfWR {F}(s t:state 64 F)tx hp log buf outer prior rv:
Ym1 s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n hp ->88<=w2n log ->w2n log+YH<=w2n hp ->
mapped s ->YbeD s tx hp log outer prior ->
((exists addr value,Ya s(strlit "key")addr /\Ya s(strlit "value")value /\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->
exists top,w2n hp<=w2n top /\Ym1 t tx top log buf outer prior /\
forall x,YA log YH x ->memory t x=memory s x.
Proof.
intros Dir Low End LoJ LogEnd M(r & T & R & Apart) [ (addr & v & K & V & SetRun)|Del].
all:pose proof Dir as(_ & _ & _ & A & H & Fit & _).
- destruct(Yg5d s t tx hp log buf outer prior r addr v rv Dir Low End R ltac:(intros b n c k Reg Seg;exact(Apart b n c k(or_introl Reg)Seg))M T K V SetRun)as(top & Grow & Done).
exists top;refine(conj Grow(conj Done _));intros x Cell.
apply(YF4 s t hp r addr v rv x R H Fit M T K V SetRun).
exists log,YH;refine(conj LoJ(conj _(conj LogEnd(conj _ Cell)))).
+ change(24<=16777216);lia.
+ exact(proj1(YeZ _ r)Apart log YH(or_intror(conj eq_refl eq_refl))).
- pose proof(Yu7 s t r hp rv R(proj1 M)T Del)as Writes.
assert(Keep:forall b n x,YgXW tx log outer prior b n ->YA b n x ->memory t x=memory s x).
{ intros b n x Reg Cell;apply Writes;intros(c & k & Seg & Start & Finish);pose proof(Apart b n c k Reg Seg)as Sep.
unfold YA in Cell;unfold YS in Sep;destruct Sep;lia. }
exists hp;split;[lia|split;[|intros x Cell;exact(Keep log YH x(or_intror(conj eq_refl eq_refl))Cell)]].
destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
refine(Ybaz s t tx hp hp log buf outer prior Dir End _ A(conj(N.le_refl _)Fit)_ D B _).
+ unfold Yo;rewrite(QkQ.delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact H.
+ intros k[<-|[<-|[<-|[]]]];[apply(QkQ.delete_global_read s t(strlit "ts")rv ltac:(cbn;tauto)(proj1 M)Del)| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];
[exact(Yao _ _ Jt(Yh guestFn_htab_del,s)(proj1 M)eq_refl _ _ Del)|exact(Yao _ _ Ct(Yh guestFn_htab_del,s)(proj1 M)eq_refl _ _ Del)].
+ intros b n x Seg Cell;exact(Keep b n x(or_introl Seg)Cell).
Qed.
End QGZ.

Module Qa0Y.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qaq Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 Qaf QaY ProtectedGlobal Qik.
Import QIv.
Theorem YiQU {F}(s t:state 64 F)tx hp log buf outer prior n:
mapped s ->Ym1 s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yv outer) ->88<=w2n log ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n<=YbC ->
YwZ s log(w2n n)outer prior ->Ykv s log(w2n n)hp outer ->
let i:=(n-n2w 1)%w in Yj s(YgA log i)0=Word(Yv outer) ->evaluate(journal_body,s)=(None,t) ->
FLOOKUP(globals t)journal_key=Some(ValWord i) /\(forall x,YA log YH x ->memory t x=memory s x) /\exists top row,w2n hp<=w2n top /\Yv row=Yv outer /\
Ym1 t tx top log buf row prior /\YwZ t log(w2n i)row prior /\Ykv t log(w2n i)top row.
Proof.
intros M Dir Tx Order Low Count(Pos & Cap)Ptrs Keys i Target Run;split;[exact(Ye0Q s t n M Count Run)|].
assert(Below:w2n i<w2n n)by(unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1<w2n n);lia).
destruct(Keys i Below Target)as(key & K0 & Reg).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & _ & (R & Log & _) & _).
pose proof(Yil s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
destruct(YgUJ s t log n outer prior key(proj1 M)J Count Pos Ptrs Target K0 Run)
as(en & fin & rv & T & K & Before & After & Branch).
pose proof(Ydq5 s en tx hp log buf outer prior i Dir ltac:(lia)Before)as Den.
assert(Result:exists top row,w2n hp<=w2n top /\Ya6R outer row hp /\YbhK en fin hp outer /\Ym1 fin tx top log buf row prior).
{ destruct Branch as[(At & Del)|(At & SetRun & ptr & V0 & V & Own)].
- destruct(YkTf en fin tx hp log buf outer prior rv Den Tx Order(YN _ _(proj1 M)_ _ At)T Del)as(Keep & Done).
exists hp,outer;exact(conj(N.le_refl _)(conj(or_introl eq_refl)(conj Keep Done))).
- exact(YkTh en fin tx hp log buf outer prior key ptr rv Den Tx Order(path_mapped _ _ _ _ M At)T K V Own Reg SetRun). }
destruct Result as(top & row & Grow & Form & Keep & Done).
pose proof(Ybay fin t _ _ _ _ _ _ After Done)as Dt.
pose proof Dt as(_ & _ & _ & _ & _ & _ & _ & _ & (New & _) & _).
assert(Word:YbhK s t hp outer).
{ intros b k x B Len End Apart Cell;change(memory(Yl t)x=memory s x);rewrite After;change(memory fin x=memory s x);rewrite(Keep b k x B Len End Apart Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before). }
destruct(YkTg s t log(w2n n)(w2n i)hp top outer row prior Low Log Cap ltac:(lia)R New Grow Form Word Keys Ptrs)as(KeysT & PtrT).
split;[intros x Cell;exact(Word log YH x Low ltac:(change(24<=16777216);lia)ltac:(lia)(YafM s hp outer log YH R Log)Cell)|].
exists top,row;refine(conj Grow(conj _(conj Dt(conj PtrT KeysT))));destruct Form as[->|(ns & ord & ->)];reflexivity.
Qed.
End Qa0Y.

Module QIT.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qaq Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import Qa0Y.
Definition Yjmr {F}(s t:state 64 F)log:=forall x,YA log YH x ->memory t x=memory s x.
End QIT.

Module QCH.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import QyX QG4 QrK.
Import QaHU Qar Qr3 Qbx Qa9.

Import QHP Qj8.
Local Opaque guestAst.
Definition YrX {F}(s:state 64 F)log count(allowed:word 64 -> word 64 -> Prop):=
forall i,w2n i<count ->exists tab key old,
Yj s(YgA log i)0=Word tab /\Yj s(YgA log i)8=Word key /\
Yj s(YgA log i)24=Word old /\allowed tab key.

Lemma Ygeq {F}(s:state 64 F)log A:YrX s log 0 A.
Proof. intros i I;lia. Qed.

Theorem Yjlt {F} root(start s t:state 64 F)deleting tail log n tab key flag old ret A:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->w2n log+YH<=dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "kc")key ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]) ->
YrX s log(w2n n)A ->A tab key ->
reached root start(YaHX deleting tail)s ->evaluate(YaHX deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\
globals z=globals s /\YrX z log(w2n n+1)A.
Proof.
intros J N Cap Room T K O Hist Good Site Run.
destruct(YeUf _ _ _ _ _ _ _ _ _ _ _ _ _ J N Cap Room T K O Site Run)
as(z & fin & Z & Ev & Exit & G & (Tab & Key & Flag & Old) & Frame).
exists z,fin;refine(conj Z(conj Ev(conj Exit(conj G _)))).
intros i Below;destruct(classic(i=n))as[->|Ne].
- exists tab,key,old;auto.
- assert(Lt:w2n i<w2n n)by(assert(w2n i<>w2n n)by(intro E;apply Ne;rewrite <-(n2w_w2n i),<-(n2w_w2n n);now rewrite E);lia).
destruct(Hist i Lt)as(a & k & v & H1 & H2 & H3 & H4).
exists a,k,v;rewrite !(Frame i _ Lt)by lia;auto.
Qed.
End QCH.

Module QF7.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Lemma YeCX {F}(s t:state 64 F)log count n A:
YrX s log n A ->count<=n ->n<=YbC ->w2n log+YH<=dimword 64 ->
Yjmr s t log ->YrX t log count A.
Proof.
intros Hist Cut Cap Fit Keep i I;destruct(Hist i ltac:(lia))as(tab & key & old & T & K & V & Ok).
assert(Word:forall off,off+8<=32 ->Yj t(YgA log i)off=Yj s(YgA log i)off).
{ intros off Size;destruct(Yxp log i ltac:(lia)Fit)as(Pos & End).
unfold Yj;apply Keep;unfold YA;rewrite Yq by lia;lia. }
exists tab,key,old;rewrite !(Word _)by lia;auto.
Qed.
End QF7.

Module QaZZ.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaAh QQ QaqN QXu Qcd Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import QaIl QGG Qaq Qx2 Qu7 QaI Qk2 Ql2 QV0 QeH Qba QF6 QeE.
Import QaO7 QFW Qjo QwO Qmx QlE Qah QkQ Qj8.
Import QaG QaD QaDo.

Import QGZ.
Definition Yd1s {F}(en fin:state 64 F)rv:=
(exists k v,Ya en(strlit "key")k /\Ya en(strlit "value")v /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin)) \/
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin).
Lemma YgXY {F}(s t:state 64 F)hp row base len rv:
Ybb s hp row ->Yo s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yv row) ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->Yat(fun b n=>b=base /\n=len)row ->Yd1s s t rv ->
forall x,YA base len x ->memory t x=memory s x.
Proof.
intros R H Fit M T Lo Size End Apart[(k & v & K & V & SetRun)|Del]x Cell.
- apply(YF4 s t hp row k v rv x R H Fit M T K V SetRun).
exists base,len;exact(conj Lo(conj Size(conj End(conj(proj1(YeZ _ row)Apart base len(conj eq_refl eq_refl))Cell)))).
- apply(Yu7 s t row hp rv R(proj1 M)T Del);intros(b & n & Seg & Start & Finish).
pose proof(Apart base len b n(conj eq_refl eq_refl)Seg)as Sep.
unfold YA in Cell;unfold YS in Sep;destruct Sep;lia.
Qed.
Theorem YdTp {F}(s t:state 64 F)tx hp log buf outer rows rv:
Ym1 s tx hp log buf outer rows ->88<=w2n tx ->w2n tx+72<=w2n hp ->mapped s ->
(YbeD s tx hp log outer rows \/
exists r,YaM s hp r /\Ya s(strlit "t")(Yv r) /\w2n tx+72<=w2n(Yv r)) ->
Yd1s s t rv ->forall x,YA tx 72 x ->memory t x=memory s x.
Proof.
intros(_ & _ & _ & _ & H & Fit & _)Low End M[(r & T & R & Apart)|(r & R & T & Order)]Run.
- refine(YgXY s t hp r tx 72 rv R H Fit M T Low ltac:(lia)End _ Run).
intros b n c k E S;exact(Apart b n c k(or_introl(or_introl E))S).
- exact(YgXY s t hp r tx 72 rv(proj1 R)H Fit M T Low ltac:(lia)End(YafM s hp r tx 72 R Order)Run).
Qed.
End QaZZ.

Module Qa2Y.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qaq Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 Qaf QaY ProtectedGlobal Qik.
Import QIv.

Import Qa0Y QaZZ.
Lemma YjXg {F}(s t:state 64 F)tx hp log buf outer prior n:
mapped s ->Ym1 s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(Yv outer) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n<=YbC ->
YwZ s log(w2n n)outer prior ->Ykv s log(w2n n)hp outer ->
let i:=(n-n2w 1)%w in Yj s(YgA log i)0=Word(Yv outer) ->evaluate(journal_body,s)=(None,t) ->
forall x,YA tx 72 x ->memory t x=memory s x.
Proof.
intros M Dir Tx Order Count(Pos & Cap)Ptrs Keys i Target Run.
assert(Below:w2n i<w2n n)by(unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1<w2n n);lia).
destruct(Keys i Below Target)as(key & K0 & Reg).
pose proof Dir as(_ & _ & _ & _ & H & Fit & J & _ & (R & Log & _) & _).
pose proof(Yil s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
destruct(YgUJ s t log n outer prior key(proj1 M)J Count Pos Ptrs Target K0 Run)
as(en & fin & rv & T & K & Before & After & Branch).
pose proof(Ydq5 s en tx hp log buf outer prior i Dir ltac:(lia)Before)as Den.
pose proof Den as(_ & _ & _ & _ & _ & _ & _ & _ & (Re & _) & _).
assert(Fin:forall x,YA tx 72 x ->memory fin x=memory en x).
{ destruct Branch as[(At & Del)|(At & SetRun & ptr & V0 & V & Own)].
- apply(YdTp en fin tx hp log buf outer prior rv Den Tx ltac:(lia)(path_mapped _ _ _ _ M At)
(or_intror(ex_intro _ outer(conj Re(conj T Order))))(or_intror Del)).
- apply(YdTp en fin tx hp log buf outer prior rv Den Tx ltac:(lia)(path_mapped _ _ _ _ M At)
(or_intror(ex_intro _ outer(conj Re(conj T Order))))(or_introl(ex_intro _ key(ex_intro _ ptr(conj K(conj V SetRun)))))). }
intros x Cell;change(memory(Yl t)x=memory s x);rewrite After;change(memory fin x=memory s x);rewrite(Fin x Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before).
Qed.
End Qa2Y.

Module QFG.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qaq Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import Qa0Y.

Import Qa2Y QIT.
Definition Yag6 {F}(s t:state 64 F)tx log:=forall x,
YA tx 72 x \/YA log YH x ->memory t x=memory s x.
End QFG.

Module Qaqq.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH Qah Qba.
Import QGG QC5 Qx8 Qav.
Import QaR QaYG QbX Qbm Qbb.

Import QGZ QaO Qage QaA QaD QaI QaT.
Definition YbO3 {F}(s:state 64 F)bs tx msg tab:=exists base rows spec,
((base=bs /\rows=List.app block_rows[YaC]) \/(base=tx /\rows=tx_rows) \/(base=msg /\rows=message_access_rows)) /\
List.In spec rows /\Yaj s base(record_offset spec)tab.

Lemma YboN {F}(s:state 64 F)base rows items spec tab:
List.Forall2(YaP s base)rows items ->List.In spec rows ->Yaj s base(record_offset spec)tab ->
exists r,List.In r items /\Yv r=tab.
Proof.
intros R I(_ & Read);destruct(Ybg s base rows items spec R I)as(pre & r & post & -> & (_ & Eq) & _).
exists r;split;[apply List.in_or_app;right;left;reflexivity|congruence].
Qed.

Theorem YkXt {F}(s:state 64 F)bs tx hp log key outer prior msg fence first owns tab:
YZ s bs tx msg fence first owns ->owns tx 72 ->owns log YH ->
(forall r,List.In r prior ->forall b n,YV r b n ->owns b n) ->
Ym1 s tx hp log key outer prior ->Ya s(strlit "t")tab ->tab<>Yv outer ->
YbO3 s bs tx msg tab ->YbeD s tx hp log outer prior.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds)Tx Log Covered
(_ & Slot & _ & _ & H & _ & _ & _ & (R & _) & _)T Other(base & specs & spec & Which & InSpec & Entry).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
set(items:=List.app(List.app old fresh)warm)in *.
assert(Member:exists r,List.In r items /\Yv r=tab).
{ destruct Which as[(-> & ->)|[(-> & ->)|(-> & ->)]].
- destruct(YboN s bs _ _ spec tab Bl InSpec Entry)as(r & I & E);exists r;split;[unfold items;apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YboN s tx _ _ spec tab Tr InSpec Entry)as(r & I & E);exists r;split;[unfold items;apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YboN s msg _ _ spec tab W InSpec Entry)as(r & I & E);exists r;split;[unfold items;apply List.in_or_app;auto|exact E]. }
destruct Member as(r & I & Id).
pose(os:=Build_record_table 32 20 24 8).
assert(Io:List.In os tx_rows)by(unfold tx_rows,os;cbn;tauto).
destruct(YboN s tx _ _ os(Yv outer)Tr Io Slot)as(o & O & Address).
assert(Oi:List.In o items)by(unfold items;apply List.in_or_app;left;apply List.in_or_app;auto).
assert(Eq:o=outer)by(exact(Y4e s hp hp o outer(proj1(proj1 Group o Oi))(proj1 R)Address));subst o.
destruct(proj1 Group r I)as(Ready & Apart).
exists r;refine(conj _(conj Ready _));[rewrite Id;exact T|].
intros b n c k[[(-> & ->)|[Seg|(q & Q & Seg)]]|(-> & ->)]S.
- exact(Apart _ _ _ _ Tx S).
- exact(proj2 Group r outer I Oi ltac:(congruence)_ _ _ _ Seg S).
- exact(Apart _ _ _ _(Covered q Q b n Seg)S).
- exact(Apart _ _ _ _ Log S).
Qed.
End Qaqq.

Module Qbdd.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import QyX QG4 QrK.
Import QaHU Qar Qr3 Qbx Qa9.

Import Qch QaU Qax Qao QcR.
Definition journal_name f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "jdel").
Definition journal_call(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>journal_name f|_=>false end.
Definition Ya5B off:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w off)]).
Definition Ygeb(f:funname)(x:exp 64):bool:=
match x with
|panLang.Load One(Op asm.Add[Var Global g;Const off])=>bool_decide(g=strlit "ts")&&
((w2n off=?64)|| (bool_decide(f=strlit "jset")&&((w2n off=?16)||(w2n off=?48))))
|Var Local g=>bool_decide(g=strlit "outer")||(bool_decide(f=strlit "jset")&&bool_decide(g=strlit "inner"))
|_=>false end.
Definition Yjk9(p:prog 64):bool:=match p with
|panLang.Call _ f(x::_)=>Ygeb f x|_=>false end.
Definition Ycqf(p:prog 64):bool:=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")|_=>false end.
Example journal_origin_checks:
forallb(YqF Ycqf journal_name)(functions guestAst)=true /\
forallb(YaE(YhI Ycqf(fun _=>false))(fun _=>true))(functions guestAst)=true /\
forallb Yjk9(YeS journal_call QG.entry_call)=true /\
List.length(YeS journal_call QG.entry_call)=7%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YksU {F}(start en:state 64 F)body:
code start=Yi ->(body=Yh guestFn_jset \/body=Yh guestFn_jdel) ->
reached QG.entry_call start body en ->
exists kind f x xs caller ls rt,reached QG.entry_call start(panLang.Call kind f(x::xs))caller /\
journal_name f=true /\Ygeb f x=true /\QJ.entry_call caller f(x::xs)body ls rt /\en=set_locals ls(dec_clock caller).
Proof.
intros C Kind At;destruct journal_origin_checks as(Names & Parents & Sites & _).
assert(M:Ycqf body=true)by(destruct Kind as[->| ->];reflexivity).
destruct(Ygb Ycqf(fun _=>false)journal_name Names Parents QG.entry_call start en body C eq_refl eq_refl At M)
as(p & u & Seen & _ & [Bad|(f & args & ls & rt & N & Call & Enter & ->)]);[discriminate Bad|].
assert(Mark:journal_call p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];exact N).
pose proof(Yc9 journal_call _ _ _ _ C Seen Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)Sites p Member)as Allowed.
destruct p;try discriminate Allowed;destruct Call as[-> ->];destruct args as[|x xs];[discriminate Allowed|].
eexists;exists f,x,xs,u,ls,rt;exact(conj Seen(conj N(conj Allowed(conj Enter eq_refl)))).
Qed.
End Qbdd.

Module Qbnb.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH Qah Qba.
Import QGG QC5 Qx8 Qav.
Import QaR QaYG QbX Qbm Qbb.

Import QGZ QaO Qage QaA QaD QaI QaT.

Import Qbdd Qaqq Qao.
Lemma YeGq {F}(s:state 64 F)tx off tab:
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->eval s(Ya5B off)=Some(ValWord tab) ->
Yaj s tx off tab.
Proof.
intros G Read;cbn[Ya5B eval extra.OPT_MMAP]in Read;rewrite G in Read.
change(mem_load One(tx+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab))in Read.
rewrite(proj1 WORD_ADD_0)in Read;cbn[mem_load mem_load_f]in Read;destruct(classical_dec _)as[D|No];[|discriminate Read].
split;[exact D|injection Read as Eq;exact Eq].
Qed.
End Qbnb.

Module QbjC.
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
Import QT QU Qbd QaD Qge QG4 QaMf QaM QQ QJ Qac QN QaX Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Y97:=Dec(strlit "klen")One Ya5A(Ycjh YckX).
Lemma YfND {F} root(start s t:state 64 F)hp log n tab x y ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbC ->w2n log+YH<=dimword 64 ->
Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start Y97 s ->evaluate(Y97,s)=(Some(panSem.Return ret),t) ->
exists z fin next,reached root start YJ5 z /\evaluate(YJ5,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
YPn s z hp next log /\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit J N Room Bound T O At Run.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(YbpC YckX root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(YfNJ root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
exists z,fin,(Yaa hp bytes);split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbjC.

Module QbhR.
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
Import QU Qbd QaD QaMf QaK7 QrK QyX QaM QQ QJ Qac QN QaX Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaHU QapY Qge QbjC QG4 Qr3 Qar QY QZ.
Definition YaBt deleting tail:=Dec(strlit "klen")One Ya5A(Ycjh(YaHX deleting tail)).


Theorem Yf4H {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret outer prior:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
YwZ s log(w2n n)outer prior ->
(tab=Yv outer ->YaxT deleting flag<>Word(n2w 0) ->exists ptr,old=Word ptr /\YfM prior ptr) ->
reached root start(YaBt deleting tail)s ->evaluate(YaBt deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\YwZ z log(w2n n+1)outer prior.
Proof.
intros M H Fit LogEnd J N Room T O Past New At Run.
unfold YaBt in At,Run.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(YbpC _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yj mid(YgA log i)off=Yj s(YgA log i)off).
{ intros i off In Size;destruct(Yxp log i ltac:(lia)Bound)as(Pos & End).
unfold Yj;apply W;left;rewrite Yq by lia;lia. }
assert(History:YwZ mid log(w2n n)outer prior).
{ intros i In Table Flag;rewrite(Word i 0 In ltac:(lia))in Table;rewrite(Word i 16 In ltac:(lia))in Flag;
rewrite(Word i 24 In ltac:(lia));exact(Past i In Table Flag). }
destruct(YhCS root start mid done_ deleting tail log n(panSem.Word tab)(panSem.Word hp)flag old ret outer prior Jm Nm Room Bound Tm K Om History
ltac:(intros Id Pos;injection Id as Id;exact(New Id Pos))Record Body)as(z & fin & Next & Pub & Fz & Final).
exists z,fin;exact(conj Next(conj Pub(conj(eq_trans Frame Fz)Final))).
Qed.
End QbhR.

Module Qcr0.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay2 QbhR QapY QaHU QyX QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Theorem YjlF {F} root(start s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->
YaM s hp outer ->YgQ s(Yv outer)(n2w(Yas outer)*n2w 8)%w(YfM prior) ->
YwZ s log(w2n n)outer prior ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start YEL z /\evaluate(YEL,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n n<YbC /\YwZ z log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past At Run;rewrite journal_set_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
destruct(YaB journal_guard Y5K b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaBs b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<YbC)in Room.
assert(V:reached root start Y5K b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(read:=st)in Get end.
assert(New:tab=Yv outer ->YaxT false(Word x)<>Word(n2w 0) ->exists ptr,Word y=Word ptr /\YfM prior ptr).
{ intros Eq;apply(YeCQ read mid hp outer prior tab addr x y false(proj1 M)eq_refl eq_refl
(YhL s read hp outer eq_refl Row)ltac:(exact(YUS s read hp outer _ _ Row eq_refl ltac:(intros;reflexivity)Owned))Get ltac:(discriminate)ltac:(congruence)). }
assert(PastB:YwZ b log(w2n n)outer prior).
{ unfold YwZ,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(Yf4H root start b last false YEL hp log n tab(Word x)(Word y)ret outer prior Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old PastB New V Tail)
as(z & fin & Next' & Pub & Fz & Safe);exists z,fin;exact(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room Safe)))).
Qed.
End Qcr0.

Module QbhS.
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
Import Qbe QaB QT Q8d QU QaD Qge QbjC QG4 QaMf QQ QbD QJ Qac Qag Qpi Qe4 QN QaX Qad Qkp Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YaAG:prog 64:=If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap")))
(Call(Some(None,None))(strlit "trap_with")[Const(n2w 5)])Skip.
Lemma YaUF {F}(s t:state 64 F)cap:code s=Yi ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(YaAG,s)=(None,t) ->
t=s /\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;unfold YaAG in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(Yd2J s t _ None C E).
Qed.
Definition Ybu1:exp 64:=Cmp asm.Equal(RField 0(Var Local(strlit "old")))(Const(n2w 0)).
Definition YbIL:=Seq YaAG Y97.
Definition Y98:=If Ybu1(panLang.Return(Const(n2w 0)))Skip.
Lemma YbFY {F} root(start s t:state 64 F)ret:
reached root start(Seq Y98 YbIL)s ->
evaluate(Seq Y98 YbIL,s)=(Some(panSem.Return ret),t) ->
Yl t=Yl s \/(reached root start YbIL s /\evaluate(YbIL,s)=(Some(panSem.Return ret),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y98,s))as[[r|]u]eqn:G in Run.
- injection Run as -> ->;left;rewrite evaluate_eqn in G;cbn[Y98 evaluate_body]in G;destruct(eval s Ybu1)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;[rewrite(return_state _ _ _ _ G);reflexivity|rewrite evaluate_eqn in G;discriminate G].
- assert(U:u=s).
{ rewrite evaluate_eqn in G;cbn[Y98 evaluate_body]in G;destruct(eval s Ybu1)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G;try congruence;destruct(_<=?_)in G;congruence. }
subst u;right;split;[eapply reached_child;[exact At|apply seq_right_run;exact G]|exact Run].
Qed.



Definition Yipw:=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "key")](Seq Y98 YbIL).
Example journal_delete_shape:Yh guestFn_jdel=Yipw.
Proof. reflexivity. Qed.
Theorem YeCy {F} root(start s t:state 64 F)hp log ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yx t=Yx s \/exists z fin next,
reached root start YJ5 z /\evaluate(YJ5,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
YPn s z hp next log /\
(forall k,List.In k[strlit "t";strlit "key"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M H Fit Bound J Cap At Run;rewrite journal_delete_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by exact(YP _ _ _ _ Get M).
assert(G:globals b=globals s)by exact Gl.
destruct(YbFY root start b last ret Next Body)as[Early|(Visit & Work)].
- left;change(Yx(Yl t)=Yx s);rewrite End,Early.
unfold Yx;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl.
- right;destruct(YaB YaAG Y97 b last ret eq_refl Work)as(u & Guard & Tail).
destruct(YaUF b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
assert(Path:reached root start Y97 b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tab:exists tab,Ya b(strlit "t")tab).
{ destruct(returned_decl _ _ _ _ _ _ _ Tail)as(xv & z & Read & _);unfold Ya5A in Read;cbn[increment eval extra.OPT_MMAP]in Read.
destruct(FLOOKUP(locals b)(strlit "t"))as[[[w]| |]|]eqn:Tb in Read;try discriminate Read;exists w;exact Tb. }
destruct Tab as(tab & Tb);assert(O:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfND root start b last hp log n tab(Word x)(Word y)ret Mb ltac:(unfold Yo;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb O Path Tail)
as(z & fin & hp' & Seen & Pub & Last & _ & Align & Range & Names & Domain & Byte & Protect & Locals).
destruct(evaluate_invariants _ _ _ _ Get)as(D & _ & B & _).
exists z,fin,hp';split;[exact Seen|split;[exact Pub|split;[exact(eq_trans End Last)|]]].
split;[exact Align|split;[exact Range|split;[now rewrite Names,G|]]].
split;[rewrite Domain;exact D|split;[rewrite Byte;exact B|split]].
+ intros a Away Outside;rewrite(Protect a Away Outside);exact(f_equal(fun m=>m a)Mem).
+ intros k In;rewrite(Locals k ltac:(cbn[List.In]in *;tauto)).
destruct In as[<-|[<-|[]]];unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbhS.

Module Qchy.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QG4 QbhS QbjC Qay2 QbhR QapY QaHU QyX Qag QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Theorem Yjj9 {F} root(start s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->
YaM s hp outer ->YgQ s(Yv outer)(n2w(Yas outer)*n2w 8)%w(YfM prior) ->
YwZ s log(w2n n)outer prior ->reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(Yx t=Yx s) \/exists z fin,reached root start YJ5 z /\evaluate(YJ5,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n n<YbC /\YwZ z log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past At Run;rewrite journal_delete_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:Yl last=Yl b ->Yx t=Yx s).
{ intro Fm;change(Yx(Yl t)=Yx s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn Y98)in Body;
cbn[Y98 Ybu1 evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _ <-;reflexivity. }
destruct(YbFY root start b last ret Next Body)as[Same|(Visit & Work)];[left;exact(Early Same)|right].
destruct(YaB YaAG Y97 b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaUF b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<YbC)in Room.
assert(V:reached root start Y97 b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(read:=st)in Get end.
assert(New:tab=Yv outer ->YaxT true(Word x)<>Word(n2w 0) ->exists ptr,Word y=Word ptr /\YfM prior ptr).
{ intros Eq;apply(YeCQ read mid hp outer prior tab addr x y true(proj1 M)eq_refl eq_refl
(YhL s read hp outer eq_refl Row)ltac:(exact(YUS s read hp outer _ _ Row eq_refl ltac:(intros;reflexivity)Owned))Get ltac:(intros;exact Positive)ltac:(congruence)). }
assert(PastB:YwZ b log(w2n n)outer prior).
{ unfold YwZ,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(Yf4H root start b last true YJ5 hp log n tab(Word x)(Word y)ret outer prior Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old PastB New V Tail)
as(z & fin & Next' & Pub & Fz & Safe);exists z,fin;exact(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room Safe)))).
Qed.
End Qchy.

Module QbJu.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaDo QapY Qak QrK QG4 Qei Qfo Qaf QJ Qac Qaa Qab QG QQ Qcd Qar Qad QaL QaG QZ QN QT QU Qae QY QaD.
Open Scope N_scope.
Definition YcU7(p:prog 64):=match p with Assign Global _ _=>true|_=>false end.
Definition Yb1W f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_del").
Definition YbIK:=checked_frame_control YcU7 Yb1W.
Example journal_control_checked:YbIK YEL=true /\YbIK YJ5=true /\YbIK(Yh guestFn_state_restore)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdB2 {F}(en:state 64 F)(log:word 64):=exists hp row key value,
YaM en hp row /\Yo en hp /\w2n hp<=w2n Yy /\Ya en(strlit "t")(Yv row) /\
Ya en(strlit "key")key /\Ya en(strlit "value")value /\w2n log+YH<=w2n(Yv row) /\w2n log+YH<=w2n hp.
Definition YdBV {F}(en:state 64 F)(log:word 64):=exists hp row,
YaM en hp row /\Ya en(strlit "t")(Yv row) /\w2n log+YH<=w2n(Yv row).
Local Opaque evaluate Yi guestAst.
Theorem Ygd5 {F} root(start s t:state 64 F)p log count outer prior ret:
mapped start ->88<=w2n log ->count<=YbC ->YbIK p=true ->
(forall en,reached root start(Yh guestFn_htab_set)en ->YdB2 en log) ->
(forall en,reached root start(Yh guestFn_htab_del)en ->YdBV en log) ->
reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
YwZ s log count outer prior ->YwZ t log count outer prior.
Proof.
intros M Low Cap Check Sets Deletes At Run Past.
set(P:=fun u:state 64 F=>YwZ u log count outer prior).
assert(Calls:YwI root start P Yb1W).
{ intros f vs body ls sh Allowed Lookup en fin rv Site Ev Hist.
unfold Yb1W in Allowed;apply orb_true_iff in Allowed as[A|A];apply bool_decide_spec in A;subst f.
- assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Sets en Site)as(h & r & k & v & Row & H & Fit & T & K & V & Before & Top).
exact(Yk9f en fin h r log count outer prior k v rv Row H Fit(path_mapped _ _ _ _ M Site)T K V Low Before Top Cap Hist Ev).
- assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Deletes en Site)as(h & r & Row & T & Before).
exact(Yip5 en fin h r log count outer prior rv Row(YN _ _(proj1 M)_ _ Site)T Before Cap Hist Ev). }
assert(Global:forall q,YcU7 q=true ->YEH root start P q).
{ intros q CheckG;destruct q;try discriminate CheckG;destruct v;try discriminate CheckG.
intros en fin res Site Ev Good Hist;rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval en e)as[x|]in Ev;[destruct(is_valid_value _ _ _ _)in Ev|];injection Ev as _ <-;exact Hist. }
exact(YKw root start P(proj1 M)YcU7 Yb1W Calls Global p Check s t _ At Run Logic.I Past).
Qed.
End QbJu.

Module Qbzb.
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
Import QU Qbd QaD QaMf QaK7 QrK QyX QaM QQ QJ Qac QN QaX Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaHU QapY Qge QbjC QG4 Qr3 Qar QY QZ.
Import QbhR QFW QEF Qcd Qdk Qc9 QaI Qat.
Lemma YbIN {F}(s:state 64 F)hp row bytes:
YaM s hp row ->Ya s(strlit "t")(Yv row) ->eval s Ya5A=Some(ValWord bytes) ->
w2n bytes=Yas row.
Proof.
intros((_ & Wide & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)T Read.
destruct Lay as(_ & _ & _ & _ & _ & (_ & Size) & _).
unfold Ya5A in Read;cbn[increment eval extra.OPT_MMAP]in Read;rewrite T in Read.
change(mem_load One(Yv row+(n2w 0+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord bytes))in Read.
rewrite(proj1 WORD_ADD_0)in Read;cbn[mem_load mem_load_f]in Read;destruct(classical_dec _)in Read;[|discriminate Read].
unfold Yj in Size;rewrite Size in Read;injection Read as <-;destruct Wide as[[->|[->|[->| ->]]]| ->];reflexivity.
Qed.
Theorem YcR9 {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret outer:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
aligned 3 hp ->YaM s hp outer ->Ykv s log(w2n n)hp outer ->
reached root start(YaBt deleting tail)s ->evaluate(YaBt deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s Ya5A=Some(ValWord bytes) /\reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n hp+w2n bytes<=w2n(Yaa hp bytes)<=w2n Yy /\Yo z(Yaa hp bytes) /\Ykv z log(w2n n+1)(Yaa hp bytes)outer.
Proof.
intros M H Fit LogEnd J N Room T O Align Row Past At Run.
unfold YaBt in At,Run.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(YbpC _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yj mid(YgA log i)off=Yj s(YgA log i)off).
{ intros i off In Size;destruct(Yxp log i ltac:(lia)Bound)as(Pos & End).
unfold Yj;apply W;left;rewrite Yq by lia;lia. }
destruct(YeUf root start mid done_ deleting tail log n(panSem.Word tab)(panSem.Word hp)flag old ret
Jm Nm Room Bound Tm K Om Record Body)as(z & fin & Next & Pub & Fz & Names & (Target & Copy & _) & Keep).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold Yo;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
intros i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key & K0 & Reg);exists key;split.
+ rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+ exact(Y5L hp outer key(Yaa hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(YeK6 s hp outer(Yaa hp bytes)Row Align).
+ unfold Yaa;apply aligned_align.
+ rewrite Id in T;rewrite <-(YbIN s hp outer bytes Row T Read);exact Span.
Qed.
End Qbzb.

Module Qb9m.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay2 QbhR QapY QaHU QyX QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QEF Qbzb.
Theorem YjlE {F} root(start s t:state 64 F)hp log n tab ret outer:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
YaM s hp outer ->aligned 3 hp ->
Ykv s log(w2n n)hp outer ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start YEL z /\evaluate(YEL,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n n<YbC /\w2n hp<=w2n top<=w2n Yy /\aligned 3 top /\Yo z top /\Ykv z log(w2n n+1)top outer.
Proof.
intros M H Fit Bound J Cap Count T Row Al Past At Run;rewrite journal_set_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
destruct(YaB journal_guard Y5K b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaBs b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<YbC)in Room.
assert(V:reached root start Y5K b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:Ykv b log(w2n n)hp outer).
{ unfold Ykv,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:YaM b hp outer)by(exact(Yhs s b hp outer Mem Dom Byte Row)).
destruct(YcR9 root start b last false YEL hp log n tab(Word x)(Word y)ret outer Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe).
exists(Yaa hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Safe))))))).
- lia.
- unfold Yaa;apply aligned_align.
Qed.
End Qb9m.

Module QbSu.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QG4 QbhS QbjC Qay2 QbhR QapY QaHU QyX Qag QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QEF Qbzb.
Theorem Yjj7 {F} root(start s t:state 64 F)hp log n tab ret outer:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
YaM s hp outer ->aligned 3 hp ->
Ykv s log(w2n n)hp outer ->reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(Yx t=Yx s) \/exists top z fin,reached root start YJ5 z /\evaluate(YJ5,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n n<YbC /\w2n hp<=w2n top<=w2n Yy /\aligned 3 top /\Yo z top /\Ykv z log(w2n n+1)top outer.
Proof.
intros M H Fit Bound J Cap Count T Row Al Past At Run;rewrite journal_delete_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:Yl last=Yl b ->Yx t=Yx s).
{ intro Fm;change(Yx(Yl t)=Yx s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn Y98)in Body;
cbn[Y98 Ybu1 evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _ <-;reflexivity. }
destruct(YbFY root start b last ret Next Body)as[Same|(Visit & Work)];[left;exact(Early Same)|right].
destruct(YaB YaAG Y97 b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaUF b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<YbC)in Room.
assert(V:reached root start Y97 b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(PastB:Ykv b log(w2n n)hp outer).
{ unfold Ykv,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:YaM b hp outer)by(exact(Yhs s b hp outer Mem Dom Byte Row)).
destruct(YcR9 root start b last true YJ5 hp log n tab(Word x)(Word y)ret outer Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe).
exists(Yaa hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Safe))))))).
- lia.
- unfold Yaa;apply aligned_align.
Qed.
End QbSu.

Module QaHq.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay2 QbhR QapY QaHU QyX QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import Qcr0 Qchy QbJu Qab Qaa Qag QG4.
Definition YzD {F} root(s:state 64 F)log:=
(forall en,reached root s(Yh guestFn_htab_set)en ->YdB2 en log) /\
(forall en,reached root s(Yh guestFn_htab_del)en ->YdBV en log).
Theorem Ye1U {F}(s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->
YaM s hp outer ->YgQ s(Yv outer)(n2w(Yas outer)*n2w 8)%w(YfM prior) ->
YwZ s log(w2n n)outer prior ->88<=w2n log ->YzD(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
YwZ t log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past Low(Sets & Deletes)Run.
destruct(YjlF(Yh guestFn_jset)s s t hp log n tab addr ret outer prior M H Fit Bound J Cap Count T K Row Owned Past(reached_root _ _)Run)
as(z & fin & At & Pub & Frame & Room & Hist).
pose proof(Ygd5(Yh guestFn_jset)s z fin YEL log(w2n n+1)outer prior ret
M Low ltac:(lia) (proj1 journal_control_checked)Sets Deletes At Pub Hist)as Final.
change(YwZ(Yl t)log(w2n n+1)outer prior);rewrite Frame;exact Final.
Qed.
Theorem YgWS {F}(s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->
YaM s hp outer ->YgQ s(Yv outer)(n2w(Yas outer)*n2w 8)%w(YfM prior) ->
YwZ s log(w2n n)outer prior ->88<=w2n log ->YzD(Yh guestFn_jdel)s log ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(Yx t=Yx s) \/YwZ t log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past Low(Sets & Deletes)Run.
destruct(Yjj9(Yh guestFn_jdel)s s t hp log n tab addr ret outer prior M H Fit Bound J Cap Count T K Row Owned Past(reached_root _ _)Run)
as[Same|(z & fin & At & Pub & Frame & Room & Hist)];[left;exact Same|right].
pose proof(Ygd5(Yh guestFn_jdel)s z fin YJ5 log(w2n n+1)outer prior ret
M Low ltac:(lia) (proj1(proj2 journal_control_checked))Sets Deletes At Pub Hist)as Final.
change(YwZ(Yl t)log(w2n n+1)outer prior);rewrite Frame;exact Final.
Qed.
End QaHq.

Module Qcr1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaDo QapY Qak QrK QG4 Qei Qfo Qaf QJ Qac Qaa Qab QG QQ Qcd Qar Qad QaL QaG QZ QN QT QU Qae QY QaD.
Open Scope N_scope.
Import QbJu Qaq QaIl QwO Qjo.
Local Opaque evaluate Yi guestAst.
Theorem Ygd4 {F} root(start s t:state 64 F)p log x ret:
mapped start ->88<=w2n log ->YA log YH x ->YbIK p=true ->
(forall en,reached root start(Yh guestFn_htab_set)en ->YdB2 en log) ->
(forall en,reached root start(Yh guestFn_htab_del)en ->YdBV en log) ->
reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t x=memory s x.
Proof.
intros M Low Cell Check Sets Deletes At Run.
set(P:=fun u:state 64 F=>memory u x=memory s x).
assert(Calls:YwI root start P Yb1W).
{ intros f vs body ls sh Allowed Lookup en fin rv Site Ev Hist.
unfold Yb1W in Allowed;apply orb_true_iff in Allowed as[A|A];apply bool_decide_spec in A;subst f.
- assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Sets en Site)as(h & r & k & v & Row & H & Fit & T & K & V & Before & Top).
unfold P in *;rewrite <-Hist;apply(YF4 en fin h r k v rv x(proj1 Row)H Fit(path_mapped _ _ _ _ M Site)T K V Ev).
exists log,YH;refine(conj Low(conj _(conj Top(conj _ Cell)))).
+ change(24<=16777216);lia.
+ exact(proj1(YeZ _ r)(YafM en h r log YH Row Before)_ _(conj eq_refl eq_refl)).
- assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Deletes en Site)as(h & r & Row & T & Before).
unfold P in *;rewrite <-Hist;apply(Yu7 en fin r h rv(proj1 Row)(YN _ _(proj1 M)_ _ Site)T Ev).
intros(b & len & Seg & Start & End);pose proof(YafM en h r log YH Row Before log YH b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YA in Cell;unfold YS in Apart;destruct Apart;lia. }
assert(Global:forall q,YcU7 q=true ->YEH root start P q).
{ intros q CheckG;destruct q;try discriminate CheckG;destruct v;try discriminate CheckG.
intros en fin res Site Ev Good Hist;rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval en e)as[value|]in Ev;[destruct(is_valid_value _ _ _ _)in Ev|];injection Ev as _ <-;exact Hist. }
exact(YKw root start P(proj1 M)YcU7 Yb1W Calls Global p Check s t _ At Run Logic.I eq_refl).
Qed.
End Qcr1.

Module QdoI.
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
Import QU Qbd QaD QaMf QaK7 QrK QyX QaM QQ QJ Qac QN QaX Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaHU QapY Qge QbjC QG4 Qr3 Qar QY QZ.
Import QbhR QFW QEF Qcd Qdk Qc9 QaI Qat.
Import QCH.
Theorem Yf4I {F} root(start s t:state 64 F)deleting tail hp log n tab flag(old:word 64)ret(A:word 64 -> word 64 -> Prop):
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]) ->
A tab hp ->YrX s log(w2n n)A ->
reached root start(YaBt deleting tail)s ->evaluate(YaBt deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s Ya5A=Some(ValWord bytes) /\reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n hp+w2n bytes<=w2n(Yaa hp bytes)<=w2n Yy /\Yo z(Yaa hp bytes) /\YrX z log(w2n n+1)A.
Proof.
intros M H Fit LogEnd J N Room T O Good Past At Run.
unfold YaBt in At,Run.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(YbpC _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yj mid(YgA log i)off=Yj s(YgA log i)off).
{ intros i off In Size;destruct(Yxp log i ltac:(lia)Bound)as(Pos & End).
unfold Yj;apply W;left;rewrite Yq by lia;lia. }

assert(Hist:YrX mid log(w2n n)A).
{ intros i I;destruct(Past i I)as(a & k & v & Tab & Key & Saved & Allowed).
exists a,k,v;rewrite !(Word i _ I)by lia;auto. }
destruct(Yjlt root start mid done_ deleting tail log n tab hp flag old ret A Jm Nm Room Bound Tm K Om Hist Good Record Body)
as(z & fin & Next & Pub & Fz & Names & Targets).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ Targets)))))).
unfold Yo;rewrite Names,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QdoI.

Module Qchz.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay2 QbhR QapY QaHU QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import Qcr0 Qchy QbJu Qab Qaa Qag QG4.

Import Qb9m QbSu QaHq Qcr1 QEF QFW QyX QZ QaL.
Lemma YdN8 {F} root(start z fin t:state 64 F)p log count top outer ret:
mapped start ->88<=w2n log ->w2n log+YH<=dimword 64 ->count<=YbC ->
YzD root start log ->YbIK p=true ->reached root start p z ->
evaluate(p,z)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->Ykv z log count top outer ->
Ykv t log count top outer.
Proof.
intros M Low Fit Cap(Sets & Dels)Check Site Run Exit Past.
refine(YJ7 z t log count count top top outer outer ltac:(lia)eq_refl _(fun k R=>R)Past).
intros i off Below Off;unfold Yj;change(Yj(Yl t)(YgA log i)off=Yj z(YgA log i)off);rewrite Exit.
assert(Cell:Qaq.YA log YH(YgA log i+n2w off)%w).
{ destruct(Yxp log i ltac:(lia)Fit)as(Pos & End).
unfold Qaq.YA;rewrite Yq by lia;destruct Off;lia. }
exact(Ygd4 root start z fin p log _ ret M Low Cell Check Sets Dels Site Run).
Qed.
End Qchz.

Module QcER.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay2 QbhR QapY QaHU QyX QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QEF Qbzb.
Import QCH QdoI QbSu Qchz QaHq Qcr1 QbJu Qaq QG4 Qchy.
Theorem YeCZ {F} root(start s t:state 64 F)hp log n tab ret(A:word 64 -> word 64 -> Prop):
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
A tab hp ->YrX s log(w2n n)A ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start YEL z /\evaluate(YEL,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n n<YbC /\w2n hp<=w2n top<=w2n Yy /\aligned 3 top /\Yo z top /\YrX z log(w2n n+1)A.
Proof.
intros M H Fit Bound J Cap Count T Good Past At Run;rewrite journal_set_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
destruct(YaB journal_guard Y5K b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaBs b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<YbC)in Room.
assert(V:reached root start Y5K b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:YrX b log(w2n n)A).
{ unfold YrX,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(Yf4I root start b last false YEL hp log n tab(Word x)y ret A Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Good PastB V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe).
exists(Yaa hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Safe))))))).
- lia.
- unfold Yaa;apply aligned_align.
Qed.
Import QG4 QbhS QbjC Qay2 QbhR QapY QaHU QyX Qag QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QEF Qbzb.
Theorem Yjj6 {F} root(start s t:state 64 F)hp log n tab ret(A:word 64 -> word 64 -> Prop):
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
A tab hp ->YrX s log(w2n n)A ->reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(Yx t=Yx s) \/exists top z fin,reached root start YJ5 z /\evaluate(YJ5,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n n<YbC /\w2n hp<=w2n top<=w2n Yy /\aligned 3 top /\Yo z top /\YrX z log(w2n n+1)A.
Proof.
intros M H Fit Bound J Cap Count T Good Past At Run;rewrite journal_delete_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:Yl last=Yl b ->Yx t=Yx s).
{ intro Fm;change(Yx(Yl t)=Yx s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn Y98)in Body;
cbn[Y98 Ybu1 evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _ <-;reflexivity. }
destruct(YbFY root start b last ret Next Body)as[Same|(Visit & Work)];[left;exact(Early Same)|right].
destruct(YaB YaAG Y97 b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaUF b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<YbC)in Room.
assert(V:reached root start Y97 b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(PastB:YrX b log(w2n n)A).
{ unfold YrX,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(Yf4I root start b last true YJ5 hp log n tab(Word x)y ret A Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Good PastB V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe).
exists(Yaa hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Safe))))))).
- lia.
- unfold Yaa;apply aligned_align.
Qed.
End QcER.

Module Qa6L.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay2 QbhR QapY QaHU QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import Qcr0 Qchy QbJu Qab Qaa Qag QG4.

Import Qb9m QbSu QaHq Qcr1 QEF QFW QyX QZ QaL.
Import QCH QcER.
Lemma YgH5 {F} root(start z fin t:state 64 F)p log count(A:word 64 -> word 64 -> Prop)ret:
mapped start ->88<=w2n log ->w2n log+YH<=dimword 64 ->count<=YbC ->
YzD root start log ->YbIK p=true ->reached root start p z ->
evaluate(p,z)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->YrX z log count A ->
YrX t log count A.
Proof.
intros M Low Fit Cap(Sets & Dels)Check Site Run Exit Past.
intros i Below;destruct(Past i Below)as(a & k & v & Tab & Key & Saved & Allowed).
assert(Kept:forall off,off+8<=32 ->Yj t(YgA log i)off=Yj z(YgA log i)off).
{ intros off Off;unfold Yj;change(Yj(Yl t)(YgA log i)off=Yj z(YgA log i)off);rewrite Exit.
assert(Cell:Qaq.YA log YH(YgA log i+n2w off)%w).
{ destruct(Yxp log i ltac:(lia)Fit)as(Pos & End).
unfold Qaq.YA;rewrite Yq by lia;lia. }
exact(Ygd4 root start z fin p log _ ret M Low Cell Check Sets Dels Site Run). }
exists a,k,v;rewrite !(Kept _)by lia;auto.
Qed.
Theorem Yc6A {F}(s t:state 64 F)hp log n tab ret(A:word 64 -> word 64 -> Prop):
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->A tab hp ->
YrX s log(w2n n)A ->88<=w2n log ->YzD(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z,reached(Yh guestFn_jset)s YEL z /\Yo z top /\w2n hp<=w2n top<=w2n Yy /\aligned 3 top /\YrX t log(w2n n+1)A.
Proof.
intros M H Fit Bound J Cap Count T Good Past Low Updates Run.
destruct(YeCZ _ s s t hp log n tab ret A M H Fit Bound J Cap Count T Good Past(reached_root _ _)Run)
as(top & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys).
exists top,z;refine(conj Site(conj Hp(conj Range(conj Az _)))).
exact(YgH5 _ s z fin t YEL log(w2n n+1)A ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Site Ev Exit Keys).
Qed.
Theorem YgWR {F}(s t:state 64 F)hp log n tab ret(A:word 64 -> word 64 -> Prop):
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->A tab hp ->
YrX s log(w2n n)A ->88<=w2n log ->YzD(Yh guestFn_jdel)s log ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yx t=Yx s \/exists top z,reached(Yh guestFn_jdel)s YJ5 z /\Yo z top /\w2n hp<=w2n top<=w2n Yy /\aligned 3 top /\YrX t log(w2n n+1)A.
Proof.
intros M H Fit Bound J Cap Count T Good Past Low Updates Run.
destruct(Yjj6 _ s s t hp log n tab ret A M H Fit Bound J Cap Count T Good Past(reached_root _ _)Run)
as[Same|(top & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys)];[left;exact Same|right].
exists top,z;refine(conj Site(conj Hp(conj Range(conj Az _)))).
exact(YgH5 _ s z fin t YJ5 log(w2n n+1)A ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1(proj2 journal_control_checked))Site Ev Exit Keys).
Qed.
End Qa6L.

Module QBQ.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH Qah Qba.
Import QGG QC5 Qx8 Qav.
Import QaR QaYG QbX Qbm Qbb.

Import QGZ QaO Qage QaA QaD QaI QaT.

Import Qbdd Qaqq Qao.

Import Qbnb Qa6L QCH QaHq QG4 QaU.
Definition Yvx {F}(en:state 64 F)tx(outer:word 64)prior(tab key:word 64):Prop:=
(exists off,List.In off[16;48;64] /\Yaj en tx off tab) \/tab=outer \/YfM prior tab.
End QBQ.

Module QaF6.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7 Qaqq QaR.

Import QBQ QaT QaO QaI.

Import QFG Qbl.
Lemma YgUQ {F}(s t:state 64 F)tx log off tab:
w2n tx+72<=dimword 64 ->off+8<=72 ->memaddrs t=memaddrs s ->Yag6 s t tx log ->
Yaj s tx off tab ->Yaj t tx off tab.
Proof.
intros Room Size D Save(Access & Val);split;[rewrite D;exact Access|].
assert(Cell:YA tx 72(tx+n2w off)%w)by(unfold YA;rewrite Yq by lia;lia).
unfold Yj in *;rewrite(Save _(or_introl Cell));exact Val.
Qed.
End QaF6.

Module QaXO.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7 Qaqq QaR.

Import QBQ QaT QaO QaI.

Import QFG Qbl.

Import QaF6.
Definition YaZj(top:word 64)(old:table_instance)(next:word 64)(row:table_instance):=
Yv row=Yv old /\Yas row=Yas old /\w2n top<=w2n next /\
forall b len,YV row b len ->YV old b len \/w2n top<=w2n b.




Lemma Yc6g top old next row key:YaZj top old next row ->
YV5 top old key ->YV5 next row key.
Proof.
intros(Id & Size & Grow & Regions)(stop & A & B & Fits & Low & Apart).
exists stop;split;[exact A|split;[exact B|split;[rewrite Size;exact Fits|split;[lia|]]]].
intros b len Seg;destruct(Regions b len Seg)as[S|Fresh];[exact(Apart b len S)|left;lia].
Qed.














Lemma YdRn {F}(s:state 64 F)hp row next nodes order:
YaM s next(Qoi.relocated_row row hp nodes order) ->w2n hp<=w2n next ->
YaZj hp row next(Qoi.relocated_row row hp nodes order).
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)Grow.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
split;[reflexivity|split;[reflexivity|split;[exact Grow|]]].
intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- left;left;auto.
- right;apply N.le_refl.
- right;cbn[Qoi.relocated_row Yv table_arrays_at array_keys array_nodes array_order]in *;lia.
- right;cbn[Qoi.relocated_row Yv table_arrays_at array_keys array_nodes array_order]in *;lia.
Qed.
Theorem Yd0F {F}(s t:state 64 F)tx log count oldcount hp next oldrows rows:
count<=oldcount ->oldcount<=YbC ->w2n log+YH<=dimword 64 ->
Yag6 s t tx log ->
(forall r,List.In r oldrows ->w2n tx+72<=w2n(Yv r) /\Ykv s log oldcount hp r) ->
(forall r,List.In r rows ->exists old,List.In old oldrows /\YaZj hp old next r) ->
forall r,List.In r rows ->w2n tx+72<=w2n(Yv r) /\Ykv t log count next r.
Proof.
intros Le Cap Fit Frame Hist Move r I;destruct(Move r I)as(old & O & Line).
destruct(Hist old O)as(Low & Keys);pose proof Line as(Id & _);split;[rewrite Id;exact Low|].
apply(YJ7 s t log count oldcount hp next old r Le Id);[|intros k;exact(Yc6g hp old next r k Line)|exact Keys].
intros i off Lt Off;assert(Size:off+8<=32)by(destruct Off as[->| ->];lia).
destruct(Yxp log i ltac:(lia)Fit)as(Pos & End).
unfold Yj;apply Frame;right;unfold YA;rewrite Yq by lia;lia.
Qed.
End QaXO.

Module Qa6M.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaAh Qj8 QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qaq Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QaWM.
Lemma YfgV prior src row:
List.In src prior ->Yv row=Yv src ->Yas row=32 ->Yas src=32 ->
forall ptr,YfM(row::YaB2 row prior)ptr <->YfM prior ptr.
Proof.
intros In Id W S ptr;split.
- intros(q & [<-|Other] & A & Width);[exists src;split;[exact In|split;congruence]|].
exists q;apply Yb5c in Other;exact(conj(proj1 Other)(conj A Width)).
- intros(q & I & A & Width);destruct(classic(Yv q=Yv row))as[Eq|Ne].
+ exists row;split;[left;reflexivity|split;congruence].
+ exists q;split;[right;apply Yb5c;auto|auto].
Qed.
Theorem YlGN {F}(s t:state 64 F)tx hp top log buf outer prior src row:
Ym1 s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->w2n tx+72<=w2n(Yv src) ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->YbhK s t hp src ->
Ya6R src row hp ->YaM t top row ->
Ym1 t tx top log buf outer(row::YaB2 row prior).
Proof.
intros Dir In Tx Order Pt A Size G Dom Byte Keep Form New.
destruct Dir as(Ts & (Slot & Tab) & Base & Align & H & Fit & J & Cap & Dir & Owned).
pose proof Dir as(R & JL & Old & Pairs).
destruct(Old src In)as(Src & (Width & Buf) & L & Sep).
assert(Id:Yv row=Yv src /\Yas row=32)by(destruct Form as[->|(ns & ord & ->)];exact(conj eq_refl Width)).
assert(TxEnd:w2n tx+72<=w2n hp)by(pose proof(Yil s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));lia).
assert(Field:Yaj t tx 32(Yv outer)).
{ split;[rewrite Dom;exact Slot|unfold Yj in *;rewrite(Keep tx 72);[exact Tab|exact Tx|lia|exact TxEnd|exact(YafM s hp src tx 72 Src Order)|]].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Cells:forall q,YaM s hp q ->Yat(YV q)src ->forall b n x,YV q b n ->YA b n x ->memory t x=memory s x).
{ intros q((Low & Wide & W & Rep) & _)Apart b n x Seg Cell.
destruct(Ycu s hp _ _ _ _ Rep Low W b n Seg)as(B & Len & End).
exact(Keep b n x B Len End ltac:(intros c k d l[-> ->]D;exact(Apart b n d l Seg D))Cell). }
assert(Peers:forall q,YaM s hp q ->Yat(YV q)src ->YaM t top q /\Yat(YV q)row).
{ intros q Q Apart;split.
- apply(Yqf t hp top q);[exact(Yed s t hp q Q Dom Byte(Cells q Q Apart))|lia].
- destruct Form as[->|(ns & ord & ->)];[exact Apart|];intros b n c k Seg Sg.
exact(Yc5i t src hp ns ord top b n(proj1 New)(Yil s hp q b n Q Seg)
(Apart b n _ _ Seg(or_introl(conj eq_refl eq_refl)))b n c k(conj eq_refl eq_refl)Sg). }
pose proof(YhbF s t hp top log buf outer prior src row Dir In(proj1 Id)(proj2 Id)(proj1(Peers outer R Sep))New
ltac:(intros q Q _ Apart;exact(Peers q Q Apart)))as Done.
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done _)))))))));try lia;try(rewrite G by(cbn;tauto);assumption).
destruct(YUS s t hp outer _ _ R Dom(Cells outer R Sep)Owned)as(ns & nx & N1 & N2 & Rows).
exists ns,nx;refine(conj N1(conj N2 _));intros i value B Tg Vl;apply(proj2(YfgV prior src row In(proj1 Id)(proj2 Id)Width value));exact(Rows i value B Tg Vl).
Qed.
End Qa6M.

Module Qa9t.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaAh QQ QaqN QXu Qcd Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import QaIl QGG Qaq Qx2 Qu7 QaI Qk2 Ql2 QV0 QeH Qba QF6 QeE.
Import QaO7 QFW Qjo QwO Qmx QlE Qah QkQ Qj8.
Import Qa6M QDl QnD QaD.
Theorem YjeT {F}(s t:state 64 F)tx hp log buf outer prior src rv:
Ym1 s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->w2n tx+72<=w2n(Yv src) ->88<=w2n log ->
mapped s ->Ya s(strlit "t")(Yv src) ->
((exists addr value,Ya s(strlit "key")addr /\Ya s(strlit "value")value /\YV5 hp src addr /\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->
exists top row,w2n hp<=w2n top /\Ya6R src row hp /\YaM t top row /\
Ym1 t tx top log buf outer(row::YaB2 row prior) /\forall x,YA log YH x ->memory t x=memory s x.
Proof.
intros Dir In Tx Ord Low M T Op;pose proof Dir as(_ & _ & _ & A & H & Fit & _ & _ & (_ & _ & Old & _) & _).
destruct(Old src In)as(R & (Width & _) & End & _).
pose proof(Yil s hp src _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Result:exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Ya6R src row hp /\YaM t top row /\
(forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\memaddrs t=memaddrs s /\be t=be s /\YbhK s t hp src).
{ destruct Op as[(key & value & K & V & Reg & Run)|Run].
- destruct(Yoy s t hp rv M H A Fit Run)as(Names & top & Pt & Al & Size).
assert(New:exists row,Ya6R src row hp /\YaM t top row).
{ destruct(Y8U s t hp src key value rv R H A Fit(YbIP hp src key Reg)M T K V Run)as[Same|(ns & ord & ht & Ht & _ & Moved)].
- exists src;exact(conj(or_introl eq_refl)(Yqf t hp top src Same(proj1 Size))).
- unfold Yo in Ht,Pt;rewrite Pt in Ht;injection Ht as <-;exists(Qoi.relocated_row src hp ns ord);split;[right;exists ns,ord;reflexivity|exact Moved]. }
all:destruct New as(row & Form & New);exists top,row;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);refine(conj Pt(conj Al(conj Size(conj Form(conj New(conj _(conj D(conj B _)))))))).
all:try solve[intros k[<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];[exact(Yao _ _ Jt(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _ Ct(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)]].
all:intros b n x B0 Len E Apart Cell;apply(YF4 s t hp src key value rv x(proj1 R)H Fit M T K V Run);exists b,n;exact(conj B0(conj Len(conj E(conj(proj1(YeZ _ src)Apart b n(conj eq_refl eq_refl))Cell)))).
- destruct(Yadt s t hp src rv(proj1 R)(proj2 R)(proj1 M)T Run)as(Rep & Shape).
assert(New:YaM t hp src)by(destruct(proj1 R)as(Base & Wide & W & _);exact(conj(conj Base(conj Wide(conj W Rep)))Shape)).
assert(Pt:Yo t hp)by(unfold Yo;rewrite(QkQ.delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Run);exact H).
exists hp,src;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);refine(conj Pt(conj A(conj(conj(N.le_refl _)Fit)(conj(or_introl eq_refl)(conj New(conj _(conj D(conj B _)))))))).
+ intros k[<-|[<-|[<-|[]]]];[apply(QkQ.delete_global_read s t(strlit "ts")rv ltac:(cbn;tauto)(proj1 M)Run)| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];[exact(Yao _ _ Jt(Yh guestFn_htab_del,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _ Ct(Yh guestFn_htab_del,s)(proj1 M)eq_refl _ _ Run)].
+ intros b n x L Size Top Apart Cell;apply(Yu7 s t src hp rv(proj1 R)(proj1 M)T Run);intros(c & k & Seg & Start & Finish).
pose proof(Apart b n c k(conj eq_refl eq_refl)Seg)as Sep;unfold YA in Cell;unfold YS in Sep;destruct Sep;lia. }
destruct Result as(top & row & Pt & Al & Size & Form & New & Names & D & B & Keep).
exists top,row;refine(conj(proj1 Size)(conj Form(conj New(conj _ _)))).
- exact(YlGN s t tx hp top log buf outer prior src row Dir In Tx Ord Pt Al Size Names D B Keep Form New).
- intros x Cell;apply(Keep log YH x Low ltac:(change(24<=16777216);lia)ltac:(lia)(YafM s hp src log YH R End)Cell).
Qed.
End Qa9t.

Module Qa8j.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7 Qaqq QaR.

Import QBQ QaT QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.
Definition YeA5 hp prior next rows:=forall r,List.In r rows ->
exists old,List.In old prior /\YaZj hp old next r.
Lemma YeA6 hp prior next:w2n hp<=w2n next ->YeA5 hp prior next prior.
Proof.
intros Grow r I;exists r;split;[exact I|split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]]].
Qed.
Lemma Yhl8 {F}(s:state 64 F)hp prior src next row:
List.In src prior ->w2n hp<=w2n next ->Ya6R src row hp ->YaM s next row ->
YeA5 hp prior next(row::YaB2 row prior).
Proof.
intros In Grow Form Row r[<-|Other].
- exists src;split;[exact In|];destruct Form as[->|(nodes & order & ->)].
+ split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]].
+ exact(YdRn s hp src next nodes order Row Grow).
- apply Yb5c in Other;exact(YeA6 hp prior next Grow r(proj1 Other)).
Qed.


Theorem YlGM {F}(s t:state 64 F)tx log count oldcount hp next prior src row:
count<=oldcount ->oldcount<=YbC ->w2n log+YH<=dimword 64 ->
Yag6 s t tx log ->List.In src prior ->w2n hp<=w2n next ->Ya6R src row hp ->
YaM t next row ->
(forall r,List.In r prior ->w2n tx+72<=w2n(Yv r) /\Ykv s log oldcount hp r) ->
forall r,List.In r(row::YaB2 row prior) ->
w2n tx+72<=w2n(Yv r) /\Ykv t log count next r.
Proof.
intros Le Cap Fit Frame I Grow Form Row Keys;exact(Yd0F s t tx log count oldcount hp next prior _
Le Cap Fit Frame Keys(Yhl8 t hp prior src next row I Grow Form Row)).
Qed.
End Qa8j.

Module QdoJ.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7 Qaqq QaR.

Import QBQ QaT QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa9t Qa8j QaZZ.
Theorem YkTB {F}(s t:state 64 F)tx hp log buf outer prior src i count key rv:
Ym1 s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->88<=w2n log ->
mapped s ->w2n i<count ->count<=YbC ->w2n log+YH<=dimword 64 ->
(forall r,List.In r prior ->w2n tx+72<=w2n(Yv r) /\Ykv s log count hp r) ->
Yj s(YgA log i)0=Word(Yv src) ->Yj s(YgA log i)8=Word key ->
Ya s(strlit "t")(Yv src) ->Ya s(strlit "key")key ->
((exists v,Ya s(strlit "value")v /\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->
exists top rows,w2n hp<=w2n top /\YeA5 hp prior top rows /\(forall ptr,YfM rows ptr <->YfM prior ptr) /\Ym1 t tx top log buf outer rows /\
Yag6 s t tx log /\(forall r,List.In r rows ->w2n tx+72<=w2n(Yv r) /\Ykv t log(w2n i)top r).
Proof.
intros Dir Member Tx Low M Lt Cap Fit Hist Tab K0 T K Op.
destruct(Hist src Member)as(Order & Keys);destruct(Keys i Lt Tab)as(actual & Read & Reg);rewrite K0 in Read;injection Read as <-.
assert(Act:(exists addr v,Ya s(strlit "key")addr /\Ya s(strlit "value")v /\YV5 hp src addr /\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t)).
{ destruct Op as[(v & V & E)|E];[left;exists key,v;auto|right;exact E]. }
destruct(YjeT s t tx hp log buf outer prior src rv Dir Member Tx Order Low M T Act)as(top & row & Grow & Form & New & After & Frame).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Ready & _) & _).
destruct(Ready src Member)as(R & (Width & _) & _).
pose proof(Yil s hp src _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Run:Yd1s s t rv)by(destruct Op as[(v & V & E)|E];[left;exists key,v;auto|right;exact E]).
assert(Keep:Yag6 s t tx log).
{ intros x[Cell|Cell];[|exact(Frame x Cell)];refine(YdTp s t tx hp log buf outer prior rv Dir Tx ltac:(lia)M _ Run x Cell).
right;exists src;auto. }
assert(Ids:Yv row=Yv src /\Yas row=32)by(destruct Form as[->|(ns & ord & ->)];exact(conj eq_refl Width)).
exists top,(row::YaB2 row prior);refine(conj Grow(conj(Yhl8 t hp prior src top row Member Grow Form New)(conj(YfgV prior src row Member(proj1 Ids)(proj2 Ids)Width)(conj After(conj Keep _))))).
exact(YlGM s t tx log(w2n i)count hp top prior src row ltac:(lia)Cap Fit Keep Member Grow Form New Hist).
Qed.
End QdoJ.

Module QBf.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7 Qaqq QaR.

Import QBQ QaT QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.

Definition YUH {F}(s:state 64 F)(tx:word 64)log count hp rows:=forall r,List.In r rows ->
w2n tx+72<=w2n(Yv r) /\Ykv s log count hp r.
Definition YM3 {F}(s:state 64 F)tx(floor:word 64)log buf address prior count:=
exists hp outer rows,(forall ptr,YfM rows ptr <->YfM prior ptr) /\
w2n floor<=w2n hp /\Yv outer=address /\Ym1 s tx hp log buf outer rows /\
YwZ s log count outer rows /\Ykv s log count hp outer /\YUH s tx log count hp rows.
Lemma YevB {F}(s t:state 64 F)tx floor log buf address prior count:Yl t=Yl s ->
YM3 s tx floor log buf address prior count ->YM3 t tx floor log buf address prior count.
Proof.
intros Frame(hp & outer & rows & Registry & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof(f_equal(@memory 64 F)Frame:memory t=memory s)as Mem.
exists hp,outer,rows;refine(conj Registry(conj Grow(conj Id(conj(Ybay s t _ _ _ _ _ _ Frame Dir)(conj _(conj _ _)))))).
- unfold YwZ,Yj;rewrite Mem;exact Ptr.
- unfold Ykv,Yj;rewrite Mem;exact Keys.
- unfold YUH,Ykv,Yj;rewrite Mem;exact Inner.
Qed.
Lemma YkTx {F}(s t:state 64 F)tx floor log buf address prior count:
mapped s ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->0<w2n count<=YbC ->
FLOOKUP(globals s)journal_key=Some(ValWord count) ->YM3 s tx floor log buf address prior(w2n count) ->
Yj s(YgA log(count-n2w 1)%w)0=Word address ->evaluate(journal_body,s)=(None,t) ->
Yag6 s t tx log /\YM3 t tx floor log buf address prior(w2n(count-n2w 1)%w).
Proof.
intros M Tx Ord Low Cap C(hp & outer & rows & Registry & Grow & Id & Dir & Ptr & Keys & Inner)Target B.
destruct(YiQU s t tx hp log buf outer rows count M Dir Tx ltac:(congruence)Low C Cap Ptr Keys ltac:(congruence)B)
as(_ & Save & top & row & More & Addr & Post & Retained & Copies).
pose proof(YjXg s t tx hp log buf outer rows count M Dir Tx ltac:(congruence)C Cap Ptr Keys ltac:(congruence)B)as TxSave.
assert(Keep:Yag6 s t tx log)by(intros x[Cell|Cell];[exact(TxSave x Cell)|exact(Save x Cell)]).
split;[exact Keep|];exists top,row,rows;refine(conj Registry(conj(N.le_trans _ _ _ Grow More)(conj(eq_trans Addr Id)(conj Post(conj Retained(conj Copies _)))))).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & _).
pose proof(Yil s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Lt:w2n(count-n2w 1)%w<=w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);lia).
exact(Yd0F s t tx log _ _ hp top rows rows Lt(proj2 Cap)ltac:(pose proof(w2n_lt hp);lia)Keep Inner(YeA6 hp rows top More)).
Qed.
End QBf.

Module Qb9n.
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
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7 QFG QaZZ.
Import QaXO QdoJ QBf Qa8j.
Lemma Ygst {F}(en fin:state 64 F)tx hp log buf outer rows count i tab key rv:
Ym1 en tx hp log buf outer rows ->88<=w2n tx ->w2n tx+72<=w2n hp ->88<=w2n log ->
w2n log+YH<=w2n hp ->mapped en ->w2n i<count ->count<=YbC ->YUH en tx log count hp rows ->
Yj en(YgA log i)0=Word tab ->Yj en(YgA log i)8=Word key ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(YbeD en tx hp log outer rows \/exists src,List.In src rows /\Yv src=tab) ->
((exists v,Ya en(strlit "value")v /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin)) \/evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) ->
exists top rs,w2n hp<=w2n top /\(forall ptr,YfM rs ptr <->YfM rows ptr) /\
Ym1 fin tx top log buf outer rs /\Yag6 en fin tx log /\YUH fin tx log(w2n i)top rs.
Proof.
intros Dir Tx Ord Low Bound M Lt Cap Hist Target Copy T K Kind Op;destruct Kind as[Ext|(src & I & <-)].
- assert(Act:Yd1s en fin rv)by(destruct Op as[(v & V & E)|E];[left;exists key,v;auto|right;exact E]).
destruct(YfWR en fin tx hp log buf outer rows rv Dir Tx Ord Low Bound M Ext Act)as(top & Grow & After & Save).
assert(Keep:Yag6 en fin tx log)by(intros x[Cell|Cell];[exact(YdTp en fin tx hp log buf outer rows rv Dir Tx Ord M(or_introl Ext)Act x Cell)|exact(Save x Cell)]).
exists top,rows;refine(conj Grow(conj(fun ptr=>iff_refl _)(conj After(conj Keep _)))).
exact(Yd0F en fin tx log(w2n i)count hp top rows rows ltac:(lia)Cap ltac:(pose proof(w2n_lt hp);lia)Keep Hist(YeA6 hp rows top Grow)).
- destruct(YkTB en fin tx hp log buf outer rows src i count key rv Dir I Tx Low M Lt Cap ltac:(pose proof(w2n_lt hp);lia)Hist Target Copy T K Op)
as(top & rs & Grow & Move & Registry & After & Saved & Post).
exists top,rs;auto 8.
Qed.
End Qb9n.

Module Qac0.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH Qah Qba.
Import QGG QC5 Qx8 Qav.
Import QaR QaYG QbX Qbm Qbb.

Import QGZ QaO Qage QaA QaD QaI QaT.
Import pan_commonProps.
Import Qaqq.
Lemma YCD {A B:Type}(P:A->B->Prop)xs ys i x:List.Forall2 P xs ys ->List.nth_error xs i=Some x ->
exists y,List.nth_error ys i=Some y /\P x y.
Proof.
intros R;revert i;induction R as[|a b xs ys H More IH];intros[|i]At;cbn in At;try discriminate;[injection At as <-;exists b;auto|exact(IH i At)].
Qed.
End Qac0.

Module QaO8.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH Qah Qba.
Import QGG QC5 Qx8 Qav.
Import QaR QaYG QbX Qbm Qbb.

Import QGZ QaO Qage QaA QaD QaI QaT.
Import pan_commonProps.
Import Qaqq.
Import Qac0 QBQ QGZ.
Lemma Ydc2 off:List.In off[16;48;64] ->
exists i spec,List.nth_error tx_rows i=Some spec /\record_offset spec=off /\i<>3%nat.
Proof.
intros[<-|[<-|[<-|[]]]];[exists 1%nat,(Build_record_table 16 20 24 32)|exists 5%nat,(Build_record_table 48 32 32 8)|exists 7%nat,(Build_record_table 64 52 56 8)];repeat split;discriminate.
Qed.
Theorem YlAY {F}(s:state 64 F)bs tx hp log key outer prior msg fence first owns off tab:
YZ s bs tx msg fence first owns ->owns tx 72 ->owns log YH ->
(forall r,List.In r prior ->forall b n,YV r b n ->owns b n) ->
Ym1 s tx hp log key outer prior ->Ya s(strlit "t")tab ->List.In off[16;48;64] ->
Yaj s tx off tab ->YbeD s tx hp log outer prior.
Proof.
intros Live Seen Log Inner Dir T Ix Slot;destruct(Ydc2 off Ix)as(i & spec & At & Off & Ne).
pose proof Live as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & W & Group & ND & Bounds).
destruct(YCD _ _ _ i spec Tr At)as(r & Ar & (Sr & _)).
destruct(YCD _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(o & Ao & (So & _)).
pose proof(proj2(proj1(proj2 Dir)))as OuterValue.
assert(Diff:tab<>Yv outer).
{ destruct Sr as(_ & Rv);rewrite Off,(proj2 Slot)in Rv;injection Rv as Id.
destruct So as(_ & Ov);change(Yj s tx 32=Word(Yv o))in Ov;rewrite OuterValue in Ov;injection Ov as Io.
rewrite !map_app in ND;apply NoDup_app_remove_r in ND;apply NoDup_app_remove_l in ND.
intros Same;apply Ne;apply(proj1(List.NoDup_nth_error _)ND i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,Ar;discriminate.
- rewrite !List.nth_error_map,Ar,Ao;cbn;congruence. }
apply(YkXt s bs tx hp log key outer prior msg fence first owns tab Live Seen Log Inner Dir T Diff).
exists tx,tx_rows,spec;split;[right;left;auto|split;[eapply List.nth_error_In;exact At|rewrite Off;exact Slot]].
Qed.
End QaO8.

Module QaCg.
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
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import QUQ QTH QUH Qfp QbT Qli.
Import QabY QOY Qaq QfJ QVn.
Import QbNp QbCv Qoi Qbf QR4.
Import QzM.
Import QbNq QV0 QbA.

Import Qmy QxQ QgW QeE Qjc.
Import Qjo.
Theorem Ye2I {F}(s t:state 64 F)floor hp child account storage target ret:
YeH s floor child account storage ->YG child ->w2n floor<=w2n hp ->
Ybb s hp target ->Yat(YV account)target ->Yat(YV storage)target ->
Yo s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yv target) ->
((exists key value,Ya s(strlit "key")key /\Ya s(strlit "value")value /\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
YeH t floor child account storage /\(forall x,w2n Yy<=w2n x ->memory t x=memory s x).
Proof.
intros(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb)Fr Grow Ready Aa Ab Ptr Limit M T Run.
assert(Inv:memaddrs t=memaddrs s /\be t=be s).
{ destruct Run as[(key & value & K & V & E)|E];destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);auto. }
assert(High:forall x,w2n Yy<=w2n x ->memory t x=memory s x).
{ destruct Run as[(key & value & K & V & E)|E].
- exact(YJ9 s t hp target key value ret Ready Ptr Limit M T K V E).
- intros x H;apply(Yu7 s t target hp ret Ready(proj1 M)T E).
destruct Ready as(Base & Width & Wide & Contents);intros(b & n & Seg & Start & End).
destruct(Ycu s hp _ _ _ _ Contents Base Wide b n Seg)as(_ & _ & Top);lia. }
assert(P:forall r,YaM s floor r ->Yat(YV r)target ->YaM t floor r).
{ intros r R Sep;apply(Yed s t floor r R(proj1 Inv)(proj2 Inv)).
pose proof R as((Base & Width & Wide & Contents) & _).
intros b n x Seg Own;destruct(Ycu s floor _ _ _ _ Contents Base Wide b n Seg)as(Low & Len & Top).
destruct Run as[(key & value & K & V & E)|E].
- exact(YjU s t hp target key value ret Ready Ptr Limit M T K V E b n x Low Len ltac:(lia)(proj1(YeZ _ _)Sep b n Seg)Own).
- apply(Yu7 s t target hp ret Ready(proj1 M)T E);intros(c & k & Hit & Start & End).
pose proof(Sep b n c k Seg Hit)as S;unfold YA in Own;unfold YS in S;destruct S;lia. }
assert(Keep:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply High;destruct Fr as(Low & End & _);change(w2n Yy<=w2n child)in Low;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|exact High].
unfold YeH;rewrite !Keep by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P _ Ra Aa)(conj(P _ Rb Ab)(conj Apart(conj Ca Cb)))))))).
Qed.

Theorem YgYb {F}(s t:state 64 F)floor hp child account storage target ret:
YeH s floor child account storage ->YG child ->w2n floor<=w2n hp ->
Ybb s hp target ->Yat(YV account)target ->Yat(YV storage)target ->
Yo s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yv target) ->
((exists key value,Ya s(strlit "key")key /\Ya s(strlit "value")value /\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
YeH t floor child account storage.
Proof.
intros Rows Fr Grow Ready Aa Ab Ptr Limit M T Run.
exact(proj1(Ye2I s t floor hp child account storage target ret Rows Fr Grow Ready Aa Ab Ptr Limit M T Run)).
Qed.
End QaCg.

Module QcES.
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
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import QUQ QTH QUH Qfp QbT Qli.
Import QabY QOY Qaq QfJ QVn.
Import QbNp QbCv Qoi Qbf QR4.
Import QzM.
Import QbNq QV0 QbA.

Import Qmy QxQ QgW QeE Qjc.
Import Qjo.
Import Qab QaCg Qei Qfo Qaf QJ QdF QC3.


Definition YdSs f:=bool_decide(f=strlit "htab_set")||bool_decide(f=strlit "htab_del").
End QcES.

Module QaS4.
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
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Definition delete_family:=Ydv(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QbW QgW QaEY QbA.
Import QaO8 QaR Qu7 QBQ Qr3 Qac0 Qx2 QaO.
Theorem YfDf {F}(s:state 64 F)bs tx hp log buf outer rows msg fence first owns child floor a b tab k:
YZ s bs tx msg fence first owns ->
Ym1 s tx hp log buf outer rows ->
(forall r,List.In r rows ->forall c n,YV r c n ->owns c n) ->
YeH s floor child a b ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
Yvx s tx(Yv outer)rows tab k ->
exists r,Yv r=tab /\Ybb s hp r /\
Yat(YV a)r /\Yat(YV b)r.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)Dir Covered C Ac St Known.
pose proof Dir as(_ & Slot & _ & _ & Ptr & _ & _ & _ & Directory & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold Y8 in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yv a=Yv ?x=>set(account:=x)in * end.
lazymatch type of Pb with Yv b=Yv ?x=>set(storage:=x)in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).

assert(Aeq:a=account)by(exact(Ya6 s floor hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Ya6 s floor hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).

assert(Selected:(exists r,List.In r(old++fresh) /\Yv r=tab) \/YfM rows tab).
{ destruct Known as[(off & Ix & Bind)|[Eq|Reg]];[left|left|now right].
- destruct(Ydc2 off Ix)as(i & spec & At & Off & _).
destruct(YCD _ _ _ i spec Tx At)as(r & I & ((L & S) & _)).
exists r;split;[apply in_or_app;right;eapply List.nth_error_In;exact I|].
rewrite Off,(proj2 Bind)in S;congruence.
- destruct(YCD _ _ _ 3%nat(Build_record_table 32 20 24 8)Tx eq_refl)as(r & I & ((L & S) & _)).
exists r;split;[apply in_or_app;right;eapply List.nth_error_In;exact I|].
change(Yj s tx 32=Word(Yv r))in S;rewrite(proj2 Slot)in S;congruence. }
destruct Selected as[(r & Ir & Id)|(r & Ir & Id & Width)].
- assert(R:List.In r((old++fresh)++[account;storage]))by(apply in_or_app;auto).
rewrite map_app in Unique.
assert(Dis:forall q,List.In q[account;storage] ->Yv r<>Yv q).
{ intros q Q Eq;destruct Q as[<-|[<-|[]]].
- apply(List.NoDup_remove_2(map Yv(old++fresh))[Yv storage](Yv account)Unique).
apply in_or_app;left;rewrite <-Eq;apply in_map;exact Ir.
- change(List.NoDup(map Yv(old++fresh)++[Yv account;Yv storage]))in Unique.
pose proof(List.NoDup_remove_1(map Yv(old++fresh))[Yv storage](Yv account)Unique)as TailUnique.
apply(List.NoDup_remove_2(map Yv(old++fresh))[](Yv storage)TailUnique).
apply in_or_app;left;rewrite <-Eq;apply in_map;exact Ir. }

exists r;refine(conj Id(conj(proj1(proj1 Group r R))_));rewrite Aeq,Beq;split.
+ exact(proj2 Group r account R Ia(Dis account ltac:(cbn;auto))).
+ exact(proj2 Group r storage R Ib(Dis storage ltac:(cbn;auto))).
- exists r;refine(conj Id(conj(proj1(proj1(proj1(proj2(proj2 Directory))r Ir)))_)).
rewrite Aeq,Beq;split;intros warm_base warm_len region_base region_len W Seg;
first[pose proof(proj2(proj1 Group account Ia)region_base region_len warm_base warm_len(Covered r Ir region_base region_len Seg)W)as Sep
|pose proof(proj2(proj1 Group storage Ib)region_base region_len warm_base warm_len(Covered r Ir region_base region_len Seg)W)as Sep];
unfold YS in *;tauto.
Qed.


Import QcES QJ.
End QaS4.

Module QDh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa QdO Qkt QeO.
Import QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT.
Import Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI.
Import PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont.
Import Qrj QeV Qnv SiteEm Qrz QrD QrH QsP QhS.
Import QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF.
Import Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx.
Import QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw.
Import Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt.
Import Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP.
Import Qq9 Qln Qw6 Qw9 QmX QCY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition okLo {F}(L:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->L<=w2n p.
Definition okGLo {F}(L:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->L<=w2n p.

Lemma okLo_keep {F} L env pr(s u:state 64 F):okLo L env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okLo L(ck pr env)u.
Proof. intros O K x c p I Lk;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px)in Lk;exact(O x c p I' Lk). Qed.

Lemma YkjA {F} H L env(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->okLo L env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd O Ol P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(Ya22 _ _ _ P)as(r & I & Le);destruct(YcvD s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;pose proof(Ol _ _ _ I Lp)as Lo;rewrite Wa by lia;lia.
Qed.
Lemma YiWB {F} H L stat(s:state 64 F)e n a:H<dimword 64 ->okG H stat s ->okGLo L stat s ->YbZY stat e n=true ->eval s e=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd O Ol P E;unfold YbZY in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(Ya22 _ _ _ P)as(r & I & Le);destruct(Ycn6 s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;pose proof(Ol _ _ _ I Lp)as Lo;rewrite Wa by lia;lia.
Qed.
Lemma Yi7B {F}(s:state 64 F)x i(p iv k a:word 64)b H L:H<dimword 64 ->
FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->w2n p+b*w2n k<=H ->L<=w2n p ->
(eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/
eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->L<=w2n a.
Proof.
intros Hd Lx Li Lt Room Lo E;destruct(YeKv s i iv k Li)as(M1 & M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(YHu _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->;
cbn[eval]in A1;rewrite Lx in A1;injection A1 as <-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as <-.
- rewrite wadd by(rewrite YVo by exact Mk;nia);rewrite YVo by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite YVo by exact Mk;nia);rewrite YVo by exact Mk;nia.
Qed.
Lemma YdNR {F} stat H L env ix(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->okLo L env s ->okIx ix s ->
okG H stat s ->okGLo L stat s ->YNq stat env ix e n=true ->eval s e=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd O Ol Oi Og Ogl P E;apply orb_true_iff in P as[P|P];[|exact(YiWB H L stat s e n a Hd Og Ogl P E)].
apply orb_true_iff in P as[P|P];[exact(YkjA H L env s e n a Hd O Ol P E)|].
unfold YdBA in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln & Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] & Ib & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(Ya22 _ _ _ Q2)as(r & Ir & Le).
pose proof(YeB1 e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(YHu _ _ _ _ E)as(aa & bb & A1 & B1 & _);cbn[eval]in A1;
cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p & iv & Lx & Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Ol _ _ _ Ir Lx)as Lo;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(Yi7B s x i p iv k a bnd H L Hd Lx Li Lt ltac:(nia)Lo _).
destruct o;[left|right];exact E.
Qed.
Lemma Yil3 {F} stat H L env(s:state 64 F)x e0 val:H<dimword 64 ->okH H env s ->okLo L env s ->okG H stat s ->okGLo L stat s ->
eval s e0=Some val ->okLo L(decenv stat x e0 env)(set_var x val s).
Proof.
intros Hd O Ol Og Ogl Ev.
assert(Kp:okLo L(ck(neqv x)env)(set_var x val s))by(apply(okLo_keep L env _ s _ Ol);intros k K;apply YgK;exact(Yru x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as ->.
destruct(YcvD s e0 y c p0 Pf Ev)as(p & Lp & Wa);pose proof(O _ _ _(YaFj _ _ _ Ag)Lp)as Bd;pose proof(Ol _ _ _(YaFj _ _ _ Ag)Lp)as Lo.
rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as ->.
destruct(Ycn6 s e0 g c p0 Gf Ev)as(p & Lp & Wa);pose proof(Og _ _ _(YaFj _ _ _ Ag)Lp)as Bd;pose proof(Ogl _ _ _(YaFj _ _ _ Ag)Lp)as Lo.
rewrite Wa by lia;lia.
Qed.
Theorem YhAF {F}(x z:state 64 F)args b ls rt(nv:word 64)v L:code x=Yi ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\L<=w2n p.
Proof.
intros C(vs & A' & Lk & _)A(hp & Hp & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in Lk;destruct(YdY _ _ _ _ _ _ _ _ Yet Lk)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
destruct(YdK(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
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
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGLo L stat s.
Lemma Yh1t se env ix p(s:state 64 F)q u:lreach b e p s ->chk isW wreq spec inS stat se env ix p=true ->
okH H env s ->okLo L env s ->okIx ix s ->sok se s ->lchild p s q u ->
exists se' env' ix',chk isW wreq spec inS stat se' env' ix' q=true /\okH H env' u /\okLo L env' u /\okIx ix' u /\sok se' u.
Proof.
intros At A O Ol Oi So Lc;pose proof(YcV b e p s C At)as Cs.
destruct Lc;cbn[chk]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decenv stat x e0 env),(ck(neqv x)ix);split;[exact A|split;[|split;[|split;[|exact(YDD se s x sh val So(eq_sym H1))]]]].
+ exact(YdqL isW wreq spec inS stat H env s x e0 val Hd O(HG _ _ At)H0).
+ exact(Yil3 stat H L env s x e0 val Hd O Ol(HG _ _ At)(HGl _ _ At)H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply YgK;exact(Yru x k K).
- exists se,env,ix;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[tauto|split;[|split;[|split]]].
+ apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okLo_keep L env _ s u Ol);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(YEb(p,s)None u H0(or_introl eq_refl))).
- exists se,env,ix;split;[destruct(negb _);tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix));split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ apply(okLo_keep L env _ s _ Ol);intros k K;reflexivity.
+ exact(Ya5z g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[cbn[chk];rewrite !YaM1;exact A|].
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u)|- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
split;
[apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|split;[apply(okLo_keep L env _ s u Ol);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|split;[apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]]]end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okLo_keep L env _ s _ Ol);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(Y6G se s _ key So);intros x N;rewrite YgK by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix);split;[exact A|].
assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
assert(Six:okIx(ck(neqv key)ix)(set_var key val(set_locals(locals s)u))).
{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
assert(KeepL:okLo L(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okLo_keep L env _ s _ Ol);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
assert(Sv:sok((key,sh)::se)(set_var key val(set_locals(locals s)u))).
{ lazymatch goal with Hs:shape_of val=sh |- _=>exact(YDD se _ key sh val So' Hs)end. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact(conj Keep(conj KeepL(conj Six Sv)))].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact(conj Keep(conj KeepL(conj Six Sv)));destruct(cval a0)as[w|]eqn:Cw;[|exact(conj Keep(conj KeepL(conj Six Sv)))].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(YaAA s a0 w Cw);reflexivity).
destruct(HA key sh _ q s At)as(hp & Hp & Lh & Hh).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(Yauw s u _ body ls rt w val Cs En Ar'(ex_intro _ hp(conj Hp Hh))Ev)as(pp & -> & Bd);
destruct(YhAF s u _ body ls rt w(ValWord pp)L Cs En Ar'(ex_intro _ hp(conj Hp Lh))Ev)as(pq & Eq & Lq)end.
injection Eq as <-.
split;[|split;[|exact(conj Six Sv)]].
+ intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-;lia.
+ intros x0 c0 p0[Eq|I];[|exact(KeepL x0 c0 p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-;exact Lq.
Qed.
Theorem YfDp se env ix q(u:state 64 F):chk isW wreq spec inS stat se env ix b=true ->okH H env e ->okLo L env e ->okIx ix e ->sok se e ->lreach b e q u ->
exists se' env' ix',chk isW wreq spec inS stat se' env' ix' q=true /\okH H env' u /\okLo L env' u /\okIx ix' u /\sok se' u.
Proof.
intros A O Ol Oi So R;induction R as[|p s q u R IH Lc];[exists se,env,ix;auto|].
destruct IH as(se' & env' & ix' & A' & O' & Ol' & Oi' & S');exact(Yh1t se' env' ix' p s q u R A' O' Ol' Oi' S' Lc).
Qed.
End BAct.

Import QzX.
Section BEntry.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Lemma YiCf {F} L(s:state 64 F)f args bd ls rt:code s=Yi ->entry_call s f args bd ls rt ->
fcheck isW wreq spec inS stat f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->L<=w2n a) ->
okLo L(env0 spec f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs & Av & Lk & _)Fc Sp;unfold lookup_code in Lk;rewrite C in Lk.
unfold fcheck,env0,pname,params in *;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate Lk].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in Lk;[injection Lk as <- <- <-|discriminate Lk].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck).
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YNu _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YaST;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x c p I Lx;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lx;rewrite(Look j x sh Nj)in Lx.
destruct(YaIC _ _ _ j _ Av Lx)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
Qed.
Lemma Yk0n {F} H L env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=false ->
okH H env s ->okLo L env s ->okIx ix s ->okG H stat s ->okGLo L stat s ->
forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd A Wf O Ol Oi Og Ogl j r x a I N E;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(_ & A).
rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(YdNR stat H L env ix s x r a Hd O Ol Oi Og Ogl P E).
Qed.
End BEntry.

Lemma YaaM(a dst:word 64)ws:w2n a+8<=w2n dst ->w2n dst+8*LENGTH ws<dimword 64 ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Le Hi;cbn[misses_words];[exact I|].
cbn[LENGTH]in Hi;split;[intro E;subst;lia|].
apply IH;change(byte.bytes_in_word:word 64)with(n2w 8:word 64);
rewrite wadd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8;lia.
Qed.
Lemma YbDn(a dst:word 64):w2n a+8<=w2n dst ->a<>byte_align dst.
Proof.
intros Le E;pose proof(Ybb4 dst)as Bw;rewrite<-E in Bw.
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
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0[]rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
Theorem Yd8j b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->
exists se env ix,chk isW wreq spec inS stat se env ix q=true /\okH H env u /\okLo L env u /\okIx ix u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(YfDp isW wreq spec inS stat H L rb start C Hd HS _ _ _ se0 en0[]q u Root Ro Rl(okIx_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(YakS rb start _ _ _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(YakS rb start _ _ _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGlall p s(YakS rb start _ _ _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & Ap & Op & Olp & Oip & Sp).
pose proof(Ychu isW wreq spec inS stat se env ix p f args Ap Here)as Cok.
pose proof(Yjv isW rb start _ _ _ _ A)as Rp.
destruct(Ye4D isW wreq spec inS stat H env ix f args s Hd Cok Wf Op Oip(HGall p s Rp))as(Si & Bds).
pose proof(YN _ _ C _ _ Rp)as Cs.
destruct(Qh7.entry_ok isW wreq spec inS stat H s f args bd ls rt Hd Cs En(Fall f Si)Bds)as(Ab & Ob & Sb).
pose proof(YiCf isW wreq spec inS stat L s f args bd ls rt Cs En(Fall f Si)
(Yk0n isW wreq spec inS stat H L env ix f args s Hd Cok Wf Op Olp Oip(HGall p s Rp)(HGlall p s Rp)))as Olb.
refine(YfDp isW wreq spec inS stat H L bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _ _[]q u Ab Ob Olb(okIx_nil _)Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(Yjv isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(Yjv isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGlall p0 s0(Yjv isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
 
Theorem YcGE b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yi5 de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,w2n a+8<=L ->misses_words a dst(flatten v).
Proof.
intros A K D V a La;destruct(Yd8j _ _ _ _ A)as(se & env & ix & Ap & Op & Olp & Oip & Sp).
pose proof(Yd0h isW wreq spec inS stat H se env ix de dv s dst v Hd Ap K Op Oip(HGall _ _(Yjv isW rb start _ _ _ _ A))Sp D V)as Up.
cbn[chk]in Ap;rewrite K in Ap;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate Ap].
pose proof(YdNR stat H L env ix s de(8*n)dst Hd Op Olp Oip(HGall _ _(Yjv isW rb start _ _ _ _ A))(HGlall _ _(Yjv isW rb start _ _ _ _ A))Ap D)as Lo.
apply YaaM;lia.
Qed.
Theorem YcGD b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->
eval s de=Some(ValWord dst) ->forall a,w2n a+8<=L ->a<>byte_align dst.
Proof.
intros A D a La;destruct(Yd8j _ _ _ _ A)as(se & env & ix & Ap & Op & Olp & Oip & Sp).
cbn[chk]in Ap.
pose proof(YdNR stat H L env ix s de 1 dst Hd Op Olp Oip(HGall _ _(Yjv isW rb start _ _ _ _ A))(HGlall _ _(Yjv isW rb start _ _ _ _ A))Ap D)as Lo.
apply YbDn;lia.
Qed.
End BGlobal.
End QDh.

Module QaaM.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import QNM Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YdSi tab(heap hp:word 64)keys nodes ord cap stride key size:
Yoi tab heap keys nodes ord cap stride key size ->w2n heap<=w2n hp ->Yoi tab hp keys nodes ord cap stride key size.
Proof.
intros(A & K & D)Le;split;[intros x Q;destruct(A x Q)as(B & O);split;[lia|exact O]|split;[lia|exact D]].
Qed.
End QaaM.

Module Q7T.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import QNM Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition fresh_row(tab ks ns ord:word 64)half:=Build_table_instance tab 32 4(Build_table_arrays ks ns ord half).
Lemma YclX {F}(s:state 64 F)heap tab(R:word 64->N->Prop)owns:
sourceBase<=w2n tab ->YyJ s heap tab 32 32 owns ->
(forall b n,R b n ->w2n b+n<=w2n tab) ->
exists ks ns ord half,Yahw s heap(fresh_row tab ks ns ord half)R /\
(forall c k,YV(fresh_row tab ks ns ord half)c k ->w2n tab<=w2n c).
Proof.
intros Base(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _)Below.
exists ks,ns,ord,half.
pose proof Lay as((TR & NR & OR) & KF & KN & _).
assert(Segs:forall c k,YV(fresh_row tab ks ns ord half)c k ->w2n tab<=w2n c).
{ intros c k Seg;unfold YV,YJE,Ytq,fresh_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order Yv]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
split;[|exact Segs].
split;[reflexivity|split;[split|split]].
- split;[exact Base|split;[right;reflexivity|split;[unfold Qar.table_stride;cbn;lia|]]].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists(n2w 0),(n2w 1),(fun _=>False),[];split;[exact Lay|split;[exact Head|split;[exact(YbHf s tab ns(n2w 1)(2*half)32(fun _=>False)Head)|]]].
split;[reflexivity|split;[change(0<1<=2*half);lia|split;[intros i[]|left;split;[reflexivity|split;[exact Empty|intros i[]]]]]].
- left;exact Empty.
- intros b n c k Rb Seg;pose proof(Below b n Rb);pose proof(Segs c k Seg);left;lia.
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
exists ns,(n2w 1);split;[exact Ns|split;[exact(Head 64 _(or_intror(or_introl eq_refl)))|]].
intros i v I;change(0<w2n i<1)in I;lia.
Qed.

 
Lemma YiWK {F}(s:state 64 F)heap stop rows R ad r:
YavW s heap rows R ->w2n heap<=w2n ad ->88<=w2n ad ->w2n ad+40<=w2n(Yv r) ->w2n ad+24<=w2n stop ->
memory s ad=Word(Yv r) ->memaddrs s ad ->Yahw s stop r R ->outside_regions R ad ->
(forall c k,YV r c k ->w2n(Yv r)<=w2n c) ->
(forall b n,R b n ->w2n b+n<=w2n heap) ->w2n heap<=w2n stop ->
YavW s stop(fun rec q=>rows rec q \/(rec=ad /\q=r))R.
Proof.
intros(Rows & Pairs)Le Floor Gap Room Cell Dom St Out Segs Below HS.
assert(OldSeg:forall rec q c k,rows rec q ->YV q c k ->w2n c+k<=w2n heap).
{ intros rec q c k H Seg;destruct(Rows rec q H)as(_ & _ & (_ & Row & _) & _);exact(proj2(proj2(YAV s heap q c k Row Seg))). }
assert(OldRec:forall rec q,rows rec q ->w2n rec+24<=w2n heap)by(intros rec q H;destruct(Rows rec q H)as(_ & _ & _ & _ & _ & B);exact B).
split.
- intros rec q[H|(-> & ->)].
+ destruct(Rows rec q H)as(G & M & (B32 & Row & Ap & Ow) & O & B1 & B2).
split;[exact G|split;[exact M|split;[|split;[exact O|lia]]]].
split;[exact B32|split;[exact(Yqf s heap stop q Row HS)|split;[exact Ap|exact Ow]]].
+ split;[exact Cell|split;[exact Dom|split;[exact St|split;[exact Out|lia]]]].
- intros rec q rec' q'[H|(-> & ->)][H'|(-> & ->)].
+ exact(Pairs rec q rec' q' H H').
+ split;[intros c k Seg;pose proof(OldSeg rec q c k H Seg);right;lia|split].
* intro E;exfalso;pose proof(Segs _ 88(or_introl(conj eq_refl eq_refl)));pose proof(OldSeg rec q(Yv q)88 H(or_introl(conj eq_refl eq_refl)));rewrite E in *;lia.
* intros _ b n c k Sb Sc;pose proof(Segs b n Sb);pose proof(OldSeg rec q c k H Sc);right;lia.
+ split;[intros c k Seg;pose proof(Segs c k Seg);pose proof(OldRec rec' q' H');left;lia|split].
* intro E;exfalso;pose proof(Segs _ 88(or_introl(conj eq_refl eq_refl)));pose proof(OldSeg rec' q'(Yv q')88 H'(or_introl(conj eq_refl eq_refl)));rewrite <-E in *;lia.
* intros _ b n c k Sb Sc;pose proof(Segs c k Sc);pose proof(OldSeg rec' q' b n H' Sb);left;lia.
+ split;[intros c k Seg;pose proof(Segs c k Seg);left;lia|split;[intros _;split;reflexivity|intros N;contradiction]].
Qed.
End Q7T.

Module QnP.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Section Protected.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition Yazu(heap:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop):=
forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n heap /\(forall b' n',R b' n' ->YS b n b' n') /\
forall rec r,rows rec r ->(forall c k,YV r c k ->YS b n c k) /\YS b n rec 24.
Definition frozen(s:state 64 F):=forall b n a,X b n ->YA b n a ->memory s a=memory s0 a.
Definition Y63(s:state 64 F)heap rows R:=YavW s heap rows R /\Yazu heap rows R /\frozen s.
Definition Yfd(s:state 64 F)heap rows R out:=Y63 s heap rows R /\Y4x s heap R out.

Lemma YcF8(s t:state 64 F)heap stop rows(R R':word 64->N->Prop):
Y63 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_regions R a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->(forall l,R l 24 ->R' l 24) ->
Y63 t stop rows R'.
Proof.
intros(G & XS & Fz)Le Dom Be Keep Ext Mono.
split;[exact(Yewt s t heap stop rows R R' G Le Dom Be Keep Ext Mono)|split].
- intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw).
split;[exact B1|split;[exact B2|split;[lia|split;[|exact Rw]]]].
intros b' n' R'b;destruct(Ext b' n' R'b)as[Rb|High];[exact(Ap b' n' Rb)|left;lia].
- intros b n a Xb Ca;destruct(XS b n Xb)as(_ & _ & B3 & Ap & _).
rewrite Keep;[exact(Fz b n a Xb Ca)| |unfold YA in Ca;lia].
intros b' n' Rb;pose proof(Ap b' n' Rb)as A;unfold YS,YA,outside_bytes in *;lia.
Qed.

Lemma YdfL(s t:state 64 F)heap stop rows R rec0 r0 r1:
let a0:=table_arrays_at r0 in
Y63 s heap rows R ->rows rec0 r0 ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall base bytes x,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->
Ynz base bytes(Yv r0)(array_keys a0)(array_nodes a0)(array_order a0)(YcT a0)(Qar.table_stride r0) ->
YA base bytes x ->memory t x=memory s x) ->
Yahw t stop r1 R ->Yv r1=Yv r0 ->
(forall c k,YV r1 c k ->YV r0 c k \/w2n heap<=w2n c) ->
Y63 t stop(Y1V rows rec0 r1)R.
Proof.
intros a0(G & XS & Fz)H0 Le Dom Be Frame St1 Addr Segs.
split;[exact(YiWN s t heap stop rows R rec0 r0 r1 G H0 Le Dom Be Frame St1 Addr Segs)|split].
- intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw).
split;[exact B1|split;[exact B2|split;[lia|split;[exact Ap|]]]].
intros rec r[(_ & H)|(-> & ->)];[exact(Rw rec r H)|].
destruct(Rw rec0 r0 H0)as(S0 & Rc);split;[|exact Rc].
intros c k Seg;destruct(Segs c k Seg)as[S|High];[exact(S0 c k S)|left;lia].
- intros b n a Xb Ca;destruct(XS b n Xb)as(B1 & B2 & B3 & _ & Rw).
rewrite(Frame b n a B1 B2 B3);[exact(Fz b n a Xb Ca)| |exact Ca].
apply(proj1(YeZ(fun b' n'=>b'=b /\n'=n)r0));[|split;reflexivity].
intros b' n' c k(-> & ->)Seg;exact(proj1(Rw rec0 r0 H0)c k Seg).
Qed.

Lemma YhsJ(s:state 64 F)heap rows rows' R:
(forall rec r,rows' rec r ->rows rec r) ->(forall rec r,rows rec r ->rows' rec r) ->Y63 s heap rows R ->Y63 s heap rows' R.
Proof.
intros A B(G & XS & Fz);split;[exact(YiWM s heap rows rows' R A B G)|split;[|exact Fz]].
intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw);split;[exact B1|split;[exact B2|split;[exact B3|split;[exact Ap|]]]].
intros rec r H;exact(Rw rec r(A _ _ H)).
Qed.
Lemma YlTQ(s t:state 64 F)heap heap' rows R R' rec0 r0:
YavW s heap rows R ->rows rec0 r0 ->Y63 t heap'(Y1V rows rec0 r0)R' ->Y63 t heap' rows R'.
Proof.
intros G H0 G';apply(YhsJ t heap'(Y1V rows rec0 r0)rows R');[| |exact G'].
- intros rec r H;destruct(classical_dec(rec=rec0))as[->|Ne];[right;split;[reflexivity|exact(Yf36 s heap rows R rec0 r r0 G H H0)]|left;split;[exact Ne|exact H]].
- intros rec r H;unfold Y1V in H;destruct H as[(_ & H)|(-> & ->)];[exact H|exact H0].
Qed.
Lemma YrS(s t:state 64 F)heap rows R out:
Yl t=Yl s ->Yfd s heap rows R out ->Yfd t heap rows R out.
Proof.
intros Fr((G & XS & Fz) & Reg).
destruct(YiWc s t heap rows R out Fr(conj G Reg))as(G' & Reg').
split;[split;[exact G'|split;[exact XS|]]|exact Reg'].
intros b n a Xb Ca;change(memory(Yl t)a=memory s0 a);rewrite Fr;exact(Fz b n a Xb Ca).
Qed.
Lemma YfkQ(s:state 64 F)heap rows R out:Yfd s heap rows R out ->88<=w2n heap.
Proof. intros(_ & Below & _ & _ & _ & Ro & _);destruct(Below out 96 Ro);lia. Qed.
End Protected.

Section ProtectedSteps.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Lemma YhsO(s:state 64 F)heap rows R out rec0 r0:
Yfd X s0 s heap rows R out ->rows rec0 r0 ->Yfd X s0 s heap(Y1V rows rec0 r0)R out.
Proof.
intros((G & XS & Fz) & Reg)H0;split;[|exact Reg].
apply(YhsJ X s0 s heap rows _ R);[|intros rec r H;destruct(classical_dec(rec=rec0))as[->|Ne];[right;split;[reflexivity|exact(Yf36 s heap rows R rec0 r r0 G H H0)]|left;split;[exact Ne|exact H]]|exact(conj G(conj XS Fz))].
intros rec r H;unfold Y1V in H;destruct H as[(_ & H)|(-> & ->)];[exact H|exact H0].
Qed.

Lemma YfkP(s t:state 64 F)heap stop rows(R R':word 64->N->Prop):
Y63 X s0 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,R b len ->R' b len) ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->
(forall a,w2n a+8<=w2n heap ->outside_regions R a ->memory t a=memory s a) ->Y63 X s0 t stop rows R'.
Proof.
intros G Le Dom Be Incl Widen Same.
exact(YcF8 X s0 s t heap stop rows R R' G Le Dom Be(fun a O B=>Same a B O)Widen(fun l H=>Incl l 24 H)).
Qed.

Lemma YlTy(s t:state 64 F)heap stop rows(R R':word 64->N->Prop):
Y63 X s0 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,R b len ->R' b len) ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->
(forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->Y63 X s0 t stop rows R'.
Proof.
intros G Le Dom Be Incl Widen Same.
exact(YfkP s t heap stop rows R R' G Le Dom Be Incl Widen(fun a B _=>Same a B)).
Qed.

Theorem YhsK(s t:state 64 F)rows heap R out rv:
Y63 X s0 s heap rows R ->YbNP R heap ->YbJo s out R ->
mapped s ->Yo s heap ->w2n heap<=w2n Yy ->88<=w2n heap ->
Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "cap")(n2w 2) ->
evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,rv=ValWord heap /\Yo t hp /\w2n heap<=w2n hp<=w2n Yy /\
Y63 X s0 t hp rows(Y8f R heap data) /\YbNP(Y8f R heap data)hp /\
YbJo t out(Y8f R heap data) /\Y8f R heap data heap 24 /\
w2n heap+24<=w2n data /\aligned 3 hp.
Proof.
intros State Below Data M Hp Limit Floor Esz Cap Run.
destruct(YjLX s t heap 40 2(Yij(n2w 0)(memory s(n2w 0)))rv(proj1 M)Hp Limit Esz Cap
ltac:(lia)ltac:(lia)ltac:(change(80<18446744073709551616);lia)
ltac:(intros a Own;cbn[Yij cells]in Own;subst a;change(w2n(n2w 0:word 64))with 0;lia)Run)
as(data & hp & -> & Head & Ht & Room & Layout).
pose proof Layout as((N0 & N8 & N16) & _ & _ & _ & _ & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
assert(Same:forall a,w2n a+8<=w2n heap ->memory t a=memory s a)by(intros a B;exact(YavT s t heap _ a M Hp Limit B Run)).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[reflexivity|split;[exact Ht|split;[lia|]]].
assert(Al:aligned 3 hp).
{ destruct(YaV0 s t heap _(proj1 M)Hp Limit Run)as(e & c & _ & _ & Ht' & _).
unfold Yo in Ht,Ht';rewrite Ht in Ht';injection Ht' as ->;unfold Yaa;apply aligned_align. }
split;[|split;[|split;[|split;[right;left;split;reflexivity|split;[exact Head|exact Al]]]]].
- apply(YlTy s t heap hp rows R _ State ltac:(lia)Dom Endian).
+ intros b len H;left;exact H.
+ intros b len[H|[(-> & _)|(-> & _)]];[left;exact H|right;lia|right;lia].
+ exact Same.
- intros b len[H|[(-> & ->)|(-> & ->)]].
+ destruct(Below b len H)as(B1 & B2 & B3);lia.
+ lia.
+ lia.
- intros l data' used slots[Rl|[(-> & _)|(_ & Bad)]]Sl;[| |lia].
+ left;destruct(Below l 24 Rl)as(_ & _ & L3).
apply(Data l data' used slots Rl).
destruct Sl as(V & Rest);split;[|exact Rest].
apply(YlIy s t l data' used slots ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact V].
intros a B;apply Same;lia.
+ right;right.
destruct Sl as((V0 & _ & V16) & _ & _ & _ & _ & _ & (_ & Bd)).
rewrite N0 in V0;injection V0 as ->.
rewrite N16 in V16.
apply(f_equal(fun w=>match w with panSem.Word x=>w2n x end))in V16;cbn beta iota in V16.
rewrite !w2n_n2w in V16;change(dimword 64)with 18446744073709551616 in V16.
rewrite !N.mod_small in V16 by lia.
split;[reflexivity|lia].
Qed.

Theorem YlTD(s t:state 64 F)rows heap R out l data count cap idx rv:
Y63 X s0 s heap rows R ->YbNP R heap ->YbJo s out R ->regions_disjoint R ->
R l 24 ->Y86 s out l data count cap 40 ->
mapped s ->Yo s heap ->w2n heap<=w2n Yy ->
Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "idx")idx ->
evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists stop base used slots ptr,Yo t stop /\w2n heap<=w2n stop<=w2n Yy /\
rv=ValWord ptr /\w2n base<=w2n ptr /\w2n ptr+40<=w2n base+slots*40 /\
w2n l+24<=w2n base /\0<slots /\YfF t l base used slots /\used<=slots /\w2n base+slots*40<=w2n stop /\
((base=data /\slots=cap /\stop=heap) \/(base=heap /\slots=cap*2 /\stop=Yaa heap(n2w(40*cap*2)))) /\
(forall l',R l' 24 ->l'<>l ->forall off,List.In off[0;8;16] ->memory t(l'+n2w off)%w=memory s(l'+n2w off)%w) /\
Y63 X s0 t stop rows(YaSv R heap base slots) /\YbNP(YaSv R heap base slots)stop /\
YbJo t out(YaSv R heap base slots) /\regions_disjoint(YaSv R heap base slots).
Proof.
intros State Below Data Disj Rl Sl M Hp Limit L W Id Run.
pose proof Sl as(V & Count & Cap & Wd & Before & SepL & (_ & DataLimit)).
pose proof(Data l data count cap Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1 & _ & L3).
destruct(Below data(cap*40)Rd)as(D1 & _ & D3).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
set(frame:={|cells:=fun a=>w2n a+8<=w2n heap /\outside_bytes a data(cap*40) /\forall off,List.In off[0;8;16] ->a<>(l+n2w off)%w;
holds:=fun _=>True;holds_local:=fun _ _ _ H=>H|}).
assert(Layout:YAE s l data heap count cap 40 frame).
{ split;[exact V|split;[exact Count|split;[exact Cap|split;[lia|split;[exact DataLimit|]]]]].
intros a(A1 & A2 & A3);auto. }
destruct(Yhmj s t l data heap count cap 40 frame idx rv M Hp Limit L W Id Before D3 Layout Run)
as(stop & base & used & slots & Ht & Stop & Lb & Bs & Cases & Used & Layout2).
destruct(YcJ3 s t l data heap count cap 40 frame idx rv M Hp Limit L W Id Layout Run)as(ptr0 & _ & _ & Keep).
destruct(Yfx8 s t l data heap count cap 40 frame idx rv M Hp Limit L W Id Before ltac:(lia)Layout Run)
as(ptr & base0 & used0 & slots0 & Rv & _ & Start & End & _ & _ & Layout0).
pose proof Layout2 as(V2 & UsedLe & Slots & _ & Span2 & _).
pose proof(Layout0 heap(N.le_refl _))as(V0 & _ & Slots0 & _ & Span0 & _).
assert(B1:w2n base0+slots0*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B2:slots<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YcE5 t l base used slots base0 used0 slots0 V2 V0 B1 B2)as(-> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
set(R':=YaSv R heap base slots).
assert(Incl:forall b len,R b len ->R' b len)by(intros b len H;left;exact H).
assert(Frame:forall a,cells frame a ->memory t a=memory s a)by(intros a C;exact(proj2(Keep a C))).
assert(Heads:forall l',R l' 24 ->l'<>l ->forall off,List.In off[0;8;16] ->memory t(l'+n2w off)%w=memory s(l'+n2w off)%w).
{ intros l' Rl' Other off In;destruct(Below l' 24 Rl')as(M1 & _ & M3).
apply Frame;cbn[cells frame].
assert(Off:w2n(l'+n2w off)%w=w2n l'+off)by(apply Ya4L;hcw In).
assert(O16:off<=16)by(cbn in In;lia).
split;[rewrite Off;lia|split].
- destruct(Disj l' 24 data(cap*40)Rl' Rd)as[(_ & Bad)|Ap];[lia|].
unfold outside_bytes,YS in *;rewrite Off;lia.
- intros off2 In2 Eq.
destruct(Disj l' 24 l 24 Rl' Rl)as[(E & _)|Ap];[exact(Other E)|].
apply(f_equal w2n)in Eq;rewrite Off,Ya4L in Eq by hcw In2.
unfold YS in Ap;cbn in In,In2;lia. }
exists stop,base,used,slots,ptr;split;[exact Ht|split;[exact Stop|split;[exact Rv|split;[exact Start|split;[exact End|]]]]].
split;[exact Lb|split;[exact Slots|split;[exact V2|split;[exact UsedLe|split;[exact Bs|split;[|split;[exact Heads|]]]]]]].
{ destruct Cases as[(-> & -> & ->)|(-> & -> & ->)];[left;auto|right;split;[reflexivity|split;[reflexivity|f_equal;f_equal;lia]]]. }
split;[|split;[|split]].
- apply(YfkP s t heap stop rows R R' State ltac:(lia)Dom Endian Incl).
+ intros b len[H|(-> & _ & Hb)];[left;exact H|right;exact Hb].
+ intros a Ba Out;apply Frame;split;[exact Ba|split;[exact(Out _ _ Rd)|]].
intros off In Eq;subst a;pose proof(Out l 24 Rl)as O;unfold outside_bytes in O.
rewrite Ya4L in O by hcw In;cbn in In;lia.
- intros b len[H|(-> & -> & Hb)];[destruct(Below b len H);lia|lia].
- intros l' data' used' slots'[Rl'|(-> & Bad & _)]Sl';[|lia].
destruct(classical_dec(l'=l))as[->|Other].
+ pose proof Sl' as(V' & _ & _ & _ & _ & _ & (_ & Fit')).
assert(B3:w2n data'+slots'*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YcE5 t l base used slots data' used' slots' V2 V' B3 B2)as(-> & ->).
destruct Cases as[(-> & -> & _)|(-> & -> & _)];[left;exact Rd|right;split;[reflexivity|split;[reflexivity|lia]]].
+ left;destruct(Below l' 24 Rl')as(M1 & _ & M3).
apply(Data l' data' used' slots' Rl').
destruct Sl' as(V' & Rest);split;[|exact Rest].
assert(B4:w2n l'+24<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
apply(Yd4a s t l' data' used' slots' B4);[|exact V'].
exact(Heads l' Rl' Other).
- intros b len b' len'[H|(-> & -> & Hb)][H'|(-> & -> & Hb')].
+ exact(Disj b len b' len' H H').
+ right;left;destruct(Below b len H);lia.
+ right;right;destruct(Below b' len' H');lia.
+ left;split;reflexivity.
Qed.

Theorem YlTA(s t:state 64 F)rows heap R out rv:
Yfd X s0 s heap rows R out ->mapped s ->88<=w2n heap ->
Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "cap")(n2w 2) ->
evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,rv=ValWord heap /\w2n heap<=w2n hp /\Yfd X s0 t hp rows(Y8f R heap data)out /\
Y8f R heap data heap 24 /\(forall b len,R b len ->Y8f R heap data b len).
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit)M Floor Esz Cap Run.
destruct(YhsK s t rows heap R out rv State Below Data M Hp Limit Floor Esz Cap Run)
as(data & hp & -> & Ht & Bnd & State' & Below' & Data' & Rh & Head & Al').
destruct(YeeO s t heap 40 2(ValWord heap)(proj1 M)Hp Limit Esz Cap ltac:(lia)ltac:(lia)
ltac:(change(80<18446744073709551616);lia)Run)as(data2 & stop2 & _ & _ & _ & _ & New).
destruct(Below out 96 Ro)as(_ & _ & O3).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[reflexivity|split;[lia|split;[|split;[exact Rh|intros b len H;left;exact H]]]].
split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact(Ygrn R heap data Disj Below Head)|]]]].
split;[|split;[left;exact Ro|split;[exact Ht|split;[exact Al'|lia]]]].
intros l[Rl|[(-> & _)|(_ & Bad)]];[|exists data2,0,2;apply New;right;lia|lia].
destruct(Formed l Rl)as(d & u & c & Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(Ya9n s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off In;apply(YavT s t heap(Some(panSem.Return(ValWord heap)))_ M Hp Limit);[rewrite Ya4L by hcw In;cbn in In;lia|exact Run].
Qed.

Theorem YhsI(s t:state 64 F)rows heap R out l idx rv:
Yfd X s0 s heap rows R out ->R l 24 ->mapped s ->
Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "idx")idx ->
evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists stop base slots ptr,rv=ValWord ptr /\w2n heap<=w2n stop /\
Yfd X s0 t stop rows(YaSv R heap base slots)out /\YaSv R heap base slots base(slots*40) /\
w2n base<=w2n ptr /\w2n ptr+40<=w2n base+slots*40 /\0<slots /\(forall b len,R b len ->YaSv R heap base slots b len).
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit)Rl M L W Id Run.
destruct(Formed l Rl)as(data & count & cap & Sl).
pose proof Sl as(_ & _ & _ & _ & _ & SepL & SepD).
destruct(YlTD s t rows heap R out l data count cap idx rv State Below Data Disj Rl Sl M Hp Limit L W Id Run)
as(stop & base & used & slots & ptr & Ht & Stop & Rv & Start & End & Lb & Slots & V2 & UsedLe & Bs & Cases & Heads & State' & Below' & Data' & Disj').
destruct(Below out 96 Ro)as(_ & _ & O3).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(SlT:Y86 t out l base used slots 40).
{ split;[exact V2|split;[exact UsedLe|split;[exact Slots|split;[lia|split;[exact Lb|split;[exact SepL|]]]]]].
destruct Cases as[(-> & -> & _)|(-> & -> & _)];[exact SepD|split;[right;lia|lia]]. }
assert(Rl':YaSv R heap base slots l 24)by(left;exact Rl).
exists stop,base,slots,ptr;split;[exact Rv|split;[lia|split]].
- split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact Disj'|split;[|split;[left;exact Ro|split;[exact Ht|split;[|lia]]]]]]]].
+ intros l'[Rl''|(-> & Bad & _)];[|lia].
destruct(classical_dec(l'=l))as[->|Other];[exists base,used,slots;exact SlT|].
destruct(Formed l' Rl'')as(d & u & c & Sl');exists d,u,c.
destruct(Below l' 24 Rl'')as(_ & _ & L3).
apply(Ya9n s t out l' d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl'].
exact(Heads l' Rl'' Other).
+ destruct Cases as[(_ & _ & ->)|(_ & _ & ->)];[exact Al|unfold Yaa;apply aligned_align].
- split;[exact(Data' l base used slots Rl' SlT)|split;[exact Start|split;[exact End|split;[exact Slots|intros b len H;left;exact H]]]].
Qed.




Theorem YlTz(s t:state 64 F)heap rows R out rec0 r0 ret:
Yfd X s0 s heap rows R out ->rows rec0 r0 ->code s=Yi ->Ya s(strlit "t")(Yv r0) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->Yfd X s0 t heap rows R out.
Proof.
intros(G & Reg)H0 C T Run.
pose proof G as((Rows & _) & _);destruct(Rows rec0 r0 H0)as(_ & _ & (B32 & Row & Apart & Owned) & _).
pose proof Reg as(Below & _ & _ & _ & _ & Hp & Al & Limit).
rewrite <-B32 in Owned.
destruct(Yfhj s t heap r0 ret _ Row Owned C T Run)as(Row' & Owned').
pose proof(Yu7 s t r0 heap ret(proj1 Row)C T Run)as W.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Frame:forall base bytes x,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->
Ynz base bytes(Yv r0)(array_keys(table_arrays_at r0))(array_nodes(table_arrays_at r0))(array_order(table_arrays_at r0))
(YcT(table_arrays_at r0))(Qar.table_stride r0) ->YA base bytes x ->memory t x=memory s x).
{ intros base bytes x _ _ _ Out Cx;apply W;intros(c & k & Seg & Ck).
assert(Ap:Yat(fun b n=>b=base /\n=bytes)r0)by(apply YeZ;intros b n(-> & ->);exact Out).
exact(Yg3e base bytes c k x x(Ap base bytes c k(conj eq_refl eq_refl)Seg)Cx Ck eq_refl). }
assert(St1:Yahw t heap r0 R)by(split;[exact B32|split;[exact Row'|split;[exact Apart|rewrite <-B32;exact Owned']]]).
pose proof(YdfL X s0 s t heap heap rows R rec0 r0 r0 G H0(N.le_refl _)Dom Be Frame St1 eq_refl(fun c k S=>or_introl S))as G'.
assert(Keep:forall b len a,R b len ->YA b len a ->memory t a=memory s a).
{ intros b len a Rb Ca;apply W;intros(c & k & Seg & Ck);exact(Yg3e b len c k a a(Apart b len c k Rb Seg)Ca Ck eq_refl). }
assert(Ht:Yo t heap).
{ unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)C Run);exact Hp. }
split;[exact(YlTQ X s0 s t heap heap rows R R rec0 r0(proj1 G)H0 G')|exact(regions_kept s t heap heap R out Reg Ht Al ltac:(lia)Keep)].
Qed.

Theorem Yd6z(s t:state 64 F)heap rows R out l ret:
Yfd X s0 s heap rows R out ->R l 24 ->code s=Yi ->
Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->
evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
Yfd X s0 t heap rows R out.
Proof.
intros(State & (Below & Data & Disj & Formed & Ro & Hp & Al & Limit))Rl C L W Run.
destruct(Formed l Rl)as(data & used & slots & Sl).
pose proof Sl as((L0 & L8 & L16) & UsedLe & Slots & _ & Before & SepL & (_ & DLim)).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1 & _ & L3).
destruct(Below data(slots*40)Rd)as(D1 & _ & D3).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Fit:w2n data+used*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
pose proof(YbDl s t l data used 40 ret C L W L0 L8 ltac:(lia)ltac:(change(72<18446744073709551616);lia)Fit Run)as Frame.
set(none:={|cells:=fun _:word 64=>False;holds:=fun _=>True;holds_local:=fun _ _ _ H=>H|}).
assert(Layout:YAE s l data heap used slots 40 none).
{ split;[exact(conj L0(conj L8 L16))|split;[exact UsedLe|split;[exact Slots|split;[lia|split;[exact DLim|intros a[]]]]]]. }
destruct(YgSu s t l data heap used slots 40 none ret C L W Before Layout Run)as(used' & Used' & (V' & Le' & _)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
pose proof(Yao(strlit "heap_ptr")YeZM(proj1 remove_keeps_heap)(Yh guestFn_bal_list_remove_idx,s)C
(proj2 remove_keeps_heap)_ _ Run)as Glob.
assert(Keep:forall a,a<>(l+n2w 8)%w ->outside_bytes a data(slots*40) ->memory t a=memory s a).
{ intros a N O;apply Frame;[exact N|unfold outside_bytes in O;nia]. }
assert(Heads:forall l',R l' 24 ->l'<>l ->forall off,List.In off[0;8;16] ->memory t(l'+n2w off)%w=memory s(l'+n2w off)%w).
{ intros l' Rl' Other off In;destruct(Below l' 24 Rl')as(_ & _ & M3).
assert(Off:w2n(l'+n2w off)%w=w2n l'+off)by(apply Ya4L;hcw In).
apply Keep.
- intros Eq;apply(f_equal w2n)in Eq;rewrite Off,Ya4L in Eq by(cbn;auto;lia).
destruct(Disj l' 24 l 24 Rl' Rl)as[(E & _)|Ap];[exact(Other E)|unfold YS in Ap;cbn in In;lia].
- destruct(Disj l' 24 data(slots*40)Rl' Rd)as[(_ & Bad)|Ap];[lia|unfold outside_bytes,YS in *;rewrite Off;cbn in In;lia]. }
assert(SlT:Y86 t out l data used' slots 40).
{ split;[exact V'|split;[exact Le'|split;[exact Slots|split;[lia|split;[exact Before|split;[exact SepL|exact(conj(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Sl)))))))DLim)]]]]]]. }
split.
- apply(YcF8 X s0 s t heap heap rows R R State(N.le_refl _)Dom Endian);[|intros b len H;left;exact H|intros l0 H;exact H].
intros a Out _;apply Keep;[|exact(Out _ _ Rd)].
intros ->;pose proof(Out l 24 Rl)as O;unfold outside_bytes in O.
rewrite Ya4L in O by(cbn;auto;lia);lia.
- split;[exact Below|split;[|split;[exact Disj|split;[|split;[exact Ro|split;[unfold Yo;rewrite Glob;exact Hp|split;[exact Al|exact Limit]]]]]]].
+ intros l' d u c Rl' Sl'.
destruct(classical_dec(l'=l))as[->|Other].
* pose proof Sl' as(V2 & _ & _ & _ & _ & _ & (_ & Fit2)).
assert(B1:w2n d+c*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B2:slots<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YcE5 t l data used' slots d u c V' V2 B1 B2)as(-> & ->);exact Rd.
* apply(Data l' d u c Rl').
destruct(Below l' 24 Rl')as(_ & _ & M3).
apply(Ya9n t s out l' d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl'].
intros off In;symmetry;exact(Heads l' Rl' Other off In).
+ intros l' Rl'.
destruct(classical_dec(l'=l))as[->|Other];[exists data,used',slots;exact SlT|].
destruct(Formed l' Rl')as(d & u & c & Sl');exists d,u,c.
destruct(Below l' 24 Rl')as(_ & _ & M3).
apply(Ya9n s t out l' d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl'].
exact(Heads l' Rl' Other).
Qed.

Theorem YlTB(s z:state 64 F)rows rec0 r heap R out key idx ret:
let tab:=Yv r in
Yfd X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
evaluate(YcyK,s)=(Some(panSem.Return ret),z) ->Yfd X s0 z heap rows R out.
Proof.
intros tab Inv H0 M T K I Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yfd X s0 en heap rows R out)by(apply(YrS X s0 s);[reflexivity|exact Inv]).
pose proof(YAJ en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "sl")val(set_locals(locals s)z1))in *.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Yfd X s0 s1 heap rows R out)by(apply(YrS X s0 s);[exact F1|exact Inv]).
assert(Ss:FLOOKUP(locals s1)(strlit "sl")=Some val)by(unfold s1;apply YD1).
assert(Os1:forall k,k<>strlit "sl" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yrf by exact Nk;reflexivity).
clearbody s1.
apply(YrS X s0 u);[reflexivity|].
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(remove_guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _ <-.
assert(Fu:Yl u1=Yl s1).
{ unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _ <-;reflexivity).
destruct(negb _);[exact(YbOu _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _ <-;reflexivity]. }
apply(YrS X s0 s1);[exact Fu|exact I1]. }
unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YOj en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ss,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YbxW _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ss,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(YaB Yb8R _ _ _ _ eq_refl Tail)as(u2 & Cl & Rest).
destruct(call_none _ _ _ _ Cl)as(b2 & ls2 & rt2 & v2 & z2 & Entry & Body & ->).
pose proof Entry as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval s1)[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")]=Some vs2)in Args2.
assert(Is1:FLOOKUP(locals s1)(strlit "idx")=Some(ValWord idx))by(rewrite Os1 by discriminate;exact I).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ss,Hit,Is1 in Args2;cbn in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 M1),remove_decl in Look2.
destruct v as[[x]|vs'|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2;
[injection Look2 as <- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? H _];cbn in H;discriminate H..].
assert(Outer:Ywi en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(YaCd en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YQM en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
lazymatch type of Body with evaluate(_,?x)=_=>set(en2:=x)in * end.
assert(Ie2:Yfd X s0 en2 heap rows R out)by(apply(YrS X s0 s1);[reflexivity|exact I1]).
pose proof(Yd6z en2 z2 heap rows R out x v2 Ie2 Rx(proj1 M1)eq_refl eq_refl Body)as I2.
destruct(evaluate_invariants _ _ _ _ Body)as(_ & _ & _ & _ & _ & _ & C2 & _).
set(w2:=set_locals(locals s1)z2)in *.
assert(Iw:Yfd X s0 w2 heap rows R out)by(apply(YrS X s0 z2);[reflexivity|exact I2]).
assert(Cw:code w2=Yi)by(change(code z2=Yi);rewrite C2;exact(proj1 M1)).
assert(Tw:FLOOKUP(locals w2)(strlit "t")=Some(ValWord tab))by(change(FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab));rewrite Os1 by discriminate;exact T).
assert(Kw:FLOOKUP(locals w2)(strlit "slot")=Some(ValWord key))by(change(FLOOKUP(locals s1)(strlit "slot")=Some(ValWord key));rewrite Os1 by discriminate;exact K).
clearbody w2.
destruct(YaB Yb8S _ _ _ _ eq_refl Rest)as(u3 & Dr & Rt).
rewrite(return_state _ _ _ _ Rt);apply(YrS X s0 u3);[reflexivity|].
unfold Yb8S in Dr;rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr.
destruct(eval w2 _)as[[[w]| | ]|];try discriminate Dr.
destruct(negb _).
- destruct(call_none _ _ _ _ Dr)as(b3 & ls3 & rt3 & v3 & z3 & Entry3 & Body3 & ->).
pose proof Entry3 as(vs3 & Args3 & Look3 & _).
change(extra.OPT_MMAP(eval w2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs3)in Args3.
cbn[extra.OPT_MMAP eval]in Args3;rewrite Tw,Kw in Args3;injection Args3 as <-.
destruct del_decl as(ps & Dd & ->).
unfold lookup_code in Look3;rewrite Cw,Dd in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- _|discriminate Look3].
lazymatch type of Body3 with evaluate(_,?x)=_=>set(en3:=x)in * end.
assert(Ie3:Yfd X s0 en3 heap rows R out)by(apply(YrS X s0 w2);[reflexivity|exact Iw]).
apply(YrS X s0 z3);[reflexivity|].
exact(YlTz en3 z3 heap rows R out rec0 r v3 Ie3 H0 Cw eq_refl Body3).
- rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr;injection Dr as <-;exact Iw.
Qed.

Theorem YlTC(s z:state 64 F)rows heap R out acc addr key idx ret:
Yfd X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->
Ywi s acc(fun rec=>exists r,rows rec r) ->
Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
evaluate(Yh guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->Yfd X s0 z heap rows R out.
Proof.
intros Inv M Acc Outer A K I Run.
rewrite remove_body_exact in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,A in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")addr)by reflexivity.
pose proof(YAJ en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Yfd X s0 s1 heap rows R out)by(apply(YrS X s0 s);[exact F1|exact Inv]).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YD1).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yrf by exact Nk;reflexivity).
assert(Mem1:memory s1=memory s)by exact(f_equal(@memory 64 F)F1).
assert(Dom1:memaddrs s1=memaddrs s)by exact(f_equal(@memaddrs 64 F)F1).
clearbody s1.
apply(YrS X s0 u);[reflexivity|].
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _ <-.
assert(Fu:Yl u1=Yl s1).
{ unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _ <-;reflexivity).
destruct(negb _);[exact(YbOu _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _ <-;reflexivity]. }
apply(YrS X s0 s1);[exact Fu|exact I1]. }
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YOj en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YbxW _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv & last & Read & Rest & ->).
apply(YrS X s0 last);[reflexivity|].
cbn[eval extra.OPT_MMAP]in Read;rewrite Ms,Hit in Read.
destruct v as[[rec]|vs'|nm fs];cbn in Read;try discriminate Read.
rewrite !(proj1 WORD_ADD_0)in Read.
rewrite Hit in Get.
destruct(YQM en z1 acc addr rec _ Cen Te Ke Outer Get)as(r & Hr).
pose proof I1 as(((Rows & _) & _) & _);destruct(Rows rec r Hr)as(Gr & Mr & _).
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as <-.
set(s2:=set_var(strlit "t")(ValWord(Yv r))s1)in *.
assert(I2:Yfd X s0 s2 heap rows R out)by(apply(YrS X s0 s1);[reflexivity|exact I1]).
assert(T2:Ya s2(strlit "t")(Yv r))by(unfold Ya,s2;apply YD1).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yrf,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yrf,Os1 by discriminate;exact I).
exact(YlTB s2 _ rows rec r heap R out key idx ret I2 Hr M1 T2 K2 I2' Rest).
Qed.

Theorem YhsG(s t:state 64 F)heap rows R out rec0 r0 key w ret:
let a0:=table_arrays_at r0 in
Yfd X s0 s heap rows R out ->rows rec0 r0 ->
Yoi(Yv r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(YcT a0)(Qar.table_stride r0)key 32 ->
mapped s ->Ya s(strlit "t")(Yv r0) ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->R w 24 ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r1,w2n heap<=w2n stop /\Yv r1=Yv r0 /\Yfd X s0 t stop(Y1V rows rec0 r1)R out.
Proof.
intros a0(G & Reg)H0 Rel M T K V Rv Run.
pose proof G as((Rows & _) & _);destruct(Rows rec0 r0 H0)as(_ & _ & (B32 & Row & Apart & Owned) & _).
pose proof Reg as(Below & _ & _ & _ & _ & Hp & Al & Limit).
rewrite <-B32 in Rel,Owned.
destruct(YcE1 s t heap r0 key w ret(fun l=>R l 24)Row Hp Al Limit Rel M T K V Rv Owned Run)as(Rows' & Out).
pose proof(YjU s t heap r0 key w ret(proj1 Row)Hp Limit M T K V Run)as Frame.
assert(Keep:forall b len x,R b len ->YA b len x ->memory t x=memory s x).
{ intros b len x Rb Cx;destruct(Below b len Rb)as(B1 & B2 & B3).
exact(Frame b len x B1 B2 B3(proj1(YeZ R r0)Apart b len Rb)Cx). }
destruct(YF6(w2n heap)s t _ M(ex_intro _ heap(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop & H & Grows & Fits).
destruct(YYJ s t _ M(ex_intro _ heap(conj Hp Al))Run Logic.I)as(h & P & Ah).
rewrite H in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Reg':Y4x t stop R out)by exact(regions_kept s t heap stop R out Reg H Ah ltac:(lia)Keep).
destruct Rows' as[Same|(nodes & order & stop' & H' & _ & Grown)].
- exists stop,r0;split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(YdfL X s0 s t heap stop rows R rec0 r0 r0 G H0 Grows Dom Be Frame);[|reflexivity|intros c k S;left;exact S].
split;[exact B32|split;[exact(Yqf t heap stop r0 Same Grows)|split;[exact Apart|rewrite <-B32;exact Out]]].
- unfold Yo in H';rewrite H in H';injection H' as <-.
set(r1:=Qoi.relocated_row r0 heap nodes order).
pose proof Grown as((_ & _ & _ & (_ & _ & _ & _ & _ & pos' & nx & lv & sl & Lay' & _)) & _).
unfold r1,Qoi.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order Yv]in Lay'.
pose proof Lay' as((_ & NR & _) & _ & KN & _).
assert(Segs:forall c k,YV r1 c k ->YV r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold YV,YJE,Ytq,r1,Qoi.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order Yv]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(YdfL X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite <-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_ & _ & B3);left;lia.
Qed.




Theorem YlTF(s u:state 64 F)rows rec0 r heap R out key:
let tab:=Yv r in
Yfd X s0 s heap rows R out ->rows rec0 r ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->
Yoi tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(Qar.table_stride r)key 32 ->
evaluate(Ycek,s)=(None,u) ->
exists stop R1 r1,w2n heap<=w2n stop /\(forall b len,R b len ->R1 b len) /\Yv r1=tab /\Yfd X s0 u stop(Y1V rows rec0 r1)R1 out /\
R1 heap 24 /\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Run.
unfold Ycek in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _(strlit "lst_new")_,s))as[[res0|]w]eqn:First in Run;[discriminate Run|].
destruct(YqM _ _ _ _ _ First)as(vs & pc & ls & sh & val & u4 & Args & Look & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in * end.
assert(Me:mapped en1)by exact M.
assert(Ie:Yfd X s0 en1 heap rows R out)by(apply(YrS X s0 s);[reflexivity|exact Inv]).
destruct(YlTA en1 u4 rows heap R out val Ie Me(YfkQ X s0 _ _ _ _ _ Inv)eq_refl eq_refl Body)
as(data & hp & -> & Grow & Inv1 & Rh & Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in *.
assert(Iw:Yfd X s0 w hp rows(Y8f R heap data)out)by(apply(YrS X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite Yrf by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite Yrf by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply YD1).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite Yrf by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4 & _ & _ & _ & _ & _ & C4 & _).
assert(Mw:mapped w)by(split;[change(code u4=Yi);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
clearbody w.
destruct(call_none _ _ _ _ Run)as(b & ls2 & rt & v & z & Entry & Body2 & ->).
pose proof Entry as(vs2 & Args2 & Look2 & Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mw),YaKO in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in * end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:Yfd X s0 en2 hp rows(Y8f R heap data)out)by(apply(YrS X s0 w);[reflexivity|exact Iw]).
destruct(YhsG en2 z hp rows(Y8f R heap data)out rec0 r key heap v Ie2 H0(YdSi _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop & r1 & Grow2 & Addr & Inv2).
exists stop,(Y8f R heap data),r1;split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
- apply(YrS X s0 z);[reflexivity|exact Inv2].
- exact Lw.
- exact Ow.
Qed.



End ProtectedSteps.
End QnP.

Module QzT.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition YYY {F}(s:state 64 F)heap acc(owns:word 64->N->Prop)(vals:word 64->Prop):=
YyJ s heap acc 20 24 owns \/
(YHO s heap acc 20 24(Yvl owns acc 24) /\YgQ s acc(n2w 20*n2w 8)%w vals).

Theorem YaS0 {F}(s t:state 64 F)heap stop acc(owns owns':word 64->N->Prop)(vals vals':word 64->Prop):
YYY s heap acc owns vals ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,owns' b len ->owns b len \/w2n heap<=w2n b) ->(forall v,vals v ->vals' v) ->
(forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->YYY t stop acc owns' vals'.
Proof.
intros[Empty|(Pop & Rows)]Grows Dom Endian Widen Incl Same.
- left;apply(Ydtt s t heap stop acc 20 24 owns');try assumption.
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Yhpv s _ _ _ _ _ _ _ _ heap owns owns' Layout End Sep Widen)]]]].
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(W:YkQ 20)by(left;left;reflexivity).
assert(Ready2:YxL t acc ks ns ord 20 24(2*half)pos next).
{ apply(YaHm s t acc ks ns ord 20 24 3(2*half)pos next Ready ltac:(lia)Ak eq_refl W Dom Endian).
intros b len a Seg[_ In];pose proof(table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg);apply Same;lia. }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(Yhpv s _ _ _ _ _ _ _ _ heap owns owns' Layout End Sep Widen)|split;[exact Ready2|]];
repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(Yb5u s acc ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Incl.
assert(C:forall k,k<32 ->memory t(YbJ ns i(n2w k))=memory s(YbJ ns i(n2w k))).
{ intros k B;apply Same;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
rewrite(YqO ns i(n2w k)(2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O;lia. }
apply(Records i v I);unfold Yfa in Tag,Val|-*;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.

 
Theorem Yd8d {F}(s t:state 64 F)heap acc owns vals key ad ret:
YYY s heap acc owns vals ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->w2n key+20<=dimword 64 ->
Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n acc ->
mapped s ->Ya s(strlit "t")acc ->Ya s(strlit "key")key ->Ya s(strlit "value")ad ->vals ad ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n Yy /\YYY t stop acc owns vals /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros State Bounds Query Fit Hp Al Limit Base M T K V Own Run.
assert(W:YkQ 20)by(left;left;reflexivity).
assert(Rows:YgQ t acc(n2w 20*n2w 8)%w vals).
{ refine(YgH3 s t acc heap 20 24 owns key ad ret vals _ Hp Limit Base M T K V W Own Run).
destruct State as[E|(O & R)];[left;exact E|right;exact(conj O R)]. }
destruct State as[Empty|(Owned & _)].
- destruct(YbZc s t acc heap 20 24 owns key ad ret Empty Bounds Hp Limit M T K V Run)as(Ht & Ot & Keep).
exists heap;split;[exact Ht|split;[exact Al|split;[lia|split;[right;exact(conj Ot Rows)|exact Keep]]]].
- destruct(YcpJ s t acc heap key ad ret 20 24 3 owns Owned Bounds Query Fit Hp Al Limit Base W eq_refl M T K V Run)
as((stop & Ht & At & Bound & Ot) & Keep).
exists stop;split;[exact Ht|split;[exact At|split;[exact Bound|split;[right;exact(conj Ot Rows)|exact Keep]]]].
Qed.
End QzT.

Module QarK.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yb0r {F}(s:state 64 F):=forall hp,Yo s hp ->aligned 3 hp.
Lemma Yjuk {F}(s mid:state 64 F)width cap l:
code s=Yi ->Yo s l ->w2n l<=w2n Yy ->
evaluate(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ya2C width cap),s)=(None,mid) ->Yb0r mid.
Proof.
intros C Hp Limit Make.
destruct(YcW s mid(Some(strlit "l"))_ _ Make)as(b & ls & sh & rv & z & (vs & A & Look & Tick) & Run & Same & Loc).
cbn[Ya2C extra.OPT_MMAP eval]in A;injection A as <-.
assert(Decl:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(YaV0 entry z l rv C Hp Limit Run)as(esz & cp & _ & _ & HZ & _).
intros hp H;unfold Yo in H,HZ.
assert(G:globals mid=globals z)by exact(f_equal(@globals 64 F)Same).
rewrite G,HZ in H;injection H as <-;apply aligned_align.
Qed.
End QarK.

Module Qasg.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QXE QRf QbI.

Import Parameters SourceSemantics.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YfgT {A}(m:fmap mlstring A)k x v:k<>x ->FLOOKUP(m |+ (x,v))k=FLOOKUP m k.
Proof. intro N;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.

Lemma Yd1u {F}(s t:state 64 F)off p ad tab ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ya s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(YbU2 off p,s)=(Some(panSem.Return ret),t) ->
exists u fin stop,reached(YbU2 off p)s p u /\Ycg9 s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H Low High Al A Small Old Run;pose proof(YYy _ _ _ _ _ s t ret Run)as Tick.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root(YbU2 off p)s)Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:QJ.entry_call s(strlit "htab_new")YcJ2 b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(Yfx5 s z tab b ls rt val M H Low High Al Entry Get)as(-> & stop & New & Prior).
destruct(YaB(Ybon off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:Ya writer(strlit "ad")ad)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(T:Ya writer(strlit "t")tab)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists u,fin,stop;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))|split;[exact(YdbD s writer u off ad tab stop(YP _ _ _ _ Get M)Aw T Small Old New Prior Put)|split;[exact Tail|split;[exact EndMem|rewrite(proj1(Ybi _ _ _ _ Put));unfold writer;rewrite Yrf by discriminate;reflexivity]]]].
Qed.

Lemma Yebb {F}(s t:state 64 F)off p ad tab ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ya s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(YbT0 off p,s)=(Some(panSem.Return ret),t) ->
exists u stop,reached(YbT0 off p)s p u /\Ycg9 s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),t) /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H Low High Al A Small Old Run.
destruct(YaB(YaCg 32 4)_ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(YaB(Ybon off)p _ _ _ eq_refl Rest)as(u & Put & Tail).
destruct(Yc4G s mid tab 32 32 4 M H Low High Al ltac:(vm_compute;reflexivity)Call)as(T & (stop & New) & Prior).
destruct(YcW s mid(Some(strlit "t"))_ _ Call)as(b & ls & sh & v & fin & Entry & E & Frame & Loc).
assert(Am:Ya mid(strlit "ad")ad)by(unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;exact A).
exists u,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[exact(YdbD s mid u off ad tab stop(YP _ _ _ _ Call M)Am T Small Old New Prior Put)|split;[exact Tail|rewrite(proj1(Ybi _ _ _ _ Put)),Loc;cbn[YCU];apply YfgT;discriminate]]].
Qed.

Lemma YiJ0 {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->Yo s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(YbU0 width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u fin data stop,reached(YbU0 width cap off p)s p u /\YcJ1 s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H High A Old Small W K Fit Run.
pose proof(YYy _ _ _ _ _ s t ret Run)as Tick.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root(YbU0 width cap off p)s)Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:QJ.entry_call s(strlit "lst_new")(Ya2C width cap)b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(YeeP s z width cap b ls rt l val M H High W K Fit Entry Get)as(data & stop & -> & End & Below & Span & Older & New).
destruct(YaB(YbU7 off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:Ya writer(strlit "ad")ad)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(L:Ya writer(strlit "l")l)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybi _ _ _ _ Put)as(Loc & G).
assert(Hp:Yo u stop)by(unfold Yo;rewrite G;exact End).
assert(Au:Ya u(strlit "ad")ad)by(unfold Ya;rewrite Loc;exact Aw).
exists u,fin,data,stop;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))|split;[|split;[exact Tail|split;[exact EndMem|rewrite(proj1(Ybi _ _ _ _ Put));unfold writer;rewrite Yrf by discriminate;reflexivity]]]].
split;[exact(YP _ writer _ _ Put(YP _ _ _ _ Get M))|].
split;[exact Hp|split;[exact Au|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(YbE writer u _(Var Local(strlit "l"))_ l(Ybc writer _ _(n2w off)Aw)L Put)as(_ & _ & Cells).
rewrite Cells by exact Away;exact(Older a Low).
- intros out Order;exact(YeT4 writer u out ad off l data 0 cap width Aw L Small Old(New out Order)Put).
Qed.

Lemma Yfrr {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->Yo s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(YcfS width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u data stop,reached(YcfS width cap off p)s p u /\YcJ1 s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),t) /\Yb0r u /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H High A Old Small W K Fit Run.
destruct(YaB(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ya2C width cap))_ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(YaB(YbU7 off)p _ _ _ eq_refl Rest)as(u & Put & Tail).
pose proof(Yjuk s mid width cap l(proj1 M)H High Call)as HA.
pose proof(proj2(Ybi _ _ _ _ Put))as GPut.
destruct(Yfrp s mid u width cap off l ad M H High A Old Small W K Fit Call Put)as(data & stop & Post).
exists u,data,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[split;[exact(YP _ mid _ _ Put(YP _ s _ _ Call M))|exact Post]|split;[exact Tail|split;[intros hp Hh;apply HA;unfold Yo in *;rewrite <-GPut;exact Hh|destruct(YcW s mid(Some(strlit "l"))_ _ Call)as(b0 & ls0 & sh0 & rv0 & z0 & _ & _ & _ & LocM);rewrite(proj1(Ybi _ _ _ _ Put)),LocM;cbn[YCU];apply YfgT;discriminate]]]].
Qed.

Theorem YdtI {F}(s t:state 64 F)ad l ret:
mapped s ->Yo s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->
evaluate(YcPn,s)=(Some(panSem.Return ret),t) ->
exists(caller fin:state 64 F)nonce code balance_data nonce_data code_data stop,Yb0r caller /\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\
reached YcPn s YVS caller /\evaluate(YVS,caller)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\mapped caller /\Ya caller(strlit "ad")ad /\Yo caller stop /\
w2n l+24<=w2n balance_data /\w2n balance_data+160<=w2n nonce /\
w2n nonce+24<=w2n nonce_data /\w2n nonce_data+64<=w2n code /\
w2n code+24<=w2n code_data /\w2n code_data+48<=w2n stop<=w2n Yy /\
(forall a,w2n a+8<=w2n l ->(forall off,List.In off[16;24;32] ->a<>(ad+n2w off)%w) ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
YarD caller out ad 16 l balance_data 4 40 /\
YarD caller out ad 24 nonce nonce_data 4 16 /\YarD caller out ad 32 code code_data 2 24.
Proof.
intros M H High A Old Run.
destruct(YiJ0 s t 40 4 16 _ l ad ret M H High A Old ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(u & fin & bd & nonce & P1 & First & Rest & Mem & KA1).
pose proof First as(Mu & Hu & Au & Hd1 & Span1 & _);change(w2n bd+160<=w2n nonce<=w2n Yy)in Span1.
destruct(Yfrr u fin 16 4 24 _ nonce ad ret Mu Hu(proj2 Span1)Au ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Rest)as(v & nd & code & P2 & Second & More & _ & KA2).
pose proof Second as(Mv & Hv & Av & Hd2 & Span2 & _);change(w2n nd+64<=w2n code<=w2n Yy)in Span2.
destruct(Yfrr v fin 24 2 32 YVS code ad ret Mv Hv(proj2 Span2)Av ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)More)as(caller & cd & stop & P3 & Third & Last & HA & KA3).
pose proof Third as(Mc & Hc & Ac & Hd3 & Span3 & _);change(w2n cd+48<=w2n stop<=w2n Yy)in Span3.
exists caller,fin,nonce,code,bd,nd,cd,stop;split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[exact(Yn _ _ _ _ _ _ P1(Yn _ _ _ _ _ _ P2 P3))|].
split;[exact Last|split;[exact Mem|split;[exact Mc|split;[exact Ac|split;[exact Hc|]]]]].
split;[exact Hd1|split;[exact(proj1 Span1)|split;[exact Hd2|split;[exact(proj1 Span2)|split;[exact Hd3|split;[exact Span3|]]]]]].
split.
{ intros a Low Away;destruct First as(_ & _ & _ & _ & _ & F1 & _);destruct Second as(_ & _ & _ & _ & _ & F2 & _);destruct Third as(_ & _ & _ & _ & _ & F3 & _).
rewrite F3,F2,F1;try reflexivity;first[lia|apply Away;cbn;auto]. }
intros out Order;pose proof First as(_ & _ & _ & _ & _ & _ & B);pose proof Second as(_ & _ & _ & _ & _ & _ & Nn);pose proof Third as(_ & _ & _ & _ & _ & _ & C).
pose proof(B out ltac:(intuition lia))as LB;pose proof(Nn out ltac:(intuition lia))as LN;pose proof(C out ltac:(intuition lia))as LC.
assert(Bv:YarD v out ad 16 l bd 4 40)by(eapply Ycqw;[exact Second|lia|lia|discriminate|exact Old|lia|exact LB]).
split;[eapply Ycqw;[exact Third|lia|lia|discriminate|exact Old|lia|exact Bv]|split;[|exact LC]].
eapply Ycqw;[exact Third|lia|lia|discriminate|lia|lia|exact LN].
Qed.

Theorem YiBC {F}(s t:state 64 F)ad tab1 ret:
mapped s ->Yo s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(Y3h,s)=(Some(panSem.Return ret),t) ->
exists(caller fin:state 64 F)tab2 l1 l2 l3 d1 d2 d3 stop,Yb0r caller /\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\reached Y3h s YVS caller /\evaluate(YVS,caller)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\mapped caller /\Ya caller(strlit "ad")ad /\Yo caller stop /\w2n tab1+88<=w2n tab2 /\w2n tab2+88<=w2n l1 /\
w2n l1+24<=w2n d1 /\w2n d1+160<=w2n l2 /\w2n l2+24<=w2n d2 /\w2n d2+64<=w2n l3 /\w2n l3+24<=w2n d3 /\w2n d3+48<=w2n stop<=w2n Yy /\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->YcRo caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(Yd1u s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia)Old Run)as(u & fin1 & tab2 & P1 & (Mu & Hu & Au & AdU & Space1 & T1 & Keep1) & Tail1 & Mem & KA1).
destruct(Yebb u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1)Au AdU ltac:(lia)ltac:(lia)Tail1)
as(v & l1 & P2 & (Mv & Hv & Av & AdV & Space2 & T2 & Keep2) & Tail2 & KA2).
destruct(YdtI v fin1 ad l1 ret Mv Hv(proj2 Space2)AdV ltac:(lia)Tail2)
as(caller & fin & l2 & l3 & d1 & d2 & d3 & stop & HA & KA3 & P3 & Publish & Exit & Mc & AdC & Hc & L1 & S1 & L2 & S2 & L3 & S3 & Keep3 & Lists).
assert(T1v:YzJ v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(YaMN u v ad tab1 tab2 l1 0[8]Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->YzJ v ad tab l1(Build_record_table off 32 32 4) ->
YzJ caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(YaMN v caller ad tab l1 stop off[16;24;32]Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[rewrite ensure_fields_schedule;exact(Yn _ _ _ _ _ _ P1(Yn _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite Yq in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i[<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Qasg.

Module QpL.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yuv(rows:word 64->table_instance->Prop)(R X:word 64->N->Prop):word 64->N->Prop:=
fun b n=>R b n \/X b n \/exists rec r,rows rec r /\(YV r b n \/(b=rec /\n=24)).
Definition YE3(rows:word 64->table_instance->Prop)(v:word 64):=exists r,rows v r.
Definition YiX {F}(s:state 64 F)heap acc rows R X:=
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) /\sourceBase<=w2n acc /\YYY s heap acc(Yuv rows R X)(YE3 rows).

Lemma Yd6x {F} X(s0 s:state 64 F)heap stop rows R ad r:
Y63 X s0 s heap rows R ->w2n heap<=w2n ad ->88<=w2n ad ->w2n ad+40<=w2n(Yv r) ->w2n ad+24<=w2n stop ->
memory s ad=Word(Yv r) ->memaddrs s ad ->Yahw s stop r R ->outside_regions R ad ->
(forall c k,YV r c k ->w2n(Yv r)<=w2n c) ->
(forall b n,R b n ->w2n b+n<=w2n heap) ->w2n heap<=w2n stop ->
Y63 X s0 s stop(fun rec q=>rows rec q \/(rec=ad /\q=r))R.
Proof.
intros(G & XS & Fz)Le Floor Gap Room Cell Dom St Out Segs Below HS.
split;[exact(YiWK s heap stop rows R ad r G Le Floor Gap Room Cell Dom St Out Segs Below HS)|split;[|exact Fz]].
intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw);split;[exact B1|split;[exact B2|split;[lia|split;[exact Ap|]]]].
intros rec q[H|(-> & ->)];[exact(Rw rec q H)|].
split;[intros c k Seg;pose proof(Segs c k Seg);left;lia|left;lia].
Qed.

 
Lemma YbS1 {F} X(s0 s t:state 64 F)heap stop rows R:
Y63 X s0 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,Yuv rows R X b n ->YA b n a ->memory t a=memory s a) ->
Y63 X s0 t stop rows R.
Proof.
intros((Rows & Pairs) & XS & Fz)Le Dom Be Same.
split;[split;[|exact Pairs]|split].
- intros rec r H;destruct(Rows rec r H)as(G & Ma & (B32 & Row & Ap & Ow) & Out & B1 & B2).
assert(Seg:forall c k a,YV r c k ->YA c k a ->memory t a=memory s a)
by(intros c k a S Ca;apply(Same c k a);[right;right;exists rec,r;split;[exact H|left;exact S]|exact Ca]).
split;[rewrite(Same rec 24 rec);[exact G|right;right;exists rec,r;split;[exact H|right;split;reflexivity]|unfold YA;lia]|].
split;[rewrite Dom;exact Ma|split;[|split;[exact Out|lia]]].
split;[exact B32|split;[exact(Yqf t heap stop r(Yed s t heap r Row Dom Be Seg)Le)|split;[exact Ap|]]].
exact(YUS s t heap r _ _ Row Dom Seg Ow).
- intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw);split;[exact B1|split;[exact B2|split;[lia|split;[exact Ap|exact Rw]]]].
- intros b n a Xb Ca;rewrite(Same b n a);[exact(Fz b n a Xb Ca)|right;left;exact Xb|exact Ca].
Qed.

Lemma YadU {F} X(s0 s:state 64 F)heap rows R out:
Yfd X s0 s heap rows R out ->forall b n,Yuv rows R X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n heap.
Proof.
intros(((Rows & _) & XS & _) & (Below & _))b n[Rb|[Xb|(rec & r & H & [Seg|(-> & ->)])]].
- exact(Below b n Rb).
- destruct(XS b n Xb)as(B1 & B2 & B3 & _);lia.
- destruct(Rows rec r H)as(_ & _ & (_ & Row & _) & _);exact(YAV s heap r b n Row Seg).
- destruct(Rows rec r H)as(_ & _ & _ & _ & B1 & B2);lia.
Qed.

Lemma Ydgp {F}(s:state 64 F)heap acc owns vals:YYY s heap acc owns vals ->w2n acc+88<=w2n heap.
Proof.
intros[(ks & ns & ord & half & Lay & _ & _ & _ & _ & _ & _ & End & _)|((ks & ns & ord & half & pos & next & _ & ((Lay & _) & _) & _ & _ & _ & _ & _ & _ & End) & _)];
pose proof Lay as((TR & NR & OR) & _);lia.
Qed.
Lemma return_var {F}(st t:state 64 F)x v:evaluate(panLang.Return(Var Local x),st)=(Some(panSem.Return v),t) ->FLOOKUP(locals st)x=Some v.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(locals st)x)as[w|];[destruct(_<=?_)|];intro E;injection E as E _;congruence.
Qed.
Example setter_keeps_accounts:keeps_key(strlit "bal_accounts")YgW(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem YlTx {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:
Yfd X s0 s heap rows R out ->YiX s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->
(forall a,Yct key 20 a ->exists b n,X b n /\YA b n a) ->w2n key+20<=dimword 64 ->
evaluate(YUw,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\YE3 rows' ptr /\
Yfd X s0 t heap' rows' R out /\YiX t heap' acc rows' R X.
Proof.
intros Inv(Acc & Base & AS)M K Q Fit Run.
pose proof Inv as(G & Reg);pose proof Reg as(Below & Data & Disj & Formed & Ro & Hp & Al & Limit).
pose proof(Ydgp s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1 & _ & O3).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & Args & Look & CallA & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_ => destruct(YdK en z(n2w 40)val(proj1 M)eq_refl CallA)as(p & Ptr & Grow & Lim2 & -> & Mem & Gz)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold Yo in Hp';rewrite Hp' in Ptr;injection Ptr as <-.
set(tab1:=Yaa heap(n2w 40))in *.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
assert(Me:mapped entry)by exact(YP _ _ _ _ CallA M).
assert(He:Yo entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite Yrf by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ & _ & BeZ & _).
destruct(YiBC entry u heap tab1 _ Me He ltac:(unfold sourceBase in *;lia)Lim2 ltac:(apply aligned_align)(YaS _ _ _)Grow Tail)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & HA & KA & At & Pub & FrU & Mc & AdC & Hc & Bd1 & Bd2 & Bd3 & Bd4 & Bd5 & Bd6 & Bd7 & (Bd8 & Bd9) & Before & Fresh).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries & Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(Yam _ _ Entries _ _ _ _(proj1 Me)Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(YcF8 X s0 s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct(Fresh out ltac:(right;lia))as(T1 & _).
destruct T1 as((Dom0 & Cell0) & T88 & Empty1).
destruct(YclX caller stop tab1 R YzC ltac:(unfold sourceBase in *;lia)Empty1
ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks & ns & ord & half & St & Segs).
set(rn:=fresh_row tab1 ks ns ord half)in *.
assert(Cell:memory caller heap=Word(Yv rn)).
{ unfold Yj in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(Yd6x X s0 caller heap stop rows R heap rn G1(N.le_refl _)ltac:(lia)ltac:(change(w2n heap+40<=w2n tab1);lia)ltac:(lia)
Cell DomH St ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia)Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb))))ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap /\q=rn))in *.
pose proof(HA stop Hc)as AlC.
assert(RegC:Y4x caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold YA in Ca;lia. }
assert(InvC:Yfd X s0 caller stop rows' R out)by exact(conj G2 RegC).
assert(ASc:YYY caller stop acc(Yuv rows' R X)(YE3 rows')).
{ apply(YaS0 s caller heap stop acc _ _ _ _ AS ltac:(lia)DomC BeC);[|intros v(r & H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Xb|(rec & r & [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- left;right;left;exact Xb.
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg);change(w2n tab1<=w2n b0)in H;lia.
- right;lia. }
unfold YVS in Pub.
destruct(YaB(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid & CallP & Back).
destruct(call_none _ _ _ _ CallP)as(b2 & ls2 & rt2 & v2 & z2 & EntryP & BodyP & ->).
pose proof EntryP as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mc),YaKO in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in * end.
destruct(Yd8d en2 z2 stop acc(Yuv rows' R X)(YE3 rows')key heap v2 ASc(YadU X s0 caller stop rows' R out InvC)
ltac:(intros a0 Qa;destruct(Q a0 Qa)as(b0 & n0 & Xb & Ca);exists b0,n0;split;[right;left;exact Xb|exact Ca])Fit Hc AlC Bd9 ltac:(lia)Mc
eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity)BodyP)as(stop2 & Ht2 & At2 & Bound2 & AS2 & Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2 & _ & Be2 & _).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as <-.
pose proof(Yao(strlit "bal_accounts")YgW Entries(Yh guestFn_htab_set,en2)(proj1 Mc)setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:Yl(set_locals(locals caller)z2)=Yl z2)by reflexivity.
exists stop2,rows';split;[lia|split;[intros rec r H;left;exact H|split;[exists rn;right;split;reflexivity|]]].
assert(Fin:Yl u=Yl z2).
{ rewrite FrU,(return_state _ _ _ _ Back);reflexivity. }
split.
- apply(YrS X s0 z2);[transitivity(Yl u);[reflexivity|exact Fin]|].
split;[exact(YbS1 X s0 caller z2 stop stop2 rows' R G2 ltac:(lia)Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- assert(AI:YiX z2 stop2 acc rows' R X)by(split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]]).
lazymatch goal with |-YiX ?T _ _ _ _ _=>change(YiX(Yl T)stop2 acc rows' R X);
replace(Yl T)with(Yl z2)by(rewrite <-Fin;reflexivity)end.
exact AI.
Qed.

Example ensure_body_exact:Yh guestFn_bal_ensure_account=
DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]
(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YUw).
Proof. vm_compute;reflexivity. Qed.
Lemma Ya8K {F}(st t:state 64 F)e w:evaluate(panLang.Return e,st)=(Some(panSem.Return w),t) ->eval st e=Some w.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval st e)as[x|];[destruct(_<=?_)|];intro E;injection E as E _;congruence. Qed.
Lemma YaSZ {F}(s:state 64 F)heap acc rows R X:
YYY s heap acc(Yuv rows R X)(YE3 rows) ->Ywi s acc(YE3 rows).
Proof.
intros[(ks & ns & ord & half & _ & _ & Empty & _)|(Owned & Rows)];[left;exact Empty|].
exact(YdEr s acc heap 20 24 _ _ Owned Rows).
Qed.

 
Theorem YlTw {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:
Yfd X s0 s heap rows R out ->YiX s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->
(forall a,Yct key 20 a ->exists b n,X b n /\YA b n a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\YE3 rows' ptr /\
Yfd X s0 t heap' rows' R out /\YiX t heap' acc rows' R X.
Proof.
intros Inv AI M K Q Fit Run.
pose proof AI as(Acc & Base & AS).
rewrite ensure_body_exact in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
pose proof(YaSZ s heap acc rows R X AS)as Outer.
pose proof(YAJ en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Yfd X s0 s1 heap rows R out)by exact(YrS X s0 s s1 heap rows R out F1 Inv).
assert(A1:YiX s1 heap acc rows R X)by(change(YiX(Yl s1)heap acc rows R X);rewrite F1;exact AI).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YD1).
assert(K1:Ya s1(strlit "addr")key)by(unfold Ya,s1;rewrite Yrf by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YOj en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(Ya8K _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(YQM en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(YbOu _ _ _ _ Gd)as Fu.
exists heap,rows;split;[lia|split;[intros rec r H;exact H|split;[exact Own|split]]].
+ apply(YrS X s0 s1);[exact Fu|exact I1].
+ lazymatch goal with |-YiX ?T _ _ _ _ _=>change(YiX(Yl T)heap acc rows R X);
replace(Yl T)with(Yl s1)by(rewrite <-Fu;reflexivity)end.
exact A1.
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YOj en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YbxW _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(YlTx X s0 s1 u heap rows R out acc key ptr I1 A1 M1 K1 Q Fit Tail)as(heap' & rows' & Le & Incl & Own & I2 & A2).
exists heap',rows';split;[exact Le|split;[exact Incl|split;[exact Own|split]]].
+ apply(YrS X s0 u);[reflexivity|exact I2].
+ lazymatch goal with |-YiX ?T _ _ _ _ _=>change(YiX(Yl T)heap' acc rows' R X);
replace(Yl T)with(Yl u)by reflexivity end.
exact A2.
Qed.
End QpL.

Module QnS.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition accounts_at {F}(s:state 64 F)(heap acc:word 64)(owns:word 64->N->Prop)(vals:word 64->Prop)(ks ns ord:word 64)half:=
let cap:=2*half in
(YdP s acc ks ns ord(n2w 0)20 24 cap /\Ydj s acc(n2w 0)(n2w 1)cap 24 /\Yd5 s acc /\1<=half /\
aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n heap /\Yvl owns acc 24 ks ns ord cap) \/
(exists pos next,Yvl owns acc 24 ks ns ord cap /\YxL s acc ks ns ord 20 24 cap pos next /\
0<w2n next<=cap /\w2n next=2*w2n pos /\1<=half /\aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n heap /\
YgQ s acc(n2w 20*n2w 8)%w vals).
Lemma YI1 {F}(s:state 64 F)heap acc owns vals:
YYY s heap acc owns vals ->exists ks ns ord half,accounts_at s heap acc owns vals ks ns ord half.
Proof.
intros[(ks & ns & ord & half & A)|((ks & ns & ord & half & pos & next & A) & Rows)];exists ks,ns,ord,half;[left;exact A|right].
destruct A as(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9);exists pos,next;exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9 Rows))))))))).
Qed.
Lemma Y0C {F}(s:state 64 F)heap acc owns vals ks ns ord half:
accounts_at s heap acc owns vals ks ns ord half ->YYY s heap acc owns vals.
Proof.
intros[A|(pos & next & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & Rows)];[left;exists ks,ns,ord,half;exact A|right].
split;[exists ks,ns,ord,half,pos,next;exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8 A9))))))))|exact Rows].
Qed.


Lemma Ya1L {F}(s:state 64 F)heap acc owns vals ks ns ord half:
sourceBase<=w2n acc ->accounts_at s heap acc owns vals ks ns ord half ->
forall c k,Ytq acc ks ns ord(2*half)24 c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n heap /\(forall b n,owns b n ->YS c k b n).
Proof.
intros Base A c k Seg.
assert(Pack:exists pos,YdP s acc ks ns ord pos 20 24(2*half) /\1<=half /\w2n ord+(2*half+1)*8<=w2n heap /\Yvl owns acc 24 ks ns ord(2*half)).
{ destruct A as[(L & _ & _ & Mn & _ & _ & _ & E & Sp)|(pos & next & Sp & ((L & _) & _) & _ & _ & Mn & _ & _ & _ & E & _)];
[exists(n2w 0);exact(conj L(conj Mn(conj E Sp)))|exists pos;exact(conj L(conj Mn(conj E Sp)))]. }
destruct Pack as(pos & L & Mn & E & Sp).
pose proof(table_segments_fit s acc ks ns ord pos 20 24(2*half)heap L E c k Seg)as Fit.
pose proof L as((TR & NR & OR) & KF & KN & _).
split;[unfold Ytq in Seg;unfold sourceBase in Base;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia|].
split;[unfold Ytq in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia|split;[exact Fit|]].
intros b n Ob;destruct(Sp b n Ob)as(H1 & H2 & H3 & H4).
unfold Ytq in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YS in *;lia.
Qed.

 
Lemma Y66 {F}(s t:state 64 F)heap stop acc owns owns' vals vals' ks ns ord half:
accounts_at s heap acc owns vals ks ns ord half ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall c k a,Ytq acc ks ns ord(2*half)24 c k ->YA c k a ->memory t a=memory s a) ->
Yvl owns' acc 24 ks ns ord(2*half) ->(forall v,vals v ->vals' v) ->
accounts_at t stop acc owns' vals' ks ns ord half.
Proof.
intros A Le Dom Be Same Sep' Incl.
assert(Hdr:forall a,w2n acc<=w2n a ->w2n a+8<=w2n acc+88 ->memory t a=memory s a)
by(intros a L H;apply(Same acc 88 a);[left;split;reflexivity|unfold YA;lia]).
destruct A as[(L & Hd & Em & Mn & Ak & An & Ao & E & Sp)|(pos & next & Sp & Ready & Nx & Tw & Mn & Ak & An & Ao & E & Rows)].
- left.
destruct(YiAr s t heap stop acc 20 24 owns ltac:(exists ks,ns,ord,half;exact(conj L(conj Hd(conj Em(conj Mn(conj Ak(conj An(conj Ao(conj E Sp)))))))))Le Dom Hdr)
as(ks' & ns' & ord' & h' & L' & Hd' & Em' & Mn' & Ak' & An' & Ao' & E' & Spx).
assert(Ek:ks'=ks /\ns'=ns /\ord'=ord /\h'=half).
{ pose proof L as(_ & _ & _ & _ & _ & _ & _ & K32 & N40 & _ & O48);pose proof L' as(_ & _ & _ & _ & _ & _ & _ & K32' & N40' & _ & O48').
destruct K32 as[_ A1];destruct K32' as[_ A2];destruct N40 as[_ B1];destruct N40' as[_ B2];destruct O48 as[_ C1];destruct O48' as[_ C2].
destruct(Hd 80 _(or_intror(or_intror(or_introl eq_refl))))as[_ D1];destruct(Hd' 80 _(or_intror(or_intror(or_introl eq_refl))))as[_ D2].
unfold Yj in *;rewrite Hdr in A2,B2,C2,D2 by(rewrite Yq by(pose proof(w2n_lt ns);destruct L as((TR & _) & _);lia);lia).
rewrite A1 in A2;rewrite B1 in B2;rewrite C1 in C2;rewrite D1 in D2.
injection A2 as ->;injection B2 as ->;injection C2 as ->.
apply(f_equal(fun w=>match w with panSem.Word x=>w2n x end))in D2;cbn beta iota in D2.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite !w2n_n2w in D2;change(dimword 64)with 18446744073709551616 in D2.
destruct L as((TR & NR & OR) & _);change(w2n Yy)with 2952790016 in OR.
pose proof L' as((_ & _ & OR') & _);change(w2n Yy)with 2952790016 in OR'.
rewrite !N.mod_small in D2 by lia;lia. }
destruct Ek as(-> & -> & -> & ->);exact(conj L'(conj Hd'(conj Em'(conj Mn'(conj Ak'(conj An'(conj Ao'(conj E' Sep')))))))).
- right;exists pos,next;split;[exact Sep'|].
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(W:YkQ 20)by(left;left;reflexivity).
assert(Ready2:YxL t acc ks ns ord 20 24(2*half)pos next).
{ apply(YaHm s t acc ks ns ord 20 24 3(2*half)pos next Ready ltac:(lia)Ak eq_refl W Dom Be).
intros b len a Seg Cw;exact(Same b len a Seg Cw). }
split;[exact Ready2|repeat split;try assumption;try lia].
pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(Yb5u s acc ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Incl.
assert(C:forall k,k+8<=32 ->memory t(YbJ ns i(n2w k))=memory s(YbJ ns i(n2w k))).
{ intros k Bk;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Same ns((2*half+1)*32));[right;right;left;split;reflexivity|].
unfold YA;rewrite(YqO ns i(n2w k)(2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O.
split;lia. }
apply(Records i v I);unfold Yfa in Tag,Val|-*;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.

Definition YcdN(heap:word 64)(rows:word 64->table_instance->Prop)(R Y:word 64->N->Prop):=
forall b n,Y b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n heap /\(forall b' n',R b' n' ->YS b n b' n') /\
forall rec r,rows rec r ->(forall c k,YV r c k ->YS b n c k) /\YS b n rec 24.
Lemma YcF7 {F} X Y(s0 s:state 64 F)heap rows R out:
Yfd X s0 s heap rows R out ->YcdN heap rows R Y ->Yfd(fun b n=>X b n \/Y b n)s s heap rows R out.
Proof.
intros((G & XS & _) & Reg)W;split;[split;[exact G|split]|exact Reg].
- intros b n[Xb|Yb];[exact(XS b n Xb)|exact(W b n Yb)].
- intros b n a _ _;reflexivity.
Qed.
Lemma YfkN {F} X Y(s0 s1 z:state 64 F)heap rows R out:
Yfd(fun b n=>X b n \/Y b n)s1 z heap rows R out ->frozen X s0 s1 ->Yfd X s0 z heap rows R out.
Proof.
intros((G & XS & Fz) & Reg)F0;split;[split;[exact G|split]|exact Reg].
- intros b n Xb;exact(XS b n(or_introl Xb)).
- intros b n a Xb Ca;rewrite(Fz b n a(or_introl Xb)Ca);exact(F0 b n a Xb Ca).
Qed.




Lemma YcfD b n c k:YS b n c k ->YS c k b n.
Proof. unfold YS;lia. Qed.
Lemma Y6C(owns:word 64->N->Prop)acc ks ns ord cap:
(forall b n,owns b n ->forall c k,Ytq acc ks ns ord cap 24 c k ->YS c k b n) ->Yvl owns acc 24 ks ns ord cap.
Proof.
intros H b n O;unfold Ynz.
split;[apply YcfD,(H b n O);left;split;reflexivity|split;[apply YcfD,(H b n O);right;left;split;reflexivity|split;[apply YcfD,(H b n O);right;right;left;split;reflexivity|apply YcfD,(H b n O);right;right;right;split;reflexivity]]].
Qed.
Example write_lookup_keeps_accounts:keeps_key(strlit "bal_accounts")YgW YSR=true.
Proof. vm_compute;reflexivity. Qed.

 



Example remove_keeps_accounts:keeps_key(strlit "bal_accounts")YgW(Yh guestFn_remove_storage_write)=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem YdfK {F} X(s0 s z:state 64 F)heap rows R out acc key slot idx ret:
Yfd X s0 s heap rows R out ->YiX s heap acc rows R X ->mapped s ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
evaluate(Yh guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->
Yfd X s0 z heap rows R out /\YiX z heap acc rows R X.
Proof.
intros Inv(Acc & Base & AS)M K SL I Run.
destruct(YI1 _ _ _ _ _ AS)as(ks & ns & ord & half & AT).
set(Y:=Ytq acc ks ns ord(2*half)24).
assert(W:YcdN heap rows R Y).
{ intros c k Seg;destruct(Ya1L s heap acc _ _ ks ns ord half Base AT c k Seg)as(C1 & C2 & C3 & Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(YcF7 X Y s0 s heap rows R out Inv W)as Inv'.
pose proof(YlTC _ s s z rows heap R out acc key slot idx ret Inv' M Acc(YaSZ s heap acc rows R X AS)K SL I Run)as I4.
pose proof Inv as((_ & _ & Fz) & _).
pose proof I4 as((_ & XS4 & Fz4) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
split;[exact(YfkN X Y s0 s z heap rows R out I4 Fz)|].
destruct accounts_key_preserved as(Entries & Good).
pose proof(Yao(strlit "bal_accounts")YgW Entries(Yh guestFn_remove_storage_write,s)(proj1 M)remove_keeps_accounts _ _ Run)as GA.
split;[rewrite GA;exact Acc|split;[exact Base|]].
apply(Y0C _ _ _ _ _ ks ns ord half).
apply(Y66 s z heap heap acc _ _ _ _ ks ns ord half AT(N.le_refl _)Dom Be);[intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca)| |intros v H;exact H].
destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sp)|(pos & next & Sp & _)];exact Sp.
Qed.
End QnS.

Module Qac1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhO QiW Qcg QmM QdF Qac Qfo Qei Qaf QN QT QJ Qaa.

Definition YaiU :=
[strlit "idx_start_storage";strlit "add_storage_write";strlit "remove_storage_write"].
Definition YauL := [strlit "htab_item";strlit "u256_eq"].
Definition Yaz1 f :=
(Yvy YauL f ||
Yvy YaiU f)%bool.




Lemma YhRu {F} root(start:state 64 F)P :
code start=Yi ->
YwI root start P(Yvy YaiU) ->
YwI root start P Yaz1.
Proof.
intros Code Writes f vs cmd ls rt IsCall Lookup on off result At Exec Kept.
unfold Yaz1 in IsCall.
apply Bool.orb_true_iff in IsCall as[Read|Write].
2:{ exact(Writes f vs cmd ls rt Write Lookup on off result At Exec Kept). }
unfold Yvy in Read.
apply existsb_exists in Read as(name & Listed & Name).
apply bool_decide_spec in Name;subst name.
change(List.In f[strlit "htab_item";strlit "u256_eq"])in Listed.
assert(Frame:Yl off=Yl on);[|now rewrite Frame].
destruct Listed as[<-|[<-|[]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item).
exact(YIJ(Yh guestFn_htab_item)eq_refl on off _
(YN _ _ Code _ _ At)Exec).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq).
exact(YIJ(Yh guestFn_u256_eq)eq_refl on off _
(YN _ _ Code _ _ At)Exec).
Qed.
End Qac1.

Module Qalt.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Open Scope N_scope.
Local Opaque evaluate Yi.

 



Example add_decl:exists ps sh,FLOOKUP Yi(strlit "add_storage_write")=Some(ps,(Yh guestFn_add_storage_write,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Example remove_decl_full:exists ps sh,FLOOKUP Yi(strlit "remove_storage_write")=Some(ps,(Yh guestFn_remove_storage_write,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.

 



 
End Qalt.

Module Qakc.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Open Scope N_scope.
Local Opaque evaluate Yi.

Section U256Steps.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).

 
Theorem YhsH(s t:state 64 F)rows heap R out b len lo n:
Yfd X s0 s heap rows R out ->R b len ->len<>24 ->w2n b<=lo ->lo+n<=w2n b+len ->
memaddrs t=memaddrs s ->be t=be s ->globals t=globals s ->(forall x,Ylg lo n x ->memory t x=memory s x) ->
Yfd X s0 t heap rows R out.
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit)Rb Len Lo Hi Dom Endian Glob Same.
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Heads:forall l,R l 24 ->forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w).
{ intros l Rl off I;apply Same.
destruct(Below l 24 Rl)as(_ & _ & L3).
assert(Off:w2n(l+n2w off)%w=w2n l+off)by(apply Ya4L;[cbn in I;lia|change(dimword 64)with 18446744073709551616;lia]).
destruct(Disj l 24 b len Rl Rb)as[(_ & E)|Ap];[congruence|].
unfold Ylg,YS in *;rewrite Off;cbn in I;lia. }
split;[|split;[exact Below|split;[|split;[exact Disj|split;[|split;[exact Ro|split;[unfold Yo;rewrite Glob;exact Hp|split;[exact Al|exact Limit]]]]]]]].
- apply(YfkP X s0 s t heap heap rows R R State(N.le_refl _)Dom Endian(fun _ _ H=>H)(fun _ _ H=>or_introl H)).
intros x Bx Out;apply Same;pose proof(Out b len Rb)as O;unfold outside_bytes,Ylg in *;lia.
- intros l d u c Rl Sl;apply(Data l d u c Rl).
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(Ya9n t s out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off I;symmetry;exact(Heads l Rl off I).
- intros l Rl;destruct(Formed l Rl)as(d & u & c & Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(Ya9n s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
exact(Heads l Rl).
Qed.

Theorem YhsL(s u:state 64 F)rows heap R out l idx nv ret:
Yfd X s0 s heap rows R out ->mapped s ->R l 24 ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
evaluate(YcF3,s)=(Some(panSem.Return ret),u) ->
exists stop R',w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\Yfd X s0 u stop rows R' out.
Proof.
intros Inv M Rl L I V Shp Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z2 & u6 & Args & Look & Body & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Me:mapped en)by exact M.
assert(Ie:Yfd X s0 en heap rows R out)by(apply(YrS X s0 s);[reflexivity|exact Inv]).
destruct(YhsI X s0 en z2 rows heap R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)
as(stop & base & slots & ptr & -> & Grow & Inv2 & Rb & Start & End & Slots & Incl).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in *.
assert(I6:Yfd X s0 s6 stop rows(YaSv R heap base slots)out)by(apply(YrS X s0 z2);[reflexivity|exact Inv2]).
assert(He:Ya s6(strlit "e")ptr)by(unfold Ya,s6;apply YD1).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some nv)by(unfold s6;rewrite Yrf by discriminate;exact V).
clearbody s6.
destruct(YaB(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Tail)as(u7 & Store & Ret).
assert(A:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(Ybc s6(strlit "e")ptr(n2w 8)He).
pose proof I6 as(_ & Below6 & _).
destruct(Below6 base(slots*40)Rb)as(_ & _ & B3).
pose proof(w2n_lt stop)as HS.
assert(Width:forall w,eval s6(Var Local(strlit "new_value"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s6)(strlit "new_value")=Some w)in Read.
rewrite V6 in Read;injection Read as <-.
pose proof(length_flatten_eq_size_of_shape nv ltac:(rewrite Shp;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shp;reflexivity. }
destruct(YKr _ _ s6 u7 None(ptr+n2w 8)%w 32 A ltac:(rewrite Yq by lia;lia)Width Store)as(GlobS & Other).
destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
pose proof(proj2(Ybi _ _ _ _ Store))as Glob.
assert(P8:w2n(ptr+n2w 8)%w=w2n ptr+8)by(rewrite Yq by lia;reflexivity).
pose proof(YhsH s6 u7 rows stop _ out base(slots*40)(w2n(ptr+n2w 8)%w)32 I6 Rb ltac:(lia)ltac:(lia)ltac:(lia)Dom Endian Glob Other)as I7.
rewrite(return_state _ _ _ _ Ret).
exists stop,(YaSv R heap base slots);split;[exact Grow|split;[exact Incl|]].
apply(YrS X s0 u7);[reflexivity|exact I7].
Qed.

Theorem YlTE(s z:state 64 F)rows rec0 r heap R out key idx nv ret:
let tab:=Yv r in
Yfd X s0 s heap rows R out ->rows rec0 r ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
Yoi tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(Qar.table_stride r)key 32 ->
evaluate(YSR,s)=(Some(panSem.Return ret),z) ->
exists stop R' r',w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\Yv r'=tab /\Yfd X s0 z stop(Y1V rows rec0 r')R' out.
Proof.
intros tab Inv H0 M T K I V Shp Rel Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yfd X s0 en heap rows R out)by(apply(YrS X s0 s);[reflexivity|exact Inv]).
pose proof(YAJ en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YD1).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yrf by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0 & u2 & E0 & Run2 & ->);cbn[eval]in E0;injection E0 as <-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in *.
assert(F2:Yl s2=Yl s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:Yfd X s0 s2 heap rows R out)by(apply(YrS X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite Yrf by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply YD1).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)
by(intros k Nm Nl;unfold s2;rewrite Yrf by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(YaB Ycei YcF3 _ _ _ eq_refl Run2)as(u3 & Choice & Up).
unfold Ycei in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[QXE.loc]in Choice.
destruct(YOj en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3 & _ & _ & _ & _ & _ & C3 & _).
assert(T2:Ya s2(strlit "t")tab)by(unfold Ya;rewrite Os2 by discriminate;exact T).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya;rewrite Os2 by discriminate;exact K).
destruct(YlTF X s0 s2 u3 rows rec0 r heap R out key I2 H0 M2 T2 K2 Rel Choice)
as(stop1 & R1 & r1 & Grow1 & Incl1 & Addr1 & I3 & Rh & Lu3 & Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
destruct(YhsL u3 u2(Y1V rows rec0 r1)stop1 R1 out heap idx nv ret I3 M3 Rh Lu3 Iu3 Vu3 Shp Up)as(stop & R' & Grow & Incl & I4).
exists stop,R',r1;split;[lia|split;[intros b' len' H;exact(Incl _ _(Incl1 _ _ H))|split;[exact Addr1|]]].
apply(YrS X s0 u2);[reflexivity|exact I4].
-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))
by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as <-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:Ywi en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(YaCd en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YQM en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in *.
assert(I3:Yfd X s0 s3 heap rows R out)by(apply(YrS X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply YD1).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite Yrf,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite Yrf,Os2 by discriminate;exact V).
clearbody s3.
destruct(YhsL s3 u2 rows heap R out x idx nv ret I3 M3 Rx Lu3 Iu3 Vu3 Shp Up)as(stop & R' & Grow & Incl & I4).
exists stop,R',r;split;[exact Grow|split;[exact Incl|split;[reflexivity|]]].
apply(YrS X s0 u2);[reflexivity|exact(YhsO X s0 _ _ _ _ _ rec0 r I4 H0)].
Qed.
End U256Steps.
End Qakc.

Module Qagu.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Lemma YfkO {F} X(s0 s:state 64 F)heap rows R out rec r key:
Yfd X s0 s heap rows R out ->rows rec r ->
(forall a,Yct key 32 a ->exists b n,X b n /\YA b n a) ->
Yoi(Yv r)heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcT(table_arrays_at r))(Qar.table_stride r)key 32.
Proof.
intros(((Rows & _) & XS & _) & (_ & _ & _ & _ & _ & _ & _ & Limit))H Q.
destruct(Rows rec r H)as(_ & _ & (B32 & Row & _ & _) & _).
pose proof Row as((_ & _ & Wide & (_ & Aks & _ & _ & End & pos & next & live & slots & Lay & _)) & _).
pose proof Lay as((TR & NR & OR) & KF & KN & _).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR,Limit.
assert(Cell:forall a,Yct key 32 a ->w2n a+8<=w2n heap /\forall c k,YV r c k ->Yu4 a c k).
{ intros a Qa;destruct(Q a Qa)as(b & n & Xb & Ca);destruct(XS b n Xb)as(B1 & B2 & B3 & _ & Rw);destruct(Rw rec r H)as(Sg & _).
split;[unfold YA in Ca;lia|intros c k Seg;pose proof(Sg c k Seg)as Ap;unfold YS,YA,Yu4 in *;lia]. }
apply aligned_iff in Aks.
assert(Q0:Yct key 32(byte_align(byte_offset key 0)))by(exists 0;split;[lia|reflexivity]).
assert(W0:w2n(byte_align(byte_offset key 0))=w2n key/8*8).
{ unfold byte_align;rewrite w2n_align,Yzo by(pose proof(w2n_lt key);lia);rewrite N.add_0_r;reflexivity. }
destruct(Cell _ Q0)as(K8 & _);rewrite W0 in K8.
assert(Kd:w2n key<w2n key/8*8+8)by(pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.mod_lt(w2n key)8 ltac:(lia));lia).
assert(Fit:w2n key+32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Wj:forall j,j<32 ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8)by(intros j J;exact(Ynn key 32 j Fit J)).
assert(Top:w2n key+32<=w2n heap).
{ assert(Q31:Yct key 32(byte_align(byte_offset key 31)))by(exists 31;split;[lia|reflexivity]).
destruct(Cell _ Q31)as(T8 & _);rewrite Wj in T8 by lia.
pose proof(N.div_mod(w2n key+31)8 ltac:(lia));pose proof(N.mod_lt(w2n key+31)8 ltac:(lia));lia. }
split;[intros a Qa;destruct(Cell a Qa)as(A8 & Out);split;[exact A8|exact(Out _ 88(or_introl(conj eq_refl eq_refl)))]|split;[exact Top|split]].
- set(len:=(YcT(table_arrays_at r)+1)*Qar.table_stride r)in *.
set(ks:=array_keys(table_arrays_at r))in *.
change(w2n ks mod 2^3=0)in Aks;change(2^3)with 8 in Aks.
assert(Lm:len mod 8=0).
{ unfold len,Qar.table_stride;rewrite N.mul_comm,<-N.mul_assoc,N.mul_comm,N.Div0.mod_mul;reflexivity. }
assert(Lp:0<len)by(unfold len;unfold Qar.table_stride in *;nia).
destruct(classical_dec(w2n key+32<=w2n ks \/w2n ks+len<=w2n key))as[Ok|Bad];[exact Ok|exfalso].
destruct(N.le_gt_cases(w2n ks)(w2n key))as[Lo|Hi].
+ destruct(Cell _ Q0)as(_ & Out);pose proof(Out ks len(or_intror(or_introl(conj eq_refl eq_refl))))as O;unfold Yu4 in O.
rewrite W0 in O.
pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.mod_lt(w2n key)8 ltac:(lia)).
pose proof(N.div_mod(w2n ks)8 ltac:(lia));pose proof(N.div_mod len 8 ltac:(lia)).
assert(D1:w2n ks/8<=w2n key/8)by(apply N.Div0.div_le_mono;lia).
assert(D3:(w2n ks+len)/8=w2n ks/8+len/8).
{ replace(w2n ks+len)with((w2n ks/8+len/8)*8)by lia;rewrite N.div_mul by lia;reflexivity. }
lia.
+ set(j:=w2n ks-w2n key).
assert(J:j<32)by(unfold j;lia).
assert(Wq:Yct key 32(byte_align(byte_offset key j)))by(exists j;split;[exact J|reflexivity]).
destruct(Cell _ Wq)as(_ & Out);pose proof(Out ks len(or_intror(or_introl(conj eq_refl eq_refl))))as O;unfold Yu4 in O.
rewrite Wj in O by exact J;unfold j in O.
replace(w2n key+(w2n ks-w2n key))with(w2n ks)in O by lia.
pose proof(N.div_mod(w2n ks)8 ltac:(lia));lia.
- intros a Qa;destruct(Cell a Qa)as(_ & Out).
split;[exact(Out _ 88(or_introl(conj eq_refl eq_refl)))|split;[exact(Out _ _(or_intror(or_introl(conj eq_refl eq_refl))))|split;[exact(Out _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))|exact(Out _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))]]].
Qed.

Theorem Yd6y {F} X(s0 s z:state 64 F)heap rows R out acc key slot idx nv ret:
Yfd X s0 s heap rows R out ->YiX s heap acc rows R X ->mapped s ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,Yct key 20 a ->exists b n,X b n /\YA b n a) ->w2n key+20<=dimword 64 ->
(forall a,Yct slot 32 a ->exists b n,X b n /\YA b n a) ->
evaluate(Yh guestFn_add_storage_write,s)=(Some(panSem.Return ret),z) ->
exists heap' rows' R',w2n heap<=w2n heap' /\(forall b n,R b n ->R' b n) /\(forall rec,(exists r,rows rec r) ->exists r,rows' rec r) /\
Yfd X s0 z heap' rows' R' out /\YiX z heap' acc rows' R' X.
Proof.
intros Inv AI M K SL I V Shp QK FitK QS Run.
rewrite write_body_shape in Run;cbv[QXE.loc]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Call1 & Tail & ->).
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct val as[[w]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Ien:Yfd X s0 en heap rows R out)by exact(YrS X s0 s en heap rows R out eq_refl Inv).
assert(Aen:YiX en heap acc rows R X)by(change(YiX(Yl en)heap acc rows R X);exact AI).
destruct(YlTw X s0 en z1 heap rows R out acc key w Ien Aen M eq_refl QK FitK Call1)as(heap1 & rows1 & Le1 & Inc1 & (r & Hr) & I1 & A1).
lazymatch type of Tail with evaluate(_,?x)=_=>set(s2:=x)in * end.
assert(I2:Yfd X s0 s2 heap1 rows1 R out)by exact(YrS X s0 z1 s2 heap1 rows1 R out eq_refl I1).
assert(A2:YiX s2 heap1 acc rows1 R X)by(change(YiX(Yl s2)heap1 acc rows1 R X);exact A1).
assert(Ad2:FLOOKUP(locals s2)(strlit "ad")=Some(ValWord w))by(unfold s2;apply YD1).
assert(Os2:forall k,k<>strlit "ad" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s2;rewrite Yrf by exact Nk;reflexivity).
assert(M2:mapped s2)by(split;[change(code z1=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ Call1))))))));exact(proj1 M)|
change(memaddrs z1=ordinaryDomain);rewrite(proj1(evaluate_invariants _ _ _ _ Call1));exact(proj2 M)]).
clearbody s2.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv & last & Read & Rest & ->).
pose proof I2 as(((Rows2 & _) & _ & _) & _);destruct(Rows2 w r Hr)as(Gr & Mr & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite Ad2 in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read.
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as <-.
set(s3:=set_var(strlit "t")(Val(Word(Yv r)))s2)in *.
assert(I3:Yfd X s0 s3 heap1 rows1 R out)by exact(YrS X s0 s2 s3 heap1 rows1 R out eq_refl I2).
assert(A3:YiX s3 heap1 acc rows1 R X)by(change(YiX(Yl s3)heap1 acc rows1 R X);exact A2).
assert(M3:mapped s3)by exact M2.
assert(T3:Ya s3(strlit "t")(Yv r))by(unfold Ya,s3;apply YD1).
assert(K3:Ya s3(strlit "slot")slot)by(unfold Ya,s3;rewrite Yrf,Os2 by discriminate;exact SL).
assert(Id3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite Yrf,Os2 by discriminate;exact I).
assert(V3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite Yrf,Os2 by discriminate;exact V).
clearbody s3.
destruct A3 as(Acc3 & Base3 & AS3);destruct(YI1 _ _ _ _ _ AS3)as(ks & ns & ord & half & AT).
set(Y:=Ytq acc ks ns ord(2*half)24).
assert(W:YcdN heap1 rows1 R Y).
{ intros c k Seg;destruct(Ya1L s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(C1 & C2 & C3 & Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(YcF7 X Y s0 s3 heap1 rows1 R out I3 W)as I3'.
pose proof(YfkO _ s3 s3 heap1 rows1 R out w r slot I3' Hr
ltac:(intros a Qa;destruct(QS a Qa)as(b0 & n0 & Xb & Ca);exists b0,n0;split;[left;exact Xb|exact Ca]))as Rel.
destruct(YlTE _ s3 s3 last rows1 w r heap1 R out slot idx nv ret I3' Hr M3 T3 K3 Id3 V3 Shp Rel Rest)
as(stop & R' & r' & Le & InclR & Addr & I4).
pose proof I3 as((_ & _ & Fz3) & _).
pose proof I4 as((_ & XS4 & Fz4) & _).
pose proof(YfkN X Y s0 s3 last stop _ R' out I4 Fz3)as I5.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom4 & _ & Be4 & _).
set(rows2:=Y1V rows1 w r')in *.
assert(AT4:accounts_at last stop acc(Yuv rows2 R' X)(YE3 rows2)ks ns ord half).
{ apply(Y66 s3 last heap1 stop acc _ _ _ _ ks ns ord half AT Le Dom4 Be4).
- intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca).
- apply Y6C;intros b0 n0 O c k Seg.
destruct(XS4 c k(or_intror Seg))as(_ & _ & _ & ApR & ApRows).
destruct O as[Rb|[Xb|(rec & q & H & [S'|(-> & ->)])]].
+ exact(ApR b0 n0 Rb).
+ destruct(Ya1L s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(_ & _ & _ & Ap);exact(Ap b0 n0(or_intror(or_introl Xb))).
+ exact(proj1(ApRows rec q H)b0 n0 S').
+ exact(proj2(ApRows rec q H)).
- intros v(q & Hq);destruct(classical_dec(v=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact Hq]]. }
destruct accounts_key_preserved as(Entries & Good).
pose proof(Yao(strlit "bal_accounts")YgW Entries(YSR,s3)(proj1 M3)write_lookup_keeps_accounts _ _ Rest)as GA.
exists stop,rows2,R';split;[lia|split;[exact InclR|split]].
- intros rec(q & Hq);destruct(classical_dec(rec=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact(Inc1 rec q Hq)]].
- split.
+ apply(YrS X s0 last);[reflexivity|exact I5].
+ assert(AI4:YiX last stop acc rows2 R' X)by(split;[rewrite GA;exact Acc3|split;[exact Base3|exact(Y0C _ _ _ _ _ _ _ _ _ AT4)]]).
lazymatch goal with |-YiX ?T _ _ _ _ _=>change(YiX(Yl T)stop acc rows2 R' X);
replace(Yl T)with(Yl last)by reflexivity end.
exact AI4.
Qed.
End Qagu.
