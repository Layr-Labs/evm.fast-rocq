From Candidate Require Import ProofBatch0002 ProofBatch0009 ProofBatch0007 ProofBatch0000 ProofBatch0012 ProofBatch0039 ProofBatch0023 ProofBatch0025 ProofBatch0036 ProofBatch0035 ProofBatch0026 ProofBatch0022 ProofBatch0013 ProofBatch0003 ProofBatch0010 ProofBatch0001 ProofBatch0028 ProofBatch0029 ProofBatch0011 ProofBatch0014 ProofBatch0038 ProofBatch0037 ProofBatch0032 ProofBatch0006 ProofBatch0005 ProofBatch0004 ProofBatch0008 ProofBatch0021 ProofBatch0020 ProofBatch0018 ProofBatch0017 ProofBatch0024 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0034.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.
Module QPf.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Definition YbkQ:list(exp 64):=[Var Local(strlit "dst");RField 1(Var Local(strlit "s"));RField 2(Var Local(strlit "s"))].
Definition YHk:prog 64:=Call(Some(None,None))(strlit "htab_set")YbkQ.
Definition YbkR(xs:list(exp 64)):=match xs with|[Var Local d;RField i(Var Local x);RField j(Var Local y)] =>bool_decide(d=strlit "dst" /\ i=1/\ x=strlit "s" /\ j=2/\ y=strlit "s")
|_=>false end.
Lemma YbkS xs:YbkR xs=true ->xs=YbkQ.
Proof.
destruct xs as[|a[|b[|c[|z zs]]]];try discriminate;destruct a;try discriminate;destruct v;try discriminate;destruct b;try discriminate;destruct b;try discriminate;destruct v;try discriminate;destruct c;try discriminate;destruct c;try discriminate;destruct v;try discriminate.
cbn[YbkR];intro H;apply bool_decide_spec in H as[-> [-> [-> [-> ->]]]];reflexivity.
Qed.
Definition YbkT(p:prog 64):=match p with|Call(Some(None,None))f xs=>YIS f&&negb(YbkR xs)
|Call _ f _|DecCall _ _ f _ _=>YIS f|_=>false end.
Example union_set_arguments_checked:forallb(YaG YbkT YbkL)(functions guestAst)=true/\
excludes_site YbkT YbkL union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YbkU p args:YN p(strlit "htab_set")args ->YbkT p=false ->p=YHk/\ args=YbkQ.
Proof.
destruct p;cbn[YN];try contradiction;intros[-> ->]Safe.
- destruct o as[[[[k nm]|][h|]]|];cbn[YbkT YIS]in Safe;try discriminate Safe.
change(negb(YbkR args)=false)in Safe.
apply negb_false_iff,YbkS in Safe;subst;auto.
- discriminate Safe.
Qed.
Local Opaque evaluate Yh.
Theorem YbkV {F} (start entry:state 64 F)tab:code start=Yh ->Ya start(strlit "dst")tab ->reached union_body start setter entry ->exists caller key val,reached union_body start YHk caller/\
Ya entry(strlit "t")tab/\Ya entry(strlit "key")key/\Ya entry(strlit "value")val/\
eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\
Yl entry=Yl caller.
Proof.
intros Code Dst Reach.
destruct(Yf2 YFT(fun _=>false)YIS(proj1 setter_incoming_checked)
(proj2 setter_incoming_checked)union_body start entry setter Code eq_refl eq_refl Reach eq_refl)as(site&caller&At&Edge& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
destruct(YbkU site args Here(YaU _ _(proj1 union_set_arguments_checked)_ _ _ _ Code(proj2 union_set_arguments_checked)At))as[-> ->].
pose proof(YbkI YbkJ YbkL(strlit "dst")union_body start(proj1 union_local_checked)Code(proj2 union_local_checked)_ _ At eq_refl)as Pres.
destruct Enter as(vals&Args&Lookup&Clock);rewrite(YP _ _ Code _ _ At)in Lookup.
destruct(Y0y vals ls rt Lookup)as(d&key&val& -> &T&K&V).
assert(D:eval caller(Var Local(strlit "dst"))=Some(ValWord tab)).
{ change(FLOOKUP(locals caller)(strlit "dst")=Some(ValWord tab));rewrite Pres;exact Dst. }
cbn[YbkQ extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval caller(RField 1(Var Local(strlit "s"))))eqn:Key;[|discriminate Args].
destruct(eval caller(RField 2(Var Local(strlit "s"))))eqn:Val;[|discriminate Args].
cbn in Args;injection Args as<- -> ->. exists caller,key,val;repeat split;assumption.
Qed.
End QPf.
Module QaE2.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG QcP QgE QaT Qfe Qa4 Qc5 Qaa.
Fixpoint scope_route(ds:list lexical_edge)(mark:prog 64->bool)(scope:prog 64):Prop:=match ds with[]=>True|_::rest=>let m:=YNY rest mark in
excludes_site(YhY m(Yi4 m))(fun _=>true)scope=true/\m scope=false/\
scope_route rest mark scope end.
Theorem YbkW {F} ds mark body goal scope(initial start last:state 64 F):unique_route ds mark body goal ->scope_route ds mark scope ->code initial=Yh ->reached QG.entry_call initial scope start ->reached scope start goal last ->exists entry,reached scope start body entry/\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H Scope C Enter R.
- destruct H as[->_];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route]in H;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(((D&P) &Only&_&_) &Tail).
destruct Scope as(Allowed&Off&Rest).
destruct(IH b Tail Rest C Enter R)as(u&At&Steps).
pose proof(YP _ _ C _ _ Enter)as Code.
destruct(Yf2 _ _ _ D P scope start u b Code Allowed Off At(YbQg _ _ _ _ Tail))as(parent&x&Site&Run& [Match|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _ C(Yn _ _ _ _ _ _ Enter Site)Match)as In.
rewrite Only in In;destruct In as[<-|[]]. exists x;split;[exact Site|exists b,u;auto].
Qed.
End QaE2.
Module QaE3.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG.
Local Abbreviation item_body:= (Yi guestFn_htab_item).
Definition YBR:=match Yi guestFn_htab_union_into with|Dec _ _ _(Dec _ _ _(Seq(While _ b)_))=>b|_=>Skip end.
Definition YbkX:=[binding_tail;seq_first;conditional_yes].
Definition YbkY(p:prog 64):=match p with|Call(Some(None,None))f args=>YIS f&&YbkR args|_=>false end.
Example item_write_route:unique_route YbkX YbkY YBR YHk.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YKX:=match YBR with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition item_if:=match YKX with Seq b _=>b|_=>Skip end.
Definition item_guard:=match item_if with If g _ _=>g|_=>Const(n2w 0)end.
Definition YbkZ:=match YKX with Seq _ a=>a|_=>Skip end.
Lemma Ybka:YBR=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")]YKX.
Proof. reflexivity. Qed.
Lemma Ybkb:YKX=Seq item_if YbkZ.
Proof. reflexivity. Qed.
Lemma guard_shape:item_if=If item_guard YHk Skip.
Proof. reflexivity. Qed.
Example item_decl:FLOOKUP Yh(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(item_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh evaluate.
Import QaE2.
Theorem Ybkc {F} scope(initial start caller:state 64 F)key:code initial=Yh ->reached QG.entry_call initial scope start ->scope_route YbkX YbkY scope ->reached scope start YHk caller ->eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) ->exists x entry finish ret, (exists ls rt,QJ.entry_call x(strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")]item_body ls rt/\ entry=set_locals ls(dec_clock x)) /\
reached scope start YBR x/\
reached scope start item_body entry/\
evaluate(item_body,entry)=(Some(panSem.Return ret),finish) /\
caller=set_var(strlit "s")ret(set_locals(locals x)finish) /\
(exists flag,eval caller item_guard=Some(ValWord flag) /\ flag<>n2w 0).
Proof.
intros C0 Entered Scope At Key;pose proof(YP _ _ C0 _ _ Entered)as Code.
destruct(YbkW _ _ _ _ _ _ _ _ item_write_route Scope C0 Entered At)as(x&X&p&y&A&Bind&q&z&B&SeqStep&u&last&C&IfStep&Id&End).
change(Some YKX=Some p)in A;injection A as<-.
change(Some item_if=Some q)in B;injection B as<-.
change(Some YHk=Some u)in C;injection C as<-;subst last.
rewrite guard_shape in IfStep;inversion IfStep;subst.
rewrite Ybkb in SeqStep;inversion SeqStep;subst.
rewrite Ybka in Bind;inversion Bind;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YP _ _ Code _ _ X),item_decl in Look;destruct(_&&_)%bool in Look;discriminate Look end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as Enter;destruct H as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YP _ _ Code _ _ X),item_decl in Look;destruct(_&&_)%bool in Look;[injection Look as Eq EqLs EqSh;subst body|discriminate Look]end.
exists x,(set_locals ls(dec_clock x)),u,val;split;[do 2 eexists;split;[exact Enter|reflexivity]|].
split;[exact X|split;[eapply reached_child;[exact X|rewrite Ybka;eapply bound_run;exact Enter]|]].
split;[exact H9|split;[reflexivity|exists w;split;[exact H5|]]].
intro Z;subst w;discriminate H4.
Qed.
End QaE3.
Module QaE4.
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
Import QU QN QT QZ Qac Qaw Qef QaH Qbc Qos QaY QgQ.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation item_body:= (Yi guestFn_htab_item).
Definition Ybkd:=match item_body with Seq _ q=>q|_=>Skip end.
Definition Ybke:exp 64:=Op Add[YeB 48;Panop Mul[Var Local(strlit "ordinal");Const(n2w 8)]].
Lemma Ybkf {F} (s:state 64 F)tab ord index leaf:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yan s tab 48 ord ->memory s(Yfq ord index)=Word leaf ->forall v,eval s(panLang.Load One Ybke)=Some v ->v=ValWord leaf.
Proof.
intros T I[D O]Cell v L.
pose proof(Ydj s tab 48 ord T D O)as Read.
assert(A:eval s Ybke=Some(ValWord(Yfq ord index))).
{ unfold Ybke;cbn[eval extra.OPT_MMAP];rewrite Read,I.
change(Some(ValWord(ord+((index*n2w 8)+n2w 0))%w)=Some(ValWord(Yfq ord index)));rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f is_wf_shape]in L.
destruct(classical_dec _)in L;[rewrite Cell in L;injection L as<-;reflexivity|discriminate L].
Qed.
Theorem Ybkg {F} (s t:state 64 F)tab keys stride ord index leaf ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yan s tab 32 keys ->Yan s tab 8 stride ->Yan s tab 48 ord ->memory s(Yfq ord index)=Word leaf ->evaluate(Ybkd,s)=(Some(panSem.Return ret),t) ->exists v,ret=panSem.RStruct[ValWord(n2w 1);ValWord(keys+leaf*stride)%w;v].
Proof.
intros T I[KD KC] [SD SC]O Cell Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vl&u&L&E& ->).
change(eval s(panLang.Load One Ybke)=Some vl)in L.
pose proof(Ybkf _ _ _ _ _ T I O Cell vl L)as ->.
set(a:=set_var(strlit "leaf")(ValWord leaf)s)in*.
assert(Ta:Ya a(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ E)as(vs&u2&S&E2& ->).
change(eval a(YeB 8)=Some vs)in S.
rewrite(Ydj a tab 8 stride Ta SD SC)in S;injection S as<-.
set(b:=set_var(strlit "stride")(ValWord stride)a)in*.
assert(Tb:Ya b(strlit "t")tab)by(apply Yat;[discriminate|exact Ta]).
assert(Lb:Ya b(strlit "leaf")leaf)by(apply Yat;[discriminate|apply YaS]).
assert(Sb:Ya b(strlit "stride")stride)by apply YaS.
destruct(returned_decl _ _ _ _ _ _ _ E2)as(vk&u3&K&E3& ->).
change(eval b(Op Add[YeB 32;Panop Mul[Var Local(strlit "leaf");Var Local(strlit "stride")]])=Some vk)in K.
cbn[eval extra.OPT_MMAP]in K;rewrite(Ydj b tab 32 keys Tb KD KC),Lb,Sb in K.
change(Some(ValWord(keys+((leaf*stride)+n2w 0))%w)=Some vk)in K;rewrite(proj1 WORD_ADD_0)in K;injection K as<-.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(v&u4&V&R& ->).
rewrite evaluate_eqn in R;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_)in R;[injection R as<- _|discriminate R].
exists v;reflexivity.
Qed.
Definition Ybkh:=Cmp NotLower(Var Local(strlit "ordinal")) (YeB 24).
Definition empty_item:panSem.v 64:=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)].
Definition Ybki:prog 64:=panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)]).
Theorem Ybkj {F} (s t:state 64 F)tab index count ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yan s tab 24 count ->evaluate(item_body,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/ (w2n index<w2n count/\evaluate(Ybkd,s)=(Some(panSem.Return ret),t)).
Proof.
intros T I[D C]E;change(evaluate(Seq(If Ybkh Ybki Skip)Ybkd,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
unfold Ybkh in E;cbn[evaluate_body eval]in E;rewrite I,(Ydj _ _ _ _ T D C)in E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n index)(w2n count))as[In|Out];cbn[negb]in E.
- change(evaluate(Ybkd,s)=(Some(panSem.Return ret),t))in E||idtac.
rewrite ?(evaluate_eqn Skip)in E;right;auto.
- change(evaluate(Ybki,s)=(Some(panSem.Return ret),t))in E||idtac.
rewrite ?(evaluate_eqn Ybki)in E;cbn[Ybki evaluate_body eval extra.OPT_MMAP]in E.
change((Some(panSem.Return empty_item),empty_locals s)=(Some(panSem.Return ret),t))in E.
injection E as<- _;left;reflexivity.
Qed.
End QaE4.
Module QmN.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU.
Import list.
Import asm.
Import QbB QaE3 QaE2 QPf QG QaE4 Qaa.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation item_body:= (Yi guestFn_htab_item).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Definition Ybkk(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "htab_item")|_=>false end.
Example item_scope_layout:scope_route YbkX YbkY union_body/\
forallb(YaG Ybkk YbkL)(functions guestAst)=true/\
local_path_check(strlit "src")YbkL union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh.
Lemma Ybkl {F} (x:state 64 F)ls rt src:code x=Yh ->Ya x(strlit "src")src ->QJ.entry_call x(strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")]item_body ls rt ->exists i,FLOOKUP ls(strlit "t")=Some(ValWord src) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C Src(vals&Args&Look&Clock);cbn[extra.OPT_MMAP eval]in Args;rewrite Src in Args.
destruct(FLOOKUP(locals x)(strlit "i"))as[v|]eqn:Idx in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_&&_)%bool eqn:Good in Look;[|discriminate Look].
injection Look as<- <-;apply andb_true_iff in Good as(_&Sh);apply bool_decide_spec in Sh.
inversion Sh;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of v|- _=>destruct(Yfh v(eq_sym H))as(i& ->)end.
eexists;split;reflexivity.
Qed.
End QmN.
Module Qma.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU.
Import list.
Import asm.
Import QbB QaE3 QaE2 QPf QG QaE4 Qaa.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation item_body:= (Yi guestFn_htab_item).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QmN QZ Qaw Qef QaH.
Local Opaque evaluate Yh.
Definition Ybkm {F} (s:state 64 F)tab(accept:word 64 ->Prop) :=exists count,Yan s tab 24 count/\ forall index,w2n index<w2n count ->exists keys stride ord leaf,Yan s tab 32 keys/\Yan s tab 8 stride/\
Yan s tab 48 ord/\memory s(Yfq ord index)=Word leaf/\accept(keys+leaf*stride)%w.
Theorem Ybkn {F}(s t:state 64 F)tab index accept ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Ybkm s tab accept ->evaluate(item_body,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;value] /\
accept key.
Proof.
intros T I(count&C&Rows)Run;destruct(Ybkj _ _ _ _ _ _ T I C Run)as[E|(In&Body)];
[now left|right]. destruct(Rows index In)as(keys&stride&ord&leaf&K&S&O&Read&Fits).
destruct(Ybkg _ _ _ _ _ _ _ _ _ T I K S O Read Body)as(v&E).
do 2 eexists;split;[exact E|exact Fits].
Qed.
Theorem Ybko {F}(initial start entry:state 64 F)src dst accept:code initial=Yh ->reached QG.entry_call initial union_body start ->Ya start(strlit "src")src ->Ya start(strlit "dst")dst ->reached union_body start setter entry ->Ybkm entry src accept ->exists key value,Ya entry(strlit "t")dst/\Ya entry(strlit "key")key/\
Ya entry(strlit "value")value/\ accept key.
Proof.
intros C Scope Src Dst At Placed;pose proof(YP _ _ C _ _ Scope)as Code.
destruct(YbkV start entry dst Code Dst At)as(caller&key&value&Site&T&K&V&Project&Frame).
destruct(Ybkc _ initial start caller key C Scope(proj1 item_scope_layout)Site Project)as(x&en&finish&ret& (ls&rt&Enter& ->) &X&En&Run& -> &flag&Flag&Nonzero).
pose proof(YbkI Ybkk YbkL(strlit "src")union_body start(proj1(proj2 item_scope_layout))Code(proj2(proj2 item_scope_layout))YBR x X eq_refl)as Eq.
assert(Sx:Ya x(strlit "src")src)by(unfold Ya;rewrite Eq;exact Src).
destruct(Ybkl x ls rt src(YP _ _ Code _ _ X)Sx Enter)as(i&Tab&Ord).
pose proof(YCt(fun s:state 64 F=>s)(fun _=>false)ltac:(intros f H;discriminate H)item_body eq_refl _ _ _(YP _ _ Code _ _ En)Run)as Fr.
assert(P:Ybkm(set_locals ls(dec_clock x))src accept).
{ change(Ybkm(Yl(set_locals ls(dec_clock x)))src accept).
change(Ybkm(Yl entry)src accept)in Placed.
rewrite Frame in Placed;change(Ybkm(Yl finish)src accept)in Placed.
rewrite<-Fr;exact Placed. }
destruct(Ybkn(set_locals ls(dec_clock x))finish src i accept ret Tab Ord P Run)as[->|(other&v& -> &Fits)].
- change(eval(set_var(strlit "s")empty_item(set_locals(locals x)finish))
(Cmp NotEqual(RField 0(Var Local(strlit "s"))) (panLang.Const(n2w 0)))=Some(ValWord flag))in Flag;cbn[eval set_var set_locals locals empty_item]in Flag;rewrite FLOOKUP_UPDATE in Flag.
injection Flag as<-;exfalso;apply Nonzero;reflexivity.
- cbn[eval set_var set_locals locals]in Project;rewrite FLOOKUP_UPDATE in Project;injection Project as<-.
exists other,value;repeat split;assumption.
Qed.
End Qma.
Module QaE5.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Section Union.
Context {F:Type} (initial start:state 64 F) (src dst:word 64).
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")src.
Hypothesis Dst:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
End Union.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBf Qy3 Qae QjQ QQ QZ QlC Qef QaH QiO Qnl Qmc Qx4 Qk0 QJC QaBe QaBi QaBj.
Theorem Ybkp {F} (s t:state 64 F)tab heap old cap stride:code s=Yh ->Ya s(strlit "t")tab ->Y1v s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->Yj s tab 48=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->YjA cap stride ->YjK cap stride ->evaluate(Yuy,s)=(None,t) ->exists nodes,Yj t tab 48=Word nodes/\aligned 3 nodes/\w2n heap<=w2n nodes/\
forall i,w2n i<=cap ->memory t(Yfq nodes i)=memory s(Yfq old i).
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Old Al Lo Hi Fit Large E;unfold Yuy in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yh(strlit "htab_grow")=Some([(strlit "t",One)],(Yi guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yi guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(Yba8 entry u tab heap old cap stride _ C eq_refl Hp Low Lim D Cap Ds S Old Al Lo Hi Fit Large R).
Qed.
Lemma Ybkq {F} (s t:state 64 F)tab heap cap stride:code s=Yh ->Ya s(strlit "t")tab ->Y1v s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->YjA cap stride ->YjK cap stride ->evaluate(Yuy,s)=(None,t) ->Yj t tab 56=Yj s tab 56.
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Fit Large E;unfold Yuy in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yh(strlit "htab_grow")=Some([(strlit "t",One)],(Yi guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yi guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(Yba9 entry u tab heap cap stride 56 _ eq_refl C eq_refl Hp Low Lim D Cap Ds S Fit Large R).
Qed.
End QaE6.
Module QaE7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl QaDr Q5s Qx4 QaE6 Qk0 QaBh.
Theorem Ybkr {F} (s t:state 64 F)tab heap old order idx cap stride ret:code s=Yh ->Yl5 tab old order cap ->Yj s tab 40=Word old ->Yj s tab 48=Word order ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists nodes ord,Yj t tab 40=Word nodes/\Yj t tab 48=Word ord/\
aligned 3 nodes/\aligned 3 ord/\w2n heap<=w2n nodes/\Yl5 tab nodes ord(2*cap) /\
Yj t tab 56=Yj s tab 56/\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(YbQ nodes i(n2w(8*lane)))=memory s(YbQ old i(n2w(8*lane)))) /\forall j,w2n j<=cap ->memory t(Yfq ord j)=memory s(Yfq order j).
Proof.
intros Code R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run.
pose proof R as(Lo&NR&OR);assert(Low:w2n tab+88<=w2n heap)by lia.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt idx);lia).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydj _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YH9=Some(ValWord(n2w 0)))by(unfold one;cbn[YH9 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydj _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(Ydv _ _ _ _ _(fun a b r R=>QcJ.Yiq(If Yz5 Yuy panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:Y1v two tab heap cap stride)by(unfold Y1v;auto).
assert(Test:eval two Yz5=Some(ValWord(n2w 1))).
{ unfold Yz5;cbn[eval];rewrite(Ydj two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yuy,two)=(None,u))in Guard.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Guard));exact T2).
pose proof(Yabw two u tab heap cap stride 64 ltac:(auto)Code T2 H Low Lim Fit Large Guard)as K.
change(Yj u tab 64=Yj two tab 64)in K.
assert(Slot:Yan u tab 64 idx)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(YbYS two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(((nodes&ord&R2&_&_&_&NP&OP) &_) &_).
destruct(YbjY two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia)Fit Large Guard)as(copied&Ptr&AN&Above&Copy).
destruct(Ybkp two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia)ltac:(lia)Fit Large Guard)as(slots&OPtr&AOrd&_&OrdCopy).
rewrite NP in Ptr;injection Ptr as<-;rewrite OP in OPtr;injection OPtr as<-.
pose proof R2 as(Lo2&NR2&OR2).
pose proof(YbjX u finish tab idx ret Tu Slot End)as Keep.
assert(Header:forall f,f<64 ->Yj finish tab f=Yj u tab f).
{ intros f SmallF;unfold Yj;apply Keep;intro Eq;apply Yds in Eq;[lia|change(f<18446744073709551616);lia|reflexivity]. }
exists nodes,ord;split;[change(Yj finish tab 40=Word nodes);rewrite Header by lia;exact NP|].
split;[change(Yj finish tab 48=Word ord);rewrite Header by lia;exact OP|].
split;[exact AN|split;[exact AOrd|split;[exact Above|split;[exact R2|]]]].
split;[change(Yj finish tab 56=Yj two tab 56);rewrite Header by lia;exact(Ybkq two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)|split].
- intros i lane I L;change(memory finish(YbQ nodes i(n2w(8*lane)))=memory two(YbQ old i(n2w(8*lane)))).
rewrite Keep;[exact(Copy i lane I L)|intro Eq;apply(f_equal w2n)in Eq;rewrite YbZi,!Yq in Eq by(pose proof(w2n_lt ord);lia);lia].
- intros j J;change(memory finish(Yfq ord j)=memory two(Yfq order j)).
rewrite Keep;[exact(OrdCopy j J)|intro Eq;apply(f_equal w2n)in Eq;rewrite(YMW ord j(2*cap)OR2 ltac:(lia)),Yq in Eq by(pose proof(w2n_lt nodes);lia);lia].
Qed.
End QaE7.
Module QaE8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ Q6n QgZ Qef QZV QZQ.
Theorem Ybks {F} (s t:state 64 F)tab old prior nodes order root bytes pos nl cap live tag p n d:mapped t ->sourceBase<=w2n nodes ->aligned 3 nodes ->Yl5 tab nodes order(2*cap) ->memaddrs t=memaddrs s ->Yj t tab 56=Yj s tab 56 ->
(forall i k,w2n i<=cap ->k<4 ->memory t(YbQ nodes i(n2w(8*k)))=memory s(YbQ old i(n2w(8*k)))) ->
(forall j,w2n j<=cap ->memory t(Yfq order j)=memory s(Yfq prior j)) ->w2n nl<=cap ->w2n(pos+n2w 1)%w<=cap ->YI8 s tab old prior root bytes pos nl cap live tag ->insertion_parent live tag(Yli s old)root d p n ->YI8 t tab nodes order root bytes pos nl(2*cap)live tag/\insertion_parent live tag(Yli t nodes)root d p n.
Proof.
intros M Base Al(Lo&NR&OR)Dom H Copy OC BL Count((D&Root) &Tree& (Tag&DT) &Back&Entries)Par.
change(w2n Yz)with 2952790016 in OR;pose proof Tree as(_&_&B&_).
assert(Domain:forall i k,w2n i<=cap ->k<4 ->memaddrs t(YbQ nodes i(n2w(8*k)))).
{ intros i k Ix K;rewrite(proj2 M);apply Y7A;rewrite YbZi.
- rewrite Yq by(pose proof(w2n_lt order);lia);lia.
- rewrite Yq by(pose proof(w2n_lt order);lia);change(w2n nodes+8*(4*w2n i+k)<2952790016);lia.
- apply aligned_iff;rewrite Yq by(pose proof(w2n_lt order);lia).
apply aligned_iff in Al;change(w2n nodes mod 8=0)in Al;change((w2n nodes+8*(4*w2n i+k))mod 8=0);lia. }
assert(Tr:YI3 t nodes root(bytes*n2w 8)%w cap live tag).
{ apply(YbZt s t old nodes root _ cap live tag Tree).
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
+split;[split;[unfold Yft;change 24 with(8*3);rewrite Copy by lia;exact Tag|exact(Domain nl 3 BL ltac:(lia))]|].
split;[unfold Yft;change 16 with(8*2);rewrite Copy by lia;exact Back|].
intros j J;destruct(Entries j J)as(i&Val&L);exists i;split;[rewrite OC by lia;exact Val|exact L].
- destruct Par as[R|(V&Cut&Edge)];[left;exact R|right;split;[exact V|split;[exact Cut|]]].
pose proof(Copy p 1(B p V)ltac:(lia))as Left;pose proof(Copy p 2(B p V)ltac:(lia))as Right.
change(8*1)with 8 in Left;change(8*2)with 16 in Right;unfold Yli,Yft in*;rewrite Left,Right;exact Edge.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl Qdi QaE7 QaE8 Q6n QZV QZQ.
Theorem Ybkt {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdI s tab keys old order count size stride cap ->YI8 s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yli s old)root d p n ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,YdI t tab heap nodes ord count size stride(2*cap) /\
YI8 t tab nodes ord root(n2w size)pos nl(2*cap)live tag/\insertion_parent live tag(Yli t nodes)root d p n.
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End[Greater Bound]BL Fit Large Run.
destruct Lay as(R&KLo&KEnd&P&Width&Len&Str&K&N&Count&O).
pose proof R as(Lo&NR&OR).
destruct(Ybkr s t tab heap old order idx cap stride ret(proj1 M)R(proj2 N) (proj2 O)T Head Hp Lim Al AO End Greater Fit Large Run)as(nn&oo&PN&PO&AN&_&Above&R2&Root&Copy&OC).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(Ybks s t tab old order nn oo root(n2w size)pos nl cap live tag p n d(YQ _ _ _ _ Run M)ltac:(lia)AN R2 Dom Root Copy OC BL P Stage Par)as(Stage2&Par2).
assert(Slots:YacJ s tab size count).
{ split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]. }
change(w2n Yz)with 2952790016 in Lim.
destruct(YbYU s t tab heap idx size stride count cap ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Slots(conj Greater Bound)ltac:(lia)Width ltac:(change(dimword 64)with 18446744073709551616;nia)Run)as(nodes&ord&stop&Layout&_).
pose proof Layout as(_&_&_&_&_&_&_&_& [_ Node] &_& [_ Order]).
rewrite Node in PN;injection PN as<-;rewrite Order in PO;injection PO as<-.
split;[exact(proj1(Yac2 s t tab heap idx cap stride ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run))|exists nodes,ord;auto].
Qed.
End QaE9.
Module QaEA.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Q4t Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBp QZv QwP Qac.
Import Q3d Q58 QaBs Qlm Qlu QK3 Qjl Qnb QaCM Q6n.
Lemma Ybku {F G}(s:state 64 F)(t:state 64 G)old nodes bits live tag stored copied n witness d nl key side:Yq8 s old bits live tag ->Yq8 t nodes bits live tag ->live n ->w2n d<w2n bits ->link_frame s t old nodes bits live tag ->
(forall i q,(live i \/i=nl) ->w2n q<w2n bits ->YcU t(copied i)q=YcU s(stored i)q) ->YcU t key d=YcU s key d ->YS2 s old bits live tag stored n witness d nl key side ->YS2 t nodes bits live tag copied n witness d nl key side.
Proof.
intros Old New Sub Small Links Stable External(Facts&Query&Copied&Prior).
pose proof(YbbR s t old nodes bits live tag stored copied n witness d side Old New Sub Small Links(fun i q L _ B=>Stable i q(or_introl L)B)Facts)as Part.
destruct Facts as(Path&_).
assert(Witness:live witness)by(exact(proj1(Ybav s s old old bits live tag Old n witness ltac:(intros i b _ _;reflexivity)Path Sub))).
split;[exact Part|split;[exact(eq_trans External Query)|split]].
- rewrite(Stable nl d(or_intror eq_refl)Small);exact Copied.
- intros q Before;rewrite(Stable nl q(or_intror eq_refl)ltac:(lia)),(Stable witness q(or_introl Witness)ltac:(lia));exact(Prior q Before).
Qed.
End QaEA.
Module QaEB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl QaDr Q5s Qx4 QaE6 Qk0 QaBh Q4Y Qlm QaDp QaDt QaBB Qlu QaDn.
Lemma Ybkv(tab heap nodes:word 64)cap stride size(i q:word 64):w2n tab+88<=w2n heap ->w2n heap+(2*cap+1)*stride<=w2n nodes ->size<=stride ->w2n i<=cap ->w2n q<size*8 ->byte_align(slot_address heap i stride+n2w(w2n q/8))%w<>(tab+n2w 64)%w.
Proof.
intros Low End Width Bound Q Eq;set(j:=w2n q/8)in*;assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(P:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Bound).
pose proof(w2n_lt nodes)as Limit.
assert(Slot:w2n(slot_address heap i stride)=w2n heap+w2n i*stride)by(unfold slot_address;apply YzB;nia).
apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n(slot_address heap i stride+n2w j)%w)with(w2n(byte_offset(slot_address heap i stride)j))in Eq.
rewrite YzB in Eq by nia;rewrite Slot,(Yq tab 64)in Eq by lia;change((w2n heap+w2n i*stride+j)/8*8=w2n tab+64)in Eq;lia.
Qed.
Lemma Ybkw {F}(s t:state 64 F)tab heap keys cap stride lanes size:stride=8*lanes ->size<=stride ->mapped s ->Ya s(strlit "t")tab ->Y1v s tab heap cap stride ->sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->w2n heap<=w2n Yz ->aligned 3 keys ->aligned 3 heap ->Yj s tab 32=Word keys ->YjA cap stride ->YjK cap stride ->evaluate(Yuy,s)=(None,t) ->forall i q,w2n i<=cap ->w2n q<size*8 ->YcU t(slot_address heap i stride)q=YcU s(slot_address keys i stride)q.
Proof.
intros Str Width M T(Hp&Dc&Cap&Ds&St)Base Low SrcEnd Lim Ak Ah Keys Fit Large E;pose proof(proj1 M)as Code.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_grow")=Some([(strlit "t",One)],(Yi guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
exact(YbjT en mid tab heap keys cap stride lanes size ret Str Width M eq_refl Hp Base Low SrcEnd Lim Ak Ah Dc Cap Ds St Keys Fit Large Body).
Qed.
Theorem Ybkx {F}(s t:state 64 F)tab heap keys idx cap stride lanes size ret:stride=8*lanes ->size<=stride ->mapped s ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->w2n heap<=w2n Yz ->aligned 3 keys ->aligned 3 heap ->Yj s tab 32=Word keys ->cap<w2n idx ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->forall i q,w2n i<=cap ->w2n q<size*8 ->YcU t(slot_address heap i stride)q=YcU s(slot_address keys i stride)q.
Proof.
intros Str Width M T Head Hp Base Header SrcEnd Lim Ak Ah Keys Grow Fit Large Run;pose proof(proj1 M)as Code.
assert(Low:w2n tab+88<=w2n heap)by lia;assert(Small:cap<dimword 64)by(pose proof(w2n_lt idx);lia).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydj _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YH9=Some(ValWord(n2w 0)))by(unfold one;cbn[YH9 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydj _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(Ydv _ _ _ _ _(fun a b r R=>QcJ.Yiq(If Yz5 Yuy panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:Y1v two tab heap cap stride)by(unfold Y1v;auto).
assert(Test:eval two Yz5=Some(ValWord(n2w 1))).
{ unfold Yz5;cbn[eval];rewrite(Ydj two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yuy,two)=(None,u))in Guard.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Guard));exact T2).
pose proof(Yabw two u tab heap cap stride 64 ltac:(auto)Code T2 H Low Lim Fit Large Guard)as K.
change(Yj u tab 64=Yj two tab 64)in K.
assert(Slot:Yan u tab 64 idx)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(YbYS two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(((nodes&ord&_&_&KeyEnd&_) &_) &_).
pose proof(Ybkw two u tab heap keys cap stride lanes size Str Width M T2 H Base Header SrcEnd Lim Ak Ah Keys Fit Large Guard)as Copied.
intros i q I Q;transitivity(YcU u(slot_address heap i stride)q);[|exact(Copied i q I Q)].
change(YcU finish(slot_address heap i stride)q=YcU u(slot_address heap i stride)q).
unfold YcU;f_equal;apply(YbY5 _ _ _ _ _ End);apply(YbjX u finish tab idx ret Tu Slot End).
apply(Ybkv tab heap nodes cap stride size i q Low KeyEnd Width I Q).
Qed.
End QaEB.
Module Qb3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl Qdi QaE7 QaE8 Q6n QZV QZQ QaE9 QaEA QaEB QaCM Qnb Qlm Qlu QaBB Q4Y QaP QaDt QaDs QCg.
Definition Ycz(key:word 64)(size:N):footprint:=fun a=>exists j,j<size/\a=byte_align(byte_offset key j).
Definition Ybky(tab heap key:word 64)(size:N):=forall a,Ycz key size a ->w2n a+8<=w2n heap/\YvI a tab 88.
Lemma YnA key size j:w2n key+size<=dimword 64 ->j<size ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8.
Proof. intros;unfold byte_align;rewrite w2n_align,YzB by lia;reflexivity. Qed.
Lemma Ybkz(tab heap key:word 64)size:w2n key+size+7<=w2n tab ->w2n tab<=w2n heap ->Ybky tab heap key size.
Proof.
intros B H a(j&J& ->);rewrite(YnA key size j)by(pose proof(w2n_lt tab);lia).
unfold YvI;rewrite(YnA key size j)by(pose proof(w2n_lt tab);lia).
split;[lia|left;lia].
Qed.
Lemma Ybl0 {F}(s t:state 64 F)tab heap cap stride next ret key size d:code s=Yh ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)next cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->cap<dimword 64 ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->Ybky tab heap key size ->w2n d/8<size ->YcU t key d=YcU s key d.
Proof.
intros C T Head Hp Room Limit Small Fit Large Run Foot J.
unfold YcU;f_equal;apply(YbY5 _ _ _ _ _ Run).
apply(Ybjc s t tab heap cap stride next ret C T Head Hp Room Limit Small Fit Large Run).
all:destruct(Foot(byte_align(byte_offset key(w2n d/8)))(ex_intro _(w2n d/8)(conj J eq_refl)))as(Below&Apart).
- exact Below.
- intros off O Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(unfold YGj in O;pose proof(w2n_lt heap);intuition subst;lia).
unfold YGj in O;unfold YvI in Apart;change(w2n(byte_align(byte_offset key(w2n d/8)))=w2n tab+off)in Eq;intuition subst;lia.
Qed.
End Qb3.
Module QfV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl Qdi QaE7 QaE8 Q6n QZV QZQ QaE9 QaEA QaEB QaCM Qnb Qlm Qlu QaBB Q4Y QaP QaDt QaDs QCg Qk0 Qb3 QaDm QfF Q3d.
Definition YPz(tab keys nodes ord:word 64)cap stride key size:=
(w2n key+size<=w2n keys \/w2n keys+(cap+1)*stride<=w2n key) /\
forall a,Ycz key size a ->YvI a tab 88/\YvI a keys((cap+1)*stride) /\
YvI a nodes((cap+1)*32) /\YvI a ord((cap+1)*8).
Lemma Ybl1 {F}(s:state 64 F)tab keys nodes ord pos size stride cap key:YdI s tab keys nodes ord pos size stride cap ->Ybky tab keys key size ->w2n key+size<=w2n keys ->YPz tab keys nodes ord cap stride key size.
Proof.
intros((Low&NR&OR) &K&KR&_)Foot End;split;[left;exact End|].
intros a Read;destruct(Foot a Read)as(B&H);split;[exact H|].
split;[left;lia|split;left;lia].
Qed.
Lemma Ybl2 tab keys nodes ord cap stride key size:Yl5 tab nodes ord cap ->YPz tab keys nodes ord cap stride key size ->forall j,j<size ->let a:=byte_align(byte_offset key j)in
YvI a keys((cap+1)*stride) /\YbY3 tab nodes cap a/\
forall i,w2n i<=cap ->a<>Yfq ord i.
Proof.
intros R(_&All)j J a;destruct(All a(ex_intro _ j(conj J eq_refl)))as(H&K&N&O).
pose proof R as(Low&NR&OR);split;[exact K|split;[split|]].
- intros off B E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt nodes);lia);destruct H;lia.
- intros i off I B E;apply(f_equal w2n)in E;assert(S:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(Yri nodes i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)I ltac:(lia)),S in E;destruct N;lia.
- intros i I E;apply(f_equal w2n)in E;rewrite(YMW _ _ _ OR I)in E;destruct O;lia.
Qed.
Theorem Ybl3 {F}(s t:state 64 F)tab next size stride keys nodes ord pos cap value key ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes ord pos size stride cap ->YPz tab keys nodes ord cap stride key size ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall d,w2n d<size*8 ->YcU t key d=YcU s key d.
Proof.
intros M T V Head Bound Pos Layout Apart Run d Width.
set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(Ybl2 tab keys nodes ord cap stride key size(proj1 Layout)Apart j J)as(K& (H&N) &O).
pose proof Layout as(_&_&_&_&W&_).
unfold YcU;fold j;f_equal;apply(YbY5 _ _ _ _ _ Run).
apply(YbjO s t tab next size stride keys nodes ord pos cap value ret M T V Head Bound Pos Layout Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n(byte_align(byte_offset key j))).
destruct K as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Bound);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- intros(off&In&Eq);apply(N next off Bound ltac:(cbn[List.In]in In;lia));exact Eq.
- apply O;lia.
- apply H;lia.
- apply H;lia.
Qed.
End QfV.
Module QaEC.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay QaC QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QdO QlC QiO Qnl Qvk QxB Qeo Qef QaH Qph Qy3 Qec.
Import Q1a Qx4 QjQ Q3n QJC Q27 QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Qlu QaCM Qnb Qlm QaC6 Q4Y QaBB Q3d QaCQ Q6n QKb QaBs Q58 QjY QaEA QOa QaCO QaCP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdi QaCR Qx0 Q7N QaCU QaCa QaCZ QfV.
Theorem Ybl4 {F}(s t:state 64 F)tab keys nodes order size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YzI s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->YI8 s tab nodes order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yli s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->live n ->w2n d<w2n bits ->YS2 s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YPz tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "n")ni ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->evaluate(Y3p,s)=(Some(panSem.Return ret),t) ->ret=ValWord ni/\YbbW t tab keys nodes order root size stride pos ni nl n p d cap live tag/\
YS2 t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Stage Par Fresh Dist BL Sub Small Facts Room Width Sep Fit Id T Bit Run.
destruct(YbbX s t tab keys nodes order root size stride pos ni nl n p d cap live tag ret Lay Stage Par Fresh Dist BL Id T Bit Run)as(Ret&Result).
split;[exact Ret|split;[exact Result|]].
pose proof Lay as(Range&BI&_&Low&_&_&_&_&_&Ns&_).
pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Result as(_& (_& (Tree2&_) &_) &_).
destruct(YbbV s t tab nodes order ni cap d ret Range BI Id T Bit Ns Run)as(_&_&_&Other&_).
destruct(YbbU s t tab nodes ni d ret T Id Bit Ns Run)as(_&_&Writes).
assert(Bytes:forall a,YbY3 tab nodes cap(byte_align a) ->Yhv t a=Yhv s a).
{ intros a(_&Nodes);apply(YbY5 _ _ _ _ _ Run);rewrite Writes,YTM;[reflexivity|].
intros(off&In&Eq);apply(Nodes ni off BI ltac:(cbn[List.In]in In;lia));exact Eq. }
assert(BoundD:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(Ybku s t nodes nodes bits live tag stored stored n witness d nl key side Tree Tree2 Sub Small).
- intros i b V _;unfold Ykl;destruct b;rewrite Other;try reflexivity;try apply Bounds;try exact V;try solve[intro E;apply Fresh;rewrite<-E;exact V|lia].
- intros i q Valid B;assert(I:w2n i<=cap)by(destruct Valid as[V| ->];[apply Bounds;exact V|exact BL]).
unfold YcU;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YzB;pose proof(w2n_lt nodes);nia).
apply(YbY4 _ _ _ _ _ Range);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YzB by(pose proof(w2n_lt nodes);nia);lia.
- unfold YcU;rewrite Bytes;[reflexivity|].
exact(proj1(proj2(Ybl2 tab keys nodes order cap stride key size Range Sep(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia)))).
- exact Facts.
Qed.
Theorem Ybl5 {F} (s t:state 64 F)tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YbbW s tab keys nodes order root size stride pos ni nl n p d cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->YKo s nodes live tag stored bits ->YPd s nodes live tag stored bits ->YcU s key d=Some side ->YcU s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->YcU s(stored nl)q=YcU s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->YcU s(stored x)d=Some(negb side)) ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YPz tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->YuT t tab nodes order(YpX p ni root)size(pos+n2w 1)%w cap(Ykb live ni nl)(Ylo tag ni nl d bits)stored.
Proof.
intros bits stored(Layout& (Root&Tree&TL&Back&Entries) &Parent&TI&D8&D16)NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(Ykl s nodes nl 16)<=cap)by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(YbZY s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run)as Done.
pose proof Layout as(Ranges&BI&_&Low&_&_&_&_&_&Ns&_).
pose proof Tree as(Ordered&_&Bounds&_);pose proof Done as(_&_&_&_&_&_&_& (NewTree&_) &_).
pose proof Ranges as(Hdr&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap)by(destruct Parent as[(-> &_)|(V&_)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p)by(destruct Parent as[(-> &_)|(V&_)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->Yli s nodes p n)by(intro V;destruct Parent as[(Z&_)|(_&_&H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->YbY3 tab nodes cap(Ybbi(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YzB;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j)by(apply YzB;pose proof(w2n_lt nodes);nia).
change(YbY3 tab nodes cap(byte_align(byte_offset(stored i)j)));apply(YbY4 _ _ _ _ _ Ranges);lia. }
assert(Away:YbY3 tab nodes cap(Ybbi key d)).
{ pose proof(proj1(proj2(Ordered n Sub)))as Bound;change(w2n(tag n)<=w2n bits)in Bound.
assert(B:w2n d/8<size)by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(Ybl2 tab keys nodes order cap stride key size Ranges Above(w2n d/8)B))). }
split;[exact Done|rewrite<-word_mul_n2w;exact(Ybbz s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T(Ydj _ _ _ _ T(proj1 Ns)(proj2 Ns))I L N P K D Run)].
Qed.
Theorem Ybl6 {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdI s tab keys nodes order pos size stride cap ->Ydh s tab(n2w 0)nl cap stride ->YI3 s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->YCv s nodes bits live tag stored n witness d side ->YcU s key d=Some side ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored witness)q) ->YPz tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YS2 t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges&Low&Room&_&Width&_);pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite YzB by(pose proof(w2n_lt nodes);nia);destruct(proj1 Above);nia. }
pose proof(YbbY s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(Ybl2 tab keys nodes order cap stride key size Ranges Above j J)))64);lia)M T V Head B Pos Lay Run)as Copy.
destruct(YbZG s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run)as(Keep&_).
pose proof Tree as(O&_&Bound&_).
assert(Field:forall i off,live i ->off<32 ->memory t(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite<-E;exact L|exact J]).
assert(Tr:YI3 t nodes root bits cap live tag).
{ apply(Y0q s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold Ykl;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->YcU t(stored i)q=YcU s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite<-Eq;exact L|exact(Bound i L)]. }
split;[exact(YbbR s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
split;[rewrite(Ybl3 s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path&Leaf&_);destruct(Ybav s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid&_).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End QaEC.
Module QaED.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay QaC QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QdO QlC QiO Qnl Qvk QxB Qeo Qef QaH Qph Qy3 Qec.
Import Q1a Qx4 QjQ Q3n QJC Q27 QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Qlu QaCM Qnb Qlm QaC6 Q4Y QaBB Q3d QaCQ Q6n QKb QaBs Q58.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS.
Import Parameters.
Import QaCc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaBo Q8R QwP Qac QAQ QOB QZv Q4I QaCd QBM QaCh.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaC8 QaCF QJk QMB QaCK QaCe QaCi.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaCL QRf Qou QuW QaCf QfU Qdy QfV QaEC.
Theorem Ybl7 {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
YzI s tab ni size stride keys nodes order count cap ->YI8 s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Yli s nodes)root d p n ->w2n d<w2n(tag n) ->YS2 s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YPz tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->YEd s tab ni(n2w cap) ->code s=Yh ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->YuT t tab nodes order(YpX p ni root)size count cap(Ykb live ni nl)(Ylo tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root&Tree&TL&Back&Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts&Query&NewBit&Earlier)Room Width Above SR Head Code Bit T L N P K Run.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&Low&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yz)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(YbQ nodes ni(n2w off))).
{ intros off Test;apply(YbZF entry z tab nodes ni(n2w cap)d id Code eq_refl eq_refl Head Ix Ns Call);cbn[List.In];intuition congruence. }
destruct(YbXk entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call)as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:YzI pre tab ni size stride keys nodes order count cap)by exact(YacE s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YI3 pre nodes root bits cap live tag).
{ apply(Y0q s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yli pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yli,Yft in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YbbW pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yj z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val&DomL);split;[unfold Yft;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold Yft;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v&E&Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(YbY6 entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call)as Bytes.
pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->YcU pre(stored i)q=YcU s(stored i)q).
{ intros i q B Q;change(YcU pre)with(YcU z);unfold YcU;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YzB;pose proof(w2n_lt nodes);nia).
apply(YbY4 _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YzB by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold Ykl;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(YbbR s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located&Leaf&Part&Prefix&Opp).
assert(Witness:live witness)by(exact(proj1(Ybav pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(YuT fin tab nodes order(YpX p ni root)size count cap(Ykb live ni nl)(Ylo tag ni nl d bits)stored).
apply(Ybl5 pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(YcU z key d=Some side);unfold YcU;rewrite Bytes;[exact Query|apply(proj1(proj2(Ybl2 tab keys nodes order cap stride key size Ranges Above(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(YcU pre(stored nl)q=YcU pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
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
Theorem Ybl8 {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdI s tab keys nodes order pos size stride cap ->YCR s tab nodes order root(n2w size)pos cap live tag ->Ydh s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Yli s nodes)root d p n ->w2n d<w2n(tag n) ->YCv s nodes bits live tag stored n witness d side ->YcU s key d=Some side ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored witness)q) ->YPz tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->YuT t tab nodes order(YpX p ni root)size count cap(Ykb live ni next)(Ylo tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y5F entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbWe entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZG entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YEd pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YI3 pre nodes root bits cap live tag).
{ apply(Y0q s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yli pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yli,Yft in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YI8 pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZH entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Ybl6 entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&_&KeyRoom&_&Width&_).
change(YuT fin tab nodes order(YpX p ni root)size count cap(Ykb live ni next)(Ylo tag ni next d bits)stored).
exact(Ybl7 pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret(YYe pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)ltac:(intro Eq;rewrite Eq in IS;lia)ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1)in IS;lia)LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact Bit])ltac:(apply Yat;[discriminate|exact T])
(YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])ltac:(apply Yat;[discriminate|exact K])Tail).
Qed.
Theorem Ybl9 {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdI s tab keys nodes order pos size stride cap ->YCR s tab nodes order root(n2w size)pos cap live tag ->Ydh s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->YPz tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YKo s nodes live tag stored bits ->YPd s nodes live tag stored bits ->YcU s key d=Some side ->YcU s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored leaf)q) ->lookup_path(Yt0 s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE1 YjH,s)=(Some(panSem.Return ret),t) ->exists p,fresh_layout t tab keys nodes order count size stride cap(ni+n2w 1)%w/\ YuT t tab nodes order(YpX p ni root)size count cap(Ykb live ni next)(Ylo tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yz)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaN s t YjH nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydj s tab 40 nodes T ND NV)(Ydj s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCv s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:YuT fin tab nodes order(YpX p ni root)size count cap(Ykb live ni next)(Ylo tag ni next d bits)stored).
{ apply(Ybl8 u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(YdI(Yl u)tab keys nodes order pos size stride cap)|change(YCR(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydh(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yli(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(YCv(Yl u)nodes bits live tag stored i leaf d side)|change(YcU(Yl u)key d=Some side)|change(forall q,w2n q<w2n d ->YcU(Yl u)key q=YcU(Yl u)(stored leaf)q)];rewrite Fr;assumption. }
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
pose proof(YbcA u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(Yl u));rewrite Fr;exact M)Tu Du Vu I P Tail)as Allocator.
exists p;split.
- change(fresh_layout(Yl t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite<-Final;exact Allocator.
- change(YuT(Yl t)tab nodes order(YpX p ni root)size count cap(Ykb live ni next)(Ylo tag ni next d bits)stored);rewrite<-Final;exact Post.
Qed.
Theorem YblA {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdI s tab keys nodes order pos size stride cap ->YuT s tab nodes order root size pos cap live tag stored ->Ydh s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->YPz tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YkF size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yok=Some(ValWord(stored leaf)) ->lookup_path(Yt0 s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->YbcD t tab keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbI s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yl t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(YbcB pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];apply(YbbP fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(Ybb2 pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YbbG _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Ybl9 pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(p&Layout&Post).
set(ni:=(next+n2w 1)%w)in*;set(count:=(pos+n2w 1)%w)in*.
split;[change(fresh_layout(Yl t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite Frame;exact Layout|].
exists(YpX p ni root),(Ykb live ni next),(Ylo tag ni next d bits);split.
+change(YuT(Yl t)tab nodes order(YpX p ni root)size count cap(Ykb live ni next)(Ylo tag ni next d bits)stored);rewrite Frame;exact Post.
+pose proof Lay as((_&_&OR) &_);change(w2n Yz)with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);[specialize(Before i Valid);lia|lia|lia].
Qed.
Theorem YblB {F} (s t:state 64 F)tab keys nodes order pos size stride cap next value key ret:YvL s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->YPz tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YkF size ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbcD t tab keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbQ entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXL entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Yms=Some(ValWord(n2w 0))).
{ cbn[Yms eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yok=Some(ValWord(stored leaf))).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(YbcD last tab keys nodes order size stride cap pos next).
apply(YblA st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdI(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbP s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydh(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(Yt0(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QaED.
Module QaEE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl Qdi QaE7 QaE8 Q6n QZV QZQ QOa QaCQ QaE9 Q3w.
Theorem YblC {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdI s tab keys old order count size stride cap ->YI8 s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yli s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,YbbW t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y3p,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybkt entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> &nodes&ord&Layout2&Stage2&Parent).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(YYe pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
destruct(YbbX pre fin tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done).
split;[exact Ret|exists nodes,ord;exact Done].
Qed.
End QaEE.
Module QaEF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl Qdi QaE7 QaE8 Q6n QZV QZQ QaE9 QaEA QaEB QaDt QaCM Qnb Qlm Qlu QaBB Q4Y.
Theorem YblD {F}(s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdI s tab keys old order count size stride cap ->YI8 s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yli s old)root d p n ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->YjA cap stride ->YjK cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->w2n key+size+7<=w2n tab ->live n ->w2n d<w2n bits ->YS2 s old bits live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists ns ord,YdI t tab heap ns ord count size stride(2*cap) /\
YI8 t tab ns ord root(n2w size)pos nl(2*cap)live tag/\
insertion_parent live tag(Yli t ns)root d p n/\
YS2 t ns bits live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(Ybkt s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run)as(_&ns&ord&Lay2&Stage2&Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R&KeyLow&KeyEnd&_&Width&_&_&Ks&Ns&_&Os).
pose proof R as(HLow&NR&OR);pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Stage2 as(_& (Tree2&_) &_).
destruct(Ybkr s t tab heap old order idx cap stride ret(proj1 M)R(proj2 Ns)(proj2 Os)T Head Hp Lim An Ao End(proj1 Grow)Fit Large Run)as(moved&ord2&Ptr&_&_&_&_&_&_&Copy&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_& (_&Ptr2) &_);rewrite Ptr2 in Ptr;injection Ptr as<-.
assert(Keys:=Ybkx s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia)Lim Ak Ah(proj2 Ks) (proj1 Grow)Fit Large Run).
assert(SmallBits:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(Ybku s t old ns bits live tag(fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride)n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold Ykl;destruct b;f_equal;[pose proof(Copy i 2(Bounds i V)ltac:(lia))as E|pose proof(Copy i 1(Bounds i V)ltac:(lia))as E];cbn in E;rewrite E;reflexivity.
- intros i q[V| ->]B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- unfold YcU;f_equal;apply(YbY5 _ _ _ _ _ Run).
apply(Ybjd s t tab heap cap stride idx ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run).
assert(J:w2n d/8<size)by(apply N.Div0.div_lt_upper_bound;lia).
unfold byte_align;rewrite w2n_align,Yq by(pose proof(w2n_lt tab);lia);change((w2n key+w2n d/8)/8*8+8<=w2n tab);lia.
- exact Facts.
Qed.
End QaEF.
Module QaEG.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Qlu QaCM Qnb Qlm QaC6 Q4Y QaBB Q3d Q6n QKb QaBs Q58 QjY Qy5 QaEA QaCQ QOa QaCO QaCP.
Theorem YblE {F}(s t:state 64 F)tab keys nodes order size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YzI s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->YI8 s tab nodes order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yli s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->live n ->w2n d<w2n bits ->YS2 s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YzT tab order cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "n")ni ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->evaluate(Y3p,s)=(Some(panSem.Return ret),t) ->ret=ValWord ni/\YbbW t tab keys nodes order root size stride pos ni nl n p d cap live tag/\
YS2 t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Stage Par Fresh Dist BL Sub Small Facts Room Width Sep Fit Id T Bit Run.
destruct(YbbX s t tab keys nodes order root size stride pos ni nl n p d cap live tag ret Lay Stage Par Fresh Dist BL Id T Bit Run)as(Ret&Result).
split;[exact Ret|split;[exact Result|]].
pose proof Lay as(Range&BI&_&Low&_&_&_&_&_&Ns&_).
pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Result as(_& (_& (Tree2&_) &_) &_).
destruct(YbbV s t tab nodes order ni cap d ret Range BI Id T Bit Ns Run)as(_&_&_&Other&_).
destruct(YbbU s t tab nodes ni d ret T Id Bit Ns Run)as(_&_&Writes).
assert(Bytes:forall a,YbY3 tab nodes cap(byte_align a) ->Yhv t a=Yhv s a).
{ intros a(_&Nodes);apply(YbY5 _ _ _ _ _ Run);rewrite Writes,YTM;[reflexivity|].
intros(off&In&Eq);apply(Nodes ni off BI ltac:(cbn[List.In]in In;lia));exact Eq. }
assert(BoundD:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(Ybku s t nodes nodes bits live tag stored stored n witness d nl key side Tree Tree2 Sub Small).
- intros i b V _;unfold Ykl;destruct b;rewrite Other;try reflexivity;try apply Bounds;try exact V;try solve[intro E;apply Fresh;rewrite<-E;exact V|lia].
- intros i q Valid B;assert(I:w2n i<=cap)by(destruct Valid as[V| ->];[apply Bounds;exact V|exact BL]).
unfold YcU;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YzB;pose proof(w2n_lt nodes);nia).
apply(YbY4 _ _ _ _ _ Range);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YzB by(pose proof(w2n_lt nodes);nia);lia.
- unfold YcU;rewrite Bytes;[reflexivity|].
exact(proj1(proj2(YbZ3 tab nodes order cap key size Range Sep Fit(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia)))).
- exact Facts.
Qed.
End QaEG.
Module QaEH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qdi QaE7 QaE8 Q6n QZV QZQ QOa QaCQ QaE9 Q3w Qnl QaEF QaEG QaCM Qlm.
Theorem YblF {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdI s tab keys old order count size stride cap ->YI8 s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yli s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->YjA cap stride ->YjK cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->w2n key+size+7<=w2n tab ->live n ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YS2 s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,YbbW t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag/\w2n heap+(2*cap+1)*stride<=w2n nodes/\YS2 t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Space Sub Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y3p,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YblD entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Space Sub Small Facts Call)as(nodes&ord&Layout2&Stage2&Parent&Moved).
destruct(Yac2 entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp ltac:(pose proof(proj1 Layout)as(G0&G1&G2);lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Call)as(-> &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(YYe pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout2 as(_&_&Room&_&Width&_).
destruct(YblE pre fin tab heap nodes ord size stride(2*cap)root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia)Sub Small Moved Room Width(or_intror Space)ltac:(pose proof(w2n_lt tab);lia) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done&Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
Qed.
End QaEH.
Module QaEI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl Qdi QaE7 QaE8 Q6n QZV QZQ QOa QaCQ QaE9 Q3w Qvk QK3 QaEE Q7l QLU Q2e QKb QaEH QaCM Qlm QaCb Qnb.
Theorem YblG {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdI s tab keys old order count size stride cap ->YI8 s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yli s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->YjA cap stride ->YjK cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->w2n key+size+7<=w2n tab ->Ya s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YS2 s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->exists nodes ord,YuT t tab nodes ord(YpX p idx root)size count(2*cap)(Ykb live idx nl)(Ylo tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Space Key Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YblF entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Space Sub Small Facts Call)as(-> &ns&ord&Ready&AllKeys& (Located&Leaf&Part&Prefix&Opp) &Query&NewBit&Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Ready as((Range&BoundI&CPos&Low&KeyRoom&Size&_) &_).
exists ns,ord;change(YuT fin tab ns ord(YpX p idx root)size count(2*cap)(Ykb live idx nl)(Ylo tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(Ybc0 pre fin tab heap ns ord root size stride pos idx nl n p d(2*cap)live tag key witness side ret Ready NZ ltac:(lia)ltac:(lia)Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QaZ Qec QaAi Qx0 QaBI QaDt Q3w Qly QaCj Qx4 QaCg QBM Q27 Qy5 QaCO QOa QaCk Q4t.
Theorem YblH {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->cap<w2n idx<=cap+1 ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists ns ord,fresh_layout t tab heap ns ord pos size stride(2*cap)(idx+n2w 1)%w.
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y3p,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:YjA cap stride/\ YjK cap stride).
{ unfold YjA,YjK;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacJ entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbYU entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(Yac2 entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold Yac0 in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
pose proof Lz as(Range&_&_&_&_&_&_&_&Ns&_).
destruct(YbW1 pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia)
(Ydj pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaS _ _ _)Bp Tail)as(Id&Dom&Hdr).
split;[exact Id|exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride(2*cap)(idx+n2w 1)%w)].
apply(Ybc7 pre fin);[|exact(conj Lz Header)].
intros off w SmallOff _[D W];split;[rewrite Dom;exact D|exact(eq_trans(Hdr off SmallOff)W)].
Qed.
Theorem YblI {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:fresh_layout s tab keys nodes order pos size stride cap ni ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->exists ns ord,fresh_layout t tab heap ns ord pos size stride(2*cap)(ni+n2w 1)%w.
Proof.
intros(Layout&Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YblH entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> &ns&ord&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof New as((Range&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord ns))by(exact(Ydj pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k YbWA ->exists i,Ya pre k i/\w2n i<=2*cap).
{ intros k[<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply YaS|lia].
- exists nl;split;[apply Yat;[discriminate|exact L]|lia].
- exists n;split;[apply Yat;[discriminate|exact N]|lia].
- exists p;split;[apply Yat;[discriminate|exact P]|lia]. }
exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride(2*cap)(ni+n2w 1)%w).
apply(Ybc7 pre fin);[|exact New].
intros off w Small Keep Slot;exact(YbWJ pre fin tab ns ord(2*cap)w off ret Small Keep Range Tp Read Slot Binds Tail).
Qed.
End QaEJ.
Module QaEK.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n QaCc QaCM Qlm Qlu Q3d QKb QaEI QdO QlC.
Theorem YblJ {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdI s tab keys nodes order pos size stride cap ->YCR s tab nodes order root(n2w size)pos cap live tag ->Ydh s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Yli s nodes)root d p n ->w2n d<w2n(tag n) ->YCv s nodes bits live tag stored n witness d side ->YcU s key d=Some side ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored witness)q) ->Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->w2n key+size+7<=w2n tab ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->exists ns ord,YuT t tab ns ord(YpX p ni root)size count(2*cap)(Ykb live ni next)(Ylo tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y5F entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbWe entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZG entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YI3 pre nodes root bits cap live tag).
{ apply(Y0q s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yli pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yli,Yft in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YI8 pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZH entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Ybc1 entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier(or_intror Sep)ltac:(pose proof(w2n_lt tab);lia)M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Hp2:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Gl;exact Hp).
assert(Fits:YjA cap stride/\YjK cap stride).
{ unfold YjA,YjK;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yz)with 2952790016 in OR2;nia. }
exact(YblG pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret(YQ _ _ _ _ Call M)ltac:(destruct Ranges as(_&NR&_);lia)Layout Stage Pr
ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)Str Ak Ah KB Sep
ltac:(apply Yat;[discriminate|exact K])ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))KF Tail).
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl QaDr Q5s Qx4 QaE6 Qk0 QaBh Ql6 QaDq QaDt Qx0 Qi6 QdI.
Lemma YblK {F}(s t:state 64 F)tab heap cap stride:code s=Yh ->Ya s(strlit "t")tab ->Y1v s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->YjA cap stride ->YjK cap stride ->evaluate(Yuy,s)=(None,t) ->Yj t tab 32=Word heap/\exists ord stop,Yj t tab 48=Word ord/\Yo t stop/\w2n ord+(2*cap+1)*8<=w2n stop/\aligned 3 stop.
Proof.
intros Code T(Hp&Dc&Cap&Ds&St)Low Lim Fit Large E.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_grow")=Some([(strlit "t",One)],(Yi guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YbjW en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds St Fit Large Body)as(((ns&oo&R&Below&Room&K&N&O) &_) &ord&stop&Order&Stop&Bound&Limit&Align).
split;[exact K|exists ord,stop;exact(conj Order(conj Stop(conj Bound Align)))].
Qed.
Theorem YblL {F} (s t:state 64 F)tab heap old order idx cap stride ret:code s=Yh ->Yl5 tab old order cap ->Yj s tab 40=Word old ->Yj s tab 48=Word order ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 heap ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->YOh t tab(2*cap).
Proof.
intros Code R Old OldOrd T Head Hp Lim Ah Al AO Size Grow Fit Large Run.
pose proof R as(Lo&NR&OR);assert(Low:w2n tab+88<=w2n heap)by lia.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt idx);lia).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydj _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YH9=Some(ValWord(n2w 0)))by(unfold one;cbn[YH9 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydj _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(Ydv _ _ _ _ _(fun a b r R=>QcJ.Yiq(If Yz5 Yuy panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:Y1v two tab heap cap stride)by(unfold Y1v;auto).
assert(Test:eval two Yz5=Some(ValWord(n2w 1))).
{ unfold Yz5;cbn[eval];rewrite(Ydj two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yuy,two)=(None,u))in Guard.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Guard));exact T2).
pose proof(Yabw two u tab heap cap stride 64 ltac:(auto)Code T2 H Low Lim Fit Large Guard)as K.
change(Yj u tab 64=Yj two tab 64)in K.
assert(Slot:Yan u tab 64 idx)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(YbYS two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(((nodes&ord&R2&_&_&_&NP&OP) &_) &_).
destruct(YblK two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(Key&oo&stop&Order&Stop&Bound&As).
destruct(YbjY two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia)Fit Large Guard)as(nn&Ptr&AN&Above&Copy).
destruct(Ybkp two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia)ltac:(lia)Fit Large Guard)as(oo' &PtrO&AO' &_).
rewrite NP in Ptr;injection Ptr as<-;rewrite OP in Order,PtrO;injection Order as<-;injection PtrO as<-.
assert(Gl:globals finish=globals u)by(exact(globals_check_sound _ YAP YabW eq_refl u finish _(eq_trans(evaluate_code_invariant _ _ _ _ Guard)Code)End)).
pose proof(YbjX u finish tab idx ret Tu Slot End)as Keep.
assert(Hdr:forall f,f<64 ->Yj finish tab f=Yj u tab f).
{ intros f B;unfold Yj;apply Keep;intro E;apply Yds in E;[lia|change(f<18446744073709551616);lia|reflexivity]. }
change(YOh finish tab(2*cap));exists heap,nodes,ord,stop.
rewrite !Hdr by lia;split;[exact Key|split;[exact NP|split;[exact OP|]]].
split;[exact Ah|split;[exact AN|split;[exact AO'|split;[unfold Yo;rewrite Gl;exact Stop|]]]].
exact(conj As Bound).
Qed.
End QaEL.
Module QaEM.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QaZ Qec QaAi Qx0 QaBI QaDt Q3w Qly QaCj Qx4 QaCg QBM Q27 Qy5 QaCO QOa QaCk Q4t Ql6 QaEL QdI Qi6.
Import alignment.
Import QaEJ.
Definition YblM {F}(s:state 64 F) (keys nodes order:word 64)cap:=aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\
exists hp,Yo s hp/\aligned 3 hp/\w2n order+(cap+1)*8<=w2n hp.
Lemma YblN {F}(s:state 64 F)tab keys nodes order pos size stride cap:YdI s tab keys nodes order pos size stride cap ->YOh s tab cap ->YblM s keys nodes order cap.
Proof.
intros(_&_&_&_&_&_&_& (_&K) & (_&N) &_& (_&O))
(k&n&o&hp&K0&N0&O0&Ak&An&Ao&Hp&Ah&End).
rewrite K in K0;injection K0 as<-;rewrite N in N0;injection N0 as<-;rewrite O in O0;injection O0 as<-.
exact(conj Ak(conj An(conj Ao(ex_intro _ hp(conj Hp(conj Ah End)))))).
Qed.
Lemma YblO {F}(s:state 64 F)tab keys nodes order pos size stride cap:YdI s tab keys nodes order pos size stride cap ->YblM s keys nodes order cap ->YOh s tab cap.
Proof.
intros(_&_&_&_&_&_&_& (_&K) & (_&N) &_& (_&O))
(Ak&An&Ao&hp&Hp&Ah&End).
exists keys,nodes,order,hp;auto 9.
Qed.
Lemma YblP {F}(s t:state 64 F)tab cap:globals t=globals s ->(forall off,off=32 \/off=40 \/off=48 ->Yj t tab off=Yj s tab off) ->YOh s tab cap ->YOh t tab cap.
Proof.
intros G H(k&n&o&hp&K&N&O&Ak&An&Ao&Hp&Ah&End).
exists k,n,o,hp;rewrite !H by auto;unfold Yo in*;rewrite G;auto 10.
Qed.
Theorem YblQ {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->cap<w2n idx<=cap+1 ->YdI s tab keys nodes order pos size stride cap ->aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->YOh t tab(2*cap).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Ah An Ao Bound Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y3p,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:YjA cap stride/\ YjK cap stride).
{ unfold YjA,YjK;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacJ entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbYU entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(Yac2 entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold Yac0 in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
pose proof Lz as(Range&_&_&_&_&_&_&_&Ns&_).
destruct(YbW1 pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia)
(Ydj pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaS _ _ _)Bp Tail)as(Id&Dom&Hdr).
pose proof(YblL entry z tab heap nodes order idx cap stride _(proj1 M)Ranges(proj2 N)(proj2 O)eq_refl Head Hp Lim Ah An Ao Bound(proj1 Grow)Fit Large Node)as At.
change(YOh fin tab(2*cap));refine(YblP pre fin tab(2*cap)_ _ At).
- exact(globals_check_sound _ YAP Y3p eq_refl pre fin _ Cp Tail).
- intros off Cases;apply Hdr;lia.
Qed.
Theorem YblR {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:fresh_layout s tab keys nodes order pos size stride cap ni ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->YOh t tab(2*cap).
Proof.
intros(Layout&Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Ah An Ao Bound Run;pose proof(proj1 M)as Code.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YblQ entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Ah An Ao Bound Call)as Arrays.
destruct(YblH entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> &ns&ord&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof New as((Range&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord ns))by(exact(Ydj pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k YbWA ->exists i,Ya pre k i/\w2n i<=2*cap).
{ intros k[<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply YaS|lia].
- exists nl;split;[apply Yat;[discriminate|exact L]|lia].
- exists n;split;[apply Yat;[discriminate|exact N]|lia].
- exists p;split;[apply Yat;[discriminate|exact P]|lia]. }
assert(Final:fresh_layout fin tab heap ns ord pos size stride(2*cap)(ni+n2w 1)%w).
{ apply(Ybc7 pre fin);[|exact New].
intros off w Small Keep Slot;exact(YbWJ pre fin tab ns ord(2*cap)w off ret Small Keep Range Tp Read Slot Binds Tail). }
destruct(YblN pre tab heap ns ord pos size stride(2*cap) (proj1 New)Arrays)as(Ak&Am&Ao' &stop&Hstop&As' &Space).
change(YOh fin tab(2*cap));apply(YblO fin tab heap ns ord pos size stride _(proj1 Final));split;[exact Ak|split;[exact Am|split;[exact Ao'|]]].
exists stop;split;[unfold Yo;rewrite(globals_check_sound _ YAP YuB eq_refl pre fin _(eq_trans(evaluate_code_invariant _ _ _ _ Call)Code)Tail);exact Hstop|auto].
Qed.
End QaEM.
Module QaEN.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n QaCc QaCM Qlm Qlu Q3d QKb QaEI QdO QlC QaEJ QaEK QfU QBM Ql6 QaEM.
Theorem YblS {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:fresh_layout s tab keys nodes order pos size stride cap next ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->YOh t tab(2*cap).
Proof.
intros(Lay&Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Ah An Ao Bound Run.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5F entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &Globals&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yz)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Heap:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Globals;exact Hp).
exact(YblR pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YQ _ _ _ _ Call M)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Ah An Ao Bound Tail).
Qed.
End QaEN.
Module QaEO.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n QaCc QaCM Qlm Qlu Q3d QKb QaEI QdO QlC QaEJ QaEK QfU QBM.
Theorem YblT {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:fresh_layout s tab keys nodes order pos size stride cap next ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->exists ns ord,fresh_layout t tab heap ns ord(pos+n2w 1)%w size stride(2*cap)((next+n2w 1)+n2w 1)%w.
Proof.
intros(Lay&Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5F entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &Globals&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yz)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Heap:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Globals;exact Hp).
exact(YblI pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YQ _ _ _ _ Call M)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail).
Qed.
End QaEO.
Module QaEP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl Qdi QaE7 QaE8 Q6n QZV QZQ QaE9 QaEA QaEB QaDt QaCM Qnb Qlm Qlu QaBB Q4Y Qb3.
Theorem YblU {F}(s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdI s tab keys old order count size stride cap ->YI8 s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yli s old)root d p n ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->YjA cap stride ->YjK cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->Ybky tab heap key size ->live n ->w2n d<w2n bits ->YS2 s old bits live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists ns ord,YdI t tab heap ns ord count size stride(2*cap) /\
YI8 t tab ns ord root(n2w size)pos nl(2*cap)live tag/\
insertion_parent live tag(Yli t ns)root d p n/\
YS2 t ns bits live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(Ybkt s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run)as(_&ns&ord&Lay2&Stage2&Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R&KeyLow&KeyEnd&_&Width&_&_&Ks&Ns&_&Os).
pose proof R as(HLow&NR&OR);pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Stage2 as(_& (Tree2&_) &_).
destruct(Ybkr s t tab heap old order idx cap stride ret(proj1 M)R(proj2 Ns)(proj2 Os)T Head Hp Lim An Ao End(proj1 Grow)Fit Large Run)as(moved&ord2&Ptr&_&_&_&_&_&_&Copy&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_& (_&Ptr2) &_);rewrite Ptr2 in Ptr;injection Ptr as<-.
assert(Keys:=Ybkx s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia)Lim Ak Ah(proj2 Ks) (proj1 Grow)Fit Large Run).
assert(SmallBits:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(Ybku s t old ns bits live tag(fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride)n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold Ykl;destruct b;f_equal;[pose proof(Copy i 2(Bounds i V)ltac:(lia))as E|pose proof(Copy i 1(Bounds i V)ltac:(lia))as E];cbn in E;rewrite E;reflexivity.
- intros i q[V| ->]B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- eapply(Ybl0 s t tab heap cap stride idx ret key size d(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run KLow).
apply N.Div0.div_lt_upper_bound;lia.
- exact Facts.
Qed.
End QaEP.
Module QaEQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QZ Q5Z Qjl Qay Q5s QgA QcZ Qxa QnU QeP QbM Ql2 Qae Qg1 Qad Qos Qa5 Qa0 QdI Qi6 Qbb QlC Qy3 QaBH QA2 QaBb QaBc QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf QjQ QaBi QaBj Qef QaH QiO QdO Qmk QaBI Qnl Qdi QaE7 QaE8 Q6n QZV QZQ QOa QaCQ QaE9 Q3w QaEF QaEG QaCM Qlm.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qvk QK3 QaEE Q7l QLU Q2e QKb QaEH QaCb Qnb Qb3 QfV QaEP QaEC.
Lemma YblV tab heap nodes ord cap stride key size:Ybky tab heap key size ->w2n key+size<=w2n heap ->w2n heap<=w2n nodes ->w2n nodes<=w2n ord ->YPz tab heap nodes ord cap stride key size.
Proof.
intros Q End NS OS;split;[now left|intros a J]. destruct(Q a J)as(B&H).
split;[exact H|split;[left;exact B|split;left;lia]].
Qed.
Theorem YblW {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdI s tab keys old order count size stride cap ->YI8 s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yli s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->YjA cap stride ->YjK cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->Ybky tab heap key size ->w2n key+size<=w2n heap ->live n ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YS2 s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,YbbW t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag/\w2n heap+(2*cap+1)*stride<=w2n nodes/\YS2 t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y3p,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YblU entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Call)as(nodes&ord&Layout2&Stage2&Parent&Moved).
destruct(Yac2 entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp ltac:(pose proof(proj1 Layout)as(G0&G1&G2);lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Call)as(-> &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(YYe pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout2 as(_&_&Room&_&Width&_).
destruct(Ybl4 pre fin tab heap nodes ord size stride(2*cap)root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia)Sub Small Moved Room Width(Ybl1 _ _ _ _ _ _ _ _ _ _ Layout2 Foot Space)ltac:(pose proof(w2n_lt heap);lia) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done&Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
Qed.
Theorem YblX {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdI s tab keys old order count size stride cap ->YI8 s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yli s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->YjA cap stride ->YjK cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->Ybky tab heap key size ->w2n key+size<=w2n heap ->Ya s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YS2 s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->exists nodes ord,YuT t tab nodes ord(YpX p idx root)size count(2*cap)(Ykb live idx nl)(Ylo tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Foot Space Key Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YblW entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Call)as(-> &ns&ord&Ready&AllKeys& (Located&Leaf&Part&Prefix&Opp) &Query&NewBit&Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Ready as((Range&BoundI&CPos&Low&KeyRoom&Size&_) &_).
exists ns,ord;change(YuT fin tab ns ord(YpX p idx root)size count(2*cap)(Ykb live idx nl)(Ylo tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(Ybl5 pre fin tab heap ns ord root size stride pos idx nl n p d(2*cap)live tag key witness side ret Ready NZ ltac:(lia)ltac:(lia)Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
- exact AllKeys.
- destruct Lay as(_&_&_&_&Width&_);exact Width.
- eapply YblV;[exact Foot|exact Space|lia|destruct Range as(_&NR&_);lia].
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
End QaEQ.
Module Qme.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay QaC QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QdO QlC QiO Qnl Qvk QxB Qeo Qef QaH Qph Qy3 Qec.
Import Q1a Qx4 QjQ Q3n QJC Q27 QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n QaCc QaCM Qlm Qlu Q3d QKb QaEI.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaEJ QaEK QfU QBM.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaBo Q58 Q8R QwP Qac QAQ QOB QZv Q4I QaCd QaBs QaCh QaEN Ql6 QaEO.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaC8 QaCF QJk QMB QaCK QaCL QRf Qou QuW Q4Y QaCf.
Import QmC Qdy Qb3 QfV QaEC QaEQ.
Definition YoU tab heap keys nodes ord cap stride key size:=Ybky tab heap key size/\ w2n key+size<=w2n heap/\YPz tab keys nodes ord cap stride key size.
Theorem YblY {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdI s tab keys nodes order pos size stride cap ->YCR s tab nodes order root(n2w size)pos cap live tag ->Ydh s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Yli s nodes)root d p n ->w2n d<w2n(tag n) ->YCv s nodes bits live tag stored n witness d side ->YcU s key d=Some side ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored witness)q) ->Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YoU tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->exists ns ord,YuT t tab ns ord(YpX p ni root)size count(2*cap)(Ykb live ni next)(Ylo tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y5F entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbWe entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZG entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YI3 pre nodes root bits cap live tag).
{ apply(Y0q s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yli pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yli,Yft in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YI8 pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZH entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Ybl6 entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier(proj2(proj2 Sep))ltac:(pose proof(w2n_lt heap);pose proof(proj1(proj2 Sep));lia)M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Hp2:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Gl;exact Hp).
assert(Fits:YjA cap stride/\YjK cap stride).
{ unfold YjA,YjK;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yz)with 2952790016 in OR2;nia. }
exact(YblX pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret(YQ _ _ _ _ Call M)ltac:(destruct Ranges as(_&NR&_);lia)Layout Stage Pr
ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)Str Ak Ah KB(proj1 Sep) (proj1(proj2 Sep))ltac:(apply Yat;[discriminate|exact K])ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))KF Tail).
Qed.
Theorem YblZ {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdI s tab keys nodes order pos size stride cap ->YCR s tab nodes order root(n2w size)pos cap live tag ->Ydh s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Yli s nodes)root d p n ->w2n d<w2n(tag n) ->YCv s nodes bits live tag stored n witness d side ->YcU s key d=Some side ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored witness)q) ->Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YoU tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->exists ns ord,YvL t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
destruct(YblY s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run)as(ns&ord&Routed).
pose proof Index as(Ranges&_&_&_&_&_&_& (_&_&Bounds&_) &_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(YblT s t tab heap keys nodes order pos size stride cap next n p d value ret(conj Lay Head)Hp ltac:(destruct Ranges as(A&B&_);lia)Lim Min Room Pos BN BP M T Bit V N P Run)as(nodes2&order2&Layout).
pose proof Layout as((_&_&_&_&_&_&_&_& (_&NPtr) &_& (_&OPtr)) &_).
pose proof Routed as((_&_&_&_& (_&N2) & (_&O2) &_) &_).
rewrite NPtr in N2;injection N2 as<-;rewrite OPtr in O2;injection O2 as<-.
exists nodes2,order2;split;[exact Layout|exists(YpX p ni root),(Ykb live ni next),(Ylo tag ni next d bits);split;[exact Routed|]].
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(NI:w2n ni=cap+1)by(unfold ni;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0)as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.
Theorem Ybla {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdI s tab keys nodes order pos size stride cap ->YCR s tab nodes order root(n2w size)pos cap live tag ->Ydh s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YoU tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YKo s nodes live tag stored bits ->YPd s nodes live tag stored bits ->YcU s key d=Some side ->YcU s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored leaf)q) ->lookup_path(Yt0 s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE1 YjH,s)=(Some(panSem.Return ret),t) ->exists ns ord,YvL t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w/\YOh t tab(2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yz)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaN s t YjH nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydj s tab 40 nodes T ND NV)(Ydj s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCv s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,YvL fin tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w).
{ apply(YblZ u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(Yo(Yl u)heap)|change(YdI(Yl u)tab keys nodes order pos size stride cap)|change(YCR(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydh(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yli(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(YCv(Yl u)nodes bits live tag stored i leaf d side)|change(YcU(Yl u)key d=Some side)|change(forall q,w2n q<w2n d ->YcU(Yl u)key q=YcU(Yl u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:YOh fin tab(2*cap)).
{ apply(YblS u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(Yo(Yl u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(Yl u));rewrite Fr;exact M. }
destruct Post as(ns&ord&Post);exists ns,ord;split;[|change(YOh(Yl t)tab(2*cap));rewrite<-Final;exact Frame];change(YvL(Yl t)tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w);rewrite<-Final;exact Post.
Qed.
Theorem Yblb {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdI s tab keys nodes order pos size stride cap ->YuT s tab nodes order root size pos cap live tag stored ->Ydh s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YoU tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YkF size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yok=Some(ValWord(stored leaf)) ->lookup_path(Yt0 s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->Ybk7 t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbI s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yl t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(YbcB pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];apply(YbbP fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(Ybb2 pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YbbG _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Ybla pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(ns&ord&Ready&Storage).
exists ns,ord;split;[|change(YOh(Yl t)tab(2*cap));rewrite Frame;exact Storage];change(YvL(Yl t)tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem Yblc {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap next value key ret:YvL s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YoU tab heap keys nodes order cap stride key size ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YkF size ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ybk7 t tab heap keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbQ entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXL entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Yms=Some(ValWord(n2w 0))).
{ cbn[Yms eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yok=Some(ValWord(stored leaf))).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Ybk7 last tab heap keys nodes order size stride cap pos next).
apply(Yblb st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(YdI(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbP s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydh(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(Yo(Yl st0)heap);rewrite F0;exact Hp.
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
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(Yt0(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qme.
Module Qgh.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QaED Qme.
Definition YHB {F} (s:state 64 F) (heap tab:word 64)size stride:=exists keys nodes order half pos next,let cap:=2*half in
YvL s tab keys nodes order size stride cap pos next/\
0<w2n next<=cap/\w2n next=2*w2n pos/\1<=half/\
aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\w2n order+(cap+1)*8<=w2n heap.
Definition YG8 {F} (s:state 64 F) (heap tab:word 64)size stride(P:word 64 ->word 64 ->word 64 ->N ->Prop) :=exists keys nodes order half pos next,let cap:=2*half in
P keys nodes order cap/\
YvL s tab keys nodes order size stride cap pos next/\
0<w2n next<=cap/\w2n next=2*w2n pos/\1<=half/\
aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\w2n order+(cap+1)*8<=w2n heap.
Theorem Ybld {F} (s t:state 64 F)tab heap key value ret size stride lanes P:YG8 s heap tab size stride P ->
(forall oldk oldn oldo cap ns ord,P oldk oldn oldo cap ->w2n heap<=w2n ns ->w2n heap<=w2n ord ->P heap ns ord(2*cap)) ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yz ->sourceBase<=w2n tab ->YkF size ->stride=8*lanes ->
(forall keys nodes ord cap pos next,YvL s tab keys nodes ord size stride cap pos next ->P keys nodes ord cap ->YoU tab heap keys nodes ord cap stride key size) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop,Yo t stop/\aligned 3 stop/\ w2n heap<=w2n stop<=w2n Yz/\
YG8 t stop tab size stride P.
Proof.
intros(keys&nodes&order&half&pos&next&Protected&Ready&Bounds&Twice&Min&Ak&An&Ao&End)Growth Hp Ah Limit Base Width Lanes Query M T K V Run.
set(cap:=2*half)in*.
pose proof Ready as((((TL&NR&ORoom) &KL&_) &_) &_).
change(w2n Yz)with 2952790016 in ORoom.
pose proof(Query keys nodes order cap pos next Ready Protected)as Regions.
assert(Front:YaJ(w2n heap)(globals s))by(exists heap;split;[exact Hp|lia]).
destruct(YGG(w2n heap)s t _ M Front Run Logic.I)as(stop&Ptr&Grows&Fits).
destruct(YYQ s t _ M(ex_intro _ heap(conj Hp Ah))Run Logic.I)as(h&Other&Al).
rewrite Ptr in Other;injection Other as<-. exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]].
assert(Next:w2n((next+n2w 1)+n2w 1)%w=w2n next+2).
{ rewrite !Yq by(change(dimword 64)with 18446744073709551616;try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);lia. }
assert(Count:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hit:YvL t tab keys nodes order size stride cap pos next ->YG8 t stop tab size stride P).
{ intro R;exists keys,nodes,order,half,pos,next;split;[exact Protected|split];[exact R|].
repeat split;try assumption;unfold cap in*;lia. }
destruct(N.eq_dec(w2n next)cap)as[Edge|Spare].
- destruct(Yblc s t tab heap keys nodes order pos size stride lanes cap next value key ret Ready
ltac:(lia)Edge ltac:(lia)Hp Limit ltac:(lia)Ak An Ao Ah End Lanes ltac:(unfold cap;lia)Regions M T V K Width Run)as[Same|(ns&ord&New&Storage)];[exact(Hit Same)|].
destruct(YbkB _ _ _ _ _ _ _ _ _ _ New Storage)as(hp&HP&AK&AN&AO&Room).
unfold Yo in HP;rewrite Ptr in HP;injection HP as<-.
exists heap,ns,ord,cap,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split.
+pose proof New as((((NT&NN&NO) &NK&KN&_) &_) &_).
assert(HN:w2n heap<=w2n ns)by(exact(N.le_trans _ _ _(N.le_add_r _ _)KN)).
eapply Growth;[exact Protected|exact HN|exact(N.le_trans _ _ _ HN(N.le_trans _ _ _(N.le_add_r _ _)NN))].
+split;[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in*;lia.
- destruct(YblB s t tab keys nodes order pos size stride cap next value key ret Ready
ltac:(lia)ltac:(lia)ltac:(lia) (proj2(proj2 Regions))ltac:(pose proof(proj1(proj2 Regions));pose proof(w2n_lt heap);lia)M T V K Width Run)as[Same|New];[exact(Hit Same)|].
exists keys,nodes,order,half,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact Protected|split];[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in*;lia.
Qed.
Theorem Yble {F} (s t:state 64 F)tab heap key value ret size stride lanes:YHB s heap tab size stride ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yz ->sourceBase<=w2n tab ->YkF size ->stride=8*lanes ->
(forall keys nodes ord cap pos next,YvL s tab keys nodes ord size stride cap pos next ->YoU tab heap keys nodes ord cap stride key size) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop,Yo t stop/\aligned 3 stop/\ w2n heap<=w2n stop<=w2n Yz/\
YHB t stop tab size stride.
Proof.
intros(keys&nodes&ord&half&pos&next&Layout)Hp Ah Lim Base Width Str Query M T K V Run.
eassert(Entry:YG8 s heap tab size stride(fun _ _ _ _=>True)).
{ exists keys,nodes,ord,half,pos,next;auto. }
destruct(Ybld s t tab heap key value ret size stride lanes _ Entry
ltac:(intros;exact Logic.I)Hp Ah Lim Base Width Str(fun k n o c p nx R _=>Query k n o c p nx R)M T K V Run)as(stop&Ptr&Al&Grows&ks&ns&os&h&p&n&_&Post).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Grows|]]].
exists ks,ns,os,h,p,n;exact Post.
Qed.
End Qgh.
Module Qaq.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN QaE5 QCg.
Definition YV(base:word 64)bytes(other:word 64)len:=w2n base+bytes<=w2n other \/w2n other+len<=w2n base.
Definition YB(base:word 64)bytes(a:word 64) :=w2n base<=w2n a/\w2n a+8<=w2n base+bytes.
Lemma Yblf base bytes a heap:88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(heap:word 64) ->YB base bytes a ->exists out:word 64,w2n base<=w2n out+80/\w2n out+96<=w2n base+bytes/\
cells(YYJ out(n2w 0)(n2w 0))a.
Proof.
intros Low Size Room(Start&End);pose proof(w2n_lt heap)as Top;pose proof(w2n_lt a)as Fit.
destruct(N.le_gt_cases(w2n a+16)(w2n base+bytes))as[First|Last].
- exists(n2w(w2n a-80));assert(Off:w2n(n2w(w2n a-80):word 64)=w2n a-80)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|left;apply w2n_11;rewrite Yq,Off;lia]].
- exists(n2w(w2n a-88));assert(Off:w2n(n2w(w2n a-88):word 64)=w2n a-88)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|right;apply w2n_11;rewrite Yq,Off;lia]].
Qed.
Definition YnJ base bytes tab keys nodes ord cap stride:=YV base bytes tab 88/\YV base bytes keys((cap+1)*stride) /\
YV base bytes nodes((cap+1)*32) /\YV base bytes ord((cap+1)*8).
Lemma Yblg {F}(s t:state 64 F)tab keys nodes ord pos size stride cap next heap key value ret base bytes:mapped s ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
((Yd7 s tab/\Ydh s tab(n2w 0)next cap stride/\w2n next<=cap/\w2n pos<cap/\
YdI s tab keys nodes ord pos size stride cap) \/
(YkF size/\YvL s tab keys nodes ord size stride cap pos next/\
0<w2n next/\w2n next<=cap+1/\(w2n next<=cap ->w2n pos<cap))) ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->YnJ base bytes tab keys nodes ord cap stride ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,YB base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Size Fits(HT&KS&NS&OS)Run a Own.
destruct(Yblf _ _ _ _ Base Size Fits Own)as(out&Low&End&Cell).
refine(Ybjy s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia)Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+intros c Includes;destruct Includes as[->| ->];unfold YvI;rewrite Yq by(pose proof(w2n_lt heap);lia);unfold YV in KS,NS,OS;repeat split;lia.
+destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.
End Qaq.
Module QKc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl Qdi QaE7 QaE8 Q6n QZV QZQ QaE9 QaEA QaEB QaCM Qnb Qlm Qlu QaBB Q4Y QaP QaDt QaDs QCg Qk0 Qb3 QaDm QfF Q3d QfV Qgh Qme.
Definition Yblh tab keys nodes ord cap stride:footprint:=fun a=>~YvI a tab 88 \/ ~YvI a keys((cap+1)*stride) \/
~YvI a nodes((cap+1)*32) \/ ~YvI a ord((cap+1)*8).
Lemma Ybli keys bytes key size:w2n key+size<=dimword 64 ->(forall a,Ycz key size a ->YvI a keys bytes) ->w2n key+size<=w2n keys \/w2n keys+bytes<=w2n key \/bytes=0 \/size=0.
Proof.
intros Fit Apart;destruct(N.le_gt_cases(w2n key+size)(w2n keys))as[L|L];[now left|right].
destruct(N.le_gt_cases(w2n keys+bytes)(w2n key))as[R|R];[now left|right].
destruct(N.eq_dec bytes 0)as[->|B];[now left|];destruct(N.eq_dec size 0)as[->|S];[now right|exfalso].
set(b:=N.max(w2n keys)(w2n key));set(j:=b-w2n key).
assert(J:j<size/\w2n key+j=b/\w2n keys<=b<w2n keys+bytes)by(unfold j,b;lia).
specialize(Apart _(ex_intro _ j(conj(proj1 J)eq_refl)));unfold YvI in Apart.
rewrite(YnA key size j Fit(proj1 J))in Apart;lia.
Qed.
Lemma Yblj tab heap keys nodes ord cap stride key size:0<size ->size<=stride ->w2n key+size<=dimword 64 ->
(forall a,Ycz key size a ->w2n a+8<=w2n heap) ->Yin(Ycz key size)(Yblh tab keys nodes ord cap stride) ->YoU tab heap keys nodes ord cap stride key size.
Proof.
intros Width S Fit Below Apart.
assert(Ranges:forall a,Ycz key size a ->YvI a tab 88/\
YvI a keys((cap+1)*stride) /\YvI a nodes((cap+1)*32) /\YvI a ord((cap+1)*8)).
{ intros a Own;specialize(Apart a Own);unfold Yblh in Apart.
repeat split;apply NNPP;intro Bad;apply Apart;tauto. }
assert(J:size-1<size)by lia.
pose proof(Below _(ex_intro _(size-1)(conj J eq_refl)))as End.
rewrite(YnA key size(size-1)Fit J)in End.
split;[intros a Own;split;[exact(Below a Own)|exact(proj1(Ranges a Own))]|split;[lia|split;[|exact Ranges]]].
destruct(Ybli keys((cap+1)*stride)key size Fit(fun a H=>proj1(proj2(Ranges a H))))as[L|[R|[Z|Z]]];try tauto;nia.
Qed.
End QKc.
Module Qfp.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN QaE5 QCg Qgh Qaq QKc Qme Qb3.
Definition YvO(owns:word 64 ->N ->Prop)tab stride keys nodes ord cap:=forall base bytes,owns base bytes ->YnJ base bytes tab keys nodes ord cap stride.
Lemma contained_outside base bytes a other len:YB base bytes a ->YV base bytes other len ->YvI a other len.
Proof. unfold YB,YV,YvI;intros[? ?] [?|?];[left|right];lia. Qed.
Theorem Yblk {F} (s t:state 64 F)tab heap key value ret size stride lanes(owns:word 64 ->N ->Prop):YG8 s heap tab size stride(YvO owns tab stride) ->
(forall base bytes,owns base bytes ->88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n heap) ->
(forall a,Ycz key size a ->exists base bytes,owns base bytes/\YB base bytes a) ->w2n key+size<=dimword 64 ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yz ->sourceBase<=w2n tab ->YkF size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(exists stop,Yo t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yz/\
YG8 t stop tab size stride(YvO owns tab stride)) /\
forall base bytes a,owns base bytes ->YB base bytes a ->memory t a=memory s a.
Proof.
intros Entry Bounds Query Fit Hp Ah Limit Base Width Str M T K V Run.
split.
- eapply Ybld;[exact Entry| |exact Hp|exact Ah|exact Limit|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+intros ks ns os cap ns' os' Sep Nodes Order b len Hb.
destruct(Sep b len Hb)as(Header&_);destruct(Bounds b len Hb)as(_&_&End).
split;[exact Header|split;[left;exact End|split;left;lia]].
+intros ks ns os cap pos next Ready Sep.
pose proof Ready as(((_&_&_&_&Small&_) &_) &_).
apply Yblj;[unfold YkF in Width;lia|exact Small|exact Fit| |].
*intros a H;destruct(Query a H)as(b&len&Hb& [_ End]);specialize(Bounds b len Hb);lia.
*intros a H;destruct(Query a H)as(b&len&Hb&Own).
destruct(Sep b len Hb)as(A&B&C&D);unfold Yblh.
pose proof(contained_outside _ _ _ _ _ Own A);pose proof(contained_outside _ _ _ _ _ Own B);pose proof(contained_outside _ _ _ _ _ Own C);pose proof(contained_outside _ _ _ _ _ Own D);tauto.
- intros b len a Hb Cell;destruct Entry as(ks&ns&os&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
destruct(Bounds b len Hb)as(Low&Size&Below).
pose proof Ready as((((Floor&NR&ORoom) &_) &_) &_).
eapply Yblg with(tab:=tab)(heap:=heap)(keys:=ks)(nodes:=ns)(ord:=os)(cap:=2*half)(stride:=stride)(pos:=pos)(size:=size)(next:=next)(key:=key)(value:=value);
[exact M|exact Hp|lia|exact Limit| |exact T|exact K|exact V| |exact Low|exact Size|exact Below|exact(Sep b len Hb)|exact Run|exact Cell].
+lia.
+right;split;[exact Width|split;[exact Ready|]];lia.
Qed.
End Qfp.
Module QdB.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh Qb3.
Section ProtectedUnion.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N)
(owns:word 64 ->N ->Prop).
Definition Yb6 key:=w2n key+size<=dimword 64/\
forall a,Ycz key size a ->exists b len,owns b len/\YB b len a.
Definition Ybll(s:state 64 F) :=forall t:state 64 F,memaddrs t=memaddrs s ->
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) ->Ybkm t src Yb6.
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")src.
Hypothesis Dst:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:YkF size.
Hypothesis Str:stride=8*lanes.
End ProtectedUnion.
End QdB.
Module Qnt.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB QY Qef QaH Qb3.
Lemma Yblm(keys leaf:word 64)size stride lanes cap:aligned 3 keys ->stride=8*lanes ->size<=stride ->w2n leaf<=cap ->w2n keys+(cap+1)*stride<dimword 64 ->let key:=(keys+leaf*n2w stride)%w in
w2n key+size<=dimword 64/\
forall a,Ycz key size a ->YB keys((cap+1)*stride)a.
Proof.
intros A Step Width Index End key.
assert(I:w2n leaf*stride+stride<=(cap+1)*stride)by nia.
assert(E:w2n key=w2n keys+w2n leaf*stride).
{ unfold key;rewrite<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w,Yq by lia;reflexivity. }
apply aligned_iff in A;change(w2n keys mod 8=0)in A.
assert(R:((cap+1)*stride)mod 8=0)by(rewrite Step;replace((cap+1)*(8*lanes))with(((cap+1)*lanes)*8)by ring;apply N.mod_mul;discriminate).
split;[lia|]. intros a(j&J& ->);unfold YB;rewrite(YnA key size j)by lia.
lia.
Qed.
Theorem Ybln {F} (s:state 64 F)src keys nodes ord size stride lanes cap pos next(owns:word 64 ->N ->Prop):YvL s src keys nodes ord size stride cap pos next ->w2n next<=cap ->aligned 3 keys ->stride=8*lanes ->owns src 88 ->owns keys((cap+1)*stride) ->owns ord((cap+1)*8) ->Ybll src size owns s.
Proof.
intros((Lay&_) &root&live&tag& (Index&_) &Live)Next Al Step Header KeyArray OrdArray.
destruct Lay as((NR&ORoom&Fit) &Tab&Nodes&Pc&Small&_&Str&Ks&_&Count&Order).
destruct Index as(_&_&_&_&_&_&_&_&Rows).
change(w2n Yz)with 2952790016 in Fit.
intros t Dom Same.
assert(Slot:forall off v,off<=48 ->Yan s src off v ->Yan t src off v).
{ intros off v B[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Same src 88 _ Header);[exact V|]].
unfold YB;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists pos;split;[apply Slot;[lia|exact Count]|]. intros i In;destruct(Rows i In)as(leaf&Read&Valid).
specialize(Live leaf Valid);exists keys,(n2w stride),ord,leaf.
split;[apply Slot;[lia|exact Ks]|split;[apply Slot;[lia|exact Str]|split;[apply Slot;[lia|exact Order]|split]]].
- rewrite(Same ord((cap+1)*8)_ OrdArray);[exact Read|].
unfold YB,Yfq;rewrite<-(n2w_w2n i)at 1 2;rewrite !word_mul_n2w,!Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Yblm keys leaf size stride lanes cap Al Step Small ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia))as(End&Words).
split;[exact End|intros a H;exists keys,((cap+1)*stride);auto].
Qed.
End Qnt.
Module Qiv.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl QY.
Definition YtA tab ks ns ord cap stride(b:word 64)len:=
(b=tab/\len=88) \/ (b=ks/\len=(cap+1)*stride) \/ (b=ns/\len=(cap+1)*32) \/(b=ord/\len=(cap+1)*8).
Theorem Yblo {F}(s t:state 64 F)tab ks ns ord size stride lanes cap pos next:YvL s tab ks ns ord size stride cap pos next ->w2n next<=cap ->aligned 3 ks ->stride=8*lanes ->YkF size ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,YtA tab ks ns ord cap stride b len ->YB b len a ->memory t a=memory s a) ->YvL t tab ks ns ord size stride cap pos next.
Proof.
intros((Layout&Head) &root&live&tag& (Idx&Part&Prefix) &Bound)Nx Al Step Width Dom Endian Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Slot:forall off v,off<=80 ->Yan s tab off v ->Yan t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold YB;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(YbQ ns i(n2w off))=memory s(YbQ ns i(n2w off))).
{ intros i off Live O;pose proof(Bound i Live)as Valid;apply(Same ns((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold YB;rewrite(Yri ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),Of;lia. }
split.
- split.
+pose proof(proj1 Layout)as Range;unfold YdI;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
- exists root,live,tag;split;[|exact Bound].
pose proof Idx as(_&_&_&_&_&_&Root&Tree&Rows).
split.
+split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(Y0q s t ns ns root _ cap live tag Tree);intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In)as(i&Read&Alive);exists i;split;[|exact Alive].
rewrite(Same ord((cap+1)*8));[exact Read|right;right;right;auto|].
unfold YB;rewrite(YMW ord j cap OR ltac:(lia));lia.
+set(bits:=n2w(size*8):word 64)in*.
assert(Tree0:Yq8 s ns bits live tag)by(unfold bits;rewrite<-word_mul_n2w;exact(proj1 Tree)).
apply(Ybaw s t ns ns bits live tag Tree0(fun i=>Qlm.slot_address ks i stride)(fun i=>Qlm.slot_address ks i stride));[| |exact Part|exact Prefix].
*intros i side Alive _;unfold Ykl;destruct side;rewrite Node by(assumption||lia);reflexivity.
*intros i q Alive Tag Cut;pose proof(Bound i Alive)as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(Yblm ks i size stride lanes cap Al Step Small ltac:(lia)Fit)as(_&Cells).
assert(A:Qlm.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qlm.slot_address,byte_offset;rewrite<-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
unfold YcU,Yhv,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto].
Qed.
End Qiv.
Module QcC.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh Qb3 Qy3.
Definition YzE {F}(s:state 64 F) (heap tab:word 64)size stride(owns:word 64 ->N ->Prop):=exists ks ns ord half,let cap:=2*half in
YdI s tab ks ns ord(n2w 0)size stride cap/\
Ydh s tab(n2w 0)(n2w 1)cap stride/\Yd7 s tab/\1<=half/\
aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n heap/\
YvO owns tab stride ks ns ord cap.
Theorem Yblp {F}(s t:state 64 F)tab heap size stride owns key value ret:YzE s heap tab size stride owns ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n heap) ->Yo s heap ->w2n heap<=w2n Yz ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yo t heap/\YG8 t heap tab size stride(YvO owns tab stride) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)Bounds Hp Limit M T K V Run.
set(cap:=2*half)in*.
destruct(YbWi s t tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word value)ret M T V
Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Run)as(G&Ready).
split;[unfold Yo;rewrite G;exact Hp|split].
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split;[exact Sep|split].
+apply YbcW;[lia|exact Ready].
+repeat split;try assumption;change(2<=2*half);lia.
- intros b len a O Own;destruct(Bounds _ _ O)as(Low&Size&Fits).
pose proof Lay as((Floor&NR&ORoom) &_).
eapply Yblg with(tab:=tab)(heap:=heap)(pos:=n2w 0)(next:=n2w 1)(size:=size)
(keys:=ks)(nodes:=ns)(ord:=ord)(cap:=cap)(stride:=stride)(key:=key)(value:=value);
[exact M|exact Hp|lia|exact Limit|unfold cap;lia|exact T|exact K|exact V| |exact Low|exact Size|exact Fits|exact(Sep b len O)|exact Run|exact Own].
left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
Qed.
End QcC.
Module Qsb.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import QZ QxA Qh0.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panProps.
Import Ast.
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 Qad QaG QaL QaY Qay QaC QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QdO QlC QiO Qnl Qvk QxB Qeo Qef QaH Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QgZ QaAk QaAj Qx4.
Lemma Yblq {F} (s t:state 64 F)a e addr w:eval s a=Some(ValWord addr) ->eval s e=Some(Val w) ->evaluate(panLang.Store a e,s)=(None,t) ->memaddrs s addr/\ memory t addr=w/\
(forall x,x<>addr ->memory t x=memory s x).
Proof.
intros A W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,W in E.
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec(pred_set.IN addr(memaddrs s)))as[inside|];[|discriminate E].
injection E as<-. split;[exact inside|]. cbn[memory set_memory].
split;[rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence|].
intros x X;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma Yblr {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret value:Yl5 tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->Yan s tab 48 order ->memory s(YbQ nodes idx(n2w 8))=value ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->memory t(YbQ nodes idx(n2w 8))=value.
Proof.
intros R Ix P T B I K LP[D O]Pos Run.
destruct(YaZR _ _ _ _ _ _ R Ix P)as(A&B' &C&E&_).
pose proof(YbWK s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run)as Mem.
rewrite Mem;[exact Pos|apply YbW8;[reflexivity|reflexivity|discriminate]| |].
- destruct R as(Low&NR&OR);change(w2n Yz)with 2952790016 in OR.
intro Eq;apply(f_equal w2n)in Eq;rewrite(Yri nodes idx(n2w 8)cap ltac:(change(dimword 64)with 18446744073709551616;lia)Ix ltac:(reflexivity))in Eq.
unfold Yfq,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64))with 8 in Eq;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply(YaYA tab nodes cap idx(n2w 8));[destruct R as(Lo&NR&OR);unfold Yvj;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.
Theorem Ybls {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:Yl5 tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->Yan s tab 40 nodes ->Yan s tab 24 pos ->Yan s tab 48 order ->evaluate(YaZC,s)=(Some(panSem.Return ret),t) ->memory t(YbQ nodes idx(n2w 8))=value.
Proof.
intros Layout Ix Bound T I K V(Dn&Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(YeB 40)=Some v)in Read;rewrite(Ydj _ _ _ _ T Dn Mn)in Read;injection Read as<-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in*.
assert(B:Ya one(strlit "nodes")nodes)by apply YaS.
assert(I1:Ya one(strlit "n")idx)by(apply Yat;[discriminate|exact I]).
destruct(YcO _ _ _ _ _ _ Body)as(u&S0&Tail).
pose proof(Yac7 one u tab nodes order idx cap(n2w 0) (panLang.Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu&Du&Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcO _ _ _ _ _ _ Tail)as(z&S8&More).
destruct(Yac7 u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz&Dz&Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v&fin&Read&Writes& ->).
change(eval z(YeB 24)=Some v)in Read.
assert(CountZ:Yan z tab 24 pos).
{ destruct Count as(D&C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydj _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as<-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in*.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcO _ _ _ _ _ _ Writes)as(endst&S16&Mark).
destruct(Yac7 pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le&De&He).
assert(OrdE:Yan endst tab 48 order).
{ destruct Ord as(D&C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Value:memory z(YbQ nodes idx(n2w 8))=value).
{ exact(proj1(proj2(Yblq u z _(Var Local(strlit "value"))_ _(YCo u _ _ _(n2w 8)Bu Iu)Vu S8))). }
destruct(YbK pre endst _(Var Local(strlit "pos"))_ _(YCo pre _ _ _(n2w 16)Bp Ip)P S16)as(_&_&Other).
change(memory fin(YbQ nodes idx(n2w 8))=value).
eapply(Yblr endst fin tab nodes idx bytes pos order cap ret value Layout Ix Bound);try exact Mark;try exact OrdE.
all:try(unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply YbW8;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem Yblt {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->YzI s tab idx size stride keys nodes order pos cap ->evaluate(Y1G,s)=(Some(panSem.Return ret),t) ->memory t(YbQ nodes idx(n2w 8))=value.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydj _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(Ydv _ _ _ _ _(Ymq Y7R eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZB two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact(Ybls u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores).
Qed.
End Qsb.
Module Q7Y.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay QaC QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QdO QlC QiO Qnl Qvk QxB Qeo Qef QaH Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QRW Qx0 QgZ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaAl QSs Q8j Qx4.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QPu QuW QcQ Qou Qac Qs6.
Import Qsb QeW.
Theorem Yblu {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(YbQ nodes next(n2w 8))=value.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3t in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YEd entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(YbWX entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Yds in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydh pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdI pre tab keys nodes order pos size stride cap).
{ unfold YdI;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:YzI pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as(R&KL&KR&W&S&L&StrideSlot&KeySlot&NodeSlot&LengthSlot&OrderSlot).
assert(Times:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold YzI;repeat first[assumption|split|lia]. }
pose proof(Yblt pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as Result.
exact Result.
Qed.
Lemma Yblv {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(YrL,s)=(Some(panSem.Return ret),t) ->memory t(YbQ nodes idx(n2w 8))=value.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5F entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
pose proof(Yblu entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as Cell.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(YcO _ _ _ _ _ _ Tail)as(fin&Store&End).
pose proof(Ypj _ _ _ End)as EndState.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Lp:Ya pre(strlit "nl")idx)by apply YaS.
destruct(YbK pre fin _(Var Local(strlit "nl"))_ _(Ybe pre _ _(n2w 56)Tp)Lp Store)as(_&_&Other).
change(memory u(YbQ nodes idx(n2w 8))=value);rewrite EndState;change(memory fin(YbQ nodes idx(n2w 8))=value).
rewrite Other;[exact Cell|].
destruct Layout as((Low&NR&OR) &_);intro Eq;apply(f_equal w2n)in Eq.
rewrite(Yri nodes idx(n2w 8)cap ltac:(pose proof(w2n_lt order);lia)Ix ltac:(reflexivity)),Yq in Eq by(pose proof(w2n_lt order);lia).
change(w2n(n2w 8:word 64))with 8 in Eq;lia.
Qed.
Theorem Yblw {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yd7 s tab ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t(YbQ nodes idx(n2w 8))=value.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZH entry z tab val eq_refl Empty Call)as ->.
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Yms=Some(ValWord(n2w 1)))by(cbn[Yms eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Yms YrL panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrL,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydh st0 tab(n2w 0)idx cap stride)by(unfold Ydh,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdI st0 tab keys nodes order pos size stride cap)by(change(YdI z tab keys nodes order pos size stride cap);unfold YdI,Yan,Yj;rewrite Dom,Mem;exact Layout).
exact(Yblv st0 fin tab idx size stride keys nodes order pos cap value ret(YQ _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End Q7Y.
Module Qbm.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG Qac.
Definition local_destination(dst:option varname):option(varkind*varname):=match dst with Some n=>Some(Local,n)|None=>None end.
Definition YD7 {F}(s:state 64 F)(dst:option varname)(ret:panSem.v 64):=match dst with Some n=>locals s|+ (n,ret)|None=>locals s end.
Lemma Yc5 {F}(s t:state 64 F)dst f args:evaluate(Call(Some(local_destination dst,None))f args,s)=(None,t) ->exists body ls sh ret u,QJ.entry_call s f args body ls sh/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\
Yl t=Yl u/\locals t=YD7 s dst ret.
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
End Qbm.
Module QvQ.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN QY QaH.
Import Qbm Qiw Qa0.
Local Abbreviation Yblx:= (Yi guestFn_htab_new).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Definition Ybly:prog 64:=Call(Some(Some(Local,strlit "binner"),None))(strlit "htab_new")
[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Definition Yblz:prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")].
Definition Ybm0:=Seq Ybly Yblz.
End QvQ.
Module Q3x.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG.
Import asm.
Import QvQ QaE2.
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
Definition Ybm1:prog 64:=panLang.Call(Some(None,None))(strlit "htab_union_into")
[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))].
Definition YPa:exp 64:=Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)).
Definition Ybm2:prog 64:=panLang.Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))).
Definition YYM:=panLang.Seq(If YPa Ybm0 Ybm2)Ybm1.
Local Opaque Yh evaluate.
End Q3x.
Module QXA.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG.
Import asm.
Import QvQ QaE2 Q3x QaE3 Qac.
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
Local Abbreviation Yqr:=(Yi guestFn_htab_get).
Definition Ybm3:=Dec(strlit "binner")One(panLang.Const(n2w 0))YYM.
Definition get_outer:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]Ybm3.
Example get_decl:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yqr,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh evaluate.
End QXA.
Module QaER.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Fixpoint local_returns(p:prog 64):option(list(exp 64)):=match p with|Skip=>Some[]
|panLang.Return e=>Some[e]
|Seq a b|If _ a b=>match local_returns a,local_returns b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end|Dec _ _ _ p|DecCall _ _ _ _ p=>local_returns p|_=>None end.
Local Opaque evaluate.
Theorem Ybm4 {F} p xs:local_returns p=Some xs ->forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists expr st,List.In expr xs/\ reached root start(panLang.Return expr)st/\eval st expr=Some ret.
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
End QaER.
Module QGA.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG.
Import asm.
Import QvQ QaE2 Q3x QaE3 Qac QXA QaER QgQ Qah.
Local Abbreviation Yqr:=(Yi guestFn_htab_get).
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
Definition Ybm5:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition Ybm6:exp 64:=Op Add[YeB 40;Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)].
Definition Ybm7:exp 64:=panLang.RStruct[panLang.Const(n2w 1);panLang.Load One Ybm6].
Example lookup_returns:local_returns Yqr=Some[Ybm5;Ybm5;Ybm7].
Proof. reflexivity. Qed.
Lemma Ybm8 {F} p(s t:state 64 F)ret:local_returns p=Some[Ybm5;Ybm5;Ybm7] ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists st val,reached p s(panLang.Return Ybm7)st/\
eval st(panLang.Load One Ybm6)=Some val/\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof.
intros Returns Run;destruct(Ybm4 _ _ Returns p s s t ret(reached_root _ _)Run)as(e&st& [<-|[<-|[<-|[]]]] &At&Read);try solve[left;injection Read as<-;reflexivity].
right;change(eval st(panLang.RStruct[panLang.Const(n2w 1);panLang.Load One Ybm6])=Some ret)in Read.
remember(panLang.Load One Ybm6)as expr in Read;cbn[eval extra.OPT_MMAP]in Read.
destruct(eval st expr)as[v|]eqn:Val in Read;[|discriminate Read];subst expr.
injection Read as<-;exists st,v;auto.
Qed.
Lemma YK0 {F}(s t:state 64 F)ret:evaluate(Yqr,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists st val,reached Yqr s(panLang.Return Ybm7)st/\
eval st(panLang.Load One Ybm6)=Some val/\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof. exact(Ybm8 Yqr s t ret lookup_returns). Qed.
End QGA.
Module QaES.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG.
Import asm.
Import QvQ QaE2 Q3x QaE3 Qac QXA QaER QgQ Qah QGA QaE1 Qew QGn Qou QdR QqF.
Local Abbreviation Yqr:=(Yi guestFn_htab_get).
Definition Ybm9:=match Yqr with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition YbmA(f:mlstring):=bool_decide(f=strlit "memeq").
Definition YbmB(p:prog 64):=match p with panLang.Return(panLang.RStruct[panLang.Const one;panLang.Load One _])=>bool_decide(one=n2w 1)|_=>false end.
Example hit_frame_checks:forallb(YaG YbmB YbmA)(functions guestAst)=true/\
local_path_check(strlit "t")YbmA Ybm9=true/\local_path_check(strlit "leaf")YbmA Ybm9=true/\
checked_frame_control(fun _=>false)YbmA Ybm9=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YbmC {F}(start st:state 64 F):code start=Yh ->reached Ybm9 start(panLang.Return Ybm7)st ->FLOOKUP(locals st)(strlit "t")=FLOOKUP(locals start)(strlit "t") /\
FLOOKUP(locals st)(strlit "leaf")=FLOOKUP(locals start)(strlit "leaf") /\Yl st=Yl start.
Proof.
intros Code At;destruct hit_frame_checks as(Closed&T&Leaf&Frame).
split;[exact(YbkI YbmB YbmA _ _ _ Closed Code T _ _ At eq_refl)|split].
- exact(YbkI YbmB YbmA _ _ _ Closed Code Leaf _ _ At eq_refl).
- refine(YbkH YbmB YbmA YbmA Ybm9 start(fun s=>s=Yl start)Closed(fun _ x=>x)Code _ _ _ Frame eq_refl At eq_refl).
intros f vs p ls rt H L entry finish v Reach Run Initial.
apply bool_decide_spec in H;subst f;lookup_merge_table_body L(Yi guestFn_memeq).
rewrite(Y09 entry finish _(YP _ _ Code _ _ Reach)Run);exact Initial.
Qed.
End QaES.
Module QYq.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG.
Import asm.
Import QvQ QaE2 Q3x QaE3 Qac QXA QgQ Qah QGA QaE1 Qew QGn Qou QdR QqF QgZ Q8R QaES Qos QaCL Qaw QaH Qeo Qdi QZ QgO QaER Qa0L.
Import lemmas.
Import QcQ.
Local Abbreviation Yqr:= (Yi guestFn_htab_get).
Local Abbreviation find_body:= (Yi guestFn_htab_find_leaf).
Local Opaque evaluate Yh.
Lemma YbmD {F}(s t:state 64 F)tab key ret:code s=Yh ->Ya s(strlit "key")key ->Ya s(strlit "t")tab ->Yd7 s tab ->evaluate(Yqr,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Proof.
intros C K T Empty Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(YaZH en z tab v eq_refl Empty Call)as ->.
lazymatch type of Tail with evaluate(_,?x)=_=>set(cont:=x)in*end.
assert(L:Ya cont(strlit "leaf")(n2w 0))by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite L in Tail.
change(evaluate(panLang.Return Ybm5,cont)=(Some(panSem.Return ret),u))in Tail||idtac.
rewrite(evaluate_eqn(panLang.Return _))in Tail.
change((Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])),empty_locals cont)=(Some(panSem.Return ret),u))in Tail.
now injection Tail.
Qed.
End QYq.
Module QaET.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG.
Import asm.
Import QvQ QaE2 Q3x QaE3 Qac QXA QgQ Qah QGA QaE1 Qew QGn Qou QdR QqF QgZ Q8R QaES Qos QaCL Qaw QaH Qeo Qdi QZ QgO QaER Qa0L.
Import lemmas.
Local Abbreviation Yqr:= (Yi guestFn_htab_get).
Local Abbreviation find_body:= (Yi guestFn_htab_find_leaf).
Local Opaque Yh evaluate.
Lemma YbmE {F}(s:state 64 F)tab nodes leaf result:Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->Yan s tab 40 nodes ->eval s(panLang.Load One Ybm6)=Some(ValWord result) ->memory s(YbQ nodes leaf(n2w 8))=Word result.
Proof.
intros T L[D N]Read.
assert(A:eval s Ybm6=Some(ValWord(YbQ nodes leaf(n2w 8)))).
{ unfold Ybm6;cbn[eval extra.OPT_MMAP];rewrite(Ydj _ _ _ _ T D N),L.
change(Some(ValWord(nodes+(leaf*n2w 32+(n2w 8+n2w 0)))%w)=Some(ValWord(YbQ nodes leaf(n2w 8))));rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn[eval]in Read;rewrite A in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
destruct(classical_dec _)in Read;[|discriminate Read];destruct(memory s(YbQ nodes leaf(n2w 8)))eqn:H;injection Read as<-;reflexivity.
Qed.
Lemma YbmF next stop a b:lookup_path next stop a b ->stop b.
Proof. intro Path;induction Path;assumption. Qed.
Theorem YbmG {F}(s t:state 64 F)tab key bytes nodes root live tag ptr:code s=Yh ->Ya s(strlit "key")key ->Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->Yan s tab 56 root ->Yq8 s nodes(bytes*n2w 8)%w live tag ->live root ->(forall i,live i ->i<>n2w 0) ->evaluate(Yqr,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),t) ->exists leaf,live leaf/\tag leaf=(bytes*n2w 8)%w/\ memory s(YbQ nodes leaf(n2w 8))=Word ptr.
Proof.
intros C K T B N R Tree Top NZ Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&ret&z&u&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct(YbbQ en z tab bytes nodes root live tag key ret eq_refl eq_refl B N R Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbmF _ _ _ _ Path)as[Zero|Terminal];[contradiction(NZ leaf Valid)|].
pose proof(YyQ en z _ C Call)as Frame.
set(cont:=set_var(strlit "leaf")(ValWord leaf)(set_locals(locals s)z))in*.
assert(InitialFrame:Yl cont=Yl s)by exact Frame.
change(evaluate(Ybm9,cont)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),u))in Tail.
destruct(Ybm8 Ybm9 cont u _ eq_refl Tail)as[Bad|(st&val&Site&Read&Eq)];[discriminate Bad|injection Eq as<-].
destruct(YbmC cont st(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Site)as(Tst&Leaf&Fr).
assert(Tab:Ya st(strlit "t")tab)by(unfold Ya;rewrite Tst;unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(L:Ya st(strlit "leaf")leaf)by(unfold Ya;rewrite Leaf;unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Slot:Yan st tab 40 nodes)by(change(Yan(Yl st)tab 40 nodes);rewrite Fr,InitialFrame;exact N).
exists leaf;split;[exact Valid|split;[exact Terminal|]];pose proof(YbmE st tab nodes leaf ptr Tab L Slot Read)as Cell.
change(memory(Yl st)(YbQ nodes leaf(n2w 8))=Word ptr)in Cell;rewrite Fr,InitialFrame in Cell;exact Cell.
Qed.
End QaET.
Module QuP.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG.
Import asm.
Import QvQ QaE2 Q3x QaE3 Qac QXA QgQ Qah QGA QaE1 Qew QGn Qou QdR QqF QgZ Q8R QaES Qos QaCL Qaw QaH Qeo Qdi QZ QgO QaER Qa0L.
Import lemmas.
Import QYq QcQ QaET QmM QbB.
Local Abbreviation Yqr:=(Yi guestFn_htab_get).
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
Definition YbmH(f:mlstring):=bool_decide(f=strlit "htab_find_leaf" \/f=strlit "memeq").
Lemma Yx2 {F}(s t:state 64 F)v:code s=Yh ->evaluate(Yqr,s)=(Some(panSem.Return v),t) ->Yl t=Yl s.
Proof.
intros C Run;refine(YLL Yqr s(fun st=>st=Yl s)C(fun _=>false)YbmH _ ltac:(intros p H;discriminate H)Yqr eq_refl s t _(reached_root _ _)Run I eq_refl).
intros f vs p ls rt H L entry finish r At E Initial;apply bool_decide_spec in H as[->| ->].
- lookup_merge_table_body L(Yi guestFn_htab_find_leaf).
rewrite(YyQ entry finish _(YP _ _ C _ _ At)E);exact Initial.
- lookup_merge_table_body L(Yi guestFn_memeq).
rewrite(Y09 entry finish _(YP _ _ C _ _ At)E);exact Initial.
Qed.
Definition YbmI {F}(s:state 64 F)(t:word 64)(owns:word 64->Prop):=exists bytes nodes root live tag,Yan s t 0 bytes/\Yan s t 40 nodes/\
Yan s t 56 root/\Yq8 s nodes(bytes*n2w 8)%w live tag/\live root/\
(forall i,live i ->i<>n2w 0) /\
forall i v,live i ->tag i=(bytes*n2w 8)%w ->memory s(YbQ nodes i(n2w 8))=Word v ->owns v.
Lemma YbmJ {F}(s t:state 64 F)tab key value owns:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->YbmI s tab owns ->evaluate(Yqr,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),t) ->owns value.
Proof.
intros C T K(bytes&nodes&root&live&tag&B&N&R&Tree&Top&NZ&Row)Run.
destruct(YbmG s t tab key bytes nodes root live tag value C K T B N R Tree Top NZ Run)as(i&Valid&Terminal&Read);exact(Row i value Valid Terminal Read).
Qed.
Definition Yrw {F}(s:state 64 F)tab owns:=Yd7 s tab \/YbmI s tab owns.
Lemma YMX {F}(s t:state 64 F)tab key value owns:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Yrw s tab owns ->evaluate(Yqr,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),t) ->owns value.
Proof.
intros C T K[Empty|Rows]Run;[pose proof(YbmD s t tab key _ C K T Empty Run);discriminate|].
exact(YbmJ s t tab key value owns C T K Rows Run).
Qed.
Local Opaque evaluate Yh.
End QuP.
Module QnH.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK Qg8.
Import QkH Ql1.
Import QmM QmN QY QaH.
Import Q7Y Qs6 QeW Qeo QgZ QuP QaE7 QlC.
Definition YtT {F}(s:state 64 F) (nodes bits next:word 64) (owns:word 64 ->Prop):=forall i v,0<w2n i<w2n next ->Yft s nodes i 24 bits ->Yft s nodes i 8 v ->owns v.
Lemma YbmK {F}(s:state 64 F)tab ks ns ord size stride cap pos next owns:YvL s tab ks ns ord size stride cap pos next ->YtT s ns(n2w(size*8))next owns ->YbmI s tab owns.
Proof.
intros(_&root&live&tag& (Index&_) &Bound)Rows.
destruct Index as(_&_&Len&_&Nodes&_&Root& (Tree&Top&NZ&_) &_).
exists(n2w size),ns,root,live,tag;split;[exact Len|split;[exact Nodes|split;[exact Root|split;[exact Tree|split;[exact Top|]]]]].
split;[intros i L E;specialize(Bound i L);subst i;change(0<0<w2n next)in Bound;lia|].
intros i v L Term Value;apply(Rows i v(Bound i L));[|exact Value].
rewrite<-word_mul_n2w,<-Term;exact(proj1(proj1(Tree i L))).
Qed.
Lemma YbmL {F}(s t:state 64 F)old new bits next owns:YtT s old bits next owns ->
(forall i lane,0<w2n i<w2n next ->(lane=1 \/lane=3) ->memory t(YbQ new i(n2w(8*lane)))=memory s(YbQ old i(n2w(8*lane)))) ->YtT t new bits next owns.
Proof.
intros Rows Copy i v I Tag Val;apply(Rows i v I);unfold Yft in*.
- pose proof(Copy i 3 I(or_intror eq_refl))as H;change(8*3)with 24 in H;congruence.
- pose proof(Copy i 1 I(or_introl eq_refl))as H;change(8*1)with 8 in H;congruence.
Qed.
Lemma YbmM {F}(s:state 64 F)nodes bits next(after:word 64)owns:w2n after=w2n next+1 ->YtT s nodes bits next owns ->
(forall v,Yft s nodes next 24 bits ->Yft s nodes next 8 v ->owns v) ->YtT s nodes bits after owns.
Proof.
intros End Rows New i v Bound Tag V;destruct(N.eq_dec(w2n i)(w2n next))as[E|E].
- apply w2n_11 in E;subst i;auto.
- apply(Rows i v);[lia|exact Tag|exact V].
Qed.
End QnH.
Module QaEU.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK Qg8.
Import QkH Ql1.
Import QmM QmN QaH.
Import Qs6 QeW Qeo QgZ QuP QlC QnH Q7Y Q7N QaE7 QnU QeP Qxa QdO Qy3 Qmk Qy5 QY QJC Q27 Q1a Qx4 Qvk QgQ.
Lemma YbmN tab nodes order cap ni nl n p i off v:Yl5 tab nodes order cap ->w2n i<=cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
(off=24 \/(off=8/\ i<>ni/\ i<>p)) ->
~List.In(YbQ nodes i(n2w off),v)(YP8 tab nodes ni nl n p).
Proof.
intros(Floor&Room&End)I Ni Nl Nn P Fields Writes.
assert(O:off<32)by lia.
assert(H:forall j k,w2n j<=cap ->k<32 ->YbQ nodes j(n2w k)=YbQ nodes i(n2w off) ->i=j/\off=k).
{ intros j k J K Eq;exact(YbXi nodes order cap i j off k Room I J O K(eq_sym Eq)). }
assert(Sep:Yvj tab nodes cap)by(unfold Yvj;pose proof(w2n_lt order);split;[lia|split;[lia|now left]]).
assert(Dtab:(tab+n2w 56)%w<>YbQ nodes i(n2w off)).
{ apply(Yzd tab nodes cap i _ 56 Sep I);[rewrite w2n_n2w,N.mod_small;[lia|change(off<18446744073709551616);lia]|lia]. }
cbn[YP8 List.In]in Writes.
repeat destruct Writes as[Pair|Writes];try contradiction;pose proof(f_equal(@fst(word 64)(word 64))Pair)as Eq;cbn[fst]in Eq;first[exact(Dtab Eq)|match type of Eq with YbQ _ ?j(n2w ?k)=_=>destruct(H j k ltac:(assumption)ltac:(lia)Eq);intuition congruence end].
Qed.
Theorem YbmO {F}(s t:state 64 F)tab nodes order cap ni nl n p ret bits next owns:Yl5 tab nodes order cap ->w2n next<=cap+1 ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
~Yft s nodes ni 24 bits ->(p=n2w 0 \/~Yft s nodes p 24 bits) ->YtT s nodes bits next owns ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->YtT t nodes bits next owns.
Proof.
intros R Bound Ni Nl Nn P New Parent Rows T Read Bi Bl Bn Bp Run i v Id Tag V.
pose proof(YbXp s t tab nodes ni nl n p ret T Read Bi Bl Bn Bp Run)as Effect.
assert(Keep:forall off,(off=24 \/(off=8/\ i<>ni/\ i<>p)) ->memory t(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off))).
{ intros off Field;destruct(Effect(YbQ nodes i(n2w off)))as[Same|(w&_&Write)];[exact Same|].
exfalso;exact(YbmN tab nodes order cap ni nl n p i off w R ltac:(lia)Ni Nl Nn P Field Write). }
unfold Yft in Tag,V;rewrite(Keep 24(or_introl eq_refl))in Tag.
apply(Rows i v Id Tag);unfold Yft;rewrite<-Keep;[exact V|right;split;[reflexivity|]].
split;intro E;subst i;[exact(New Tag)|destruct Parent as[Z|Diff];[subst p;change(0<0<w2n next)in Id;lia|exact(Diff Tag)]].
Qed.
End QaEU.
Module QaEV.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK Qg8.
Import QkH Ql1.
Import QmM QmN QaH.
Import Qs6 QeW Qeo QgZ QuP QlC QnH Q7Y Q7N QaE7 QnU QeP Qxa QdO Qy3 Qmk Qy5 QY.
Theorem YbmP {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret owns:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "value")value ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->YtT s nodes(n2w(size*8))next owns ->owns value ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YtT t nodes(n2w(size*8)) (next+n2w 1)%w owns.
Proof.
intros M T V Head Ix P Layout Rows New Run.
destruct(YbZG s t tab next size stride keys nodes order pos cap(Word value)ret M T V Head Ix P Layout Run)as(Old&_).
pose proof(Yblu s t tab next size stride keys nodes order pos cap(Word value)ret M T V Head Ix P Layout Run)as Stored.
pose proof Layout as((_&_&Room) &_);change(w2n Yz)with 2952790016 in Room.
apply(YbmM t nodes(n2w(size*8))next _ owns).
- apply Yq;change(dimword 64)with 18446744073709551616;lia.
- apply(YbmL s t nodes nodes _ next owns Rows).
intros i lane Range Case;apply Old;[lia|intro E;subst i;lia|lia].
- intros v _ R;unfold Yft in R;rewrite Stored in R;injection R as<-;exact New.
Qed.
Theorem YbmQ {F} (s t:state 64 F)tab heap old order idx cap stride ret bits owns:code s=Yh ->Yl5 tab old order cap ->Yj s tab 40=Word old ->Yj s tab 48=Word order ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->YjA cap stride ->YjK cap stride ->w2n idx=cap+1 ->YtT s old bits idx owns ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists nodes,Yj t tab 40=Word nodes/\YtT t nodes bits idx owns.
Proof.
intros C R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Edge Rows Run.
destruct(Ybkr s t tab heap old order idx cap stride ret C R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run)as(nodes&ord&Ns&_&_&_&_&_&_&Copy&_).
exists nodes;split;[exact Ns|apply(YbmL s t old nodes bits idx owns Rows)].
intros i lane Range Cases;apply Copy;lia.
Qed.
Theorem YbmR {F}(s t:state 64 F)tab nodes order next cap bit bits ret owns:Yl5 tab nodes order cap ->w2n next<=cap ->code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->YEd s tab next(n2w cap) ->Yan s tab 40 nodes ->YtT s nodes bits next owns ->bit<>bits ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->YtT t nodes bits(next+n2w 1)%w owns.
Proof.
intros R Ix C T B Head Ns Rows Diff Run.
destruct(YbXk s t tab nodes order next cap bit ret R Ix C T B Head Ns Run)as(_&Tag&_&Old&_).
destruct R as(_&_&Room);change(w2n Yz)with 2952790016 in Room.
apply(YbmM t nodes bits next _ owns).
- apply Yq;change(dimword 64)with 18446744073709551616;lia.
- apply(YbmL s t nodes nodes _ next owns Rows).
intros i lane Range Case;apply Old;[lia|intro E;subst i;lia|lia].
- intros v E;unfold Yft in Tag,E;congruence.
Qed.
End QaEV.
Module QaEW.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ QaEU QaEV QnH.
Theorem YbmS {F}(s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret owns:let bits:=(n2w size*n2w 8)%w in
YzI s tab ni size stride keys nodes order count cap ->YI3 s nodes root bits cap live tag ->w2n nl<=cap ->~live ni ->live n ->insertion_parent live tag(Yli s nodes)root d p n ->w2n d<w2n(tag n) ->YEd s tab ni(n2w cap) ->code s=Yh ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->YtT s nodes bits ni owns ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->YtT t nodes bits(ni+n2w 1)%w owns.
Proof.
intros bits Layout Tree BL Fresh Sub Par Strict Head Code Bit T L N P Rows Run.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&_&_&_&_&_&_&Ns&_).
pose proof Tree as(Ordered&Top&Bound&_).
assert(Small:w2n d<w2n bits)by(pose proof(proj1(proj2(Ordered n Sub)));lia).
destruct(YbXk entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call)as(-> &Internal&Header&Other&_).
pose proof(YbmR entry z tab nodes order ni cap d bits(ValWord ni)owns Ranges BI Code eq_refl eq_refl Head Ns Rows ltac:(intro E;rewrite E in Small;lia)Call)as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bound p Valid)]).
pose proof Ranges as(_&_&End);change(w2n Yz)with 2952790016 in End.
apply(YbmO pre fin tab nodes order cap ni nl n p ret bits(ni+n2w 1)%w owns Ranges
ltac:(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia)BI BL(Bound n Sub)BP).
- change(~Yft z nodes ni 24 bits);unfold Yft in Internal;intro E;unfold Yft in E;rewrite Internal in E;injection E as Eq;rewrite Eq in Small;lia.
- destruct Par as[(-> &_)|(Valid&Cut&_)];[now left|right].
pose proof(proj1(proj1(Ordered p Valid)))as Tag;change(~Yft z nodes p 24 bits);unfold Yft.
rewrite Other by(first[exact BP|intro E;subst p;contradiction|lia]);change(~Yft s nodes p 24 bits);unfold Yft in Tag|- *;rewrite Tag;intro E;injection E as Eq;rewrite Eq in Cut;lia.
- exact Kept.
- apply Yat;[discriminate|exact T].
- apply(Ydj pre tab 40 nodes ltac:(apply Yat;[discriminate|exact T]));[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|change(Yj z tab 40=Word nodes);rewrite Header by lia;exact(proj2 Ns)].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.
End QaEW.
Module QaEX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl Qdi QaE7 QaE8 Q6n QZV QZQ QOa QaCQ QaE9 Q3w QaEV QnH QaCP.
Theorem YbmT {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret bits owns:let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdI s tab keys old order count size stride cap ->YI8 s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yli s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->YjA cap stride ->YjK cap stride ->w2n idx=cap+1 ->YtT s old bits idx owns ->d<>bits ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->exists nodes,Yan t tab 40 nodes/\YtT t nodes bits(idx+n2w 1)%w owns.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Edge Rows Diff Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y3p,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybkt entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> &nodes&ord&Layout2&Stage2&Parent).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(YYe pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout as(Ranges&_&_&_&_&_&_&_& [_ Old] &_& [_ Ord]).
destruct(YbmQ entry z tab heap old order idx cap stride(ValWord idx)bits owns C Ranges Old Ord eq_refl Head Hp Lim Al AO End ltac:(lia)Fit Large Edge Rows Call)as(ns&Stored&Kept).
pose proof Layout2 as(R2&_&_&_&_&_&_&_&Slot&_).
assert(Same:ns=nodes)by(pose proof(proj2 Slot)as S;change(Yj z tab 40=Word nodes)in S;congruence).
subst ns.
destruct(YbbV pre fin tab nodes ord idx(2*cap)d ret R2 ltac:(lia)
(YaS _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Slot Tail)as(_&Tag&Header&Other&_).
exists nodes;split.
- change(Yan fin tab 40 nodes);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Slot)|rewrite Header by lia;exact(proj2 Slot)].
- apply(YbmM fin nodes bits idx _ owns).
+apply Yq;destruct R2 as(_&_&B);change(w2n Yz)with 2952790016 in B;change(dimword 64)with 18446744073709551616;lia.
+apply(YbmL pre fin nodes nodes bits idx owns Kept);intros i lane I Case;apply Other;[lia|intro E;subst i;lia|lia].
+intros v E;unfold Yft in E,Tag;congruence.
Qed.
End QaEX.
Module QaEY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl Qdi QaE7 QaE8 Q6n QZV QZQ QOa QaCQ QaE9 Q3w QaEV QaCP QnH QaEU Qvk.
Theorem YbmU {F}(s t:state 64 F)tab keys nodes ord root size stride pos ni nl n p d cap live tag next owns ret:let bits:=(n2w size*n2w 8)%w in
YbbW s tab keys nodes ord root size stride pos ni nl n p d cap live tag ->live n ->w2n d<w2n bits ->w2n next<=cap+1 ->w2n nl<=cap ->YtT s nodes bits next owns ->Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->YtT t nodes bits next owns.
Proof.
intros bits((R&BI&_&_&_&_&_&_&_&NS&_) & (_& (Tree&Top&Bounds&_) &_) &Parent& (Node&_) &_)Live Strict End BL Rows T I L N P Run.
assert(BP:w2n p<=cap)by(destruct Parent as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
apply(YbmO s t tab nodes ord cap ni nl n p ret bits next owns R End BI BL(Bounds n Live)BP).
- intro E;unfold Yft in Node,E;rewrite Node in E;injection E as Eq;rewrite Eq in Strict;lia.
- destruct Parent as[(-> &_)|(Valid&Cut&_)];[now left|right].
pose proof(proj1(proj1(Tree p Valid)))as Tag;unfold Yft in Tag;intro E;unfold Yft in E;rewrite Tag in E;injection E as Eq;rewrite Eq in Cut;lia.
- exact Rows.
- exact T.
- exact(Ydj s tab 40 nodes T(proj1 NS)(proj2 NS)).
- exact I.
- exact L.
- exact N.
- exact P.
- exact Run.
Qed.
End QaEY.
Module QaEZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import Q5Z QcZ QU Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3 QaBH Qjl Q5s QA2 Qeo QaBb QaBc QjU QaBd QaAx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q5s QaBc Q5Z QcZ QgA.
Import Parameters SourceSemantics.
Import QCG QaBe QaBf Qy3 Qae QjQ QQ QZ QaBi QaBj QlC Qef QaH QiO QdO Qmk QaBI Qnl Qdi QaE7 QaE8 Q6n QZV QZQ QOa QaCQ QaE9 Q3w Qvk QK3 QaEE Q7l QLU Q2e QaEX QaEY QnH.
Theorem YbmV {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret owns:let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdI s tab keys old order count size stride cap ->YI8 s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yli s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->YjA cap stride ->YjK cap stride ->w2n idx=cap+1 ->YtT s old(n2w size*n2w 8)%w idx owns ->evaluate(Yox,s)=(Some(panSem.Return ret),t) ->exists nodes ord,YtT t nodes(n2w size*n2w 8)%w(idx+n2w 1)%w owns/\YCR t tab nodes ord(YpX p idx root)(n2w size)count(2*cap)(Ykb live idx nl)(Ylo tag idx nl d(n2w size*n2w 8)%w).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Edge Rows Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change Yox with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuB)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yi guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YblC entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> &moved&ord&Layout& (Root&Tree&Leaf&Back&Entries) &Parent&Internal&D8&D16).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(D:w2n d<w2n((n2w size:word 64)*n2w 8)%w)by(pose proof Stage as(_& (Tr&_) &_);pose proof(proj1(proj2(Tr n Sub)));lia).
destruct(YbmT entry z tab heap keys old order root size pos nl idx cap stride live tag p n d(ValWord idx) (n2w size*n2w 8)%w owns M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Edge Rows ltac:(intros E;rewrite E in D;lia)Call)as(ns&S&Kept).
assert(NS:ns=moved)by(destruct Layout as(_&_&_&_&_&_&_&_&_& [_ X] &_);destruct S as[_ Y];rewrite X in Y;now injection Y).
subst ns;exists moved,ord;split.
{ apply(YbmU pre fin tab heap moved ord root size stride pos idx nl n p d(2*cap)live tag(idx+n2w 1)%w owns ret).
- exact(conj Layout(conj(conj Root(conj Tree(conj Leaf(conj Back Entries))))(conj Parent(conj Internal(conj D8 D16))))).
- exact Sub.
- exact D.
- destruct Layout as((_&_&Room) &_);change(w2n Yz)with 2952790016 in Room;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- lia.
- exact Kept.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail. }
change(YCR fin tab moved ord(YpX p idx root)(n2w size)count(2*cap)(Ykb live idx nl)(Ylo tag idx nl d(n2w size*n2w 8)%w)).
apply(YbZY pre fin tab moved ord heap size stride(2*cap)root count idx nl n p d live tag ret Layout Root Tree NZ ltac:(lia)ltac:(intro E;rewrite E in Bound;lia)IZ LZ Fresh Free Sub Parent Strict Internal Leaf).
- change(w2n(Ykl z moved nl 16)<=2*cap);rewrite(link_value _ _ _ _ _ Back);lia.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n QaCc QaCM Qlm Qlu Q3d QKb QaEI QdO QlC QaCh QaEO QBM QaCg QaEW QaEZ QaEV QnH.
Theorem YbmW {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap root next n p d live tag value ret owns:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
YdI s tab keys nodes order pos size stride cap ->YCR s tab nodes order root(n2w size)pos cap live tag ->Ydh s tab(n2w 0)next cap stride ->0<w2n next<=cap ->w2n pos<cap ->2<=cap ->
(forall i,live i ->0<w2n i<w2n next) ->live n ->insertion_parent live tag(Yli s nodes)root d p n ->w2n d<w2n(tag n) ->Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "value")value ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->YtT s nodes bits next owns ->owns value ->evaluate(YjH,s)=(Some(panSem.Return ret),t) ->Yan t tab 64(ni+n2w 1)%w/\exists ns,Yan t tab 40 ns/\YtT t ns bits(ni+n2w 1)%w owns.
Proof.
intros ni count bits Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Bound Pos Min Before Sub Par Strict Hp Lim KB An Ao End M T Bit V N P Rows New Run.
assert(Free:~live next)by(intro H;specialize(Before next H);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i H E;specialize(Before i H);subst i;change(0<0<w2n next)in Before;lia).
assert(LZ:next<>n2w 0)by(intro E;rewrite E in Bound;change(0<0<=cap)in Bound;lia).
split.
{ pose proof(Before n Sub)as BN;assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
assert(Floor:w2n tab+88<=w2n heap)by(destruct Ranges as(Floor&NR&OR);lia).
assert(Header:exists c,Ydh t tab(n2w 0)(ni+n2w 1)%w c stride).
{ destruct(N.eq_dec(w2n next)cap)as[Edge|Spare].
- destruct(YblT s t tab heap keys nodes order pos size stride cap next n p d(Word value)ret(conj Lay Head)Hp Floor Lim Min Edge Pos ltac:(lia)BP M T Bit V N P Run)as(ns&ord&_&Done);eauto.
- destruct(YbcA s t tab keys nodes order pos size stride cap next n p d(Word value)ret(conj Lay Head)ltac:(lia)Pos ltac:(lia)BP M T Bit V N P Run)as(_&Done);eauto. }
destruct Header as(c&H);apply H;right;left;reflexivity. }
change YjH with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yox)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y5F entry z tab next size stride keys nodes order pos cap(Word value)id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbWe entry z tab next size stride keys nodes order pos cap(Word value)_ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZG entry z tab next size stride keys nodes order pos cap(Word value)_ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YI3 pre nodes root bits cap live tag).
{ apply(Y0q s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yli pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yli,Yft in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YI8 pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZH entry z tab next size stride keys nodes order pos cap(Word value)_ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(YbmP entry z tab next size stride keys nodes order pos cap value(ValWord next)owns M eq_refl eq_refl Head B Pos Lay ltac:(rewrite<-word_mul_n2w;exact Rows)New Call)as More.
change(YtT pre nodes(n2w(size*8))ni owns)in More;rewrite<-word_mul_n2w in More.
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Hp2:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Gl;exact Hp).
destruct(N.eq_dec(w2n next)cap)as[Edge|Spare].
- assert(Fits:YjA cap stride/\YjK cap stride).
{ unfold YjA,YjK;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yz)with 2952790016 in OR2;nia. }
destruct(YbmV pre fin tab heap keys nodes order root size pos next ni cap stride live tag p n d ret owns(YQ _ _ _ _ Call M)ltac:(destruct Ranges as(_&NR&_);lia)Layout Stage Pr
ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)ltac:(lia)More Tail)as(ns&ord&Done&_&_&_&_&Node&_).
exists ns;split;[exact Node|exact Done].
- assert(S:YzI pre tab ni size stride keys nodes order count cap)by(apply YYe;[exact Layout|lia]).
assert(H:YEd pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(Code:code pre=Yh)by exact(proj1(YQ _ _ _ _ Call M)).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
pose proof(Ybc9 pre fin tab keys nodes order count size stride cap ni next n p d ret(conj Layout Next)ltac:(lia)B(Bounds n Sub)BP Code Tp Dp(YaS _ _ _)Np Pp Tail)as((_&_&_&_&_&_&_&_&Ns&_) &_).
exists nodes;split;[exact Ns|].
exact(YbmS pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret owns S Tr B
ltac:(intro I;specialize(Before ni I);lia)Sub Pr Strict H Code Dp Tp(YaS _ _ _)Np Pp More Tail).
Qed.
End QaEa.
Module QmF.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay QaC QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QdO QlC QiO Qnl Qvk QxB Qeo Qef QaH Qph Qy3 Qec.
Import Q1a Qx4 QjQ Q3n QJC Q27 QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Qlu QaCM Qnb Qlm QaC6 Q4Y QaBB Q3d QaCQ Q6n QKb QaBs Q58.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS.
Import Parameters.
Import QaCc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaBo Q8R QwP Qac QAQ QOB QZv Q4I QaCd QBM QaCh.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaC8 QaCF QJk QMB QaCK QaCe QaCi.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaCL QRf Qou QuW QaCf QfU Qdy QfV QaEC QaEa QaEV QnH.
Definition Yhc {F}(s:state 64 F)tab bits owns:=exists nodes next,Yan s tab 40 nodes/\Yan s tab 64 next/\YtT s nodes bits next owns.
Theorem YbmX {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret owns:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdI s tab keys nodes order pos size stride cap ->YCR s tab nodes order root(n2w size)pos cap live tag ->Ydh s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "value")value ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YKo s nodes live tag stored bits ->YPd s nodes live tag stored bits ->YcU s key d=Some side ->YcU s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->YcU s key q=YcU s(stored leaf)q) ->lookup_path(Yt0 s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->YtT s nodes bits next owns ->owns value ->evaluate(YE1 YjH,s)=(Some(panSem.Return ret),t) ->Yhc t tab bits owns.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Rows New Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yz)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaN s t YjH nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydj s tab 40 nodes T ND NV)(Ydj s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:Ya u(strlit "value")value)by(unfold Ya;rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Post:Yhc fin tab bits owns).
{ assert(Result:Yan fin tab 64(ni+n2w 1)%w/\exists ns,Yan fin tab 40 ns/\YtT fin ns bits(ni+n2w 1)%w owns).
{ apply(YbmW u fin tab heap keys nodes order pos size stride cap root next i p d live tag value ret owns);try assumption;try lia.
all:first[change(YdI(Yl u)tab keys nodes order pos size stride cap)|change(YCR(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydh(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yli(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(Yo(Yl u)heap)|change(YtT(Yl u)nodes bits next owns)];rewrite Fr;assumption. }
destruct Result as(Next&ns&Slot&Keep);exists ns,(ni+n2w 1)%w;auto. }
change(Yhc(Yl t)tab bits owns);rewrite<-Final;exact Post.
Qed.
End QmF.
Module QaEb.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK Qg8.
Import QkH Ql1.
Import QmM QmN QaH.
Import Qs6 QeW Qeo QgZ QuP QlC QnH Q7Y Q7N QaE7 QnU QeP Qxa QdO Qy3 Qmk Qy5 QY QJC Q27 Q1a Qx4 Qvk QgQ Qak QaC3 QaC2 Qsb QMB.
Theorem YbmY {F}(s t:state 64 F) (nodes order:word 64)cap idx value ret bits next owns:w2n nodes+(cap+1)*32<=w2n order ->w2n next<=cap+1 ->w2n idx<=cap ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->Ya s(strlit "value")value ->YtT s nodes bits next owns ->owns value ->evaluate(YQl,s)=(Some(panSem.Return ret),t) ->YtT t nodes bits next owns.
Proof.
intros Room Bound Ix Nodes Leaf V Rows New Run.
change(evaluate(Seq(Store Ybaq(Var Local(strlit "value")))
(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Write&Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;destruct(_<=?_)in Done;[injection Done as _<-|discriminate Done].
assert(A:eval s Ybaq=Some(ValWord(YbQ nodes idx(n2w 8)))).
{ unfold Ybaq;cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
destruct(Yblq s u Ybaq(Var Local(strlit "value"))_(Word value)A V Write)as(_&Written&Old).
change(YtT u nodes bits next owns);intros i v I Tag Val;unfold Yft in*.
destruct(decide(YbQ nodes i(n2w 8)=YbQ nodes idx(n2w 8)))as[Eq|Diff].
- rewrite Eq,Written in Val;injection Val as<-;exact New.
- apply(Rows i v I);unfold Yft.
+rewrite<-Old;[exact Tag|]. intro E.
destruct(YbXi nodes order cap i idx 24 8 Room ltac:(lia)Ix ltac:(lia)ltac:(lia)E);discriminate.
+rewrite<-Old by exact Diff;exact Val.
Qed.
End QaEb.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay QaC QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QdO QlC QiO Qnl Qvk QxB Qeo Qef QaH Qph Qy3 Qec.
Import Q1a Qx4 QjQ Q3n QJC Q27 QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Qlu QaCM Qnb Qlm QaC6 Q4Y QaBB Q3d QaCQ Q6n QKb QaBs Q58.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS.
Import Parameters.
Import QaCc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaBo Q8R QwP Qac QAQ QOB QZv Q4I QaCd QBM QaCh.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaC8 QaCF QJk QMB QaCK QaCe QaCi.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaCL QRf Qou QuW QaCf QfU Qdy QfV QaEC QaEa QaEV QnH QmF QaEb.
Theorem YbmZ {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next live tag value key leaf ret owns:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdI s tab keys nodes order pos size stride cap ->YuT s tab nodes order root size pos cap live tag stored ->Ydh s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "value")value ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YkF size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yok=Some(ValWord(stored leaf)) ->lookup_path(Yt0 s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->YtT s nodes bits next owns ->owns value ->evaluate(Yrd,s)=(Some(panSem.Return ret),t) ->Yhc t tab bits owns.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M T V Key Len Width Leaf Live Tag A Path Rows NewValue Run.
destruct(YbbI s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Lp:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vp:Ya pre(strlit "value")value)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YbcB pre fin tab keys nodes order pos size stride cap next leaf(Word value)ret(conj Lay Head)ltac:(lia)Tp Lp Vp Up)as(Layout&Header).
pose proof Layout as(_&_&_&_&_&_&_&_&Ns&_).
pose proof Lay as((_&NR&_) &_&_&_&_&_&_&_&Os&_).
change(Yhc(Yl t)tab bits owns);rewrite Frame.
exists nodes,next;split;[exact Ns|split;[apply Header;right;left;reflexivity|]].
exact(YbmY pre fin nodes order cap leaf value ret bits next owns NR ltac:(lia)ltac:(lia)
(Ydj pre tab 40 nodes Tp(proj1 Os)(proj2 Os))Lp Vp Rows NewValue Up).
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YbbG _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:Ya pre(strlit "value")value)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
change(Yhc(Yl t)tab bits owns);rewrite Frame.
exact(YbmX pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret owns Lay Index Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path Rows NewValue New).
Qed.
End QaEc.
Module QaEd.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF QaCb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay QaC QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QdO QlC QiO Qnl Qvk QxB Qeo Qef QaH Qph Qy3 Qec.
Import Q1a Qx4 QjQ Q3n QJC Q27 QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Qlu QaCM Qnb Qlm QaC6 Q4Y QaBB Q3d QaCQ Q6n QKb QaBs Q58.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS.
Import Parameters.
Import QaCc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaBo Q8R QwP Qac QAQ QOB QZv Q4I QaCd QBM QaCh.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaC8 QaCF QJk QMB QaCK QaCe QaCi.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaCL QRf Qou QuW QaCf QfU Qdy QfV QaEC QaEa QaEV QnH QmF QaEc.
Theorem Ybma {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next value key ret owns:YvL s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "value")value ->Ya s(strlit "key")key ->YkF size ->YtT s nodes(n2w size*n2w 8)%w next owns ->owns value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yhc t tab(n2w size*n2w 8)%w owns.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Min Hp Limit Base An Ao BeforeEnd M T V K Width Rows New Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbQ entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXL entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydj _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Yms YrL panLang.Skip)Yrd,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Yms=Some(ValWord(n2w 0))).
{ cbn[Yms eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yok=Some(ValWord(stored leaf))).
{ unfold Yok,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Yhc last tab(n2w size*n2w 8)%w owns).
apply(YbmZ st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret owns).
- change(YdI(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbP s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydh(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(Yo(Yl st0)heap);rewrite F0;exact Hp.
- exact Limit.
- exact Base.
- exact An.
- exact Ao.
- exact BeforeEnd.
- exact Before.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold Ya,st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(Yt0(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- change(YtT(Yl st0)nodes(n2w size*n2w 8)%w next owns);rewrite F0;exact Rows.
- exact New.
- exact End.
Qed.
End QaEd.
Module Qqh.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh Qb3 Qy3 Q7Y QnH QmF QaEd QcC QaH QuP.
Lemma Ybmb {F}(s:state 64 F)tab ns next bits owns:Yan s tab 40 ns ->Yan s tab 64 next ->Yhc s tab bits owns ->YtT s ns bits next owns.
Proof.
intros[_ N] [_ H] (other&bound& [_ A] & [_ B] &Rows).
rewrite N in A;rewrite H in B;injection A as<-;injection B as<-;exact Rows.
Qed.
Lemma Ybmc {F}(s:state 64 F)tab hp size stride P owns:YG8 s hp tab size stride P ->Yhc s tab(n2w size*n2w 8)%w owns ->Yrw s tab owns.
Proof.
intros(ks&ns&ord&half&pos&next&Sep&Ready&_)Rows;right.
pose proof Ready as(((_&_&_&_&_&_&_&_&Ns&_) &Head) &_).
apply(YbmK s tab ks ns ord size stride(2*half)pos next owns Ready).
rewrite<-word_mul_n2w;apply(Ybmb s tab ns next _ owns Ns);[apply Head;right;left;reflexivity|exact Rows].
Qed.
Theorem Ybmd {F}(s t:state 64 F)tab heap size stride segments key value ret owns:
(YzE s heap tab size stride segments \/
(YG8 s heap tab size stride(YvO segments tab stride) /\
Yhc s tab(n2w size*n2w 8)%w owns)) ->Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YkF size ->owns value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yhc t tab(n2w size*n2w 8)%w owns.
Proof.
intros[Empty|(Table&Rows)]Hp Limit Base M T K V Width New Run.
- destruct Empty as(ks&ns&ord&half&Lay&Head&Empty&Min&_).
set(cap:=2*half)in*.
destruct(YbWi s t tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word value)ret M T V Empty Head
ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Run)as(_&Layout&Done&_).
pose proof(Yblw s t tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word value)ret M T V Empty Head
ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Run)as Stored.
destruct Layout as(_&_&_&_&_&_&_&_&Ns&_).
exists ns,(n2w 2);split;[exact Ns|split;[apply Done;right;left;reflexivity|]].
intros i v I Tag Val;change(0<w2n i<2)in I;assert(E:i=n2w 1)by(apply word_eq_w2n;change(w2n i=1);lia).
subst i;unfold Yft in Val;rewrite Stored in Val;injection Val as<-;exact New.
- destruct Table as(ks&ns&ord&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
pose proof Ready as(((_&Floor&_&_&_&_&_&_&Ns&_) &Head) &_).
exact(Ybma s t tab heap ks ns ord pos size stride(2*half)next value key ret owns
Ready ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Limit ltac:(lia)An Ao End M T V K Width(Ybmb s tab ns next _ owns Ns(Head 64 next(or_intror(or_introl eq_refl)))Rows)New Run).
Qed.
End Qqh.
Module QXj.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh Qb3 QdB QcC QPf.
Section UnionLifecycle.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N)
(owns:word 64 ->N ->Prop).
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")src.
Hypothesis Dst:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:YkF size.
Hypothesis Str:stride=8*lanes.
End UnionLifecycle.
End QXj.
Module Qol.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh Qb3 Qy3 Q7Y QaEd QcC QaH QuP Qqh QXj QmF QnH.
Lemma Ybme {F}(s:state 64 F)tab bits(P Q:word 64 ->Prop):
(forall ptr,P ptr ->Q ptr) ->Yhc s tab bits P ->Yhc s tab bits Q.
Proof.
intros Move(ns&next&N&H&Rows);exists ns,next;split;[exact N|split;[exact H|]].
intros i v I Tag Value;apply Move;exact(Rows i v I Tag Value).
Qed.
End Qol.
Module Qws.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh Qb3 Qy3 QcC Qgj.
Theorem Ybmf {F}(s t:state 64 F)tab size stride half ret(owns:word 64 ->N ->Prop):let cap:=2*half in mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->aligned 3 tab ->Ya s(strlit "key_len")(n2w size) ->Ya s(strlit "cap")(n2w cap) ->1<=half ->(cap+1)*32<dimword 64 ->table_stride(n2w size)=n2w stride ->size<=stride ->
(cap+1)*stride<dimword 64 ->(forall b len,owns b len ->w2n b+len<=w2n tab) ->evaluate(Yi guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\exists stop,Yo t stop/\aligned 3 stop/\
w2n tab<=w2n stop/\YzE t stop tab size stride owns.
Proof.
intros cap M Hp Base Limit A K C Min Fit Str Width Room Before Run.
assert(Cap:2<=cap)by(unfold cap;lia).
assert(Norm:N.max 2(w2n(n2w cap:word 64))=cap)by(rewrite w2n_n2w,N.mod_small,N.max_r by lia;reflexivity).
destruct(YbWW s t tab size stride cap ret M Hp Base Limit((proj1(aligned_iff 3 tab))A)K C Cap Fit Str Width Room Run)as(Id&ks&ns&ord&Lay&Head&Empty).
pose proof(Ybcb s t tab _ _ ret(proj1 M)Hp Limit K C ltac:(rewrite Norm;exact Fit)Run)as Storage.
rewrite Norm in Storage;destruct Storage as(k&n&o&stop&K0&N0&O0&Ak&An&Ao&Ptr&Al&End).
pose proof Lay as((Low&NR&ORoom) &KF&KN&_&_&_&_& [_ Ks] & [_ Ns] &_& [_ Os]).
rewrite Ks in K0;rewrite Ns in N0;rewrite Os in O0;injection K0 as<-;injection N0 as<-;injection O0 as<-.
split;[exact Id|exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]]].
exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
intros b len O;specialize(Before b len O);unfold YnJ;repeat split;left;lia.
Qed.
End Qws.
Module Qlh.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl QY Qiv QcC Qol Qqh QnH QmF.
Lemma table_segments_fit {F}(s:state 64 F)tab ks ns ord pos size stride cap(heap:word 64):YdI s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->forall b len,YtA tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros((Nfloor&Nodes&_) &KeyFloor&Keys&_)End b len Cases;destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma Ybmg {F}(s t:state 64 F) (hp stop tab:word 64)size stride owns:YzE s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YzE t stop tab size stride owns.
Proof.
intros(ks&ns&ord&h&Layout&Head&Empty&Min&Ak&An&Ao&End&Sep)Grows Dom Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Cell:forall off,off<=80 ->Yj t tab off=Yj s tab off).
{ intros off O;unfold Yj;apply Same;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(Slot:forall off v,off<=80 ->Yan s tab off v ->Yan t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout)as Range;unfold YdI;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold Yd7;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.
End Qlh.
Module QaEe.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCL QRf Qou QuW Qef Q4Y QaCf Q3d QfU QBM Qdy QfF QcQ Qly QeW QqE QhS Qp5 Qg8 QZ.
Definition YK6 {F}(s:state 64 F)tab keys nodes order cap rows:=
(rows=0/\ Yd7 s tab/\fresh_layout s tab keys nodes order(n2w 0)32 32 cap(n2w 1)) \/exists pos next,YvL s tab keys nodes order 32 32 cap pos next/\
1<=w2n pos<=rows/\w2n next=2*w2n pos.
Theorem Ybmh {F}(s t:state 64 F)tab keys nodes order cap rows total key value ret:YK6 s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->YzT tab order cap key 32 ->w2n key+32<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YK6 t tab keys nodes order cap(rows+1) /\
(forall cell,Y1U tab order cap cell ->memory t cell=memory s cell).
Proof.
intros Index Row Capacity Fits Sep Addr M T V K Run;destruct Index as[(-> &Empty&Lay&Head)|(pos&next&Ready&Count&Frontier)].
- destruct(YbWi s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap value ret M T V Empty Head
ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Lay Run)as(_&One).
split;[right;exists(n2w 1),(n2w 2);split;[apply(YbcW t tab keys nodes order 32 32 cap ltac:(lia)One)|change((1<=1<=0+1) /\2=2*1);lia]|].
exact(YbcM s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap value ret M T V Empty Head
ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Lay Run).
- assert(Width:YkF 32)by(right;reflexivity).
split;[|exact(YbcU s t tab keys nodes order pos 32 32 cap next value key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Sep Addr M T V K Width Run)].
right;destruct(YbcF s t tab keys nodes order pos 32 32 cap next value key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Sep Addr M T V K Width Run)as[Same|New].
+exists pos,next;split;[exact Same|lia].
+exists(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact New|].
assert(P:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;lia).
assert(N:w2n(next+n2w 1)%w=w2n next+1)by(apply Yq;lia).
rewrite P,Yq by lia;lia.
Qed.
End QaEe.
Module QaEf.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Qlu QaCM Qnb Qlm QaC6 Q4Y QaBB Q3d QaCQ Q6n QKb QaBs Q58 QfU QBM Q3n Qk0 Qbb QjY.
Theorem Ybmi {F} (s t:state 64 F)tab keys nodes order size stride cap pos next buf bytes:YvL s tab keys nodes order size stride cap pos next ->
(YbYz order cap buf \/w2n buf+bytes<=w2n tab) ->YdH s t(w2n buf)bytes ->memaddrs t=memaddrs s ->be t=be s ->YvL t tab keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag& (Index&Part&Prefix) &Before)Above Outside Dom Endian.
pose proof Lay as((Lo&NR&OR) &Low&Room&P&Width&_);unfold YbYz in Above.
assert(Frame:forall a,indexed_cell tab nodes order cap a ->memory t a=memory s a).
{ intros a Cell;apply Outside;destruct Cell as[off B|i off BI B|j J].
- rewrite Yq by(pose proof(w2n_lt nodes);lia);lia.
- rewrite(Yri nodes i(n2w off)cap ltac:(pose proof(w2n_lt order);lia)BI ltac:(rewrite w2n_n2w,N.mod_small;[exact B|change(off<18446744073709551616);lia])).
rewrite w2n_n2w,N.mod_small by(change(off<18446744073709551616);lia);lia.
- rewrite(YMW order j cap OR J);lia. }
assert(New:YCR t tab nodes order root(n2w size)pos cap live tag)by(apply(YbXS s t _ _ _ _ _ _ _ _ _ Index);intros a C;split;[apply Frame;exact C|rewrite Dom;auto]).
split.
- apply(Ybc7 s t);[|exact(conj Lay Head)];intros off w B _(D&V);split;[rewrite Dom;exact D|unfold Yj;rewrite Frame;[exact V|apply indexed_header;exact B]].
- exists root,live,tag;split;[split;[exact New|]|exact Before].
pose proof Index as(_&_&_&_&_&_&_& (Tree&_&Bounds&_) &_);rewrite word_mul_n2w in Tree.
apply(Ybaw s t nodes nodes(n2w(size*8))live tag Tree(fun i=>slot_address keys i stride)(fun i=>slot_address keys i stride));try assumption.
+intros i b V H;unfold Ykl;rewrite Frame;[reflexivity|apply indexed_node;[exact(Bounds i V)|destruct b;reflexivity]].
+intros i q V Leaf Q;pose proof(Bounds i V)as B;pose proof(N.mul_le_mono_r _ _ stride B)as Prod.
assert(SS:size*8<dimword 64)by(change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;nia).
rewrite w2n_n2w,N.mod_small in Q by exact SS.
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Slot:w2n(slot_address keys i stride)=w2n keys+w2n i*stride)by(unfold slot_address;apply YzB;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(slot_address keys i stride)j)=w2n(slot_address keys i stride)+j)by(apply YzB;pose proof(w2n_lt nodes);nia).
assert(Cell:memory t(byte_align(byte_offset(slot_address keys i stride)j))=memory s(byte_align(byte_offset(slot_address keys i stride)j))).
{ apply Outside;unfold byte_align;rewrite w2n_align;change(w2n(byte_offset(slot_address keys i stride)j)/8*8+8<=w2n buf \/w2n buf+bytes<=w2n(byte_offset(slot_address keys i stride)j)/8*8);lia. }
unfold YcU,Yhv,mem_load_byte;rewrite Dom,Endian;fold j;change(byte_offset(slot_address keys i stride)j)with(slot_address keys i stride+n2w j)%w in Cell;rewrite Cell;reflexivity.
Qed.
Theorem Ybmj {F} (s t:state 64 F)tab keys nodes order size stride cap pos next buf bytes:YvL s tab keys nodes order size stride cap pos next ->YbYz order cap buf ->YdH s t(w2n buf)bytes ->memaddrs t=memaddrs s ->be t=be s ->YvL t tab keys nodes order size stride cap pos next.
Proof.
intros Ready Above;apply Ybmi;[exact Ready|left;exact Above].
Qed.
End QaEf.
Module QaEg.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qtl QaP QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:YbCg(strlit "stp")keccak_lane_offsets(Yi guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:Ya s(strlit "stp")ptr ->evaluate(Yi guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->forall frame,Yin(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y3k frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbCn _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.
Import QIY Qa0 QaZ QaO Qak QaG QaL Qgy QfN QaC QbJ QaY Qdr QcJ QaB QaN QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8e QFV Qay Qir Qsw Qa8f.
Lemma Ybmk {F} (s:state 64 F)n i:Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n<dimword 64 ->eval s(fst(fst Ya14))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;change(eval s(Cmp NotLower(local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn[eval];rewrite(Ybe _ _ _ _ I),N,word_add_n2w;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n((i+136)mod dimword 64)),(N.leb_spec((i+136)mod dimword 64)n);try lia;reflexivity.
Qed.
Theorem Ybml {F} (s t:state 64 F)base n i:code s=Yh ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(YZy,s)=(None,t) ->exists end_,Ya t(strlit "i")(n2w end_) /\end_<=n/\n-end_<136/\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
forall frame,Yin(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
remember(clock s)as remaining eqn:Rank;revert s t i Rank.
induction remaining as[remaining IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->C Nw I B Le Fit E;unfold YZy in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Ybmk s n i Nw I Le Fit)in E;destruct(N.leb_spec((i+136)mod dimword 64)n)as[More|Done].
2:{ injection E as<-;exists i;pose proof(N.mod_le(i+136)(dimword 64)ltac:(discriminate));split;[exact I|split;[exact Le|split;[lia|auto]]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Cl;[discriminate E|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Yun hash_step eq_refl _ _ _ Body)as Flow;destruct r;contradiction||discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";YFu])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u))in Body.
destruct(Ya3 _ _ _ _ Body)as(v&Call&Next).
pose proof(YhL _ _ _ _ Call)as Lv.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
destruct(YcY _ _ _ _ Next)as(w&V& ->);rewrite(Ybe _ _ _ _ Iv),word_add_n2w in V;injection V as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136)))v)in*.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence||reflexivity. }
assert(Inext:Ya next(strlit "i")(n2w(i+136)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock next<=clock s-1)in Fuel.
set(j:=(i+136)mod dimword 64)in*.
assert(J:Ya next(strlit "i")(n2w j))by(unfold j;rewrite<- (@w2n_n2w 64(i+136)),n2w_w2n;exact Inext).
destruct(IH(clock next)ltac:(lia)next t j eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)ltac:(unfold Ya;rewrite Names by discriminate;exact Nw)J
ltac:(unfold Ya;rewrite Names by discriminate;exact B)More Fit E)as(k&Id&Bound&Small&Later&Keep).
exists k.
split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(YbIG(dec_clock s)v(local_arg "stp")YFu base C B Call frame D Own).
Qed.
End QaEg.
Module Qzk.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qtl QaP QZ QT QN QU.
Open Scope N_scope.
Import QIY Qa0 QaZ QaO Qak QaG QaL Qgy QfN QaC QbJ QaY Qdr QcJ QaB QaN QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8e QFV Qay Qir Qsw Qa8f Qpm Qbb QoM QcX.
Import QeA QQJ Qa5n Qa5m ProtectedGlobal Qa2 Qy2 Qak QaL QZ.
Import alignment.
Import QfH Qaw Qa8g QN QsK QaEg.
Lemma Ybmm {F} (s t:state 64 F)st pad out n ret:code s=Yh ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ya1D,s)=(Some(panSem.Return ret),t) ->forall frame,Yx3 frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(Ydv YZy Ya1A entry last ret(fun a b v R=>Yun YZy eq_refl a b _ R)Body)as(u&Loop&Tail).
assert(S:Ya entry(strlit "stp")st)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybml entry u st n 0 C Ns Z S ltac:(lia)Fit Loop)as(blocks&Idx&Le&Small&Other&W).
pose proof(YbI(strlit "keccak_pad")_(@Ybx F _ 6)YZy eq_refl entry u None C Loop)as Gu.
refine(YbIf u last st pad out n _ ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) (eq_trans Gu Pad)_ _ _ Idx Le ltac:(lia)Small Al Rs Rp Ro Tail frame P _).
- unfold Ya;rewrite Other by discriminate;exact S.
- unfold Ya;rewrite Other by discriminate;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Other by discriminate;exact Ns.
- exact(W frame(YbIU frame st Rs(proj1 P))Own).
Qed.
Theorem Ybmn {F} (s t:state 64 F)st pad out n ret:code s=Yh ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yuz,s)=(Some(panSem.Return ret),t) ->forall frame,Yx3 frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change Yuz with(Dec(strlit "stp")One(Var Global(strlit "keccak_st")) (Seq Ya0l Ya1D))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value&last&V&Body& ->).
cbn[eval]in V;rewrite St in V;injection V as<-.
set(entry:=set_var(strlit "stp")(ValWord st)s)in*.
destruct(YaD Ya0l _ entry last ret eq_refl Body)as(u&Clear&Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st))by(unfold entry;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbId entry u(local_arg "stp")200 st C S eq_refl eq_refl As Rs Clear)as(Gu&W).
pose proof(YhL _ _ _ _ Clear)as Lu.
refine(Ybmm u last st pad out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)_ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold Ya;rewrite Lu;exact S.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(YbIJ entry u _ _ W frame(proj1 P)Own).
Qed.
End Qzk.
Module Q4g.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qtl QaP QZ QT QN QU.
Open Scope N_scope.
Import QIY Qa0 QaZ QaO Qak QaG QaL Qgy QfN QaC QbJ QaY Qdr QcJ QaB QaN QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8e QFV Qay Qir Qsw Qa8f Qpm Qbb QoM QcX.
Import QeA QQJ Qa5n Qa5m ProtectedGlobal Qa2 Qy2 Qak QaL QZ.
Import alignment.
Import QfH Qaw Qa8g QN QsK QCl QFM QdA Qfu Qam Qua QPU QaP Qad Qhi QdI Qzk.
Lemma Ybmo {F} (s t:state 64 F)src len dst st pad out(n:word 64):code s=Yh ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->forall frame,Yx3 frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw As Ap Rs Rp Ro E frame P Own.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&R&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Out,Nw in Args;destruct(eval s src)as[v|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(Ybmn entry mid st pad out(w2n n)rv C St Pad _ _(w2n_lt n)As Ap Rs Rp Ro R frame P Own)end.
all:rewrite ?n2w_w2n;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ybmp {F} (s t:state 64 F)src len dst st pad out n a:code s=Yh ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n out ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
apply(Ybmo s t src len dst st pad out n C St Pad D L As Ap ltac:(lia)ltac:(lia)Fit E(YiE a(memory s a))).
- unfold Yx3,Yin,YnF;cbn[YiE cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Q4g.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCL QRf Qou QuW Qef Q4Y QaCf Q3d QfU QBM Qdy QfF QcQ Qly QeW QqE QhS Qp5 Qg8 QZ Qae QaH Qad QY QaZ QfH QaEe QaEf Qbb Q4g QaP QsK QeA Qcd Qua.
Lemma Ybmq {F}(s t:state 64 F)tab keys nodes order cap rows:YK6 s tab keys nodes order cap rows ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->memory t a=memory s a) ->YK6 t tab keys nodes order cap rows.
Proof.
intros Index Dom Endian Keep;destruct Index as[(Rows&Empty&Lay)|(pos&next&Ready&Count)].
- left;split;[exact Rows|];pose proof(proj1(proj1 Lay))as(Lo&R&Hi).
assert(Header:forall off,off<88 ->Yj t tab off=Yj s tab off).
{ intros off O;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt nodes);lia);lia. }
split;[unfold Yd7;rewrite Header by lia;exact Empty|].
apply(Ybc7 s t tab keys nodes order(n2w 0)32 32 cap(n2w 1));[|exact Lay].
intros off w Small _(D&V);split;[rewrite Dom;exact D|rewrite(Header off Small);exact V].
- right;exists pos,next;split;[|exact Count].
apply(Ybmi s t tab keys nodes order 32 32 cap pos next(n2w 0)(w2n tab)Ready);
[right;change(0+w2n tab<=w2n tab);lia|intros a[Bad|Good];[change(w2n a+8<=0)in Bad;lia|apply Keep;exact Good]|exact Dom|exact Endian].
Qed.
Lemma Ybmr {F}(s t:state 64 F)src len dst st pad out n a:code s=Yh ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad Out Len As Ap S P O Hash;pose proof(w2n_lt a)as Limit.
apply(Ybmo s t src len dst st pad out n C St Pad Out Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash(YiE a(memory s a))).
- unfold Yx3,Yin,YnF;cbn[YiE cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem Ybms {F}(s t:state 64 F)tab keys nodes order cap rows src len dst st pad out n:YK6 s tab keys nodes order cap rows ->code s=Yh ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+32<=w2n tab ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->YK6 t tab keys nodes order cap rows.
Proof.
intros Index C St Pad Out Len As Ap S P O Hash;destruct(evaluate_invariants _ _ _ _ Hash)as(D&_&B&_).
apply(Ybmq s t tab keys nodes order cap rows Index D B);intros a Above.
exact(Ybmr s t src len dst st pad out n a C St Pad Out Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash).
Qed.
End QaEh.
Module QaEi.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi.
Definition YGb:=match Ya6B with DecCall _ _ _ _(Dec _ _ _(Seq(While g b)_))=>(g,b)|_=>(panLang.Const(n2w 0),panLang.Skip)end.
Import Parameters SourceSemantics.
Import Qdf QcL QQ QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8 QbR QaO Qa0.
Definition row_work:=4621034542786344334083133964418385287093167.
Lemma Ybmt {F}:@Yci F YI(snd YGb)row_work.
Proof. apply(Ye8 YamP YamQ);vm_compute;reflexivity. Qed.
End QaEi.
Module QaEj.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi QaEi.
Import Parameters SourceSemantics.
Import Qdf QcL QQ QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8 QbR QaO Qa0.
Lemma Ybmu {F} guard body base key scale stride byte b:
(forall(s t:state 64 F)r,evaluate(body,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->exists v,eval s(Ya7H byte(indexed_address base key scale))=Some v) ->nested_stride base body=Some 0 ->nested_stride key body=Some stride ->0<stride*scale<=32 -> @Yci F YI body b ->let cost:=YI(While guard body)in @Yci F YI(While guard body) (cost+(cost+b)*Yjt(stride*scale)).
Proof.
intros read base_fixed step range price cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+Y1x base key scale stride st).
assert(bound:h<=cost+(cost+b)*rank s).
{ eapply(Ynt YI guard body(fun st k=>mapped st/\ k=rank st)b);
[|split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u[Map ->]G nz clk B nt.
split;[intros j;exact(price(dec_clock st)res u j Map B nt)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
all:destruct(read _ _ _ B ltac:(auto))as[val V];destruct(Y7U _ _(dec_clock st)_(proj2 Map)V)as(w&A&inside);destruct(Ya7G _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(YhO _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhO _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhO _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|reflexivity]].
unfold rank,Y1x;rewrite(YuA _ _ _ _ _ scale p' i'),Ya9g.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya24;assumption.
}
unfold rank,Y1x in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold Yjt;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Ywv;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Lemma Ybmv {F}(s t:state 64 F)r:evaluate(snd YGb,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->exists v,eval s(Ya7H false(indexed_address(strlit "slice_arr")(strlit "i")16))=Some v.
Proof.
intros E Active;change(snd YGb)with(match snd YGb with Seq a b=>Seq a b|p=>p end)in E.
lazymatch type of E with _=>set(a:=match snd YGb with Seq a _=>a|_=>panLang.Skip end);set(b:=match snd YGb with Seq _ b=>b|_=>panLang.Skip end);change(evaluate(Seq a b,s)=(r,t))in E end.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn a)in E;unfold a in E;cbn[snd YGb Ya6B Yi guestFn_nodedb_build body evaluate_body extra.OPT_MMAP]in E.
destruct(eval s(Ya7H false(indexed_address(strlit "slice_arr")(strlit "i")16)))as[v|]eqn:V;[eauto|].
change(eval s(panLang.Load One(indexed_address(strlit "slice_arr")(strlit "i")16))=None)in V.
change(eval s(panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]))=None)in V;rewrite V in E;destruct Active as[->| ->];discriminate.
Qed.
Lemma Ybmw {F}:let g:=fst YGb in let b:=snd YGb in
@Yci F YI(While g b) (YI(While g b)+(YI(While g b)+row_work)*Yjt 16).
Proof.
apply(Ybmu _ _(strlit "slice_arr")(strlit "i")16 1 false row_work);
[apply Ybmv|reflexivity|reflexivity|split;reflexivity||discriminate|apply Ybmt].
Qed.
End QaEj.
Module QaEk.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi QaEi.
Import Parameters SourceSemantics.
Import Qdf QcL QQ QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8 QbR QaO Qa0 QaE QaEj QZ.
Definition row_loop:=While(fst YGb)(snd YGb).
Definition counted_database_work n:=YI row_loop+(YI row_loop+row_work)*N.min n(Yjt 16).
Theorem counted_database_rows {F}(s t:state 64 F)total r k:mapped s ->Ya s(strlit "n")total ->evaluate(row_loop,s)=(r,t) ->r<>Some panSem.TimeOut ->source_work YI row_loop s=Some k ->k<=counted_database_work(w2n total).
Proof.
intros M Len E Nt W.
set(rank:=fun st:state 64 F=>w2n total-YuD w2n st(strlit "i")).
assert(P:k<=YI row_loop+(YI row_loop+row_work)*rank s).
{ refine(Ynt YI _ _(fun st j=>mapped st/\Ya st(strlit "n")total/\j=rank st)row_work
_ _ s r t(conj M(conj Len eq_refl))E Nt k W).
intros st j v res u(Map&Size& ->)Test NZ Fuel Run Ok;split;[intros h;apply(Ybmt(dec_clock st)res u h Map Run Ok)|].
destruct(lower_true st(strlit "i")(Var Local(strlit "n"))v Test NZ)as(i&top&Ix&Top&Lt).
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord top))in Top;rewrite Size in Top;injection Top as<-.
pose proof(YhO(strlit "n")(snd YGb)0 eq_refl(dec_clock st)total Size)as Same.
pose proof(YhO(strlit "i")(snd YGb)1 eq_refl(dec_clock st)i Ix)as Step.
rewrite Run,(proj1 WORD_ADD_0)in Same;rewrite Run in Step.
unfold rank;rewrite(Ywj _ _ _ _ Ix).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(w2n total-w2n(i+n2w 1)%w);split.
- rewrite Yq by(pose proof(w2n_lt total);lia);lia.
- split;[exact(YQ _ _ _ _ Run Map)|];split;[exact Same|rewrite(Ywj _ _ _ _ Step);reflexivity]. }
pose proof(@Ybmw F s r t k M E Nt W)as Window.
unfold counted_database_work;destruct(N.min_spec(w2n total)(Yjt 16))as[(_& ->)|(_& ->)];[|exact Window].
eapply N.le_trans;[exact P|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
End QaEk.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCL QRf Qou QuW Qef Q4Y QaCf Q3d QfU QBM Qdy QfF QcQ Qly QeW QqE QhS Qp5 Qg8 QZ Qae QaH Qad QY QaZ QfH QaEe QaEf Qbb Q4g QaP QsK QeA Qcd Qua QaEh Qay Qa0B.
Theorem Ybmx {F}(s t:state 64 F)tab keys nodes order cap rows total key value tab_exp key_exp val_exp:YK6 s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->YzT tab order cap key 32 ->w2n key+32<=dimword 64 ->mapped s ->eval s tab_exp=Some(ValWord tab) ->eval s key_exp=Some(ValWord key) ->eval s val_exp=Some(Val value) ->evaluate(discard "htab_set"[tab_exp;key_exp;val_exp],s)=(None,t) ->YK6 t tab keys nodes order cap(rows+1) /\
(forall cell,Y1U tab order cap cell ->memory t cell=memory s cell).
Proof.
intros Index Row Room Cap Sep Fit M T K V E.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&p&ls&rt&rv&z&Args&Look&Call&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite T,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1(proj2 database_declarations))in Look.
destruct(_&&_)%bool in Look;[injection Look as P L R;subst p ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(LocalT:Ya entry(strlit "t")tab)by reflexivity.
assert(LocalV:FLOOKUP(locals entry)(strlit "value")=Some(Val value))by reflexivity.
assert(LocalK:Ya entry(strlit "key")key)by reflexivity.
destruct(Ybmh entry z tab keys nodes order cap rows total key value rv
ltac:(apply(Ybmq s entry tab keys nodes order cap rows Index);reflexivity)Row Room Cap Sep Fit M LocalT LocalV LocalK Call)as(New&Frame).
split;[apply(Ybmq z _ tab keys nodes order cap(rows+1)New);reflexivity|exact Frame].
Qed.
End QaEl.
Module QaEm.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCL QRf Qou QuW Qef Q4Y QaCf Q3d QfU QBM Qdy QfF QcQ Qly QeW QqE QhS Qp5 Qg8 QZ Qae QaH Qad QY QaZ QfH QaEe QaEf Qbb Q4g QaP QsK QeA Qcd Qua QaEh Qay Qa0B QaEl QaEi Qg5 Qa0 Qag Qa2 QcX QU Qbc QbJ.
Definition Ybmy:=indexed_address(strlit "slice_arr")(strlit "i")16.
Definition db_src:=panLang.Load One Ybmy.
Definition db_len:=panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]):exp 64.
Definition db_key:=Var Global(strlit "mpt_hash_scratch"):exp 64.
Definition Ybmz:=discard "keccak256"[db_src;db_len;db_key].
Definition db_set:=discard "htab_set"[Var Local(strlit "t");db_key;Ybmy].
Definition Ybn0:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Example db_row_shape:snd YGb=Seq Ybmz(Seq db_set Ybn0).
Proof. reflexivity. Qed.
Theorem Ybn1 {F}(s t:state 64 F)tab keys nodes order cap rows total base st pad out:YK6 s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")base ->Ya s(strlit "i")(n2w rows) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->evaluate(snd YGb,s)=(None,t) ->YK6 t tab keys nodes order cap(rows+1) /\
(forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a).
Proof.
intros Index Row Room Cap M T Base I St Pad Out As Ap S P O E;rewrite db_row_shape in E.
destruct(Ya3 _ _ _ _ E)as(mid&Hash&Rest);destruct(Ya3 _ _ _ _ Rest)as(z&Hset&Inc).
destruct(YbE _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&rt&v&w&Args&_&_&_&Eq).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s db_src);[|discriminate Args];destruct(eval s db_len)as[len|]eqn:L;[|discriminate Args].
destruct(Yg4 _ _ _ L)as(n& ->).
pose proof(Ybms s mid tab keys nodes order cap rows db_src db_len db_key st pad out n Index(proj1 M)St Pad Out L As Ap S P ltac:(lia)Hash)as Im.
pose proof(f_equal(@locals 64 F)Eq)as Loc;change(locals mid=locals s)in Loc.
assert(Key:eval mid db_key=Some(ValWord out)).
{ change(FLOOKUP(globals mid)(strlit "mpt_hash_scratch")=Some(ValWord out)).
rewrite(YbI(strlit "mpt_hash_scratch")_(Ybx(strlit "mpt_hash_scratch")6)Ybmz eq_refl s mid _(proj1 M)Hash);exact Out. }
pose proof(w2n_lt tab)as Limit;destruct(Ybmx mid z tab keys nodes order cap rows total out(panSem.Word(Ygr base(n2w rows)16)) (Var Local(strlit "t"))db_key Ybmy Im Row Room Cap
ltac:(right;lia)ltac:(lia) (YQ _ _ _ _ Hash M)ltac:(cbn[eval];rewrite Loc;exact T)Key
ltac:(apply YuA;unfold Ya;rewrite Loc;assumption)Hset)as(New&Outside).
destruct(YcY _ _ _ _ Inc)as(value&_& ->).
split;[apply(Ybmq z _ tab keys nodes order cap(rows+1)New);reflexivity|].
intros a S0 P0 O0 Before;change(memory z a=memory s a);rewrite(Outside a(or_introl Before)).
exact(Ybmr s mid db_src db_len db_key st pad out n a(proj1 M)St Pad Out L As Ap S0 P0 O0 Hash).
Qed.
End QaEm.
Module QxG.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qah QaU Qbn QDU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qbu Qir QfN Qds.
Lemma Ybn2 {F}(P:state 64 F->Prop)g body:ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) ->
(forall s t,P s ->evaluate(body,s)=(None,t) ->P t) ->forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Tick Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Inv Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact Inv].
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in Run.
- pose proof(YfT body Safe _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
exact(IH(clock u)ltac:(lia)u eq_refl t(Step _ _(Tick _ Inv)B)Run).
Qed.
End QxG.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCL QRf Qou QuW Qef Q4Y QaCf Q3d QfU QBM Qdy QfF QcQ Qly QeW QqE QhS Qp5 Qg8 QZ Qae QaH Qad QY QaZ QfH QaEe QaEf Qbb Q4g QaP QsK QeA Qcd Qua QaEh Qay Qa0B QaEl QaEi Qg5 Qa0 Qag Qa2 QcX QU Qbc QbJ Qpb QaEm QaEk QdP Qdf Qds QxG.
Theorem Ybn3 {F}(s t:state 64 F)tab keys nodes order cap total base st pad out a:mapped s ->YK6 s tab keys nodes order cap 0 ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")total ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")base ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->2*w2n total+2<=cap ->cap<dimword 64 ->evaluate(row_loop,s)=(None,t) ->memory t a=memory s a/\ YK6 t tab keys nodes order cap(w2n total).
Proof.
intros Map Index Zero Count Tab Base St Pad Out Ast Apad S P O Before Room Cap Run.
set(Inv:=fun(z:state 64 F)i=>mapped z/\ YK6 z tab keys nodes order cap i/\
Ya z(strlit "i")(n2w i) /\ Ya z(strlit "n")total/\ Ya z(strlit "t")tab/\ Ya z(strlit "slice_arr")base/\
FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ memory z a=memory s a).
assert(Start:Inv s 0)by(unfold Inv;repeat first[assumption|reflexivity|apply conj];assumption||reflexivity).
assert(Loop:forall z u i,Inv z i ->i<=w2n total ->evaluate(row_loop,z)=(None,u) ->memory u a=memory s a/\ YK6 u tab keys nodes order cap(w2n total)).
{ intros z;remember(clock z)as fuel;revert z Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros z ->u i(M&Idx&Ix&Nn&T&B&Ks&Kp&Ko&Mem)Li E.
unfold row_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval z(fst YGb))as[[[v]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E.
- destruct(clock z=?0)eqn:Fuel in E;[discriminate|apply N.eqb_neq in Fuel].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd YGb,dec_clock z))as[[r|]mid]eqn:R in E.
{ pose proof(YfT(snd YGb)eq_refl _ _ _ R)as Flow;destruct r;try discriminate;contradiction. }
assert(Lt:i<w2n total).
{ destruct(lower_true z(strlit "i")(Var Local(strlit "n"))v G ltac:(intro Eq;subst v;discriminate On))as(j&n&J&Nw&H).
unfold Ya in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n))in Nw.
rewrite Ix in J;rewrite Nn in Nw;injection J as<-;injection Nw as<-;rewrite w2n_n2w,N.mod_small in H by(pose proof(w2n_lt total);lia);exact H. }
destruct(Ybn1(dec_clock z)mid tab keys nodes order cap i(w2n total)base st pad out Idx Lt Room Cap M T B Ix Ks Kp Ko Ast Apad ltac:(lia)ltac:(lia)ltac:(lia)R)as(New&Earlier).
pose proof(evaluate_clock _ _ _ _ R)as C;change(clock mid<=clock z-1)in C.
apply(IH(clock mid)ltac:(lia)mid eq_refl u(i+1));[|lia|exact E].
unfold Inv;refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(_)))))))))).
+exact(YQ _ _ _ _ R M).
+exact New.
+pose proof(YhO(strlit "i") (snd YGb)1 eq_refl(dec_clock z)_ Ix)as A;rewrite R,word_add_n2w in A;exact A.
+pose proof(YhO(strlit "n") (snd YGb)0 eq_refl(dec_clock z)_ Nn)as A;rewrite R,(proj1 WORD_ADD_0)in A;exact A.
+pose proof(YhO(strlit "t") (snd YGb)0 eq_refl(dec_clock z)_ T)as A;rewrite R,(proj1 WORD_ADD_0)in A;exact A.
+pose proof(YhO(strlit "slice_arr") (snd YGb)0 eq_refl(dec_clock z)_ B)as A;rewrite R,(proj1 WORD_ADD_0)in A;exact A.
+rewrite(YbI _ _(Ybx(strlit "keccak_st")6) (snd YGb)eq_refl(dec_clock z)mid None(proj1 M)R);exact Ks.
+rewrite(YbI _ _(Ybx(strlit "keccak_pad")6) (snd YGb)eq_refl(dec_clock z)mid None(proj1 M)R);exact Kp.
+rewrite(YbI _ _(Ybx(strlit "mpt_hash_scratch")6) (snd YGb)eq_refl(dec_clock z)mid None(proj1 M)R);exact Ko.
+rewrite(Earlier a S P O Before);exact Mem.
- injection E as<-;split;[exact Mem|].
assert(Not:i=w2n total).
{ apply Bool.negb_false_iff in On;apply bool_decide_spec in On;subst v.
destruct(YOy z(Var Local(strlit "i"))(Var Local(strlit "n"))G)as(x&y&X&Y&Ge).
change(FLOOKUP(locals z)(strlit "i")=Some(ValWord x))in X;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord y))in Y.
rewrite Ix in X;rewrite Nn in Y;injection X as<-;injection Y as<-;rewrite w2n_n2w,N.mod_small in Ge by(pose proof(w2n_lt total);lia);lia. }
subst i;exact Idx. }
exact(Loop s t 0 Start ltac:(lia)Run).
Qed.
End QaEn.
Module QaEo.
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
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Qa7h Qdd Qa3B Qfv.
Import Qfs Qaw Qad Qg1 Qae QaCn Qbc.
Lemma Ybn4 {F} vs pc ls rt(s t:state 64 F)ret:lookup_code Yh(strlit "alloc")vs=Some(pc,(ls,rt)) ->code s=Yh ->evaluate(pc,set_locals ls s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros L C Run;pose proof L as Shape;unfold lookup_code in Shape;rewrite Yew in Shape.
destruct(_&&_)%bool eqn:B in Shape;[|discriminate];apply Bool.andb_true_iff in B as[_ OK];apply bool_decide_spec in OK.
inversion OK as[|? arg ? rest Eq Nil];subst;inversion Nil;subst;destruct arg as[[bytes]| |];try discriminate Eq.
injection Shape as<- <- <-;lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdU st t bytes ret C eq_refl Run)as(p&_&_&_&_&Mem&_);exact Mem end.
Qed.
Definition Ybn5 {F}(p:prog 64):=forall(s t:state 64 F)tab ret,mapped s ->Ya s(strlit "t")tab ->w2n tab+88<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Lemma Ybn6 {F} e:@Ybn5 F(panLang.Return e).
Proof.
intros s t tab ret M T Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate];destruct(_<=? _)in E;[injection E as _<-;reflexivity|discriminate].
Qed.
Lemma Ybn7 {F} k sh e q:k<>strlit "t" ->@Ybn5 F q ->@Ybn5 F(Dec k sh e q).
Proof.
intros Ne IH s t tab ret M T Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&z&_&Body& ->).
exact(IH(set_var k v s)z tab ret M(Yat _ _ _ _ _ Ne T)Fit Body).
Qed.
Lemma Ybn8 {F} k sh args q:k<>strlit "t" ->@Ybn5 F q ->@Ybn5 F(DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne IH s t tab ret M T Fit E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L;pose proof(Ybn4 _ _ _ _(dec_clock s)_ _ L(proj1 M)Call)as Mem.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "t")tab)by(apply Yat;[exact Ne|exact T]).
intros cell Low;change(memory last cell=memory s cell);rewrite(IH bound last tab ret(YQ _ _ _ _ Call M)Tb Fit Body cell Low);change(memory mid cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Lemma prefix_store {F} e off q:off<88 ->@Ybn5 F q ->
@Ybn5 F(Seq(Store(increment(strlit "t")(n2w off))e)q).
Proof.
intros Off IH s t tab ret M T Fit Run cell Low;destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Tail).
destruct(Ybl _ _ _ _ Put)as(Lu&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
rewrite(IH u t tab ret(YQ _ _ _ _ Put M)Tu Fit Tail cell Low).
eapply(Yr6 s u _ _(tab+n2w off)%w(w2n tab)M(Ybe _ _ _ _ T));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma prefix_read {F} a q:falls_through a=true ->YlJ no_reads a=true ->QaO.framed(strlit "t")a=true ->
@Ybn5 F q ->@Ybn5 F(Seq a q).
Proof.
intros Flow Read Frame IH s t tab ret M T Fit E;destruct(YaD _ _ _ _ _ Flow E)as(u&A&B).
pose proof(Yf7 _(@Yhb F)_ Read _ _ _(proj1 M)A)as MG.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(QaO.Ybi _ _ Frame _ _ _ A Logic.I);exact T).
intros cell Low;rewrite(IH u t tab ret(YQ _ _ _ _ A M)Tu Fit B cell Low),(f_equal fst MG:memory u=memory s);reflexivity.
Qed.
Lemma Ybn9 {F}:@Ybn5 F constructor_tail.
Proof.
unfold constructor_tail,Yi;cbn[guestFn_htab_new body].
repeat first[apply Ybn6|apply Ybn7;[discriminate|]|apply Ybn8;[discriminate|]|lazymatch goal with|- Ybn5(Seq(Store(Op asm.Add[_;Const(n2w ?off)])?e)?q)=>apply(prefix_store e off q);[vm_compute;reflexivity|]end|apply prefix_read;[reflexivity|reflexivity|reflexivity|]].
Qed.
Theorem YbnA {F}(s t:state 64 F)tab ret:mapped s ->Yo s tab ->w2n tab<=w2n Yz ->evaluate(Yi guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Hp Fit E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st mid(n2w 88)val(proj1 M)eq_refl Call)as(p&Ptr&Room&Lim& -> &Mem&G)end.
change(Yo s p)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n tab+88<=w2n(Yab tab(n2w 88)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
intros cell Low;change(memory last cell=memory s cell);rewrite(Ybn9 bound last tab ret(YQ _ _ _ _ Call M) (YaS _ _ _)ltac:(pose proof(w2n_lt(Yab tab(n2w 88)));lia)Body cell Low).
change(memory mid cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End QaEo.
Module QA3.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaEo Qae Qad QaS QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw.
Definition YbnB {F}(p:prog 64):=forall(s t:state 64 F)a,mapped s ->YaJ(w2n a+8)(globals s) ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma YbnC {F} kind key f args:(f=strlit "htab_new" \/f=strlit "alloc") ->
@YbnB F(Call(Some(Some(kind,key),None))f args).
Proof.
intros Fn s t a M(hp&Hp&Low&Hi)E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
assert(Mem:memory z a=memory s a).
{ rewrite(proj1 M)in L;destruct Fn as[-> | ->].
- assert(D:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[|discriminate L]. injection L as P _ _;subst pc.
exact(YbnA(set_locals ls(dec_clock s))z hp _ M Hp Hi Run a Low).
- rewrite(Ybn4 vs pc ls rt(dec_clock s)z _ L(proj1 M)Run);reflexivity. }
destruct kind;exact Mem.
Qed.
Lemma YbnD {F} key e:@YbnB F(Assign Global key e).
Proof.
intros s t a M Hp Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e);[|discriminate Run].
destruct(is_valid_value _ _ _ _);[injection Run as<-;reflexivity|discriminate Run].
Qed.
End QA3.
Module QfS.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaEo Qae Qad QaS QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw QA3 Qag.
Definition YSd(f:funname):=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "trap_with")||bool_decide(f=strlit "htab_new").
Definition YQQ key w:exp 64:=Op Add[Var Global key;panLang.Const w].
Definition YbnE {F}(key:varname)(p:prog 64):=forall(s t:state 64 F)(a ptr:word 64),mapped s ->YaJ(w2n a+8)(globals s) ->FLOOKUP(globals s)key=Some(ValWord ptr) ->w2n a+8<=w2n ptr ->w2n ptr<=w2n Yz ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma YbnF {F} key p:@YbnB F p ->@YbnE F key p.
Proof. intros P s t a ptr M F0 K Lo Hi Run;exact(P s t a M F0 Run). Qed.
Lemma YbnG {F} key w e:w2n w<128 ->@YbnE F key(Store(YQQ key w)e).
Proof.
intros Small s t a ptr M H K Low High E.
apply(Yr6 s t(YQQ key w)e(ptr+w)%w(w2n ptr)M).
- unfold YQQ;cbn[eval extra.OPT_MMAP];rewrite K;change(Some(ValWord(ptr+(w+n2w 0))%w)=Some(ValWord(ptr+w)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite<- (n2w_w2n w)at 1;rewrite Yq;[lia|change(w2n Yz)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia].
- exact E.
- lia.
Qed.
Definition YbnH {F} key(p:prog 64):=forall(s t:state 64 F)(a ptr:word 64)ret,mapped s ->YaJ(w2n a+8)(globals s) ->FLOOKUP(globals s)key=Some(ValWord ptr) ->w2n a+8<=w2n ptr ->w2n ptr<=w2n Yz ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma YbnI {F} key e:@YbnH F key(panLang.Return e).
Proof. intros s t a ptr ret M H K L B E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _<-;reflexivity. Qed.
Lemma YbnJ {F} key head tail:falls_through head=true ->arena_check Ybcc head=true ->List.forallb(entry_ok key YSd)(functions guestAst)=true ->keeps_key key YSd head=true ->@YbnE F key head ->
@YbnH F key tail ->@YbnH F key(Seq head tail).
Proof.
intros Fall Check Closed Key Head Tail s t a ptr ret M Floor K L Hi E.
destruct(YaD head tail s t ret Fall E)as(u&H&T).
rewrite(Tail u t a ptr ret(YQ _ _ _ _ H M) (Y2v s u head _ _ Check M Floor H(or_introl eq_refl))ltac:(rewrite(Yar key _ Closed(head,s) (proj1 M)Key _ _ H);exact K)L Hi T).
exact(Head s u a ptr M Floor K L Hi H).
Qed.
Fixpoint after_global_alloc key(p:prog 64):option(prog 64):=match p with|Seq a b=>match a with Call(Some(Some(Global,k),None))f _=>if bool_decide(k=key/\f=strlit "alloc")then Some b else after_global_alloc key b|_=>after_global_alloc key b end|Dec _ _ _ b|DecCall _ _ _ _ b=>after_global_alloc key b|_=>None end.
Definition YBc:=match after_global_alloc(strlit "bs")(Yi guestFn_state_init)with Some p=>p|_=>panLang.Skip end.
Example block_state_unchanged_by_tables:List.forallb(entry_ok(strlit "bs")YSd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbnK {F}:@YbnH F(strlit "bs")YBc.
Proof.
unfold YBc,after_global_alloc,Yi;cbn[guestFn_state_init body].
repeat first[apply YbnI|apply YbnJ;[reflexivity|vm_compute;reflexivity|exact block_state_unchanged_by_tables|vm_compute;reflexivity|first[apply YbnG;vm_compute;reflexivity|apply YbnF;first[apply YbnD|apply YbnC;first[left;reflexivity|right;reflexivity]]]|]].
Qed.
End QfS.
Module QbQ.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl QY Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh Qsb QfS.
Definition Yz8(_:word 64)(_:N):Prop:=False.
Definition YbnL size stride half:=let cap:=2*half in bool_decide(1<=half/\(cap+1)*32<dimword 64/\table_stride(n2w size)=n2w stride/\
size<=stride/\(cap+1)*stride<dimword 64).
Definition YGU size half:list(exp 64):=[panLang.Const(n2w size);panLang.Const(n2w(2*half))].
Definition YbnM size half:prog 64:=panLang.Call(Some(Some(Local,strlit "t"),None))(strlit "htab_new")(YGU size half).
Definition YxJ {F}(s:state 64 F)tab stop size stride:=Yo s stop/\aligned 3 stop/\ w2n tab+88<=w2n stop<=w2n Yz/\
YzE s stop tab size stride Yz8.
Theorem Y2j {F}(s t:state 64 F)tab size stride half ret:mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->aligned 3 tab ->YbnL size stride half=true ->Ya s(strlit "key_len")(n2w size) ->Ya s(strlit "cap")(n2w(2*half)) ->evaluate(Yi guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\exists stop,YxJ t tab stop size stride.
Proof.
intros M Hp Base Limit Al Ok K C Run;apply bool_decide_spec in Ok as(Min&Fit&Str&W&Size).
destruct(Ybmf s t tab size stride half ret Yz8 M Hp Base Limit Al K C Min Fit Str W Size
ltac:(intros b len X;contradiction)Run)as(Id&stop&Ptr&A&Grow&Empty).
pose proof Empty as(ks&ns&ord&h& ((Floor&NR&_) &_) &_&_&_&_&_&_&End&_).
assert(Credit:YaJ(w2n tab)(globals t)).
{ apply(Y2v s t(Yi guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M);[exists tab;split;[exact Hp|lia]|exact Run|right;exists ret;reflexivity]. }
destruct Credit as(q&P&Low&Fits);rewrite Ptr in P;injection P as<-.
split;[exact Id|exists stop;split;[exact Ptr|split;[exact A|split;[lia|exact Empty]]]].
Qed.
Lemma YbnN {F}(s t:state 64 F)tab size stride half:mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->aligned 3 tab ->YbnL size stride half=true ->evaluate(YbnM size half,s)=(None,t) ->Ya t(strlit "t")tab/\(exists stop,YxJ t tab stop size stride) /\
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M Hp Low Hi Al Ok Run;destruct(Yc5 s t(Some(strlit "t"))_ _ Run)as(p&ls&sh&ret&fin& (vs&A&Lookup&Tick) &E&Frame&Loc).
cbn[YGU extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>set(en:=st)in E end.
destruct(Y2j en fin tab size stride half ret M Hp Low Hi Al Ok eq_refl eq_refl E)as(-> &stop&New).
split;[unfold Ya;rewrite Loc;cbn[YD7];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exists stop;change(YxJ(Yl t)tab stop size stride);rewrite Frame;exact New.
- intros a Fits;change(memory(Yl t)a=memory s a);rewrite Frame;exact(YbjJ en fin tab _ a M Hp Hi Fits E).
Qed.
End QbQ.
Module QaQ.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh Qsb QfS QbQ QY QaH.
Lemma YNJ {F}(s t:state 64 F) (hp stop tab:word 64)size stride owns:YzE s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->Yj t tab off=Yj s tab off) ->YzE t stop tab size stride owns.
Proof.
intros(ks&ns&ord&h&Layout&Head&Empty&Min&Ak&An&Ao&End&Sep)Grows Dom Cell.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Slot:forall off v,off<=80 ->Yan s tab off v ->Yan t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout)as Range;unfold YdI;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold Yd7;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.
Record record_table:= {
record_offset:N;record_key_size:N;record_stride:N;record_half:N
}.
Definition YbnO record row:=panLang.Store(YQQ record(n2w(record_offset row))) (Var Local(strlit "t")).
Definition YAF {F}(s:state 64 F)(record tab endp:word 64)(row:record_table) :=Yan s record(record_offset row)tab/\w2n tab+88<=w2n endp/\
YzE s endp tab(record_key_size row)(record_stride row)Yz8.
Lemma YbnP {F}(s t:state 64 F)record name tab endp width row:FLOOKUP(globals s)name=Some(ValWord record) ->Ya s(strlit "t")tab ->record_offset row+8<=width ->w2n record+width<=w2n tab ->YxJ s tab endp(record_key_size row)(record_stride row) ->evaluate(YbnO name row,s)=(None,t) ->YAF t record tab endp row/\globals t=globals s/\locals t=locals s/\
forall a,a<>(record+n2w(record_offset row))%w ->memory t a=memory s a.
Proof.
intros Rec T Off Base(Hp&Al&Bounds&Layout)Run.
assert(Addr:eval s(YQQ name(n2w(record_offset row)))=Some(ValWord(record+n2w(record_offset row))%w)).
{ unfold YQQ;cbn[eval extra.OPT_MMAP];rewrite Rec;change(Some(ValWord(record+(n2w(record_offset row)+n2w 0))%w)=Some(ValWord(record+n2w(record_offset row))%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Yblq s t _(Var Local(strlit "t"))_(Word tab)Addr T Run)as(D&Cell&Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(UG:locals t=locals s/\globals t=globals s)by(exact(Ybl _ _ _ _ Run)).
split;[split;[split;[rewrite Dom;exact D|exact Cell]|split;[lia|]]|tauto].
apply(YNJ s t endp endp tab _ _ _ Layout ltac:(lia)Dom).
intros k K;unfold Yj;apply Other;intro E;apply(f_equal w2n)in E.
rewrite !Yq in E by(pose proof(w2n_lt endp);lia);lia.
Qed.
End QaQ.
Module Qd4.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh Qsb QfS QbQ QY QaH QaQ.
Fixpoint records_in_order {F}(s:state 64 F)(base lo hi:word 64)(rows:list record_table):Prop:=match rows with|[]=>w2n lo<=w2n hi|r::more=>exists tab stop,w2n lo<=w2n tab/\YAF s base tab stop r/\
w2n stop<=w2n hi/\records_in_order s base stop hi more
end.
Definition YbnQ(base a:word 64)(rows:list record_table):=forall r,List.In r rows ->a<>(base+n2w(record_offset r))%w.
Definition YbnR {F}(s t:state 64 F)(base initial last:word 64)rows:=Yo t last/\aligned 3 last/\w2n initial<=w2n last<=w2n Yz/\
records_in_order t base initial last rows/\
forall a,w2n a+8<=w2n initial ->YbnQ base a rows ->memory t a=memory s a.
Lemma YbnS {F}(s u t:state 64 F)base tab stop last width row rows:
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->w2n base+width<=w2n tab ->YAF u base tab stop row ->memaddrs t=memaddrs u ->
(forall a,w2n a+8<=w2n tab ->a<>(base+n2w(record_offset row))%w ->memory u a=memory s a) ->YbnR u t base stop last rows ->YbnR s t base tab last(row::rows).
Proof.
intros Size Fresh Before(Slot&Range&Layout)Dom Prefix(Hp&Al&End&Built&Frame).
pose proof(Size row(or_introl eq_refl))as Off.
pose proof(w2n_lt tab)as Fit.
assert(Field:memory t(base+n2w(record_offset row))%w=memory u(base+n2w(record_offset row))%w).
{ apply Frame;[rewrite Yq by lia;lia|].
intros r Member E;specialize(Fresh r Member);specialize(Size r(or_intror Member));apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
assert(Head:forall k,k<=80 ->Yj t tab k=Yj u tab k).
{ intros k K;unfold Yj;apply Frame;[rewrite Yq by(pose proof(w2n_lt stop);lia);lia|].
intros r Member E;specialize(Size r(or_intror Member));apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt stop);lia);lia. }
split;[exact Hp|split;[exact Al|split;[lia|split]]].
- exists tab,stop;split;[lia|split;[|split;[lia|exact Built]]].
split;[destruct Slot as(D&C);split;[rewrite Dom;exact D|unfold Yj;rewrite Field;exact C]|split;[exact Range|]].
exact(YNJ u t stop stop tab _ _ _ Layout ltac:(lia)Dom Head).
- intros a Low Apart;rewrite Frame;[apply Prefix;[exact Low|apply(Apart row);now left]|lia|intros r I;apply(Apart r);now right].
Qed.
End Qd4.
Module Quo.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh Qsb QbQ QY QaH QaQ QaB Qak Qd4 Qag QA3 QfS.
Definition YbnT name row tail:prog 64:=Seq(YbnM(record_key_size row)(record_half row))(Seq(YbnO name row)tail).
Definition YbnU {F}(name:varname)width rows(p:prog 64):=forall(s t:state 64 F)(base hp:word 64)ret,mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n base+width<=w2n hp ->w2n hp<=w2n Yz ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists stop,YbnR s t base hp stop rows.
Definition YbnV n:=n=strlit "ts" \/n=strlit "bs".
Lemma YbnW n:YbnV n ->forallb(entry_ok n YSd)(functions guestAst)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Lemma YbnX {F} name width rows(row:record_table)tail:
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
@YbnU F name width rows tail ->forall(s t:state 64 F)base tab hp ret,mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->Ya s(strlit "t")tab ->sourceBase<=w2n tab ->w2n base+width<=w2n tab ->YxJ s tab hp(record_key_size row)(record_stride row) ->evaluate(Seq(YbnO name row)tail,s)=(Some(panSem.Return ret),t) ->exists stop,YbnR s t base tab stop(row::rows).
Proof.
intros Width Dist IH s t base tab hp ret M G T Low Room Created E.
destruct(YcO _ _ _ _ _ _ E)as(u&Write&Tail).
destruct(YbnP s u base name tab hp width row G T(Width row(or_introl eq_refl))Room Created Write)as(Stored&Globals&Loc&Other).
destruct Created as(Ptr&Al&End&_).
destruct(IH u t base hp ret(YQ _ _ _ _ Write M)ltac:(rewrite Globals;exact G)ltac:(unfold Yo in*;rewrite Globals;exact Ptr)Al ltac:(lia)ltac:(lia)ltac:(lia)Tail)as(stop&Post).
exists stop;exact(YbnS s u t base tab hp stop width row rows Width Dist Room Stored(proj1(evaluate_invariants _ _ _ _ Tail)) (fun a _ X=>Other a X)Post).
Qed.
Lemma YbnY {F} name width rows(row:record_table)tail:YbnV name ->YbnL(record_key_size row)(record_stride row)(record_half row)=true ->
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
@YbnU F name width rows tail ->@YbnU F name width(row::rows)(YbnT name row tail).
Proof.
intros Name Ok Width Dist IH s t base hp ret M G Ptr Al Low Room Limit Run.
unfold YbnT in Run.
destruct(YaD(YbnM(record_key_size row)(record_half row))_ _ _ _ eq_refl Run)as(mid&New&Tail).
destruct(YbnN s mid hp _ _ _ M Ptr Low Limit Al Ok New)as(T& (endp&Created) &Old).
assert(Gmid:FLOOKUP(globals mid)name=Some(ValWord base)).
{ rewrite(Yar name YSd(YbnW name Name)
(YbnM(record_key_size row)(record_half row),s)(proj1 M)eq_refl _ _ New);exact G. }
destruct(YbnX name width rows row tail Width Dist IH mid t base hp endp ret(YQ _ _ _ _ New M)Gmid T Low Room Created Tail)as(stop&H&A&E&Tables&Frame).
exists stop;split;[exact H|split;[exact A|split;[exact E|split;[exact Tables|]]]].
intros a B X;rewrite Frame by assumption;exact(Old a B).
Qed.
End Quo.
Module QcK.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh Qsb QbQ QY QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo.
Definition YbnZ name row tail:prog 64:=DecCall(strlit "t")One(strlit "htab_new")(YGU(record_key_size row)(record_half row))(Seq(YbnO name row)tail).
Lemma Ybna {F}(s t:state 64 F)base lo hi rows:Yl s=Yl t ->records_in_order s base lo hi rows ->records_in_order t base lo hi rows.
Proof.
intros Eq;revert lo;induction rows as[|r rs IH];intros lo H;[exact H|].
destruct H as(tab&stop&Begin&Stored&Bound&Tail).
exists tab,stop;split;[exact Begin|split;[|split;[exact Bound|exact(IH stop Tail)]]].
change(YAF(Yl t)base tab stop r);rewrite<-Eq;exact Stored.
Qed.
Lemma Ybnb {F} name width rows(row:record_table)tail:YbnV name ->YbnL(record_key_size row)(record_stride row)(record_half row)=true ->
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
@YbnU F name width rows tail ->@YbnU F name width(row::rows)(YbnZ name row tail).
Proof.
intros Name Ok Width Dist IH s t base hp ret M G Ptr Al Low Room Limit Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&mid&fin&A&L&New&Tail& ->).
cbn[YGU extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Y2j en mid hp _ _ _ value M Ptr Low Limit Al Ok eq_refl eq_refl New)as(-> &endp&Created).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in Tail end.
assert(Binding:FLOOKUP(globals pre)name=Some(ValWord base)).
{ change(FLOOKUP(globals mid)name=Some(ValWord base));rewrite(Yar name YSd(YbnW name Name)(Yi guestFn_htab_new,en)(proj1 M)ltac:(vm_compute;reflexivity)_ _ New);exact G. }
destruct(YbnX name width rows row tail Width Dist IH pre fin base hp endp ret(YQ _ _ _ _ New M)Binding(YaS _ _ _)Low Room Created Tail)as(stop&H&A&E&Tables&Frame).
exists stop;split;[exact H|split;[exact A|split;[exact E|split;[exact(Ybna fin(YcQ s fin(strlit "t"))base hp stop _ eq_refl Tables)|]]]].
intros a B X;change(memory fin a=memory s a);rewrite Frame by assumption;exact(YbjJ en mid hp _ a M Ptr Limit B New).
Qed.
Fixpoint plan_fields_ok width(rows:list record_table):bool:=match rows with|[]=>true|r::rs=>YbnL(record_key_size r)(record_stride r)(record_half r) &&
(record_offset r+8<=?width) &&forallb(fun k=>negb(record_offset k=?record_offset r))rs&&plan_fields_ok width rs end.
Lemma YiG width rows:plan_fields_ok width rows=true ->forall r,List.In r rows ->record_offset r+8<=width.
Proof.
induction rows as[|h tl IH];intros Check r In;[contradiction|];cbn[plan_fields_ok]in Check;repeat rewrite andb_true_iff in Check;destruct Check as(((_&B) &_) &C).
destruct In as[<-|In];[now apply N.leb_le|exact(IH C r In)].
Qed.
Lemma Ybnc width row rows:plan_fields_ok width(row::rows)=true ->YbnL(record_key_size row)(record_stride row)(record_half row)=true/\
(forall r,List.In r(row::rows) ->record_offset r+8<=width) /\
(forall r,List.In r rows ->record_offset r<>record_offset row) /\plan_fields_ok width rows=true.
Proof.
intros C;pose proof(YiG width _ C)as Bound;cbn[plan_fields_ok]in C;repeat rewrite andb_true_iff in C.
destruct C as(((Ok&_) &Different) &Good);split;[exact Ok|split;[exact Bound|split;[|exact Good]]].
rewrite forallb_forall in Different;intros r In;specialize(Different r In);apply negb_true_iff,N.eqb_neq in Different;exact Different.
Qed.
Theorem Ybnd {F} name width rows tail:YbnV name ->plan_fields_ok width rows=true ->@YbnU F name width[]tail ->
@YbnU F name width rows(fold_right(YbnT name)tail rows).
Proof.
intros Name;induction rows as[|r rs IH];intros Check End;[exact End|].
destruct(Ybnc width r rs Check)as(Ok&B&D&More).
apply(YbnY name width rs r _ Name Ok B D);exact(IH More End).
Qed.
End QcK.
Module QDH.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh Qsb QbQ QY QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK.
Theorem Ybne {F} name width rows tail(s t:state 64 F)base hp ret:YbnV name ->plan_fields_ok width rows=true ->mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n base+width<=w2n hp ->w2n hp<=w2n Yz ->evaluate(fold_right(YbnT name)tail rows,s)=(Some(panSem.Return ret),t) ->exists mid stop,YbnR s mid base hp stop rows/\mapped mid/\memaddrs mid=memaddrs s/\
FLOOKUP(globals mid)name=Some(ValWord base) /\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
intros Name;revert s hp;induction rows as[|row rows IH];intros s hp Good M G Ptr Al Low Room Limit Run.
- exists s,hp;split;[split;[exact Ptr|split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]]]|auto].
- destruct(Ybnc _ _ _ Good)as(Ok&Width&Fresh&Checked).
change(evaluate(YbnT name row(fold_right(YbnT name)tail rows),s)=(Some(panSem.Return ret),t))in Run.
unfold YbnT in Run;destruct(YaD(YbnM _ _)_ _ _ _ eq_refl Run)as(after&C&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(u&Write&More).
destruct(YbnN s after hp _ _ _ M Ptr Low Limit Al Ok C)as(T& (hi&Created) &Old).
assert(Ga:FLOOKUP(globals after)name=Some(ValWord base)).
{ rewrite(Yar name YSd(YbnW name Name)
(YbnM(record_key_size row)(record_half row),s)(proj1 M)eq_refl _ _ C);exact G. }
destruct(YbnP after u base name hp hi width row Ga T(Width row(or_introl eq_refl))Room Created Write)as(Stored&Globals&Loc&Other).
destruct Created as(H&Align&Limit2&_).
destruct(IH u hi Checked(YQ _ _ _ _ Write(YQ _ _ _ _ C M))ltac:(rewrite Globals;exact Ga)ltac:(unfold Yo in*;rewrite Globals;exact H)Align ltac:(lia)ltac:(lia)ltac:(lia)More)as(mid&stop&Post&Mm&Dom&Gm&Tail).
exists mid,stop;split.
+apply(YbnS s u mid base hp hi stop width row rows Width Fresh Room Stored Dom);[|exact Post].
intros a B X;rewrite Other by exact X;exact(Old a B).
+split;[exact Mm|split;[rewrite Dom,(proj1(evaluate_invariants _ _ _ _ Write)),(proj1(evaluate_invariants _ _ _ _ C));reflexivity|auto]].
Qed.
End QDH.
Module Qbd.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QvQ Qlh Qsb QbQ QY QaH QaQ QaB Qak Qd4 Qag QA3 QfS QlD Qf4 QcJ Quo QcK QDH Qip QbH.
Definition block_rows:list record_table:=[Build_record_table 8 20 24 128;Build_record_table 16 20 24 128;Build_record_table 24 52 56 128;Build_record_table 32 20 24 32;Build_record_table 40 52 56 32;Build_record_table 48 32 32 32].
Definition YaF:=Build_record_table 72 20 24 128.
Definition Ybnf off:prog 64:=panLang.Store(YQQ(strlit "bs")(n2w off))(panLang.Const(n2w 0)).
Definition Ybng key e:prog 64:=panLang.Call(Some(Some(Global,strlit key),None))(strlit "alloc")[e].
Definition journal_tail:prog 64:=Seq(Ybng "sk_buf" (panLang.Const(n2w 64)))
(Seq(Assign Global(strlit "journal_cap")(panLang.Const(n2w 524288)))
(Seq(Ybng "journal" (Panop Mul[Var Global(strlit "journal_cap");panLang.Const(n2w 32)]))
(Seq(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))
(Seq(Assign Global(strlit "ts")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0))))))).
Definition Ybnh:=Seq(Ybnf 56)(Seq(Ybnf 64)(YbnT(strlit "bs")YaF journal_tail)).
Example block_initializer_shape:YBc=Seq(panLang.Store(YQQ(strlit "bs")(n2w 0))(Var Global(strlit "ws")))
(fold_right(YbnT(strlit "bs"))Ybnh block_rows).
Proof. reflexivity. Qed.
Example block_rows_checked:plan_fields_ok 80 block_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybni {F} p q:falls_through p=true ->arena_check YMp p=true ->arena_check Ybcc p=true ->keeps_key(strlit "bs")YSd p=true ->@YbnB F p ->
@YbnU F(strlit "bs")80[]q ->@YbnU F(strlit "bs")80[](Seq p q).
Proof.
intros Fall Align Floor Stable Keep IH s t base hp ret M G Ptr Al Low Room Limit Run.
destruct(YaD p q s t ret Fall Run)as(mid&Head&Tail).
destruct(Y2v s mid p None(w2n hp)Floor M ltac:(exists hp;split;[exact Ptr|lia])Head(or_introl eq_refl))as(h&H&B&End).
destruct(YpQ _ Y82 _ YbkA p Align s mid None M(ex_intro _ hp(conj Ptr Al))Head Logic.I)as(h2&P&Ah).
rewrite H in P;injection P as<-.
destruct(IH mid t base h ret(YQ _ _ _ _ Head M)ltac:(rewrite(Yar _ _ block_state_unchanged_by_tables(p,s)(proj1 M)Stable _ _ Head);exact G)H Ah ltac:(lia)ltac:(lia)End Tail)as(stop&P&A&E&_&Frame).
exists stop;split;[exact P|split;[exact A|split;[lia|split;[change(w2n hp<=w2n stop);lia|]]]].
intros a Bound X;rewrite Frame by(first[lia|exact X]);apply(Keep s mid a M);[exists hp;split;[exact Ptr|lia]|exact Head].
Qed.
Theorem Ybnj {F}:@YbnU F(strlit "bs")80[]journal_tail.
Proof.
unfold journal_tail,Ybng;repeat first[apply Ybni;[reflexivity|reflexivity|reflexivity|reflexivity|first[apply YbnD|apply YbnC;now right]|]].
intros s t base hp ret M G Ptr Al Low Room Limit Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;injection Run as _<-.
exists hp;split;[exact Ptr|split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]]].
Qed.
End Qbd.
Module QaEp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import QjC QaCw Qsc Qbd QgP QbB.
Section FixedBuffer.
Variable key:mlstring.
Variable bytes:N.
Hypothesis sized:bytes<=scratchStart.
Definition Ybnk:prog 64:=Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w bytes)].
Definition Ybnl(p:prog 64):=match p with|Call(Some(Some(Global,k),None))f[Const n]=>bool_decide(k=key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w bytes)
|_=>false end.
Lemma Ybnm:Ybnl Ybnk=true.
Proof. unfold Ybnl,Ybnk;repeat rewrite Bool.andb_true_iff;repeat split;apply bool_decide_spec;reflexivity. Qed.
Definition Ybnn(p:prog 64):=negb(Ybeg p)&&negb(keeps_key key(fun _=>true)p)&&negb(Ybnl p).
Hypothesis buffer_only_update:forallb(YaG Ybnn(fun _=>true))(functions guestAst)=true.
Hypothesis buffer_alloc_heap_observer:forallb(YaG Ybnl writer_family)(functions guestAst)=true/\
forallb(YaG Ybnl Yjn)(functions guestAst)=true.
Hypothesis buffer_alloc_callees:forallb(entry_ok key writer_family)(functions guestAst)=true.
Lemma Ybno p:Ybnl p=true ->p=Ybnk.
Proof.
intro Q;unfold Ybnl in Q;solve_mark_match Q;repeat rewrite Bool.andb_true_iff in Q;destruct Q as((K&Fn) &N);apply bool_decide_spec in K,Fn,N;subst;reflexivity.
Qed.
Definition Ybnp(gs:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP gs key=Some(ValWord w) /\w2n w+bytes<=scratchStart.
Lemma Ybnq {F}(s:state 64 F):code s=Yh ->Ygg s ->YXT Ybnp 0 Ybnk s.
Proof.
intros C(hp&Hp&Lo&Fit&Align)r t Run Ok Low(old&Old&OldRange).
unfold Ybnk in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in Run.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)])as[[p[ls rt]]|]eqn:L;[|injection Run as<- <-;contradiction].
destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res fin]eqn:Body.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(G:FLOOKUP(globals fin)key=Some(ValWord old)).
{ lazymatch type of Body with evaluate(?body,?entry)=_=>rewrite(Yar _ _ buffer_alloc_callees(body,entry)C ltac:(apply(Yaz1 _ _ _ _ _ _ buffer_alloc_callees Yew);reflexivity)_ _ Body);exact Old end. }
destruct res as[[| | | |v|tag ex|event]|];try solve[injection Run as<- <-;contradiction|| (exists old;split;assumption)].
destruct(negb _)in Run;[injection Run as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<- <-|injection Run as<- <-;contradiction].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(YdU entry fin(n2w bytes)v C eq_refl Body)as(ptr&Start&Space&End& -> &_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Start;rewrite Hp in Start;injection Start as<-.
exists hp;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence|].
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(unfold scratchStart in sized;change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in End;lia.
Qed.
Theorem Ybnr {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Ybnp(globals start) ->forall p s,reached QG.entry_call start p s ->Ybnp(globals s).
Proof.
intros M Base Initial;apply(Ybei[key]Ybnp).
- intros g h Same(w&W&Bound);exists w;rewrite(Same _(or_introl eq_refl));auto.
- exact(proj1 M).
- intros p s At Simple;pose proof(YaU Ybnn(fun _=>true)buffer_only_update QG.entry_call start p s(proj1 M)eq_refl At)as Good.
unfold Ybnn in Good;rewrite Simple in Good;cbn[negb andb]in Good.
destruct(keeps_key key(fun _=>true)p)eqn:Safe;[left;intros k[<-|[]];exact Safe|right].
assert(Mark:Ybnl p=true)by(destruct(Ybnl p);[reflexivity|discriminate Good]).
apply Ybno in Mark;subst p;apply Ybnq;[exact(YP _ _(proj1 M)_ _ At)|].
exact(YB1 Ybnl(proj1 buffer_alloc_heap_observer)(proj2 buffer_alloc_heap_observer)eq_refl eq_refl eq_refl start s Ybnk M Base Ybnm At).
- exact Initial.
Qed.
Hypothesis starts_zero:declared_literal key(n2w 0)false guestAst=true.
Lemma Ybns {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->Ybnp(globals t).
Proof. intro D;exists(n2w 0);split;[apply(Ybed key _ guestAst s t false);[discriminate|exact D|exact starts_zero]|change(0+bytes<=scratchStart);exact sized]. Qed.
End FixedBuffer.
End QaEp.
Module Qbv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import QjC QaCw Qsc Qbd QgP QbB QaEp.
Definition sk_key:=strlit "sk_buf".
Definition Ybnt:=Ybnk sk_key 64.
Definition Ybnu:=Ybnl sk_key 64.
Definition Ybnv:=Ybnn sk_key 64.
Example sk_only_update:forallb(YaG Ybnv(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sk_alloc_heap_observer:forallb(YaG Ybnu writer_family)(functions guestAst)=true/\
forallb(YaG Ybnu Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example sk_alloc_callees:forallb(entry_ok sk_key writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ybnw:=Ybnp sk_key 64.
Theorem Ybnx {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Ybnw(globals start) ->forall p s,reached QG.entry_call start p s ->Ybnw(globals s).
Proof. apply(Ybnr sk_key 64 ltac:(change(64<=2952790016);lia)sk_only_update sk_alloc_heap_observer sk_alloc_callees). Qed.
Lemma Ybny {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->Ybnw(globals t).
Proof. apply(Ybns sk_key 64 ltac:(change(64<=2952790016);lia)eq_refl). Qed.
End Qbv.
Module QwY.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Import QbX Qbt Qpm QJ Qbj QaCv QwQ QdI Qak QgA Qi6.
Import extra.
Lemma Ybnz {F}(s:state 64 F)de se le dst size addr:code s=Yh ->eval s de=Some(ValWord dst) ->eval s le=Some(ValWord(n2w size)) ->size+32<dimword 64 ->w2n dst+size<=w2n addr ->YLD addr(copy_call de se le)s.
Proof.
intros C D Len Fit Cap q t R;destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(b&u&Edge&Inside)];[exact Logic.I|].
unfold copy_call in Edge;inversion Edge;subst.
match goal with E:entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&Tick)end.
cbn[OPT_MMAP]in Args;rewrite D,Len in Args;destruct(eval s se)as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inside with reached _ ?en _ _=>pose proof(YbeM en dst size addr eq_refl eq_refl Fit Cap)as(Word&Byte)end.
destruct q;cbn[YbeD];try exact Logic.I;[intros dst0 v0;apply(Word _ _ _ dst0 v0 Inside)|intros dst0;apply(Byte _ _ _ dst0 Inside)].
Qed.
Theorem Ybo0 {F}(s:state 64 F)buf addr:code s=Yh ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n addr ->Ye0(Yi guestFn_sk_make)s addr.
Proof.
intros C Buf Cap;assert(Fit:w2n buf+20<dimword 64)by(pose proof(w2n_lt addr);lia).
apply YbeE;change(YLD addr(Seq Yabf(Seq Yabg Yabh))s).
apply Y6p;[exact(Ybnz s(Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20))buf 20 addr C Buf eq_refl ltac:(vm_compute;reflexivity)ltac:(lia))|].
intros u One;pose proof(Qi6.globals_check_sound _ YAP Yabf eq_refl _ _ _ C One)as G.
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ One)C).
apply Y6p;[|intros v Two;apply Y0s;[exact Logic.I|intros q t Bad;inversion Bad]].
apply(Ybnz u _ _ _(buf+n2w 20)%w 32 addr Cu);[apply YdC;rewrite G;exact Buf|reflexivity|vm_compute;reflexivity|rewrite Yq by lia;lia].
Qed.
End QwY.
Module QaEq.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Import QbX Qbt Qpm QJ Qbj QaCv QaO.
Import list.
Definition field_source {F}(s:state 64 F)src key:=eval s(Var src key).
Definition Ybo1 {F} (width:varkind->varname->option N)(s:state 64 F):=forall src key count v,width src key=Some count ->field_source s src key=Some v ->list.LENGTH(flatten v)=count.
Lemma Ybo2(words:list(word_lab 64))dst addr:w2n dst+8*list.LENGTH words<=w2n addr ->misses_words addr dst words.
Proof.
revert dst;induction words as[|w tail IH];intros dst Bound;[exact Logic.I|].
cbn[list.LENGTH]in Bound;split;[intro Eq;subst;lia|].
apply IH;change byte.bytes_in_word with(n2w 8:word 64).
rewrite Yq by(pose proof(w2n_lt addr);lia);lia.
Qed.
Fixpoint packed_fields(base:varname) (size:N) (width:varkind->varname->option N)(p:prog 64):bool:=match p with|Seq(Store(Op Add[Var Local k;Const off])(Var src key))tail=>bool_decide(k=base) &&(match width src key with Some count=>w2n off+8*count<=?size|None=>false end)&&packed_fields base size width tail|panLang.Return _=>true|_=>false end.
Lemma Ybo3 {F} base size width p:packed_fields base size width p=true ->forall(s:state 64 F)ptr addr,Ya s base ptr ->Ybo1 width s ->w2n ptr+size<=w2n addr ->YLD addr p s.
Proof.
induction p;intro Check;try discriminate Check;intros s ptr addr Ptr Fields Bound.
2:{ apply Y0s;[exact Logic.I|intros q t Bad;inversion Bad]. }
cbn[packed_fields]in Check;repeat match type of Check with context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Check|fail 1]end.
repeat rewrite Bool.andb_true_iff in Check;destruct Check as((Eq&Fit) &Tail);apply bool_decide_spec in Eq;subst.
lazymatch type of Fit with context[match ?lookup with _=>_ end]=>destruct lookup as[count|]eqn:Width in Fit;[|discriminate Fit]end.
apply N.leb_le in Fit;apply Y6p.
- apply Y0s;[|intros q t Bad;inversion Bad].
intros dst val D V;match type of D with eval _(Op Add[_;Const ?i])=_=>change(eval s(increment base i)=Some(ValWord dst))in D;rewrite(Ybe _ _ _ _ Ptr)in D;injection D as<-;rewrite<-(n2w_w2n i)end.
apply Ybo2;rewrite Yq by(pose proof(w2n_lt addr);lia);rewrite(Fields _ _ _ val Width V);lia.
- intros u E;destruct(Ybl _ _ _ _ E)as(L&G).
apply(IHp2 Tail u ptr addr);[unfold Ya;rewrite L;exact Ptr| |exact Bound].
intros source name count' value W;unfold field_source;destruct source;cbn[eval];rewrite L||rewrite G;exact(Fields _ _ _ value W).
Qed.
End QaEq.
Module Qzv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import QjC QaCw Qsc Qbd QgP QbB QaEq QaCv QbG Qam QbY Qaa QBc.
Import list.
Import extra.
Definition Ybo4:=(match Yi guestFn_acct_new with DecCall _ _ _ _ b=>b|_=>Skip end).
Definition Ybo5(src:varkind)(key:varname):option N:=match src with|Local=>if decide(key=strlit "balance")then Some 4 else if bool_decide(key=strlit "nonce")||bool_decide(key=strlit "code_hash")then Some 1 else None|Global=>if decide(key=strlit "empty_trie_root")then Some 1 else None end.
Example account_fields_fit:packed_fields(strlit "a")56 Ybo5 Ybo4=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ybo6(p:prog 64):=match p with DecCall k One f[Const n]_=>bool_decide(k=strlit "a")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 56)|_=>false end.
Example account_alloc_writers:forallb(YaG Ybo6 writer_family)(functions guestAst)=true/\forallb(YaG Ybo6 Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ybo7:=[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "code_hash",One)].
Example account_declaration:FLOOKUP Yh(strlit "acct_new")=Some(Ybo7,(Yi guestFn_acct_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ybo8 {F}(s:state 64 F)args ls rt p:code s=Yh ->lookup_code(code s)(strlit "acct_new")args=Some(p,(ls,rt)) ->exists(nonce balance hash:panSem.v 64),FLOOKUP ls(strlit "nonce")=Some nonce/\FLOOKUP ls(strlit "balance")=Some balance/\FLOOKUP ls(strlit "code_hash")=Some hash/\
shape_of nonce=One/\shape_of balance=Comb[One;One;One;One] /\shape_of hash=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,account_declaration in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
cbv[Ybo7]in Shapes;repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
do 3 eexists;repeat split;reflexivity||symmetry;assumption.
Qed.
Local Opaque Ybo4 Yi Yh evaluate.
Theorem Ybo9 {F}(start s:state 64 F)site args p ls rt addr:mapped start ->base_addr start=n2w sourceBase ->YhR start(strlit "empty_trie_root") ->reached QG.entry_call start site s ->YN site(strlit "acct_new")args ->QJ.entry_call s(strlit "acct_new")args p ls rt ->scratchStart<=w2n addr ->Ye0 p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Trie At Here Enter Floor;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&A&L&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ C account_declaration L)as ->.
destruct(Ybo8 _ _ _ _ _ C L)as(nonce&balance&hash&N&B&H&Sn&Sb&Sh).
set(en:=set_locals ls(dec_clock s));assert(Site:reached QG.entry_call start(Yi guestFn_acct_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(YB1 Ybo6(proj1 account_alloc_writers)(proj2 account_alloc_writers)eq_refl eq_refl eq_refl start en(Yi guestFn_acct_new)M Base eq_refl Site)as(hp&Hp&Lo&Hi&Align).
pose proof(YqU _ _ _ _ _ Site Trie)as TE.
apply YbeE;intros q t Path.
assert(Form:Yi guestFn_acct_new=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]Ybo4)by reflexivity.
rewrite Form in Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(b&u&Edge&More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(av&AA&LL&_);injection AA as<- end.
all:unfold lookup_code in LL;rewrite C in LL||change(code en)with(code s)in LL;try rewrite C in LL;rewrite Yew in LL;destruct(_&&_)%bool in LL;[injection LL as<- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(YaU Y0W YbRK dispatch_readers_closed(Yi guestFn_alloc)st q t C ltac:(vm_compute;reflexivity)More)as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
-
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(YdU st z(n2w 56)v C eq_refl E)as(ptr&Old&Room&End&Ret&_)end.
subst val.
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return _),?z) |- _=>pose proof(Ytt _ st _ _(strlit "empty_trie_root")TE E)as(zero&Z)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Hi);change(w2n(n2w 56:word 64))with 56 in Room;change(w2n Yz)with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>eapply(Ybo3 _ _ _ _ account_fields_fit st hp addr)end;[reflexivity| |lia|exact More].
intros src key count val Width Read;unfold Ybo5 in Width;unfold field_source in Read.
destruct src.
+cbn[eval set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(key=strlit "balance"))as[->|Diff].
*injection Width as<-;change(FLOOKUP ls(strlit "balance")=Some val)in Read;rewrite B in Read;injection Read as<-.
rewrite length_flatten_eq_size_of_shape,Sb;[reflexivity|rewrite Sb;reflexivity].
*destruct(_||_)%bool eqn:Name in Width;[injection Width as<-|discriminate Width].
apply Bool.orb_true_iff in Name as[K|K];apply bool_decide_spec in K;subst key;
[change(FLOOKUP ls(strlit "nonce")=Some val)in Read;rewrite N in Read;injection Read as<-;destruct(Yfh _ Sn)as(w& ->)
|change(FLOOKUP ls(strlit "code_hash")=Some val)in Read;rewrite H in Read;injection Read as<-;destruct(Yfh _ Sh)as(w& ->)];reflexivity.
+destruct(decide(key=strlit "empty_trie_root"))as[->|Diff];[injection Width as<-|discriminate Width].
cbn[eval set_var set_locals globals]in Read;rewrite Z in Read;injection Read as<-;reflexivity.
Qed.
End Qzv.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Definition account_remaining f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_set";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Lemma YboA f:account_writer f=true ->f=strlit "acct_new" \/f=strlit "sk_make" \/account_remaining f=true.
Proof.
unfold account_writer;rewrite existsb_exists;intros(g&In&Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto;right;right;reflexivity.
Qed.
End QaEr.
Module QWH.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 QjY QaBC QaBD Qbc QaO QaBE Qac QaBA QaBF.
Import byte alignment.
Import QaBG Qbb.
Lemma YboB {F} (s t:state 64 F)dst rhs a w:eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->evaluate(StoreByte dst rhs,s)=(None,t) ->Yhv t a=Some(w2w w) /\forall other,other<>a ->Yhv t other=Yhv s other.
Proof.
intros D V Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite D,V in Run.
cbn[ValWord]in Run;unfold mem_store_byte in Run;destruct(memory s(byte_align a))as[old]eqn:Old.
destruct(classical_dec(pred_set.IN(byte_align a)(memaddrs s)))as[Dom|];[|discriminate Run].
injection Run as<-;unfold Yhv,mem_load_byte;cbn[memory set_memory be memaddrs];split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[|Bad];[|contradiction];destruct(classical_dec _)as[|Bad];[rewrite get_byte_set_byte by(change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Same|];[|reflexivity];rewrite<-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply YbYH;congruence]]|reflexivity].
Qed.
Definition YboC {F} (s:state 64 F)(addr:word64):=exists w,Yhv s addr=Some w/\w2n w<16.
Lemma YboD {F} (s t:state 64 F)dst rhs a w:eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n w<16 ->evaluate(StoreByte dst rhs,s)=(None,t) ->YboC t a/\forall b,b<>a ->YboC s b ->YboC t b.
Proof.
intros D V Size W;destruct(YboB s t dst rhs a w D V W)as(Here&Keep);split.
- exists(w2w w);split;[exact Here|unfold w2w;rewrite w2n_n2w,N.mod_small;[exact Size|change(w2n w<256);lia]].
- intros b Diff(u&B&Small);exists u;rewrite Keep by exact Diff;auto.
Qed.
Lemma YboE {F} (s:state 64 F)addr:YboC s addr ->exists i,i<16/\eval s(LoadByte(panLang.Const addr))=Some(ValWord(n2w i)).
Proof.
intros(w&Read&Small);exists(w2n w);split;[exact Small|cbn[eval ValWord];fold(Yhv s addr);rewrite Read;reflexivity].
Qed.
End QWH.
Module QaEs.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 QjY QaBC QaBD Qbc QaO QaBE Qac QaBA QaBF.
Import byte alignment.
Import wordLang.
Import QWH Qbb.
Definition YboF hi(w:word 64):=if hi:bool then wordLang.word_sh ast.Lsr w 4 else wordLang.word_op asm.And[w;n2w 15].
Definition YboG hi i:=match YboF hi(n2w(N.of_nat i))with Some w=>w2n w<?16|None=>false end.
Example nibble_values_checked:forallb(YboG true)(List.seq 0 256) &&forallb(YboG false)(List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YboH hi w:w2n w<256 ->exists n,YboF hi w=Some n/\w2n n<16.
Proof.
intro Small;destruct(proj1(andb_true_iff _ _)nibble_values_checked)as[H L].
assert(Table:forallb(YboG hi)(List.seq 0 256)=true)by(destruct hi;assumption).
rewrite forallb_forall in Table;specialize(Table(N.to_nat(w2n w))ltac:(apply in_seq;lia)).
unfold YboG in Table;rewrite N2Nat.id,n2w_w2n in Table;destruct(YboF hi w)as[v|];[exists v;split;[reflexivity|apply N.ltb_lt,Table]|discriminate].
Qed.
Definition YboI hi k:panLang.exp 64:=if hi:bool then panLang.Shift ast.Lsr(panLang.Var Local k)(panLang.Const(n2w 4))else panLang.Op asm.And[panLang.Var Local k;panLang.Const(n2w 15)].
Lemma YboJ {F} (s:state 64 F)k w hi:Ya s k w ->w2n w<256 ->exists n,eval s(YboI hi k)=Some(ValWord n) /\w2n n<16.
Proof.
intros K Small;destruct(YboH hi w Small)as(n&Calc&B);exists n;split;[|exact B].
destruct hi;cbn[YboI eval extra.OPT_MMAP];rewrite K;
[change(option_map ValWord(YboF true w)=Some(ValWord n))|change(option_map ValWord(YboF false w)=Some(ValWord n))];rewrite Calc;reflexivity.
Qed.
Lemma YboK {F} (s:state 64 F)e v:eval s(panLang.LoadByte e)=Some v ->exists w,v=ValWord w/\w2n w<256.
Proof.
cbn[eval];destruct(eval s e)as[[[a]| | ]|];try discriminate;lazymatch goal with|-context[match ?opt with Some _=>_|None=>_ end]=>destruct opt as[b|]end;try discriminate.
intros[= <-];exists(w2w b);split;[reflexivity|unfold w2w;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt b)as Bound;change(w2n b<256)in Bound;[exact Bound|change(w2n b<18446744073709551616);lia]].
Qed.
End QaEs.
Module QzY.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 QjY QaBC QaBD Qbc QaO QaBE Qac QaBA QaBF.
Import byte alignment.
Import QbJ Qy2 QaEs QWH Qbb QdS QZ Qa0.
Definition YyS {F} (s:state 64 F)dst count:=forall j,j<count ->YboC s(dst+n2w j)%w.
Lemma YboL {F} (s t:state 64 F)dst j a rhs w:YyS s dst j ->j<dimword 64 ->eval s a=Some(ValWord(dst+n2w j)%w) ->eval s rhs=Some(ValWord w) ->w2n w<16 ->evaluate(StoreByte a rhs,s)=(None,t) ->YyS t dst(j+1).
Proof.
intros Old Room A V B W;destruct(YboD s t a rhs _ w A V B W)as(New&Keep).
intros i I;destruct(N.eq_dec i j)as[->|Diff];[exact New|apply Keep].
- intro E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by lia;lia.
- apply Old;lia.
Qed.
Inductive nibble_pairs d:N->prog 64->Prop:=
|pairs_end:nibble_pairs d(2*d)(Assign Local(strlit "i")(increment(strlit "i")(n2w d)))
|pairs_next off key src p:key<>strlit "out" ->key<>strlit "i" ->off+2<=2*d ->nibble_pairs d(off+2)p ->nibble_pairs d off(Dec key One(LoadByte src)(Seq(StoreByte(YaGI off)(YboI true key))
(Seq(StoreByte(YaGI(off+1))(YboI false key))p))).
Lemma YboM:nibble_pairs 4 0 YaGA/\nibble_pairs 1 0 YaGK.
Proof. split;repeat first[apply pairs_end|eapply pairs_next;[discriminate|discriminate|lia|]]. Qed.
Lemma YboN {F} d off p:nibble_pairs d off p ->forall(s t:state 64 F)dst x,Ya s(strlit "out")dst ->Ya s(strlit "i")(n2w x) ->2*(x+d)<=dimword 64 ->YyS s dst(2*x+off) ->evaluate(p,s)=(None,t) ->YyS t dst(2*(x+d)).
Proof.
induction 1 as[|off key src p Dk Ik Limit Pair IH];intros s t dst x D X Room Prefix Run.
- destruct(YcY _ _ _ _ Run)as(w&_& ->);replace(2*(x+d))with(2*x+2*d)by lia;exact Prefix.
- destruct(YdV _ _ _ _ _ _ Run)as(v&z&Read&Steps& ->).
destruct(YboK s src v Read)as(w& -> &Small).
set(entry:=set_var key(ValWord w)s)in Steps.
assert(Keys:Ya entry key w/\Ya entry(strlit "out")dst/\Ya entry(strlit "i")(n2w x)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K&O&I);destruct(Ya3 _ _ _ _ Steps)as(u&A&Tail).
destruct(Ya3 _ _ _ _ Tail)as(y&B&End).
destruct(YboJ entry key w true K Small)as(hi&Hi&HSmall).
pose proof(YboL entry u dst(2*x+off)_ _ hi Prefix ltac:(lia) (YaGJ entry dst x off O I)Hi HSmall A)as P1.
pose proof(Yb91 _ _ _ _ A)as L1;pose proof(Yb91 _ _ _ _ B)as L2.
assert(Keys:Ya u key w/\Ya u(strlit "out")dst/\Ya u(strlit "i")(n2w x))by(unfold Ya;rewrite L1;auto).
destruct Keys as(Ku&Ou&Iu);destruct(YboJ u key w false Ku Small)as(lo&Lo&LSmall).
replace(2*x+off+1)with(2*x+(off+1))in P1 by lia.
pose proof(YboL u y dst(2*x+(off+1))_ _ lo P1 ltac:(lia) (YaGJ u dst x(off+1)Ou Iu)Lo LSmall B)as P2.
replace(2*x+(off+1)+1)with(2*x+(off+2))in P2 by lia.
apply(IH y z dst x);[unfold Ya;rewrite L2;exact Ou|unfold Ya;rewrite L2;exact Iu|exact Room|exact P2|exact End].
Qed.
End QzY.
Module QaEt.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Import QbX Qbt Qpm QJ Qbj QaCv QLJ Qy2 QdP Qbb QzY.
Lemma YboO {F} d p:nibble_chunk d p ->forall(s:state 64 F)dst x size addr,Ya s(strlit "out")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->YLD addr p s.
Proof.
induction 1;intros s dst x size addr D X Fit Room Beyond.
- apply Y0s;[exact Logic.I|intros q t Bad;inversion Bad].
- intros q t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(b&u&Step&More)];[exact Logic.I|].
inversion Step;subst;lazymatch type of More with reached _ ?st _ _=>eapply(IHnibble_chunk st dst x size addr)end;try eassumption;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- pose proof(YaGJ s dst x k D X)as A.
assert(B:w2n dst<=w2n(dst+n2w(2*x+k))%w<w2n dst+2*size)by(rewrite Yq by lia;lia).
apply Y6p.
+apply Y0s;[|intros q t Bad;inversion Bad].
intros v V;rewrite A in V;injection V as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(2*x+k))%w/8*8)in Eq;lia.
+intros t Put;pose proof(proj1(YEV _ _ _ _ _ _ _ A B Put))as L.
apply(IHnibble_chunk t dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.
Lemma YboP {F} dst size addr full d p:nibble_chunk d p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->forall x(s:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->Ya s(strlit "out")dst ->YLD addr(While(chunk_guard(strlit "i")(strlit "n")d full)p)s.
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond x;remember(size-x)as rem;revert x Heqrem.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x ->s Bound Cur D q t At.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
pose proof(YY9 s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as<-;contradiction]. }
inversion Edge;subst.
- eapply(YboO d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue|- _=>assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Y01 p Ordinary(dec_clock s)_ _ B)as Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I&Narg).
pose proof(YhO _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;rewrite word_add_n2w in NI.
pose proof(YhO _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(YhO _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.
Theorem YboQ {F}(s:state 64 F)dst n addr:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=w2n addr ->Ye0(Yi guestFn_key_to_nibbles)s addr.
Proof.
intros D Nw Fits Beyond;pose proof(w2n_lt addr)as Max;apply YbeE;intros q t At.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Step&More)];[exact Logic.I|].
inversion Step;subst;match goal with H:eval s(Const _)=Some _|- _=>injection H as<- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(DS:Ya en(strlit "out")dst)by(unfold Ya,en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor en(strlit "i")(strlit "n")0(w2n n))by(unfold cursor,Ya,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
eapply Y6p;[| |exact More].
- exact(YboP dst(w2n n)addr true 4 YaGA(proj1 YaGL)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits ltac:(lia)Beyond 0 en ltac:(lia)Cur DS).
- intros mid Wide;destruct(YaGN true 4 YaGA(w2n n)dst(proj1 YaGL)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits ltac:(lia)0 en mid ltac:(lia)Cur DS Wide)as(x&Bound&C&DM&_).
apply Y6p.
+apply(YboP dst(w2n n)addr false 1 YaGK(proj2 YaGL)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(auto)ltac:(lia)ltac:(lia)Beyond x mid Bound C DM).
+intros z End;apply Y0s;[exact Logic.I|intros cmd u Bad;inversion Bad].
Qed.
End QaEt.
Module Quf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import QjC QaCw Qsc Qbd QgP QbB QaEp QaEt QBc.
Import SourceSemantics.
Definition YOW:=strlit "mpt_nib_scratch".
Example nibble_global_sources:forallb(YaG(Ybnn YOW 64)(fun _=>true))(functions guestAst)=true/\
(forallb(YaG(Ybnl YOW 64)writer_family)(functions guestAst)=true/\
forallb(YaG(Ybnl YOW 64)Yjn)(functions guestAst)=true) /\
forallb(entry_ok YOW writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YboR:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global YOW].
Definition YboS(p:prog 64):=match p with Call _ f args|DecCall _ _ f args _=>bool_decide(f=strlit "key_to_nibbles") &&negb(match args with[Var Local key;Const n;Var Global buf]=>bool_decide(key=strlit "key_hash32") &&bool_decide(n=n2w 32)&&bool_decide(buf=YOW)|_=>false end)|_=>false end.
Example dispatch_key_arguments:forallb(YaG YboS Yob)(functions guestAst)=true/\
excludes_site YboS Yob YaI=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YboT {F}(en s:state 64 F)p args:code en=Yh ->reached YaI en p s ->YN p(strlit "key_to_nibbles")args ->args=YboR.
Proof.
intros C At Here;pose proof(YaU YboS Yob(proj1 dispatch_key_arguments)_ _ _ _ C(proj2 dispatch_key_arguments)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YboS]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YOW)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qaj.
Local Opaque guestAst.
Theorem YboU input ctxt s0 k en site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaI en ->reached YaI en site s ->YN site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here(vs&A&L&Tick)Floor.
assert(M:mapped start).
{ split.
- change(code s0=Yh);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(YR guestAst _ s0 D). }
destruct nibble_global_sources as(Only&Observe&Callees);pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YboT en s site args(YP _ _(proj1 M)_ _ Root)At Here)as ->.
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Ybns YOW 64 Small eq_refl _ _ D)as Init.
destruct(Ybnr YOW 64 Small Only Observe Callees start M(Yae _ _ _ D)Init site s All)as(buf&Buf&End).
cbn[YboR extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ All),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YboQ _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End Quf.
Module Q9h.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab Qmy QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw.
Definition Y5Z f:=YbQl f&&negb(bool_decide(f=strlit "depth0_prepare")).
Example nested_reservoir_exclusion:forallb(YaG YbQa Y5Z)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YboV:=match YaY with Seq _(Dec _ _ _ b)=>b|_=>Skip end.
Definition YboW:=Dec(strlit "msg")One(Ygp 112)YboV.
Example depth_message_origin:YaY=Seq Skip YboW.
Proof. reflexivity. Qed.
Example reservoir_message_scope:scoped_slot(strlit "msg")YbQa Y5Z YboV=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YboV.
Lemma YboX {F}(en s:state 64 F)ev msg:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->reached YaY en YbQY s ->Ya s(strlit "msg")msg.
Proof.
intros C E D Cell At;rewrite depth_message_origin in At.
destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(a&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(other&mid&Edge' &_)];[discriminate Bad|inversion Edge'].
- match goal with R:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(b&v&Step&Tail)];[discriminate Bad|].
unfold YboW in Step;inversion Step;subst.
pose proof(YeI en ev 112 msg E D Cell)as Read.
match goal with R:eval en _=Some _|- _=>rewrite Read in R;injection R as<- end.
unfold Ya;rewrite(YbQh(strlit "msg")YbQa Y5Z nested_reservoir_exclusion
YboV reservoir_message_scope(set_var(strlit "msg")(ValWord msg)en)s YbQY C Tail eq_refl).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YboY {F}(en:state 64 F)ev rec msg:mapped en ->YpN en ev rec ->YdT ev ->Yj en ev 112=panSem.Word msg ->
(rec+n2w 16)%w<>(msg+n2w 48)%w ->YbQd en ev rec.
Proof.
intros M Root(_&Cells)V Away s local At _ L.
assert(D:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply Cells;try lia;reflexivity).
pose proof(YboX en s ev msg(proj1 M)(proj1 Root)D V At)as Local.
unfold Ya in L,Local;rewrite Local in L;injection L as<-;exact Away.
Qed.
End Q9h.
Module QKd.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Q9h Qax.
Definition YboZ(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "prepare_dispatch")|_=>false end.
Example inside_depth_excludes_dispatch:forallb(YaG YboZ Y5Z)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Paths.
Context {F:Type}(en:state 64 F)(addr:word 64).
Definition Yboa p:=forall s t,reached YaY en p s ->evaluate(p,s)=(None,t) ->memory t addr=memory s addr.
Fixpoint Ybob(p:prog 64):Prop:=if excludes_site YboZ Y5Z p then True else match p with|Dec _ _ _ b=>Ybob b|Seq a b=>Ybob a/\Ybob b/\
(excludes_site YboZ Y5Z b=false ->Yboa a)
|Call(Some(None,None))f _=>Y5Z f=true|_=>False end.
Local Opaque Yh evaluate.
Lemma Yboc p:Ybob p ->forall s site t,code s=Yh ->reached YaY en p s ->reached p s site t ->YboZ site=true ->memory t addr=memory s addr.
Proof.
induction p;intros Check st site fin C At R Mark;cbn[Ybob]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];try contradiction;destruct(Ya2 _ _ _ _ R)as[(_& ->)|(x&u&E&Tail)];try reflexivity;pose proof(Yfi _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L&Right&Fr);inversion E;subst.
+eapply IHp1;eassumption.
+rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with|- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(YaU _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check)as Off end.
pose proof(YaU _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Definition depth_authorizations:=match YaY with Seq _(Dec _ _ _(Dec _ _ _(Seq a _)))=>a|_=>Skip end.
Lemma skip_prefix:Yboa Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as<-;reflexivity. Qed.
Lemma Ybod:Yboa depth_authorizations ->Ybob YaY.
Proof.
intro Auth;change(True/\ (True/\ (True/\ ((Y5Z(strlit "prepare_dispatch")=true) /\ True/\ (true=false ->Yboa(Call(Some(None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->Yboa Skip)) /\ (false=false ->Yboa depth_authorizations)) /\ (false=false ->Yboa Skip)).
repeat split;intros;try discriminate;try exact Auth;apply skip_prefix.
Qed.
End Paths.
Theorem Yboe {F}(en s:state 64 F)ev msg site args:code en=Yh ->Yj en ev 112=panSem.Word msg ->Yboa en(ev+n2w 112)%w depth_authorizations ->reached YaY en site s ->YN site(strlit "prepare_dispatch")args ->Yj s ev 112=panSem.Word msg.
Proof.
intros C Init Auth At Here;assert(Mark:YboZ site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
unfold Yj;rewrite(Yboc en _ YaY(Ybod en _ Auth)en site s C(reached_root _ _)At Mark);exact Init.
Qed.
End QKd.
Module QqG.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd Q9h.
Definition Ybof f:=bool_decide(f=strlit "set_delegation")||bool_decide(f=strlit "frame_state_gas_used").
Example authorization_plan:YeN YZh Ybof depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_keeps_active:keeps_key(strlit "ev")Ymw YaY=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybog {F}(en:state 64 F)ev msg:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n ev ->
(forall p s args b ls rt,reached YaY en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->Ye0 b(set_locals ls(dec_clock s))(ev+n2w 112)%w) ->Yboa en(ev+n2w 112)%w depth_authorizations.
Proof.
intros M Ev Cells Value Ext Floor Delegate initial final At Run.
set(addr:=(ev+n2w 112)%w). set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
assert(Same:forall s t:state 64 F,Yy t=Yy s ->P s ->P t).
{ intros s t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory s);auto. }
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
assert(Act:Yd0 YaY en P depth_authorizations).
{ refine(Yyp YaY en P Same YZh Ybof _ _ _ authorization_plan).
- intros p Q s r t Visit Prior E Flow;unfold YZh in Q;apply orb_true_iff in Q as[Pure|Q].
+exact(Same _ _(Ydq _(@Yhb F)p Pure s t r(YP _ _(proj1 M)_ _ Visit)E)Prior).
+pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)depth_keeps_active Visit))as Global.
assert(Active:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Global Ev).
destruct(YbQb p Q)as[Eq|[Eq|Eq]];subst p;pose proof(YKn _ _ _ _ _ E Flow)as ->;unfold P in*.
*rewrite(Yr6 _ _ _ _ _(w2n ev+200)Ms(YdC s _ ev 200 Active)ltac:(rewrite Yq by(pose proof(proj1 Cells);lia);lia)E);
[exact Prior|unfold addr;rewrite Yq by(pose proof(proj1 Cells);lia);lia].
*rewrite(Yr6 _ _ _ _ _(w2n ev+192)Ms(YdC s _ ev 192 Active)ltac:(rewrite Yq by(pose proof(proj1 Cells);lia);lia)E);
[exact Prior|unfold addr;rewrite Yq by(pose proof(proj1 Cells);lia);lia].
*pose proof(YboX en s ev msg(proj1 M)Ev Dom Value Visit)as Local.
destruct(Yj s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(YbK s t _ _ _ _(Ybe s _ msg(n2w 48)Local) (YeI s ev 72 w Active D W)E)as(_&_&Keep).
rewrite Keep;[exact Prior|intro Eq;apply(f_equal w2n)in Eq;unfold addr in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);unfold scratchStart in Ext;change(dimword 64)with 18446744073709551616 in*;lia);lia].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold Ybof in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;pose proof(YP _ _(proj1 M)_ _ Visit)as C;pose proof Enter as(vs&_&L&_).
+assert(Fn:FLOOKUP Yh(strlit "set_delegation")=Some([],(Yi guestFn_set_delegation,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(st:=set_locals ls(dec_clock s))in*;unfold P in*;rewrite(Yg3 _ st addr C(Delegate _ _ _ _ _ _ Visit Here Enter) (_,st) (reached_root _ _)ltac:(vm_compute;reflexivity)r t E);exact Prior.
+assert(Fn:FLOOKUP Yh(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yi guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(Same _ _(Ydq _(@Yhb F) (Yi guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))t r C E)Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.
End QqG.
Module QtK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Definition Yct:=Yi guestFn_set_delegation.
Definition YUZ:=strlit "code".
Definition Yboh(i:N):exp 64:=if i=?0 then Var Local YUZ else increment YUZ(n2w i).
Definition prefix_byte i n:prog 64:=StoreByte(Yboh i)(Const(n2w n)).
Definition copy_args:list(exp 64):=[Yboh 3;panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)].
Definition Yboi:prog 64:=Call(Some(None,None))(strlit "memcpy")copy_args.
Definition YT6:prog 64:=Call(Some(None,None))(strlit "set_code")[Var Local(strlit "authority");Var Local YUZ;Const(n2w 23)].
Definition copy_tail:=Seq Yboi YT6.
Definition Yboj:=Seq(prefix_byte 2 0)copy_tail.
Definition Ybok:=Seq(prefix_byte 1 1)Yboj.
Definition first_tail:=Seq(prefix_byte 0 239)Ybok.
Definition Ybol:=DecCall YUZ One(strlit "alloc")[Const(n2w 24)]first_tail.
Definition Ybom(p:prog 64):=match p with DecCall k One f[Const n]_=>bool_decide(k=YUZ)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition Ybon i(e:exp 64):=match e with|Var Local k=>bool_decide(k=YUZ)&&(i=?0)
|Op Add[Var Local k;Const w]=>bool_decide(k=YUZ)&&bool_decide(w=n2w i)
|_=>false end.
Definition Yboo i n(p:prog 64):=match p with StoreByte e(Const v)=>Ybon i e&&bool_decide(v=n2w n)|_=>false end.
Definition copy_mark(p:prog 64):=match p with Call _ f[e;_;Const n]=>bool_decide(f=strlit "memcpy")&&Ybon 3 e&&bool_decide(n=n2w 20)|_=>false end.
Definition Ybop(m:prog 64->bool)(p:prog 64):=match p with Seq a _=>m a|_=>false end.
Example allocation_sources:forallb(YaG Ybom writer_family)(functions guestAst)=true/\
forallb(YaG Ybom Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example header_parents:YpW(Ybop(Yboo 0 239))Ybol/\YpW(Ybop(Yboo 1 1))first_tail/\
YpW(Ybop(Yboo 2 0))Ybok/\YpW(Ybop copy_mark)Yboj/\
YpW(Yboo 0 239)first_tail/\YpW(Yboo 1 1)Ybok/\
YpW(Yboo 2 0)Yboj/\YpW copy_mark copy_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition code_buffer {F}(s:state 64 F):=exists dst,Ya s YUZ dst/\w2n dst+24<=scratchStart.
Lemma Yboq {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start first_tail s ->code_buffer s.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(Yko _ _ _ _ _(proj1 header_parents)C At eq_refl)as(en&Alloc&Step).
pose proof(YB1 Ybom(proj1 allocation_sources)(proj2 allocation_sources)eq_refl eq_refl eq_refl start en Ybol M Base eq_refl Alloc)as(hp&Pointer&Lo&Hi&Align).
unfold Ybol in Step;inversion Step;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite(YP _ _ C _ _ Alloc),Yew in L;destruct(_&&_)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(YdU st z(n2w 24)v(YP _ _ C _ _ Alloc)eq_refl H)as(dst&Old&Space&End& -> &_)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64))with 24 in Space;change(w2n Yz)with scratchStart in End;lia.
Qed.
Import QdP.
Section Header.
Context {F:Type}(start:state 64 F).
Definition Ybor p:=forall s,reached QG.entry_call start p s ->code_buffer s.
Context(C:code start=Yh).
Lemma Ybos m a b:YpW m(Seq a b) ->m b=true ->a<>b ->nested_stride YUZ a=Some 0 ->Ybor(Seq a b) ->Ybor b.
Proof.
intros Parents Mark Ne Fr Buf s At;destruct(Yko _ _ _ _ _ Parents C At Mark)as(en&Visit&Edge).
destruct(Buf en Visit)as(dst&D&End);inversion Edge;subst;try congruence.
exists dst;split;[|exact End].
match goal with H:evaluate(_,_)=(None,_) |- _=>pose proof(YhO _ _ _ Fr en _ D)as Keep;rewrite H,(proj1 WORD_ADD_0)in Keep;exact Keep end.
Qed.
Lemma Ybot m a b:YpW m(Seq a b) ->m a=true ->a<>b ->Ybor(Seq a b) ->Ybor a.
Proof.
intros Parents Mark Ne Buf s At;destruct(Yko _ _ _ _ _ Parents C At Mark)as(en&Visit&Edge).
inversion Edge;subst;[exact(Buf _ Visit)|congruence].
Qed.
Lemma Ybou:mapped start ->base_addr start=n2w sourceBase ->Ybor(prefix_byte 0 239) /\Ybor(prefix_byte 1 1) /\Ybor(prefix_byte 2 0) /\Ybor Yboi.
Proof.
intros M Base;destruct header_parents as(P0&P1&P2&P3&A&B&D&E).
assert(First:Ybor first_tail)by(intros s R;exact(Yboq start s M Base R)).
assert(Second:Ybor Ybok)by(exact(Ybos _ _ _ P1 eq_refl ltac:(discriminate)eq_refl First)).
assert(Third:Ybor Yboj)by(exact(Ybos _ _ _ P2 eq_refl ltac:(discriminate)eq_refl Second)).
assert(Copy:Ybor copy_tail)by(exact(Ybos _ _ _ P3 eq_refl ltac:(discriminate)eq_refl Third)).
repeat split;first[exact(Ybot _ _ _ A eq_refl ltac:(discriminate)First)|exact(Ybot _ _ _ B eq_refl ltac:(discriminate)Second)|exact(Ybot _ _ _ D eq_refl ltac:(discriminate)Third)|exact(Ybot _ _ _ E eq_refl ltac:(discriminate)Copy)].
Qed.
End Header.
End QtK.
Module Qvr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import QtK.
Definition Ybov a v:=Yboo 0 239(StoreByte a v)||Yboo 1 1(StoreByte a v)||Yboo 2 0(StoreByte a v).
Lemma Y7Z {F} mark a b(start s:state 64 F)p:YpW mark(Seq a b) ->mark b=false ->code start=Yh ->reached QG.entry_call start p s ->mark p=true ->p=a.
Proof.
intros Parent Off C At On;destruct(Yko _ _ _ _ _ Parent C At On)as(en&Visit&Edge).
inversion Edge;subst;congruence.
Qed.
Lemma Ybow {F}(start s:state 64 F)a e dst addr:mapped start ->base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->reached QG.entry_call start(StoreByte a e)s ->Ybov a e=true ->eval s a=Some(ValWord dst) ->addr<>byte_align dst.
Proof.
intros M Base Floor At Mark Dest.
destruct(Ybou start(proj1 M)M Base)as(First&Second&Third&Copy).
destruct header_parents as(_&_&_&_&A&B&D&_).
unfold Ybov in Mark;repeat rewrite Bool.orb_true_iff in Mark;destruct Mark as[[H|H]|H].
all:first[pose proof(Y7Z _ _ _ _ _ _ A eq_refl(proj1 M)At H)as Eq|pose proof(Y7Z _ _ _ _ _ _ B eq_refl(proj1 M)At H)as Eq|pose proof(Y7Z _ _ _ _ _ _ D eq_refl(proj1 M)At H)as Eq].
all:rewrite Eq in At;injection Eq as -> ->;first[destruct(First s At)as[buf[Ptr Bound]]|destruct(Second s At)as[buf[Ptr Bound]]|destruct(Third s At)as[buf[Ptr Bound]]].
- change(FLOOKUP(locals s)YUZ=Some(ValWord dst))in Dest;unfold Ya in Ptr;rewrite Ptr in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n buf/8*8)in Eq;lia.
- change(eval s(increment YUZ(n2w 1))=Some(ValWord dst))in Dest;rewrite(Ybe s _ buf _ Ptr)in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 1)%w/8*8)in Eq;rewrite Yq in Eq by(unfold scratchStart in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
- change(eval s(increment YUZ(n2w 2))=Some(ValWord dst))in Dest;rewrite(Ybe s _ buf _ Ptr)in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 2)%w/8*8)in Eq;rewrite Yq in Eq by(unfold scratchStart in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ybox {F}(start s:state 64 F)site args b ls rt addr:mapped start ->base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->reached QG.entry_call start site s ->copy_mark site=true ->YN site(strlit "memcpy")args ->QJ.entry_call s(strlit "memcpy")args b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Floor At Mark Here(vs&Args&L&Tick).
destruct header_parents as(_&_&_&_&_&_&_&Parent).
pose proof(Y7Z _ _ _ _ _ _ Parent eq_refl(proj1 M)At Mark)as ->.
destruct Here as(_& <-);destruct(Ybou start(proj1 M)M Base)as(_&_&_&Copy).
destruct(Copy s At)as(buf&Ptr&Bound).
change(extra.OPT_MMAP(eval s)[increment YUZ(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite(Ybe s _ buf _ Ptr)in Args;destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YbeM _(buf+n2w 3)%w 20 addr);try reflexivity;rewrite Yq by(unfold scratchStart in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qvr.
Module QCM.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QtK Qvr.
Lemma YRB {F}(s:state 64 F)f args b ls rt ev addr:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->Yo4 f=true ->QJ.entry_call s f args b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Away Fee Enter;assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(Yer YbRN fee_member fee_store_table s f args b ls rt C Enter Member)as Region.
assert(NoChange:keeps_key(strlit "ev")Ymw b=true).
{ apply(YAn _ _(proj1 active_writer_table)_ _ _ _ _ _ C Enter).
unfold Yo4 in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s))in*;split.
- intros a e q dst v At D V;pose proof(YaU _ _ fee_store_table _ en _ q C Region At)as Check.
change(negb(YbRM a e)=false)in Check;apply Bool.negb_false_iff in Check.
destruct(YbRO a e Check)as(i&I& -> &Sc);destruct(Yae7 _ _ _ Sc V)as(w& ->).
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C NoChange At))as G.
rewrite(YdC q _ ev i(eq_trans G Ev))in D;injection D as<-;split;[|exact Logic.I].
exact(Away i I).
- intros a e q dst At;pose proof(YaU _ _ fee_store_table _ en _ q C Region At)as Bad;discriminate Bad.
Qed.
Definition Yboy f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_new";"htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Definition Yboz f:=Yo4 f||bool_decide(f=strlit "acct_new")||bool_decide(f=strlit "sk_make")||Yboy f.
Definition Ybp0 p f:=if bool_decide(f=strlit "memcpy")then copy_mark p else bounded_writers Yboz 12 f.
Example delegation_cut_checked:site_writer_check(fun _ _=>false)Ybov Ybp0 Yct=true.
Proof. vm_compute;reflexivity. Qed.
Example delegation_keeps_active:keeps_key(strlit "ev")Ymw Yct=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybp1 input ctxt s0 k en ev addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n addr ->(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->
(forall site s f args b ls rt,reached Yct en site s ->YN site f args ->Yboy f=true ->QJ.entry_call s f args b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr) ->Ye0 Yct en addr.
Proof.
intros D start Root Ev Floor Away Data.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
apply(YbRE(fun _ _=>false)Ybov Ybp0 Yct en addr delegation_cut_checked).
- intros site s f args b ls rt At Here Good Enter;unfold Ybp0 in Good;destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
+apply bool_decide_spec in Eq;subst f;exact(Ybox start s site args b ls rt addr M Base Floor(Yn _ _ _ _ _ _ Root At)Good Here Enter).
+refine(YbeU Yboz Yct en addr C _ 12 site s f args b ls rt At Here Good Enter).
intros p u g xs q loc sh Visit Call Class Entry.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
unfold Yboz in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[[Fee|Acct]|Sk]|Other].
*pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C delegation_keeps_active Visit))as G.
exact(YRB u g xs q loc sh ev addr(YP _ _ C _ _ Visit) (eq_trans G Ev)Away Fee Entry).
*apply bool_decide_spec in Acct;subst g.
assert(G:YhR start(strlit "empty_trie_root")).
{ change(YhR s0(strlit "empty_trie_root"));eapply(Y1A _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(Ybo9 start u p xs q loc sh addr M Base G All Call Entry Floor).
*apply bool_decide_spec in Sk;subst g.
destruct(Ybnx start M Base(Ybny _ _ D)p u All)as(buf&Buf&End).
destruct Entry as(vs&A&L&Tick);pose proof(YP _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Ybo0(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
*exact(Data _ _ _ _ _ _ _ Visit Call Other Entry).
- intros a e st dst v Visit Bad;discriminate Bad.
- intros a e st dst Visit Mark Dest;exact(Ybow start st a e dst addr M Base Floor(Yn _ _ _ _ _ _ Root Visit)Mark Dest).
Qed.
End QCM.
Module QNJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import QjC QaCw Qsc Qbd QgP QbB QaEq QaCv QbG Qam QbY Qaa QBc.
Import list.
Import extra.
Import Qbw QVq QaA8 QaAB Q1p.
Definition table_fields:=match Yi guestFn_htab_new with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition header_key:=strlit "t".
Definition Ybp2(p:prog 64):=match p with Store(Op Add[Var Local k;Const off])_=>bool_decide(k=header_key)&&(w2n off<=?80)|_=>false end.
Definition Ybp3:YbQz:=(FEMPTY|+ (strlit "key_len",One)) |+ (strlit "cap",One).
Example table_field_checks:forallb(YaG Ybp2 YbRK)(functions guestAst)=true/\
scoped_slot header_key Ybp2 YbRK table_fields=true/\
scalar_store_scope Ybp2 YbRK Ybp3 table_fields=true/\
YbRF(fun a e=>Ybp2(Store a e))(fun _ _=>false)YbRK table_fields=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma field_offset a e:Ybp2(Store a e)=true ->exists i,w2n i<=80/\a=increment header_key i.
Proof. intro Q;unfold Ybp2 in Q;solve_mark_match Q;apply andb_true_iff in Q as(K&B);apply bool_decide_spec in K;subst;apply N.leb_le in B;eauto. Qed.
Lemma Ybp4 {F}(s:state 64 F)t addr:code s=Yh ->Ya s header_key t ->YbR0 Ybp3 s ->w2n t+88<=w2n addr ->Ye0 table_fields s addr.
Proof.
intros C Ptr Lex End;destruct table_field_checks as(Closed&Scope&Shapes&Direct).
apply(YbRG _ _ _ _ _ _ Direct).
- intros p u f xs b ls rt At Here Read Enter.
pose proof(YP _ _ C _ _ At)as Cu.
pose proof(Yer Y0W YbRK dispatch_readers_closed u f xs b ls rt Cu Enter Read)as Z.
split;intros a e st dst;[intros v Visit|intro Visit];pose proof(YaU Y0W YbRK dispatch_readers_closed _(set_locals ls(dec_clock u))_ st Cu Z Visit)as Bad;discriminate Bad.
- intros a e u dst v At Mark D V.
destruct(YKz _ _ Closed _ _ Shapes s u a e C Lex At Mark v V)as(w& ->).
pose proof(YbQh header_key _ _ Closed table_fields Scope s u _ C At Mark)as Same.
destruct(field_offset _ _ Mark)as(i&B& ->);rewrite(Ybe u _ t _(eq_trans Same Ptr))in D;injection D as<-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;rewrite<-(n2w_w2n i),Yq in Eq by(pose proof(w2n_lt addr);lia);lia.
- intros a e st dst At Bad;discriminate Bad.
Qed.
Definition Ybp5(p:prog 64):=match p with DecCall k One f[Const n]_=>bool_decide(k=header_key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 88)|_=>false end.
Example table_alloc_sources:forallb(YaG Ybp5 writer_family)(functions guestAst)=true/\forallb(YaG Ybp5 Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ybp6:=[(strlit "key_len",One);(strlit "cap",One)].
Example table_decl:FLOOKUP Yh(strlit "htab_new")=Some(Ybp6,(Yi guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ybp7 {F}(s:state 64 F)args ls rt p:code s=Yh ->lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->exists(l c:panSem.v 64),FLOOKUP ls(strlit "key_len")=Some l/\ FLOOKUP ls(strlit "cap")=Some c/\shape_of l=One/\shape_of c=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,table_decl in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
cbv[Ybp6]in Shapes;repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
do 2 eexists;repeat split;reflexivity||symmetry;assumption.
Qed.
Lemma Ybp8 {F}(s:state 64 F)args ls rt p:code s=Yh ->lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->YbR0 Ybp3(set_locals ls s).
Proof.
intros C L;destruct(Ybp7 s args ls rt p C L)as(l&c&Len&Cap&Sl&Sc).
intros key sh;unfold Ybp3;rewrite !FLOOKUP_UPDATE;destruct(decide(key=strlit "cap"))as[->|N];[|destruct(decide(key=strlit "key_len"))as[->|N2]];intro E.
- injection E as<-;unfold YI7;change(option_map(@shape_of 64) (FLOOKUP ls(strlit "cap"))=Some One);rewrite Cap;cbn;congruence.
- injection E as<-;unfold YI7;change(option_map(@shape_of 64) (FLOOKUP ls(strlit "key_len"))=Some One);rewrite Len;cbn;congruence.
- rewrite FLOOKUP_EMPTY in E;repeat match type of E with context[if ?x then _ else _]=>destruct x end;congruence.
Qed.
Local Opaque table_fields Yi Yh evaluate.
Theorem Ybp9 {F}(start s:state 64 F)site args p ls rt addr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start site s ->YN site(strlit "htab_new")args ->QJ.entry_call s(strlit "htab_new")args p ls rt ->scratchStart<=w2n addr ->Ye0 p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At Here Enter Floor;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&A&L&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ C table_decl L)as ->.
pose proof(Ybp8 _ _ _ _ _ C L)as Lex.
set(en:=set_locals ls(dec_clock s));assert(Site:reached QG.entry_call start(Yi guestFn_htab_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(YB1 Ybp5(proj1 table_alloc_sources)(proj2 table_alloc_sources)eq_refl eq_refl eq_refl start en(Yi guestFn_htab_new)M Base eq_refl Site)as(hp&Hp&Lo&Hi&Align).
apply YbeE;intros q t Path.
assert(Form:Yi guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[Const(n2w 88)]table_fields)by reflexivity.
rewrite Form in Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(b&u&Edge&More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(av&AA&LL&_);injection AA as<- end.
all:unfold lookup_code in LL;rewrite C in LL||change(code en)with(code s)in LL;try rewrite C in LL;rewrite Yew in LL;destruct(_&&_)%bool in LL;[injection LL as<- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(YaU Y0W YbRK dispatch_readers_closed(Yi guestFn_alloc)st q t C ltac:(vm_compute;reflexivity)More)as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
-
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(YdU st z(n2w 88)v C eq_refl E)as(ptr&Old&Room&End&Ret&_)end.
subst val.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Hi);change(w2n(n2w 88:word 64))with 88 in Room;change(w2n Yz)with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>assert(Fields:Ye0 table_fields st addr)end.
{ lazymatch goal with|-Ye0 _ ?st _=>apply(Ybp4 st hp addr)end;
[exact(Yfi _ en _ _ C Edge)|reflexivity| |lia].
intros key sh Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold YI7;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;repeat match goal with|-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key sh Known). }
destruct Fields as(W&B);destruct q;try exact Logic.I;
[intros dst v;exact(W _ _ _ dst v More)|intro dst;exact(B _ _ _ dst More)].
Qed.
End QNJ.
Module QNZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import QjC QaCw Qsc Qbd QgP QbB QaEp QaEt QBc.
Import SourceSemantics.
Import Quf QtK Q9h.
Example delegation_key_arguments:forallb(YaG YboS Y5Z)(functions guestAst)=true/\
excludes_site YboS Y5Z Yct=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YbpA {F}(en s:state 64 F)p args:code en=Yh ->reached Yct en p s ->YN p(strlit "key_to_nibbles")args ->args=YboR.
Proof.
intros C At Here;pose proof(YaU YboS Y5Z(proj1 delegation_key_arguments)_ _ _ _ C(proj2 delegation_key_arguments)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YboS]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YOW)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qaj.
Local Opaque guestAst.
Theorem YbpB input ctxt s0 k en site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yct en ->reached Yct en site s ->YN site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here(vs&A&L&Tick)Floor.
assert(M:mapped start).
{ split.
- change(code s0=Yh);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(YR guestAst _ s0 D). }
destruct nibble_global_sources as(Only&Observe&Callees);pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YbpA en s site args(YP _ _(proj1 M)_ _ Root)At Here)as ->.
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Ybns YOW 64 Small eq_refl _ _ D)as Init.
destruct(Ybnr YOW 64 Small Only Observe Callees start M(Yae _ _ _ D)Init site s All)as(buf&Buf&End).
cbn[YboR extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ All),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YboQ _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End QNZ.
Module QXw.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK.
Definition YbpC f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256"]).
Lemma YbpD f:Yboy f=true ->f=strlit "htab_new" \/f=strlit "key_to_nibbles" \/YbpC f=true.
Proof.
unfold Yboy;rewrite existsb_exists;intros(g&In&Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Theorem YbpE input ctxt s0 k en ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaY en ->YpN en ev rec ->w2n rec+104<=w2n ev ->YdT ev ->scratchStart<=w2n rec ->w2n msg+176<=scratchStart ->Yj en ev 112=panSem.Word msg ->
(forall entry,reached YaY en Yct entry ->forall site s f args b ls rt,reached Yct entry site s ->YN site f args ->YbpC f=true ->QJ.entry_call s f args b ls rt ->forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->Ye0 b(set_locals ls(dec_clock s))addr) ->
(forall site s args b ls rt,reached YaY en site s ->YN site(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->Ye0 b(set_locals ls(dec_clock s))(ev+n2w 112)%w/\
(YpN s ev rec ->Ye0 b(set_locals ls(dec_clock s))(rec+n2w 16)%w)).
Proof.
intros D start Depth Root Gap Cells Floor Ext Value Delegate.
intros site s args b ls rt At Here Enter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Depth)as C.
pose proof(YP _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yh(strlit "set_delegation")=Some([],(Yct,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&L&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Body:reached YaY en Yct entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(Yn _ _ _ _ _ _ Depth Body)as BodyAt.
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
assert(W:forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->Ye0 Yct entry addr).
{ intros addr Choice;assert(FloorA:scratchStart<=w2n addr).
{ destruct Choice as[Eq|Eq];rewrite Eq;rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
apply(Ybp1 input ctxt s0 k entry ev addr D BodyAt(eq_trans G(proj1 Root))FloorA).
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Choice as[Eq|Eq];rewrite Eq in Bad;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Bad by(pose proof(proj1 Cells);lia);lia.
- intros p u f xs q loc sh Visit Call Class H;pose proof(Yn _ _ _ _ _ _ BodyAt Visit)as All.
destruct(YbpD f Class)as[Eq|[Eq|Other]];[subst f|subst f|exact(Delegate _ Body _ _ _ _ _ _ _ Visit Call Other H addr Choice)].
+exact(Ybp9 start u p xs q loc sh addr M(Yae _ _ _ D)All Call H FloorA).
+exact(YbpB input ctxt s0 k entry p u xs q loc sh addr D BodyAt Visit Call H FloorA). }
split;[apply W;left;reflexivity|intro _Root;apply W;right;reflexivity].
Qed.
End QXw.
Module QzG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import Qqs Qvr QgP.
Definition YbpF:list(exp 64):=[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")].
Definition YJ5:=Call(Some(None,None))(strlit "keccak256")YbpF.
Definition hash_site(p:prog 64):=match p with Call(Some(None,None))f[Var Local a;Const n;Var Local h]=>bool_decide(f=strlit "keccak256")&&bool_decide(a=strlit "addr")&&bool_decide(n=n2w 20)&&bool_decide(h=strlit "h")|_=>false end.
Definition hash_tail:=match Yi guestFn_ws_account_leaf with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ b))=>b|_=>Skip end.
Definition hash_seq:=Seq YJ5 hash_tail.
Definition YbpG:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]hash_seq.
Definition YbpH(p:prog 64):=match p with Seq a _=>hash_site a|_=>false end.
Definition YbpI(p:prog 64):=match p with DecCall _ _ _ _ b=>YbpH b|_=>false end.
Example hash_sources:YpW hash_site hash_seq/\YpW YbpH YbpG.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example hash_alloc_sources:forallb(YaG YbpI writer_family)(functions guestAst)=true/\
forallb(YaG YbpI Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YbpJ(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "keccak256")&&negb(hash_site p)|_=>false end.
Example only_dispatch_hash:forallb(YaG YbpJ Yob)(functions guestAst)=true/\
excludes_site YbpJ Yob YaI=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YbpK {F}(en s:state 64 F)p args:code en=Yh ->reached YaI en p s ->YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaU _ _(proj1 only_dispatch_hash)_ _ _ _ C(proj2 only_dispatch_hash)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbpJ ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Local Opaque hash_tail.
Lemma YbpL {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YJ5 s ->exists dst,Ya s(strlit "h")dst/\w2n dst+32<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(Yko _ _ _ _ _(proj1 hash_sources)C At eq_refl)as(mid&Visit&Edge).
change(child_run(Seq YJ5 hash_tail)mid YJ5 s)in Edge;inversion Edge;subst.
destruct(Yko _ _ _ _ _(proj2 hash_sources)C Visit eq_refl)as(en&Alloc&Step).
pose proof(YB1 YbpI(proj1 hash_alloc_sources) (proj2 hash_alloc_sources)eq_refl eq_refl eq_refl start en YbpG M Base eq_refl Alloc)as(hp&Pointer&Lo&Hi&Align).
unfold YbpG in Step;inversion Step;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite(YP _ _ C _ _ Alloc),Yew in L;destruct(_&&_)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(YdU st z(n2w 32)v(YP _ _ C _ _ Alloc)eq_refl H)as(dst&Old&Space&End& -> &_)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 32:word 64))with 32 in Space;change(w2n Yz)with scratchStart in End;lia.
Qed.
Example early_hash_exclusion:forallb(YaG hash_site YJx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbpM {F} a b(s dest:state 64 F)p:code s=Yh ->excludes_site hash_site YJx a=true ->hash_site p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ early_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YbpN {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->hash_site p=true ->reached QG.entry_call s p u ->Yb5 u Yc9 Yc8 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YbpM Yf3 _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YbpM Ymr _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YbpM YmX _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7u entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import Q4g Qzk QeA QfH QaP.
End QzG.
Module QaEu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import Qqs Qvr QgP QzG Q4g Qzk QeA QfH QaP QaZ Qkx QqJ QwG QaU.
Import list.
Import extra.
Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbpO {F}(start en s t:state 64 F)p args b ls rt r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaI en ->reached YaI en p s ->YN p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YP _ _(proj1 M)_ _ All)as C.
pose proof(YbpK en s p args(YP _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Y7Z _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Ynd 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(YbpL start s M Base All)as(out&Out&Fit).
destruct(YbpN start s YJ5 M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YbpF=Some vs)in A;cbn[YbpF extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybmn entry t Yc9 Yc8 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold Yx3,Yin,YnF;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End QaEu.
Module QQ7.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QaEu QJs.
Section Calls.
Variables(semantic spatial:funname->bool) (write_depth:nat).
Fixpoint call_frame_check(n:nat)(f:funname):bool:=if semantic f then true else if bounded_writers spatial write_depth f then true else
match n with O=>false|S k=>match FLOOKUP Yh f with|Some(_,(body,_))=>YeN Ylr(call_frame_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64)(C:code start=Yh).
Variable initial:word_lab 64.
Definition YmB(s:state 64 F):=memory s addr=initial.
Hypothesis Semantic:forall site f args,semantic f=true ->YN site f args ->YcF root start YmB site f args.
Hypothesis Spatial:forall site s f args b ls rt,reached root start site s ->YN site f args ->spatial f=true ->QJ.entry_call s f args b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr.
Local Opaque Yh guestAst evaluate.
Lemma Yw5(s t:state 64 F):Yy t=Yy s ->YmB s ->YmB t.
Proof. intros Eq;unfold YmB;rewrite(f_equal fst Eq:memory t=memory s);auto. Qed.
Theorem YbpP fuel:forall p f args,call_frame_check fuel f=true ->YN p f args ->YcF root start YmB p f args.
Proof.
induction fuel as[|fuel IH];intros p f args Good Here;cbn[call_frame_check]in Good.
all:destruct(semantic f)eqn:Sem.
1,3:exact(Semantic p f args Sem Here).
all:destruct(bounded_writers spatial write_depth f)eqn:W.
2:discriminate Good.
all:intros s b ls rt r t At Prior Enter E Flow;pose proof(YP _ _ C _ _ At)as Cs.
1,2:pose proof(YbeU spatial root start addr C Spatial write_depth p s f args b ls rt At Here W Enter)as Foot;unfold YmB in*;rewrite(Yg3 _(set_locals ls(dec_clock s))addr Cs Foot(_,_) (reached_root _ _)
(Qbt.checked_callee _ _ _ _ _ _ Cs Enter)r t E);exact Prior.
destruct(FLOOKUP Yh f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good].
pose proof Enter as(vs&A&L&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Body:Yd0 root start YmB body).
{ refine(Yyp root start YmB Yw5 Ylr(call_frame_check fuel)_ IH body Good).
intros q Pure u o z Site In Run _;apply(Yw5 u z);[|exact In].
exact(Ydq _(@Yhb F)q Pure u z o(YP _ _ C _ _ Site)Run). }
apply(Body _ _ _ Inside Prior E).
destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
End Calls.
End QQ7.
Module QaEv.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP.
Definition YbpQ f:=bool_decide(f=strlit "keccak256").
Definition YbpR f:=YbpQ f||bool_decide(f=strlit "decode_account_from_leaf").
End QaEv.
Module QaEw.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv.
Definition YbpS(p:prog 64):=Ylr p||YbeP p||match p with Store a e=>YbRL a e|_=>false end.
Definition YbpT f:=existsb(fun g=>bool_decide(f=g))YbeZ.
Definition YbpU f:=YbRK f||Yo4 f||bool_decide(f=strlit "compute_jumpdests") ||YbpT f.
Example semantic_dispatch_check:YeN YbpS YbpU YaI=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbpV ev addr:YdT ev ->w2n addr<w2n ev ->forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w.
Proof.
intros Cells Below i Small _ Eq;apply(f_equal w2n)in Eq.
rewrite Yq in Eq by(pose proof(proj1 Cells);lia);lia.
Qed.
Lemma YbpW {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->
(forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) ->reached YaI en(Store a e)s ->YbRL a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRL in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(YbRC en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YKz Y27 Yob dispatch_frame_nested YaI FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRH a e Frame)as(i&Inside& ->).
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(Yfs(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdC s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Away;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YCn _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Theorem YbpX input ctxt s0 k en ev msg addr r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaI en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->(forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) ->
(forall p args,YN p(strlit "compute_jumpdests")args ->YcF YaI en(YmB addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f YbeZ ->YN p f args ->YcF YaI en(YmB addr(memory en addr))p f args) ->evaluate(YaI,en)=(r,t) ->Yaf r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@YmB F addr(memory en addr))end.
assert(Keep:Yd0 YaI en P YaI).
{ refine(Yyp _ _ P(Yw5 addr(memory en addr))YbpS YbpU _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold YbpS in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+exact(Yw5 _ _ _ _(Ydq _(@Yhb _)p Pure s z o(YP _ _ C _ _ Visit)E)Val).
+apply YbeW in Copy;subst p.
refine(YbMg YaI en P(Yw5 addr(memory en addr))None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(YbeT start u b ls rt addr M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Root At)Enter Floor)as Foot.
pose proof(YP _ _ C _ _ At)as Cu;unfold P,YmB in*;rewrite(Yg3 b(set_locals ls(dec_clock u))addr Cu Foot(_,_) (reached_root _ _)
(Qbt.checked_callee _ _ _ _ _ _ Cu Enter)rr v Body);exact Prior.
+destruct p;try discriminate Direct;unfold P,YmB in*;rewrite(YbpW en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor Away Visit Direct E);exact Val.
- intros p f args H Here;unfold YbpU in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+intros s b ls rt o z At Prior Enter E _;pose proof(YP _ _ C _ _ At)as Cu.
pose proof(Yer Y0W YbRK dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:Ye0 b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(YaU Y0W YbRK dispatch_readers_closed _(set_locals ls(dec_clock s))_ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,YmB in*;rewrite(Yg3 b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _)
(Qbt.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+intros s b ls rt o z At Prior Enter E _;pose proof(YP _ _ C _ _ At)as Cu.
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply Away;lia. }
pose proof(YRB s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,YmB in*;rewrite(Yg3 b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _)
(Qbt.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+unfold YbpT in Query;apply existsb_exists in Query as(g&In&Eq);apply bool_decide_spec in Eq;subst g;exact(Data p f args In Here). }
apply(Keep _ r _(reached_root _ _)eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
Theorem YbpY input ctxt s0 k en ev msg addr r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaI en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->w2n addr<w2n ev ->
(forall p args,YN p(strlit "compute_jumpdests")args ->YcF YaI en(YmB addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f YbeZ ->YN p f args ->YcF YaI en(YmB addr(memory en addr))p f args) ->evaluate(YaI,en)=(r,t) ->Yaf r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Below Bitmap Data Run Flow.
exact(YbpX input ctxt s0 k en ev msg addr r t
D Root Ev Cells Value Ext Floor(YbpV ev addr Cells Below)Bitmap Data Run Flow).
Qed.
End QaEw.
Module QaEx.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP Qa5t Qaw Qkx QwG QqJ.
Example bitmap_no_error:evm_safe_callee 6(strlit "compute_jumpdests")=true.
Proof. vm_compute;reflexivity. Qed.
End QaEx.
Module QaEy.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab Qmy QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QQB QaA7.
Definition YbpZ {F}(en:state 64 F)ev rec:=forall p f args,YDt f=true ->YN p f args ->YcF YaY en(fun s=>root_credit s ev rec YUF)p f args.
Theorem Ybpa {F}(en t:state 64 F)ev rec rv:mapped en ->YpN en ev rec ->w2n rec+104<=w2n ev ->YdT ev ->YbQd en ev rec ->YbpZ en ev rec ->evaluate(YaY,en)=(Some(panSem.Return rv),t) ->YpN t ev rec.
Proof.
intros M Root Gap Cells Reservoir Calls Run.
set(P:=fun s:state 64 F=>root_credit s ev rec YUF).
assert(Plan:Yd0 YaY en P YaY).
{ refine(Yyp YaY en P(fun s t Eq=>YyX s t ev rec YUF Eq)YZh YbQc _ _ YaY direct_prepare_plan).
- intros p H;unfold YZh in H;apply orb_true_iff in H as[Pure|H];[exact(YbPz _ _ _ _ _ _(proj1 M)Pure)|].
apply YbQb in H;intros s r z At Fund E Flow;apply YbMp;apply YbMp in Fund.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct H as[H|[H|H]];subst p;pose proof(YKn _ _ _ _ _ E Flow)as ->.
+exact(YbQe 200 _ s z ev rec Ms Fund Gap Cells ltac:(lia)E).
+exact(YbQe 192 _ s z ev rec Ms Fund Gap Cells ltac:(lia)E).
+exact(YbQf en s z ev rec Ms Fund Cells Reservoir At E).
- intros p f args H Here;apply orb_true_iff in H as[Helper|Reader].
+exact(Calls p f args Helper Here).
+apply bool_decide_spec in Reader;subst f;intros s b ls rt r z At Fund(vs&_&L&_)E Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
assert(Fn:FLOOKUP Yh(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yi guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _ C Fn L)as ->.
set(st:=set_locals ls(dec_clock s))in*.
exact(YyX st z ev rec YUF(Ydq _(@Yhb F) (Yi guestFn_frame_state_gas_used)eq_refl st z r C E) (YyX s st ev rec YUF eq_refl Fund)). }
apply YbMp;exact(Plan en _ t(reached_root _ _) (proj1(YbMp en ev rec)Root)Run Logic.I).
Qed.
Lemma Ybpb {F}(u s:state 64 F)ev rec:mapped u ->YpN u ev rec ->w2n rec+104<=w2n ev ->YdT ev ->
(forall en,reached preparation u YaY en ->Yy en=Yy u ->YbQd en ev rec/\ YbpZ en ev rec) ->evaluate(preparation,u)=(None,s) ->YpN s ev rec.
Proof.
intros M Root Gap Cells Sites Run;pose proof(proj1 M)as Cu.
destruct(QaE.YaL YI preparation u)as(j&W).
destruct(YBp u s j Cu Run W)as[(Eq&_)|(en&z&value&i&Ce&Mu&Call&Work&Mt&Cost&_&Edge)].
- exact(YbPi u s ev rec Eq Root).
- destruct(Sites en Edge Mu)as(Reservoir&Calls).
exact(YbPi z s ev rec Mt(Ybpa en z ev rec value(path_mapped _ _ _ _ M Edge) (YbPi u en ev rec Mu Root)Gap Cells Reservoir Calls Call)).
Qed.
End QaEy.
Module Qno.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN Qaw QcZ QaG QaY Qiy ProtectedGlobal Qc7 QU Qak QaL QQJ Qdr Qnh Qam QQ QT Qap.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Ybpc {F}(s:state 64 F):=FLOOKUP(globals s)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "scratch_ptr").
Lemma Ybpd {F}(s t:state 64 F)rec ret:Ya s(strlit "rec")rec ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord rec) ->evaluate(YaXW,s)=(Some(panSem.Return ret),t) ->Ybpc t.
Proof.
intros R G E;unfold YaXW,YaMg in E.
unfold Ya in R.
do 4(let u:=fresh "u" in destruct(YcO _ _ _ _ _ _ E)as(u&Store&Tail);destruct(Ybl _ _ _ _ Store)as(L&Gl);rewrite<-L in R;rewrite<-Gl in G;clear E Store L Gl;rename Tail into E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval _ _)as[v|]in E;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[|discriminate].
lazymatch type of E with evaluate(_,?st)=_=>apply(YaXY _ _ _ st _ _ _ R)in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;[|discriminate].
destruct(_<=?_)in E;[|discriminate];injection E as _<-.
unfold Ybpc;cbn[globals empty_locals set_locals set_var set_kvar set_global set_globals];rewrite !FLOOKUP_UPDATE;cbn;congruence.
Qed.
Definition Ybpe(gs:fmap mlstring(panSem.v 64)):=exists rec,FLOOKUP gs(strlit "cur_cont")=Some(ValWord rec) /\Yd8(w2n rec)gs.
Theorem Ybpf {F}(s t:state 64 F)ret:code s=Yh ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Ybpc t/\ Ybpe(globals t).
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&z&P&B& ->).
destruct(Ybb _ _ _ _ _ _ _ _ B)as(vs&pc&ls&sh&val&u&last&_&_&New&Tail& ->).
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C).
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(args&b&loc&shape&rv&a&final&Args&L&Alloc&Body& ->).
injection Args as<-;unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite Cu,YzS in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
assert(Ca:code a=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(alloc_entry:=st)in Alloc end.
destruct(YyZ(n2w 104)alloc_entry _ _ Cu eq_refl Alloc)as(old&fp&_&Fp&Below&_& -> &_&Gl).
set(rec:=Yqi(n2w 104)old)in*.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(R:Ya entry(strlit "rec")rec)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yqx _ _ _ entry final _ Body)as(vv&pp&ll&ss&value&cleared&_&Lookup&Zero&Finish).
pose proof(Yaj _ _ _ _ _ _ _ _ _(Ca:code entry=Yh)YWO Lookup)as ->.
pose proof(YbS1(set_locals ll(dec_clock entry))cleared _ Ca Zero)as G.
set(mid:=set_locals(locals entry)cleared)in Finish.
assert(Ps:FLOOKUP(globals mid)(strlit "scratch_ptr")=Some(ValWord rec)).
{ change(FLOOKUP(globals cleared)(strlit "scratch_ptr")=Some(ValWord rec));rewrite G;change(FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord rec));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Cursor:Ybpc final)by exact(Ybpd mid final rec ret R Ps Finish).
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)Ca).
assert(Kept:forall k,k=strlit "scratch_ptr" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals final)k=FLOOKUP(globals mid)k).
{ intros k[->| ->];refine(globals_check_sound _ _(Yv5 _ 0)YaXW _ mid final _ Cm Finish);vm_compute;reflexivity. }
split;[exact Cursor|];exists rec;split;[rewrite Cursor,(Kept _(or_introl eq_refl));exact Ps|].
change(Yd8(w2n rec)(globals final));exists fp,rec;rewrite(Kept _(or_intror eq_refl)),(Kept _(or_introl eq_refl));split.
- change(FLOOKUP(globals cleared)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite G;change(FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gl,FLOOKUP_UPDATE;exact Fp.
- split;[exact Ps|lia].
Qed.
End Qno.
Module QaEz.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QN QJ QbC Qdj Qfe QaK Qmn QbE QaT Qcl.
Definition Ybpg p:=match Yb5T p with Some child_pair=>true|_=>false end.
Definition Ybph:=match Yj6 with|Seq(If _ yes _)_=>yes|_=>Skip
end.
Definition Ybpi:=match Yj6 with Seq test _=>test|_=>Skip end.
Definition Ybpj:=Yi4 Ybpg.
Definition Ybpk:=Yi4 Ybpj.
Definition Ybpl:=Yi4 Ybpk.
Definition Ybpm:=Yi4 Ybpl.
Definition Ybpn:=Yi4 Ybpm.
Definition Ybpo:=Yi4 Ybpn.
Definition Ybpp:=Yi4 Ybpo.
Definition Ybpq:=Yi4 Ybpp.
Example checked_child_restore_parents:YpW Ybpg Ybph/\
YpW Ybpj Ybpi/\
YpW Ybpk Yj6/\
YpW Ybpl YJs/\
YpW Ybpm YbA3/\
YpW Ybpn YbA4/\
YpW Ybpo Y8J/\
YpW Ybpp preparation/\
YpW Ybpq after_open_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaEz.
Module QPV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QzF QbD QcJ QEx Qa0 Qpc.
Local Opaque create_branch YCL Ys6 evaluate Yh.
Lemma YET {F} key f args(s t:state 64 F):evaluate(Call(Some(Some(Local,key),None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[p[ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem Ybpr {F} (s t:state 64 F)out frame:code s=Yh ->Ya s(strlit "out")out ->evaluate(create_branch,s)=(None,t) ->Ya t(strlit "frame")frame ->exists entry mid,reached create_branch s(Yi guestFn_process_create_message)entry/\
evaluate(Yi guestFn_process_create_message,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya t(strlit "out")out/\memory t=memory mid.
Proof.
intros C O E Fm;rewrite creation_shape in E;pose proof E as Orig.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&b&ls&rt&v&z&u&Args&Look&Body&Tail& ->).
set(after:=set_var(strlit "dep")v(set_locals(locals s)z))in*.
assert(Entry:QJ.entry_call s(strlit "account_deployable")YDS b ls rt).
{ exists vs;split;[exact Args|split;[exact Look|intro Z;rewrite evaluate_eqn in Orig;cbn[evaluate_body]in Orig;rewrite Args,Look,Z in Orig;discriminate]]. }
assert(Shapes:shape_of v=One/\shape_of v=rt).
{ rewrite evaluate_eqn in Orig;cbn[evaluate_body]in Orig;rewrite Args,Look in Orig;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,Body in Orig;destruct(_&&_)%bool eqn:V;[|discriminate];apply Bool.andb_true_iff in V as(A&B);apply bool_decide_spec in A,B;auto. }
destruct(Ya3 _ _ _ _ Tail)as(a&Cond&Call).
assert(Eq:a=after).
{ rewrite evaluate_eqn in Cond;cbn[evaluate_body]in Cond;destruct(eval after YCL)as[[[w]| |]|];try discriminate Cond.
destruct(negb(bool_decide(w=n2w 0)));[exfalso;exact(Y7l Ys6 eq_refl _ _ Cond)|].
rewrite evaluate_eqn in Cond;injection Cond;auto. }
subst a;destruct(Yrh _ _ _ _ _ Call)as(vals&p&binds&sh&ret&m&A&L&Run& ->).
assert(Ca:code after=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(D:FLOOKUP Yh(strlit "process_create_message")=Some([(strlit "msg",One)],(Yi guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Ca D L)as ->.
unfold Ya,YcQ in Fm;cbn[set_locals locals]in Fm;rewrite FLOOKUP_pan_res_var_thm in Fm;cbn[set_var set_locals locals]in Fm;rewrite FLOOKUP_UPDATE in Fm;injection Fm as ->.
exists(set_locals binds(dec_clock after)),m;split.
- rewrite creation_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Body|exact(proj1 Shapes)|exact(proj2 Shapes)]]|apply seq_right_run;exact Cond]|].
unfold creation_call;eapply(called_run _ _ _ _ _ binds sh);exists vals;split;[exact A|split;[exact L|]].
exact(YET _ _ _ _ _ Call).
- split;[exact Run|split;[|reflexivity]]. apply YcI;[discriminate|].
unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
Qed.
End QPV.
Module QaF0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Theorem Ybps {F} (s t:state 64 F)rv:code s=Yh ->eval s YLm=Some(ValWord(n2w 0)) ->evaluate(YdG,s)=(Some(panSem.Return rv),t) ->exists entry mid out frame,Ya s(strlit "out")out/\reached YdG s Ycj entry/\
evaluate(Ycj,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
forall scratch saved,Yj mid frame 208=panSem.Word scratch ->Yj mid frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->alignment.aligned 3 scratch ->YW8 scratch saved ->YbRd t out scratch rv.
Proof.
intros C Guard E;rewrite(proj2 Yq1)in E.
set(sel:=If YLm create_branch YJM).
assert(Route:evaluate(sel,s)=evaluate(YJM,s))by(unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(YJM,s))as[[r|]u]eqn:Call.
{ injection E as -> ->;exfalso;exact(QcJ.Yiq YJM eq_refl _ _ _ Call). }
destruct(Yrh _ _ _ _ _ Call)as(vs&p&ls&rt&ret&mid&Args&Look&Exec& ->).
assert(D:FLOOKUP Yh(strlit "process_message")=Some([(strlit "msg",One)],(Ycj,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(Clock:clock s<>0)by(intro Z;unfold YJM in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s))in*;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid))in*.
destruct(YbCt post t rv E)as(out&frame&Out&Frame).
assert(Ret:ret=ValWord frame)by(unfold post,Ya in Frame;cbn[set_var set_locals locals]in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached YdG s Ycj entry).
{ rewrite(proj2 Yq1);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ Ycj ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
intros scratch saved S A Sep Align Safe.
exact(YbRg post t out frame scratch saved rv(eq_trans(evaluate_code_invariant _ _ _ _ Exec)C)Out Frame S A Sep Align Safe E).
Qed.
End QaF0.
Module QaF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QaF0 QMQ QG Qad QZ.
Import SourceSemantics.
Import HostMemory.
Lemma Ybpt(out frame:word 64) :w2n out+96<=w2n Yz ->w2n Yz<=w2n frame ->w2n frame+280<=dimword 64 ->forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w.
Proof.
intros Out Low End i j I J E;pose proof(w2n_lt Yz);apply(f_equal w2n)in E.
cbn[List.In]in I;rewrite !Yq in E by lia;lia.
Qed.
End QaF1.
Module QaF2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QzF QbD QcJ QEx Qa0 Qpc.
Local Opaque create_branch YCL Ys6 evaluate Yh.
Import QPV QaF1 QaF0 Qad.
Definition Ybpu {F} (s t:state 64 F)out ret body:=exists entry mid frame,reached YdG s body entry/\evaluate(body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
forall scratch saved,w2n Yz<=w2n frame ->w2n frame+280<=dimword 64 ->Yj mid frame 208=panSem.Word scratch ->Yj mid frame 224=panSem.Word saved ->alignment.aligned 3 scratch ->YW8 scratch saved ->YbRd t out scratch ret.
End QaF2.
Module QCb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QzF QbD QcJ Qe9 QbB Qap QcH QaF2.
Definition Yfv:=Yi guestFn_frame_open.
Example process_open_site:prefix_target(Yn9(strlit "frame_open"))[]Ycj=Some(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yay).
Proof. reflexivity. Qed.
Example Ybpv:FLOOKUP Yh(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yfv,One)).
Proof. vm_compute;reflexivity. Qed.
Example process_decl:FLOOKUP Yh(strlit "process_message")=Some([(strlit "msg",One)],(Ycj,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Ybpw {F} root(start s t:state 64 F)tail ret:=exists body_start last,reached root start tail body_start/\memory body_start=memory s/\
evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Definition Ybpx {F} root(start mid:state 64 F)frame:=exists entry opened,reached root start Yfv entry/\
evaluate(Yfv,entry)=(Some(panSem.Return(ValWord frame)),opened) /\
Ybpw root start opened mid Yay(ValWord frame).
Lemma Ybpy {F} root(start s t:state 64 F)frame:code start=Yh ->reached root start Ycj s ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->Ybpx root start t frame.
Proof.
intros C Site Run;destruct(YbRl root start s t _ _ _ _ _ _ _(eq_trans(Ylt _ _ _ _ Site)C)Site process_open_site Ybpv(proj2 child_return_checks)Run)as(child&entry&mid&b&z&Ret&Visit&Body&At&M&Q&T);injection Ret as<-.
exists entry,mid;split;[exact Visit|split;[exact Body|exists b,z;auto]].
Qed.
Theorem Ybpz {F} root(start s t:state 64 F)frame:code start=Yh ->reached root start creation_body s ->evaluate(creation_body,s)=(Some(panSem.Return(ValWord frame)),t) ->exists mid,Ybpx root start mid frame/\Ybpw root start mid t Yjr(ValWord frame).
Proof.
intros C Site Run;destruct(YbRl root start s t _ _ _ _ _ _ _(eq_trans(Ylt _ _ _ _ Site)C)Site creation_child_site process_decl creation_returns_child Run)as(child&entry&mid&b&z&Ret&Visit&Body&At&M&Q&T);injection Ret as<-.
exists mid;split;[exact(Ybpy root start entry mid frame C Visit Body)|exists b,z;auto].
Qed.
End QCb.
Module QaF3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdj Qno QcP QbC Qcl QaEz Qaf Qao QaT Qax Qfe QaK Qam QCb.
Definition Ybq0(p:prog 64):=match p with|Seq Skip(Dec k One _(Dec l One _ _))=>bool_decide(k=strlit "msg") &&bool_decide(l=strlit "te")
|_=>false end.
Definition Ybq1(f:funname):=bool_decide(f=strlit "depth0_prepare").
Definition Ybq2(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>Ybq1 f|_=>false end.
Example depth_origins:YzL Ybq0 YlH Ybq1/\
YeY Ybq2 QG.entry_call=[YJs].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Lemma Ybq3 {F}(s t:state 64 F)v:evaluate(Yb9y,s)=(Some(panSem.Return v),t) ->globals t=globals s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem YE9 {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start YaY en ->Ybpc en/\ Ybpe(globals en).
Proof.
intros C Site;destruct depth_origins as((D&P) &Only).
destruct(Yf2 _ _ _ D P QG.entry_call start en YaY C eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:Ybq2 p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc4 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(Yko _ _ _ _ _ A C Seen eq_refl)as(u5&P5&X5).
destruct(Yko _ _ _ _ _ B C P5 eq_refl)as(u6&P6&X6).
destruct(Yko _ _ _ _ _ D1 C P6 eq_refl)as(u7&P7&X7).
destruct(Yko _ _ _ _ _ E C P7 eq_refl)as(u8&P8&X8).
destruct(Yko _ _ _ _ _ G C P8 eq_refl)as(u9&P9&X9).
destruct preparation_origins as(_&Prep&Cont).
destruct(Yko _ _ _ _ _ Prep C P9 eq_refl)as(u10&P10&X10).
destruct(Yko _ _ _ _ _ Cont C P10 eq_refl)as(u11&P11&X11).
assert(G5:globals s=globals u5)by(unfold YbA3 in X5;inversion X5;subst;reflexivity).
assert(G6:globals u5=globals u6)by(unfold YbA4 in X6;inversion X6;subst;reflexivity).
assert(G7:globals u6=globals u7).
{ pose proof(YP _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(Yb9y,One)))by(vm_compute;reflexivity).
unfold Y8J in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Ybq3 _ _ _ H)end. }
assert(G8:globals u7=globals u8)by(inversion X8;subst;reflexivity).
assert(G9:globals u8=globals u9)by(inversion X9;subst;reflexivity).
assert(G10:globals u9=globals u10).
{ unfold YP9 in X10;inversion X10;subst;match goal with H:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in H;injection H as<-;reflexivity end. }
change(Ybpc s/\ Ybpe(globals s));unfold Ybpc;rewrite G5,G6,G7,G8,G9,G10.
pose proof(YP _ _ C _ _ P11)as Cu.
unfold root_open in X11;inversion X11;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct En as(vs&Args&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu Ybpv L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?t)|-_=>exact(Ybpf st t v Cu H)end.
Qed.
End QaF3.
Module QaF4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QJ Qao Qax QjO Qdj QkV Qx6.
Open Scope N_scope.
Definition Ybq4 f(args:list(exp 64)):=bool_decide(f=strlit "scratch_release") &&negb(YbLW args).
Definition Ybq5(p:prog 64):=match p with|Call _ f args|DecCall _ _ f args _=>Ybq4 f args||bool_decide(f=strlit "frame_mem_release" \/f=strlit "mem_init")
|_=>false end.
Example depth_release_check:forallb(YaG Ybq5 YbQl)(functions guestAst)=true/\
excludes_site Ybq5 YbQl YaY=true/\check_live false YaY=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybq6 {F}(en s:state 64 F)p args:code en=Yh ->reached YaY en p s ->YN p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros C At Here;destruct depth_release_check as(Table&Body&_).
pose proof(YaU _ _ Table _ en _ _ C Body At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change((true&&negb(YbLW args)) ||false=false)in Good;destruct args as[|x[|y tail]];try discriminate Good;destruct x;try discriminate Good;match goal with k:varkind|-_=>destruct k end;try discriminate Good;unfold YbLW in Good;destruct(bool_decide _)eqn:Eq in Good;try discriminate Good;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
End QaF4.
Module QV2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QU Qiy Qay QbI QkV Qx6 QlN Qax.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Ybq7(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init" \/f=strlit "frame_mem_alloc" \/f=strlit "frame_mem_release")|_=>false end.
Example no_frame_reset:forallb(YaG Ybq7 YbQl)(functions guestAst)=true/\
excludes_site Ybq7 YbQl YaY=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition cursor_keys:=map strlit["frame_mem_ptr";"scratch_ptr"].
Lemma Ybq8 cap g h:(forall k,List.In k cursor_keys ->FLOOKUP h k=FLOOKUP g k) ->Yd8 cap g ->Yd8 cap h.
Proof. intros Eq(fp&sp&Fp&Sp&O);exists fp,sp;rewrite !Eq by(cbn[cursor_keys List.map List.In];auto);auto. Qed.
Definition Ybq9 {F}(en:state 64 F)cap lower:=forall st shape tail,reached YaY en(DecCall mark_key shape(strlit "scratch_mark")[]tail)st ->lower<clock st ->Yd8 cap(globals st).
Lemma YbqA {F}(en:state 64 F)cap lower p s q u:code en=Yh ->Ybq9 en cap lower ->reached YaY en p s ->YbLM p s q u ->YXT(Yd8 cap)lower q u.
Proof.
intros C Prior Site(f&args&ls&sh&In&Here&Enter& ->)r t Run Ok Low Ord.
pose proof(YP _ _ C _ _ Site)as Cs;pose proof Enter as(vs&Args&Look&Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yh f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold YbLN in Ex;rewrite D in Ex;pose proof(Yb2K _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(Ybq8 cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold YazA in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k YIz)by(right;exact K).
exact(Yaz8 8 k _(All k A) (set_locals ls(dec_clock s))t tag x Cs Run). }
assert(No:f<>strlit "mem_init" /\ f<>strlit "frame_mem_alloc" /\ f<>strlit "frame_mem_release").
{ destruct no_frame_reset as(Table&Root);pose proof(YaU _ _ Table _ en _ _ C Root Site)as Clean.
clear - Here Clean. destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Ybq7]in Clean;assert(Bad:~(f=strlit "mem_init" \/f=strlit "frame_mem_alloc" \/f=strlit "frame_mem_release"))by(intro Yes;apply(proj2(bool_decide_spec _))in Yes;congruence);tauto. }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try solve[exfalso;destruct No as(A&B&D0);first[exact(A eq_refl)|exact(B eq_refl)|exact(D0 eq_refl)]].
1,2:apply(Ybq8 cap(globals s));try exact Ord;intros k[<-|[<-|[]]];refine(Yv5 _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(Yd2 _ _ _ _ _ _ _ _ YzS Look)as(n&_&N& ->).
destruct(YyZ n(set_locals ls(dec_clock s))t v Cs N Run)as(old&low&S&Fp&Above&Room&_&_&G).
destruct Ord as(fp&sp&Fg&Sg&O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as<-;rewrite Fg in Fp;injection Fp as<-;specialize(Room(proj1 O)).
exists fp,(Yqi n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(Yd2 _ _ _ _ _ _ _ _ Qay.release_lookup Look)as(w& -> &W& ->).
pose proof(Ybq6 en s p args C Site Here)as ->.
destruct(YbLn YaY en s p _ ls sh w C(proj2(proj2 depth_release_check))Site Here Enter W)as(st&shape&tail&Mark&Earlier&Frame&Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp&sp&Fg&Sg&O);rewrite Sg in Saved;injection Saved as<-.
destruct(YaCt _ _ _ s t sp v Look Run)as(G&_).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)YXR=Some(ValWord fp));rewrite Frame;exact Fg|auto].
Qed.
End QV2.
