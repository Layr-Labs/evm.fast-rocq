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
Module QUd.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import Qav.
Import string.
Import Qnx Qeg QjA Qaq QcC QH8 QU.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition Ybkv:list(exp 64):=[Var Local(strlit "dst");RField 1(Var Local(strlit "s"));RField 2(Var Local(strlit "s"))].
Definition YIk:prog 64:=Call(Some(None,None))(strlit "htab_set")Ybkv.
Definition Ybkw(xs:list(exp 64)):=match xs with|[Var Local d;RField i(Var Local x);RField j(Var Local y)] =>bool_decide(d=strlit "dst" /\ i=1/\ x=strlit "s" /\ j=2/\ y=strlit "s") |_=>false end.
Lemma Ybkx xs:Ybkw xs=true ->xs=Ybkv.
Proof.
destruct xs as[|a[|b[|c[|z zs]]]];try discriminate;destruct a;try discriminate;destruct v;try discriminate;destruct b;try discriminate;destruct b;try discriminate;destruct v;try discriminate;destruct c;try discriminate;destruct c;try discriminate;destruct v;try discriminate.
cbn[Ybkw];intro H;apply bool_decide_spec in H as[-> [-> [-> [-> ->]]]];reflexivity.
Qed.
Definition Ybky(p:prog 64):=match p with|Call(Some(None,None))f xs=>YJr f&&negb(Ybkw xs) |Call _ f _|DecCall _ _ f _ _=>YJr f|_=>false end.
Example union_set_arguments_checked:forallb(YaF Ybky Ybkq)(functions guestAst)=true/\ excludes_site Ybky Ybkq union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ybkz p args:YN p(strlit "htab_set")args ->Ybky p=false ->p=YIk/\ args=Ybkv.
Proof.
destruct p;cbn[YN];try contradiction;intros[-> ->]Safe.
- destruct o as[[[[k nm]|][h|]]|];cbn[Ybky YJr]in Safe;try discriminate Safe.
change(negb(Ybkw args)=false)in Safe.
apply negb_false_iff,Ybkx in Safe;subst;auto.
- discriminate Safe.
Qed.
Local Opaque evaluate Yi.
Theorem Ybl0 {F} (start entry:state 64 F)tab:code start=Yi ->Ya start(strlit "dst")tab ->reached union_body start setter entry ->exists caller key val,reached union_body start YIk caller/\ Ya entry(strlit "t")tab/\Ya entry(strlit "key")key/\Ya entry(strlit "value")val/\ eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\ Yj entry=Yj caller.
Proof.
intros Code Dst Reach.
destruct(Ygi YGs(fun _=>false)YJr(proj1 setter_incoming_checked) (proj2 setter_incoming_checked)union_body start entry setter Code eq_refl eq_refl Reach eq_refl)as(site&caller&At&Edge& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
destruct(Ybkz site args Here(YaU _ _(proj1 union_set_arguments_checked)_ _ _ _ Code(proj2 union_set_arguments_checked)At))as[-> ->].
pose proof(Ybkn Ybko Ybkq(strlit "dst")union_body start(proj1 union_local_checked)Code(proj2 union_local_checked)_ _ At eq_refl)as Pres.
destruct Enter as(vals&Args&Lookup&Clock);rewrite(YJ _ _ Code _ _ At)in Lookup.
destruct(Y2K vals ls rt Lookup)as(d&key&val& -> &T&K&V).
assert(D:eval caller(Var Local(strlit "dst"))=Some(ValWord tab)).
{ change(FLOOKUP(locals caller)(strlit "dst")=Some(ValWord tab));rewrite Pres;exact Dst. }
cbn[Ybkv extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval caller(RField 1(Var Local(strlit "s"))))eqn:Key;[|discriminate Args].
destruct(eval caller(RField 2(Var Local(strlit "s"))))eqn:Val;[|discriminate Args].
cbn in Args;injection Args as<- -> ->. exists caller,key,val;repeat split;assumption.
Qed.
End QUd.
Module QaDt.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import Qav.
Import string.
Import Qeg QcC QaX QG QaW QY.
Fixpoint scope_route(ds:list lexical_edge)(mark:prog 64->bool)(scope:prog 64):Prop:=match ds with[]=>True|_::rest=>let m:=YJ9 rest mark in excludes_site(Yip m(Yjw m))(fun _=>true)scope=true/\m scope=false/\ scope_route rest mark scope end.
Theorem Ybl1 {F} ds mark body goal scope(initial start last:state 64 F):unique_route ds mark body goal ->scope_route ds mark scope ->code initial=Yi ->reached QG.entry_call initial scope start ->reached scope start goal last ->exists entry,reached scope start body entry/\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H Scope C Enter R.
- destruct H as[->_];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route]in H;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(((D&P) &Only&_&_) &Tail).
destruct Scope as(Allowed&Off&Rest).
destruct(IH b Tail Rest C Enter R)as(u&At&Steps).
pose proof(YJ _ _ C _ _ Enter)as Code.
destruct(Ygi _ _ _ D P scope start u b Code Allowed Off At(YbRB _ _ _ _ Tail))as(parent&x&Site&Run& [Match|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Enter Site)Match)as In.
rewrite Only in In;destruct In as[<-|[]]. exists x;split;[exact Site|exists b,u;auto].
Qed.
End QaDt.
Module QaDu.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import string.
Import Qeg QjA QUd QaX QG.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Definition YBd:=match Yh guestFn_htab_union_into with|Dec _ _ _(Dec _ _ _(Seq(While _ b)_))=>b|_=>Skip end.
Definition Ybl2:=[binding_tail;seq_first;conditional_yes].
Definition Ybl3(p:prog 64):=match p with|Call(Some(None,None))f args=>YJr f&&Ybkw args|_=>false end.
Example item_write_route:unique_route Ybl2 Ybl3 YBd YIk.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YMH:=match YBd with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition item_if:=match YMH with Seq b _=>b|_=>Skip end.
Definition item_guard:=match item_if with If g _ _=>g|_=>Const(n2w 0)end.
Definition Ybl4:=match YMH with Seq _ a=>a|_=>Skip end.
Lemma Ybl5:YBd=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item") [Var Local(strlit "src");Var Local(strlit "i")]YMH.
Proof. reflexivity. Qed.
Lemma Ybl6:YMH=Seq item_if Ybl4.
Proof. reflexivity. Qed.
Lemma guard_shape:item_if=If item_guard YIk Skip.
Proof. reflexivity. Qed.
Example item_decl:FLOOKUP Yi(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(item_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import QaDt.
Theorem Ybl7 {F} scope(initial start caller:state 64 F)key:code initial=Yi ->reached QG.entry_call initial scope start ->scope_route Ybl2 Ybl3 scope ->reached scope start YIk caller ->eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) ->exists x entry finish ret, (exists ls rt,QJ.entry_call x(strlit "htab_item") [Var Local(strlit "src");Var Local(strlit "i")]item_body ls rt/\ entry=set_locals ls(dec_clock x)) /\ reached scope start YBd x/\ reached scope start item_body entry/\ evaluate(item_body,entry)=(Some(panSem.Return ret),finish) /\ caller=set_var(strlit "s")ret(set_locals(locals x)finish) /\ (exists flag,eval caller item_guard=Some(ValWord flag) /\ flag<>n2w 0).
Proof.
intros C0 Entered Scope At Key;pose proof(YJ _ _ C0 _ _ Entered)as Code.
destruct(Ybl1 _ _ _ _ _ _ _ _ item_write_route Scope C0 Entered At)as(x&X&p&y&A&Bind&q&z&B&SeqStep&u&last&C&IfStep&Id&End).
change(Some YMH=Some p)in A;injection A as<-.
change(Some item_if=Some q)in B;injection B as<-.
change(Some YIk=Some u)in C;injection C as<-;subst last.
rewrite guard_shape in IfStep;inversion IfStep;subst.
rewrite Ybl6 in SeqStep;inversion SeqStep;subst.
rewrite Ybl5 in Bind;inversion Bind;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YJ _ _ Code _ _ X),item_decl in Look;destruct(_&&_)%bool in Look;discriminate Look end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as Enter;destruct H as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YJ _ _ Code _ _ X),item_decl in Look;destruct(_&&_)%bool in Look;[injection Look as Eq EqLs EqSh;subst body|discriminate Look]end.
exists x,(set_locals ls(dec_clock x)),u,val;split;[do 2 eexists;split;[exact Enter|reflexivity]|].
split;[exact X|split;[eapply reached_child;[exact X|rewrite Ybl5;eapply bound_run;exact Enter]|]].
split;[exact H9|split;[reflexivity|exists w;split;[exact H5|]]].
intro Z;subst w;discriminate H4.
Qed.
End QaDu.
Module QaDv.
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
Import QU QN QT Qab QeM QaL Qbe QsX Qa1 Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Definition Ybl8:=match item_body with Seq _ q=>q|_=>Skip end.
Definition Ybl9:exp 64:=Op Add[Ye3 48;Panop Mul[Var Local(strlit "ordinal");Const(n2w 8)]].
Lemma YblA {F} (s:state 64 F)tab ord index leaf:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yao s tab 48 ord ->memory s(YfR ord index)=Word leaf ->forall v,eval s(panLang.Load One Ybl9)=Some v ->v=ValWord leaf.
Proof.
intros T I[D O]Cell v L.
pose proof(Ydt s tab 48 ord T D O)as Read.
assert(A:eval s Ybl9=Some(ValWord(YfR ord index))).
{ unfold Ybl9;cbn[eval extra.OPT_MMAP];rewrite Read,I.
change(Some(ValWord(ord+((index*n2w 8)+n2w 0))%w)=Some(ValWord(YfR ord index)));rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f is_wf_shape]in L.
destruct(classical_dec _)in L;[rewrite Cell in L;injection L as<-;reflexivity|discriminate L].
Qed.
Theorem YblB {F} (s t:state 64 F)tab keys stride ord index leaf ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yao s tab 32 keys ->Yao s tab 8 stride ->Yao s tab 48 ord ->memory s(YfR ord index)=Word leaf ->evaluate(Ybl8,s)=(Some(panSem.Return ret),t) ->exists v,ret=panSem.RStruct[ValWord(n2w 1);ValWord(keys+leaf*stride)%w;v].
Proof.
intros T I[KD KC] [SD SC]O Cell Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vl&u&L&E& ->).
change(eval s(panLang.Load One Ybl9)=Some vl)in L.
pose proof(YblA _ _ _ _ _ T I O Cell vl L)as ->.
set(a:=set_var(strlit "leaf")(ValWord leaf)s)in*.
assert(Ta:Ya a(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ E)as(vs&u2&S&E2& ->).
change(eval a(Ye3 8)=Some vs)in S.
rewrite(Ydt a tab 8 stride Ta SD SC)in S;injection S as<-.
set(b:=set_var(strlit "stride")(ValWord stride)a)in*.
assert(Tb:Ya b(strlit "t")tab)by(apply Yat;[discriminate|exact Ta]).
assert(Lb:Ya b(strlit "leaf")leaf)by(apply Yat;[discriminate|apply YaT]).
assert(Sb:Ya b(strlit "stride")stride)by apply YaT.
destruct(returned_decl _ _ _ _ _ _ _ E2)as(vk&u3&K&E3& ->).
change(eval b(Op Add[Ye3 32;Panop Mul[Var Local(strlit "leaf");Var Local(strlit "stride")]])=Some vk)in K.
cbn[eval extra.OPT_MMAP]in K;rewrite(Ydt b tab 32 keys Tb KD KC),Lb,Sb in K.
change(Some(ValWord(keys+((leaf*stride)+n2w 0))%w)=Some vk)in K;rewrite(proj1 WORD_ADD_0)in K;injection K as<-.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(v&u4&V&R& ->).
rewrite evaluate_eqn in R;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_)in R;[injection R as<- _|discriminate R].
exists v;reflexivity.
Qed.
Definition YblC:=Cmp NotLower(Var Local(strlit "ordinal")) (Ye3 24).
Definition empty_item:panSem.v 64:=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)].
Definition YblD:prog 64:=panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)]).
Theorem YblE {F} (s t:state 64 F)tab index count ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yao s tab 24 count ->evaluate(item_body,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/ (w2n index<w2n count/\evaluate(Ybl8,s)=(Some(panSem.Return ret),t)).
Proof.
intros T I[D C]E;change(evaluate(Seq(If YblC YblD Skip)Ybl8,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
unfold YblC in E;cbn[evaluate_body eval]in E;rewrite I,(Ydt _ _ _ _ T D C)in E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n index)(w2n count))as[In|Out];cbn[negb]in E.
- change(evaluate(Ybl8,s)=(Some(panSem.Return ret),t))in E||idtac.
rewrite ?(evaluate_eqn Skip)in E;right;auto.
- change(evaluate(YblD,s)=(Some(panSem.Return ret),t))in E||idtac.
rewrite ?(evaluate_eqn YblD)in E;cbn[YblD evaluate_body eval extra.OPT_MMAP]in E.
change((Some(panSem.Return empty_item),empty_locals s)=(Some(panSem.Return ret),t))in E.
injection E as<- _;left;reflexivity.
Qed.
End QaDv.
Module Qoj.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import Qav.
Import string.
Import Qnx Qeg QjA QH8 QU.
Import list.
Import asm.
Import QbL QaDu QaDt QUd QG QaDv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YblF(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "htab_item")|_=>false end.
Example item_scope_layout:scope_route Ybl2 Ybl3 union_body/\ forallb(YaF YblF Ybkq)(functions guestAst)=true/\ local_path_check(strlit "src")Ybkq union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma YblG {F} (x:state 64 F)ls rt src:code x=Yi ->Ya x(strlit "src")src ->QJ.entry_call x(strlit "htab_item") [Var Local(strlit "src");Var Local(strlit "i")]item_body ls rt ->exists i,FLOOKUP ls(strlit "t")=Some(ValWord src) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C Src(vals&Args&Look&Clock);cbn[extra.OPT_MMAP eval]in Args;rewrite Src in Args.
destruct(FLOOKUP(locals x)(strlit "i"))as[v|]eqn:Idx in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_&&_)%bool eqn:Good in Look;[|discriminate Look].
injection Look as<- <-;apply andb_true_iff in Good as(_&Sh);apply bool_decide_spec in Sh.
inversion Sh;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of v|- _=>destruct(YfD v(eq_sym H))as(i& ->)end.
eexists;split;reflexivity.
Qed.
End Qoj.
Module QnE.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import string.
Import Qnx Qeg QjA QH8 QU.
Import list.
Import asm.
Import QbL QaDu QUd QG QaDv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qoj QeM QaL.
Local Opaque evaluate Yi.
Definition YblH {F} (s:state 64 F)tab(accept:word 64 ->Prop) :=exists count,Yao s tab 24 count/\ forall index,w2n index<w2n count ->exists keys stride ord leaf,Yao s tab 32 keys/\Yao s tab 8 stride/\ Yao s tab 48 ord/\memory s(YfR ord index)=Word leaf/\accept(keys+leaf*stride)%w.
Theorem YblI {F}(s t:state 64 F)tab index accept ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->YblH s tab accept ->evaluate(item_body,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;value] /\ accept key.
Proof.
intros T I(count&C&Rows)Run;destruct(YblE _ _ _ _ _ _ T I C Run)as[E|(In&Body)]; [now left|right]. destruct(Rows index In)as(keys&stride&ord&leaf&K&S&O&Read&Fits).
destruct(YblB _ _ _ _ _ _ _ _ _ T I K S O Read Body)as(v&E).
do 2 eexists;split;[exact E|exact Fits].
Qed.
Theorem YblJ {F}(initial start entry:state 64 F)src dst accept:code initial=Yi ->reached QG.entry_call initial union_body start ->Ya start(strlit "src")src ->Ya start(strlit "dst")dst ->reached union_body start setter entry ->YblH entry src accept ->exists key value,Ya entry(strlit "t")dst/\Ya entry(strlit "key")key/\ Ya entry(strlit "value")value/\ accept key.
Proof.
intros C Scope Src Dst At Placed;pose proof(YJ _ _ C _ _ Scope)as Code.
destruct(Ybl0 start entry dst Code Dst At)as(caller&key&value&Site&T&K&V&Project&Frame).
destruct(Ybl7 _ initial start caller key C Scope(proj1 item_scope_layout)Site Project)as(x&en&finish&ret& (ls&rt&Enter& ->) &X&En&Run& -> &flag&Flag&Nonzero).
pose proof(Ybkn YblF Ybkq(strlit "src")union_body start(proj1(proj2 item_scope_layout))Code(proj2(proj2 item_scope_layout))YBd x X eq_refl)as Eq.
assert(Sx:Ya x(strlit "src")src)by(unfold Ya;rewrite Eq;exact Src).
destruct(YblG x ls rt src(YJ _ _ Code _ _ X)Sx Enter)as(i&Tab&Ord).
pose proof(YCa(fun s:state 64 F=>s)(fun _=>false)ltac:(intros f H;discriminate H)item_body eq_refl _ _ _(YJ _ _ Code _ _ En)Run)as Fr.
assert(P:YblH(set_locals ls(dec_clock x))src accept).
{ change(YblH(Yj(set_locals ls(dec_clock x)))src accept).
change(YblH(Yj entry)src accept)in Placed.
rewrite Frame in Placed;change(YblH(Yj finish)src accept)in Placed.
rewrite<-Fr;exact Placed. }
destruct(YblI(set_locals ls(dec_clock x))finish src i accept ret Tab Ord P Run)as[->|(other&v& -> &Fits)].
- change(eval(set_var(strlit "s")empty_item(set_locals(locals x)finish)) (Cmp NotEqual(RField 0(Var Local(strlit "s"))) (panLang.Const(n2w 0)))=Some(ValWord flag))in Flag;cbn[eval set_var set_locals locals empty_item]in Flag;rewrite FLOOKUP_UPDATE in Flag.
injection Flag as<-;exfalso;apply Nonzero;reflexivity.
- cbn[eval set_var set_locals locals]in Project;rewrite FLOOKUP_UPDATE in Project;injection Project as<-.
exists other,value;repeat split;assumption.
Qed.
End QnE.
Module QaDw.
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
Import QN QT QU QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG.
Import Qhl Qgv QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Section Union.
Context {F:Type} (initial start:state 64 F) (src dst:word 64).
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")src.
Hypothesis Dst:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
End Union.
End QaDw.
Module QaDx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdL QZ.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import QU Qsv Qek QZ Qh5 Qad QN QT Qa6 Qao Qbb QoE Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import QoE QeM QkN QaBX QaBY.
Theorem YblK {F} (s t:state 64 F)tab heap old cap stride:code s=Yi ->Ya s(strlit "t")tab ->YZP s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yl s tab 48=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->Yi9 cap stride ->YjM cap stride ->evaluate(Yt2,s)=(None,t) ->exists nodes,Yl t tab 48=Word nodes/\aligned 3 nodes/\w2n heap<=w2n nodes/\ forall i,w2n i<=cap ->memory t(YfR nodes i)=memory s(YfR old i).
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Old Al Lo Hi Fit Large E;unfold Yt2 in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(Ybae entry u tab heap old cap stride _ C eq_refl Hp Low Lim D Cap Ds S Old Al Lo Hi Fit Large R).
Qed.
Lemma YblL {F} (s t:state 64 F)tab heap cap stride:code s=Yi ->Ya s(strlit "t")tab ->YZP s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yi9 cap stride ->YjM cap stride ->evaluate(Yt2,s)=(None,t) ->Yl t tab 56=Yl s tab 56.
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Fit Large E;unfold Yt2 in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(Ybaf entry u tab heap cap stride 56 _ eq_refl C eq_refl Hp Low Lim D Cap Ds S Fit Large R).
Qed.
End QaDx.
Module QaDy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qa1 Qil QdL QZ QcG.
Import asm.
Import Qmk Qe2 Qbe QaR QfR Qqm QJ.
Import alignment.
Import QU Qsv Qek Qil QZ Qae Qh5 Qaa Qad Qa1 QaA QN QT QsX Qa6 Qbe QaZ Qao Qbb QoE QaBP Qe2 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaBP.
Import Parameters SourceSemantics.
Import Qae Qaa QoE QeM QaL QkN Qes QpB QaB4 QaDi QaBP QaDx Qmw.
Theorem YblM {F} (s t:state 64 F)tab heap old order idx cap stride ret:code s=Yi ->YmX tab old order cap ->Yl s tab 40=Word old ->Yl s tab 48=Word order ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists nodes ord,Yl t tab 40=Word nodes/\Yl t tab 48=Word ord/\ aligned 3 nodes/\aligned 3 ord/\w2n heap<=w2n nodes/\YmX tab nodes ord(2*cap) /\ Yl t tab 56=Yl s tab 56/\ (forall i lane,w2n i<=cap ->lane<4 ->memory t(Yb1 nodes i(n2w(8*lane)))=memory s(Yb1 old i(n2w(8*lane)))) /\forall j,w2n j<=cap ->memory t(YfR ord j)=memory s(YfR order j).
Proof.
intros Code R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run.
pose proof R as(Lo&NR&OR);assert(Low:w2n tab+88<=w2n heap)by lia.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt idx);lia).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite Yabf in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydt _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YGF=Some(ValWord(n2w 0)))by(unfold one;cbn[YGF eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye3 64)=Some n)in Read;rewrite(Ydt _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdA _ _ _ _ _(fun a b r R=>QcG.YiD(If Yy5 Yt2 panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:YZP two tab heap cap stride)by(unfold YZP;auto).
assert(Test:eval two Yy5=Some(ValWord(n2w 1))).
{ unfold Yy5;cbn[eval];rewrite(Ydt two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaT;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yt2,two)=(None,u))in Guard.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YyH _ _ _ _ Guard));exact T2).
pose proof(YacB two u tab heap cap stride 64 ltac:(auto)Code T2 H Low Lim Fit Large Guard)as K.
change(Yl u tab 64=Yl two tab 64)in K.
assert(Slot:Yao u tab 64 idx)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(YbYy two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(((nodes&ord&R2&_&_&_&NP&OP) &_) &_).
destruct(Ybk3 two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia)Fit Large Guard)as(copied&Ptr&AN&Above&Copy).
destruct(YblK two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia)ltac:(lia)Fit Large Guard)as(slots&OPtr&AOrd&_&OrdCopy).
rewrite NP in Ptr;injection Ptr as<-;rewrite OP in OPtr;injection OPtr as<-.
pose proof R2 as(Lo2&NR2&OR2).
pose proof(Ybk2 u finish tab idx ret Tu Slot End)as Keep.
assert(Header:forall f,f<64 ->Yl finish tab f=Yl u tab f).
{ intros f SmallF;unfold Yl;apply Keep;intro Eq;apply YdC in Eq;[lia|change(f<18446744073709551616);lia|reflexivity]. }
exists nodes,ord;split;[change(Yl finish tab 40=Word nodes);rewrite Header by lia;exact NP|].
split;[change(Yl finish tab 48=Word ord);rewrite Header by lia;exact OP|].
split;[exact AN|split;[exact AOrd|split;[exact Above|split;[exact R2|]]]].
split;[change(Yl finish tab 56=Yl two tab 56);rewrite Header by lia;exact(YblL two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)|split].
- intros i lane I L;change(memory finish(Yb1 nodes i(n2w(8*lane)))=memory two(Yb1 old i(n2w(8*lane)))).
rewrite Keep;[exact(Copy i lane I L)|intro Eq;apply(f_equal w2n)in Eq;rewrite YbaE,!Yo in Eq by(pose proof(w2n_lt ord);lia);lia].
- intros j J;change(memory finish(YfR ord j)=memory two(YfR order j)).
rewrite Keep;[exact(OrdCopy j J)|intro Eq;apply(f_equal w2n)in Eq;rewrite(YOJ ord j(2*cap)OR2 ltac:(lia)),Yo in Eq by(pose proof(w2n_lt nodes);lia);lia].
Qed.
End QaDy.
Module QaDz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab QdL QZ.
Import asm.
Import Qmk Qe2 Qbe QQ QaR QfR Qqm QJ.
Import alignment.
Import QQ QZ Qae Qh5 Qaa Qad QN QT Qa6 Qbe QaZ Qao Qbb QaBP Qe2 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaBP.
Import Parameters SourceSemantics.
Import QGg QaBU Qae Qlj QQ Qaa Q8C QeM Q4d Q38.
Theorem YblN {F} (s t:state 64 F)tab old prior nodes order root bytes pos nl cap live tag p n d:mapped t ->sourceBase<=w2n nodes ->aligned 3 nodes ->YmX tab nodes order(2*cap) ->memaddrs t=memaddrs s ->Yl t tab 56=Yl s tab 56 -> (forall i k,w2n i<=cap ->k<4 ->memory t(Yb1 nodes i(n2w(8*k)))=memory s(Yb1 old i(n2w(8*k)))) -> (forall j,w2n j<=cap ->memory t(YfR order j)=memory s(YfR prior j)) ->w2n nl<=cap ->w2n(pos+n2w 1)%w<=cap ->YKq s tab old prior root bytes pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->YKq t tab nodes order root bytes pos nl(2*cap)live tag/\insertion_parent live tag(Yl2 t nodes)root d p n.
Proof.
intros M Base Al(Lo&NR&OR)Dom H Copy OC BL Count((D&Root) &Tree& (Tag&DT) &Back&Entries)Par.
change(w2n Yy)with 2952790016 in OR;pose proof Tree as(_&_&B&_).
assert(Domain:forall i k,w2n i<=cap ->k<4 ->memaddrs t(Yb1 nodes i(n2w(8*k)))).
{ intros i k Ix K;rewrite(proj2 M);apply Y5G;rewrite YbaE.
- rewrite Yo by(pose proof(w2n_lt order);lia);lia.
- rewrite Yo by(pose proof(w2n_lt order);lia);change(w2n nodes+8*(4*w2n i+k)<2952790016);lia.
- apply aligned_iff;rewrite Yo by(pose proof(w2n_lt order);lia).
apply aligned_iff in Al;change(w2n nodes mod 8=0)in Al;change((w2n nodes+8*(4*w2n i+k))mod 8=0);lia. }
assert(Tr:YKl t nodes root(bytes*n2w 8)%w cap live tag).
{ apply(YbaP s t old nodes root _ cap live tag Tree).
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
+split;[split;[unfold YfQ;change 24 with(8*3);rewrite Copy by lia;exact Tag|exact(Domain nl 3 BL ltac:(lia))]|].
split;[unfold YfQ;change 16 with(8*2);rewrite Copy by lia;exact Back|].
intros j J;destruct(Entries j J)as(i&Val&L);exists i;split;[rewrite OC by lia;exact Val|exact L].
- destruct Par as[R|(V&Cut&Edge)];[left;exact R|right;split;[exact V|split;[exact Cut|]]].
pose proof(Copy p 1(B p V)ltac:(lia))as Left;pose proof(Copy p 2(B p V)ltac:(lia))as Right.
change(8*1)with 8 in Left;change(8*2)with 16 in Right;unfold Yl2,YfQ in*;rewrite Left,Right;exact Edge.
Qed.
End QaDz.
Module QaE0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdL.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qek QQ Qae Qh5 Qad QN QT Qa6 Qao Qbb QoE Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QoE Qes QaB4 QqH QdN QaDy QaDz Q8C Q4d Q38.
Theorem YblO {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->YKq s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,YdQ t tab heap nodes ord count size stride(2*cap) /\ YKq t tab nodes ord root(n2w size)pos nl(2*cap)live tag/\insertion_parent live tag(Yl2 t nodes)root d p n.
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End[Greater Bound]BL Fit Large Run.
destruct Lay as(R&KLo&KEnd&P&Width&Len&Str&K&N&Count&O).
pose proof R as(Lo&NR&OR).
destruct(YblM s t tab heap old order idx cap stride ret(proj1 M)R(proj2 N) (proj2 O)T Head Hp Lim Al AO End Greater Fit Large Run)as(nn&oo&PN&PO&AN&_&Above&R2&Root&Copy&OC).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(YblN s t tab old order nn oo root(n2w size)pos nl cap live tag p n d(YI _ _ _ _ Run M)ltac:(lia)AN R2 Dom Root Copy OC BL P Stage Par)as(Stage2&Par2).
assert(Slots:Yacf s tab size count).
{ split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]. }
change(w2n Yy)with 2952790016 in Lim.
destruct(YbZ0 s t tab heap idx size stride count cap ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Slots(conj Greater Bound)ltac:(lia)Width ltac:(change(dimword 64)with 18446744073709551616;nia)Run)as(nodes&ord&stop&Layout&_).
pose proof Layout as(_&_&_&_&_&_&_&_& [_ Node] &_& [_ Order]).
rewrite Node in PN;injection PN as<-;rewrite Order in PO;injection PO as<-.
split;[exact(proj1(YacJ s t tab heap idx cap stride ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run))|exists nodes,ord;auto].
Qed.
End QaE0.
Module QaE1.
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
Import Qh5 QN QT Qa6 Qao Qbb Qgn QdL.
Import Q6L Qh3 Qab.
Import Q8y Qna Qo2 QaCC.
Lemma YblP {F G}(s:state 64 F)(t:state 64 G)old nodes bits live tag stored copied n witness d nl key side:YqH s old bits live tag ->YqH t nodes bits live tag ->live n ->w2n d<w2n bits ->link_frame s t old nodes bits live tag -> (forall i q,(live i \/i=nl) ->w2n q<w2n bits ->Yc6 t(copied i)q=Yc6 s(stored i)q) ->Yc6 t key d=Yc6 s key d ->YUV s old bits live tag stored n witness d nl key side ->YUV t nodes bits live tag copied n witness d nl key side.
Proof.
intros Old New Sub Small Links Stable External(Facts&Query&Copied&Prior).
pose proof(Ybbx s t old nodes bits live tag stored copied n witness d side Old New Sub Small Links(fun i q L _ B=>Stable i q(or_introl L)B)Facts)as Part.
destruct Facts as(Path&_).
assert(Witness:live witness)by(exact(proj1(YbbR s s old old bits live tag Old n witness ltac:(intros i b _ _;reflexivity)Path Sub))).
split;[exact Part|split;[exact(eq_trans External Query)|split]].
- rewrite(Stable nl d(or_intror eq_refl)Small);exact Copied.
- intros q Before;rewrite(Stable nl q(or_intror eq_refl)ltac:(lia)),(Stable witness q(or_introl Witness)ltac:(lia));exact(Prior q Before).
Qed.
End QaE1.
Module QaE2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qa1 Qil QdL QZ QcG.
Import asm.
Import Qmk Qbe QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qsv Qek QQ Qil QZ Qae Qh5 Qaa Qad Qa1 QaA QN QT QsX Qa6 Qbe QaZ Qao Qbb QoE Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ Qaa QoE QaL QkN Qes QpB QaB4 QaDi Q7U Qm0 QaDg QaAx Qna.
Lemma YblQ(tab heap nodes:word 64)cap stride size(i q:word 64):w2n tab+88<=w2n heap ->w2n heap+(2*cap+1)*stride<=w2n nodes ->size<=stride ->w2n i<=cap ->w2n q<size*8 ->byte_align(slot_address heap i stride+n2w(w2n q/8))%w<>(tab+n2w 64)%w.
Proof.
intros Low End Width Bound Q Eq;set(j:=w2n q/8)in*;assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(P:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Bound).
pose proof(w2n_lt nodes)as Limit.
assert(Slot:w2n(slot_address heap i stride)=w2n heap+w2n i*stride)by(unfold slot_address;apply YAb;nia).
apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n(slot_address heap i stride+n2w j)%w)with(w2n(byte_offset(slot_address heap i stride)j))in Eq.
rewrite YAb in Eq by nia;rewrite Slot,(Yo tab 64)in Eq by lia;change((w2n heap+w2n i*stride+j)/8*8=w2n tab+64)in Eq;lia.
Qed.
Lemma YblR {F}(s t:state 64 F)tab heap keys cap stride lanes size:stride=8*lanes ->size<=stride ->mapped s ->Ya s(strlit "t")tab ->YZP s tab heap cap stride ->sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->w2n heap<=w2n Yy ->aligned 3 keys ->aligned 3 heap ->Yl s tab 32=Word keys ->Yi9 cap stride ->YjM cap stride ->evaluate(Yt2,s)=(None,t) ->forall i q,w2n i<=cap ->w2n q<size*8 ->Yc6 t(slot_address heap i stride)q=Yc6 s(slot_address keys i stride)q.
Proof.
intros Str Width M T(Hp&Dc&Cap&Ds&St)Base Low SrcEnd Lim Ak Ah Keys Fit Large E;pose proof(proj1 M)as Code.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
exact(Ybjy en mid tab heap keys cap stride lanes size ret Str Width M eq_refl Hp Base Low SrcEnd Lim Ak Ah Dc Cap Ds St Keys Fit Large Body).
Qed.
Theorem YblS {F}(s t:state 64 F)tab heap keys idx cap stride lanes size ret:stride=8*lanes ->size<=stride ->mapped s ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->w2n heap<=w2n Yy ->aligned 3 keys ->aligned 3 heap ->Yl s tab 32=Word keys ->cap<w2n idx ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->forall i q,w2n i<=cap ->w2n q<size*8 ->Yc6 t(slot_address heap i stride)q=Yc6 s(slot_address keys i stride)q.
Proof.
intros Str Width M T Head Hp Base Header SrcEnd Lim Ak Ah Keys Grow Fit Large Run;pose proof(proj1 M)as Code.
assert(Low:w2n tab+88<=w2n heap)by lia;assert(Small:cap<dimword 64)by(pose proof(w2n_lt idx);lia).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite Yabf in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydt _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YGF=Some(ValWord(n2w 0)))by(unfold one;cbn[YGF eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye3 64)=Some n)in Read;rewrite(Ydt _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdA _ _ _ _ _(fun a b r R=>QcG.YiD(If Yy5 Yt2 panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:YZP two tab heap cap stride)by(unfold YZP;auto).
assert(Test:eval two Yy5=Some(ValWord(n2w 1))).
{ unfold Yy5;cbn[eval];rewrite(Ydt two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaT;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yt2,two)=(None,u))in Guard.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YyH _ _ _ _ Guard));exact T2).
pose proof(YacB two u tab heap cap stride 64 ltac:(auto)Code T2 H Low Lim Fit Large Guard)as K.
change(Yl u tab 64=Yl two tab 64)in K.
assert(Slot:Yao u tab 64 idx)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(YbYy two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(((nodes&ord&_&_&KeyEnd&_) &_) &_).
pose proof(YblR two u tab heap keys cap stride lanes size Str Width M T2 H Base Header SrcEnd Lim Ak Ah Keys Fit Large Guard)as Copied.
intros i q I Q;transitivity(Yc6 u(slot_address heap i stride)q);[|exact(Copied i q I Q)].
change(Yc6 finish(slot_address heap i stride)q=Yc6 u(slot_address heap i stride)q).
unfold Yc6;f_equal;apply(YbYb _ _ _ _ _ End);apply(Ybk2 u finish tab idx ret Tu Slot End).
apply(YblQ tab heap nodes cap stride size i q Low KeyEnd Width I Q).
Qed.
End QaE2.
Module Qcw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import QU Qek Qae Qh5 Qaa Qad QN QT Qa6 QaZ Qao Qbb QoE Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae Qaa QoE Qes Qna QaAx Q7U QaP QaDk QaDj QGk.
Definition YcM(key:word 64)(size:N):footprint:=fun a=>exists j,j<size/\a=byte_align(byte_offset key j).
Definition YblT(tab heap key:word 64)(size:N):=forall a,YcM key size a ->w2n a+8<=w2n heap/\YwA a tab 88.
Lemma YoB key size j:w2n key+size<=dimword 64 ->j<size ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8.
Proof. intros;unfold byte_align;rewrite w2n_align,YAb by lia;reflexivity. Qed.
Lemma YblU(tab heap key:word 64)size:w2n key+size+7<=w2n tab ->w2n tab<=w2n heap ->YblT tab heap key size.
Proof.
intros B H a(j&J& ->);rewrite(YoB key size j)by(pose proof(w2n_lt tab);lia).
unfold YwA;rewrite(YoB key size j)by(pose proof(w2n_lt tab);lia).
split;[lia|left;lia].
Qed.
Lemma YblV {F}(s t:state 64 F)tab heap cap stride next ret key size d:code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->YblT tab heap key size ->w2n d/8<size ->Yc6 t key d=Yc6 s key d.
Proof.
intros C T Head Hp Room Limit Small Fit Large Run Foot J.
unfold Yc6;f_equal;apply(YbYb _ _ _ _ _ Run).
apply(Ybk7 s t tab heap cap stride next ret C T Head Hp Room Limit Small Fit Large Run).
all:destruct(Foot(byte_align(byte_offset key(w2n d/8)))(ex_intro _(w2n d/8)(conj J eq_refl)))as(Below&Apart).
- exact Below.
- intros off O Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(unfold YHn in O;pose proof(w2n_lt heap);intuition subst;lia).
unfold YHn in O;unfold YwA in Apart;change(w2n(byte_align(byte_offset key(w2n d/8)))=w2n tab+off)in Eq;intuition subst;lia.
Qed.
End Qcw.
Module Qg9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdL.
Import asm.
Import Qmk Qe2 QQ QaR QfR Qqm QJ.
Import alignment.
Import QU QQ Qae Qh5 Qaa QN QT Qa6 QaZ Qao Qbb Qe2 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ Qaa QeM Qes QdN Qna QaAx Q7U QaP QGk Qmw Qcw QaDd.
Definition YRw(tab keys nodes ord:word 64)cap stride key size:= (w2n key+size<=w2n keys \/w2n keys+(cap+1)*stride<=w2n key) /\ forall a,YcM key size a ->YwA a tab 88/\YwA a keys((cap+1)*stride) /\ YwA a nodes((cap+1)*32) /\YwA a ord((cap+1)*8).
Lemma YblW {F}(s:state 64 F)tab keys nodes ord pos size stride cap key:YdQ s tab keys nodes ord pos size stride cap ->YblT tab keys key size ->w2n key+size<=w2n keys ->YRw tab keys nodes ord cap stride key size.
Proof.
intros((Low&NR&OR) &K&KR&_)Foot End;split;[left;exact End|].
intros a Read;destruct(Foot a Read)as(B&H);split;[exact H|].
split;[left;lia|split;left;lia].
Qed.
Lemma YblX tab keys nodes ord cap stride key size:YmX tab nodes ord cap ->YRw tab keys nodes ord cap stride key size ->forall j,j<size ->let a:=byte_align(byte_offset key j)in YwA a keys((cap+1)*stride) /\YbYZ tab nodes cap a/\ forall i,w2n i<=cap ->a<>YfR ord i.
Proof.
intros R(_&All)j J a;destruct(All a(ex_intro _ j(conj J eq_refl)))as(H&K&N&O).
pose proof R as(Low&NR&OR);split;[exact K|split;[split|]].
- intros off B E;apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(w2n_lt nodes);lia);destruct H;lia.
- intros i off I B E;apply(f_equal w2n)in E;assert(S:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(Ysb nodes i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)I ltac:(lia)),S in E;destruct N;lia.
- intros i I E;apply(f_equal w2n)in E;rewrite(YOJ _ _ _ OR I)in E;destruct O;lia.
Qed.
Theorem YblY {F}(s t:state 64 F)tab next size stride keys nodes ord pos cap value key ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdQ s tab keys nodes ord pos size stride cap ->YRw tab keys nodes ord cap stride key size ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall d,w2n d<size*8 ->Yc6 t key d=Yc6 s key d.
Proof.
intros M T V Head Bound Pos Layout Apart Run d Width.
set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YblX tab keys nodes ord cap stride key size(proj1 Layout)Apart j J)as(K& (H&N) &O).
pose proof Layout as(_&_&_&_&W&_).
unfold Yc6;fold j;f_equal;apply(YbYb _ _ _ _ _ Run).
apply(Ybjt s t tab next size stride keys nodes ord pos cap value ret M T V Head Bound Pos Layout Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n(byte_align(byte_offset key j))).
destruct K as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Bound);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- intros(off&In&Eq);apply(N next off Bound ltac:(cbn[List.In]in In;lia));exact Eq.
- apply O;lia.
- apply H;lia.
- apply H;lia.
Qed.
End Qg9.
Module QaE3.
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
Import Qh5 Qad QsX Qa6 QaZ Qao Qbb Qgn Qes Qzu Qe2 Qs1 QdL.
Import Qlj Q6L QkS QQe QDv Q9l QQS Q5W QnP Q4d Q38.
Import alignment.
Import Qna QaCC Qo2 Qm0 Q7U QaAx QaCG Q8C QPQ QaBi Q8y Qli QaE1 QSW QaCE QaCF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdN QaCH QaBE QaCK QaCQ Qg9.
Theorem YblZ {F}(s t:state 64 F)tab keys nodes order size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YzT s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->YKq s tab nodes order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->live n ->w2n d<w2n bits ->YUV s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YRw tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "n")ni ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->evaluate(Y5O,s)=(Some(panSem.Return ret),t) ->ret=ValWord ni/\Ybc2 t tab keys nodes order root size stride pos ni nl n p d cap live tag/\ YUV t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Stage Par Fresh Dist BL Sub Small Facts Room Width Sep Fit Id T Bit Run.
destruct(Ybc3 s t tab keys nodes order root size stride pos ni nl n p d cap live tag ret Lay Stage Par Fresh Dist BL Id T Bit Run)as(Ret&Result).
split;[exact Ret|split;[exact Result|]].
pose proof Lay as(Range&BI&_&Low&_&_&_&_&_&Ns&_).
pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Result as(_& (_& (Tree2&_) &_) &_).
destruct(Ybc1 s t tab nodes order ni cap d ret Range BI Id T Bit Ns Run)as(_&_&_&Other&_).
destruct(Ybc0 s t tab nodes ni d ret T Id Bit Ns Run)as(_&_&Writes).
assert(Bytes:forall a,YbYZ tab nodes cap(byte_align a) ->Yh4 t a=Yh4 s a).
{ intros a(_&Nodes);apply(YbYb _ _ _ _ _ Run);rewrite Writes,YVD;[reflexivity|].
intros(off&In&Eq);apply(Nodes ni off BI ltac:(cbn[List.In]in In;lia));exact Eq. }
assert(BoundD:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(YblP s t nodes nodes bits live tag stored stored n witness d nl key side Tree Tree2 Sub Small).
- intros i b V _;unfold Yk5;destruct b;rewrite Other;try reflexivity;try apply Bounds;try exact V;try solve[intro E;apply Fresh;rewrite<-E;exact V|lia].
- intros i q Valid B;assert(I:w2n i<=cap)by(destruct Valid as[V| ->];[apply Bounds;exact V|exact BL]).
unfold Yc6;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YAb;pose proof(w2n_lt nodes);nia).
apply(YbYa _ _ _ _ _ Range);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YAb by(pose proof(w2n_lt nodes);nia);lia.
- unfold Yc6;rewrite Bytes;[reflexivity|].
exact(proj1(proj2(YblX tab keys nodes order cap stride key size Range Sep(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia)))).
- exact Facts.
Qed.
Theorem Ybla {F} (s t:state 64 F)tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in Ybc2 s tab keys nodes order root size stride pos ni nl n p d cap live tag -> (forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->YLY s nodes live tag stored bits ->YQ7 s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored nl)d=Some side -> (forall q,w2n q<w2n d ->Yc6 s(stored nl)q=Yc6 s(stored witness)q) -> (forall x,tag x=bits ->below s nodes tag bits n x ->Yc6 s(stored x)d=Some(negb side)) ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YRw tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->evaluate(YuZ,s)=(Some(panSem.Return ret),t) ->YvD t tab nodes order(YqN p ni root)size(pos+n2w 1)%w cap(YkR live ni nl)(Ymb tag ni nl d bits)stored.
Proof.
intros bits stored(Layout& (Root&Tree&TL&Back&Entries) &Parent&TI&D8&D16)NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(Yk5 s nodes nl 16)<=cap)by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(Yba4 s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run)as Done.
pose proof Layout as(Ranges&BI&_&Low&_&_&_&_&_&Ns&_).
pose proof Tree as(Ordered&_&Bounds&_);pose proof Done as(_&_&_&_&_&_&_& (NewTree&_) &_).
pose proof Ranges as(Hdr&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap)by(destruct Parent as[(-> &_)|(V&_)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p)by(destruct Parent as[(-> &_)|(V&_)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->Yl2 s nodes p n)by(intro V;destruct Parent as[(Z&_)|(_&_&H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->YbYZ tab nodes cap(YbcE(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YAb;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j)by(apply YAb;pose proof(w2n_lt nodes);nia).
change(YbYZ tab nodes cap(byte_align(byte_offset(stored i)j)));apply(YbYa _ _ _ _ _ Ranges);lia. }
assert(Away:YbYZ tab nodes cap(YbcE key d)).
{ pose proof(proj1(proj2(Ordered n Sub)))as Bound;change(w2n(tag n)<=w2n bits)in Bound.
assert(B:w2n d/8<size)by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(YblX tab keys nodes order cap stride key size Ranges Above(w2n d/8)B))). }
split;[exact Done|rewrite<-word_mul_n2w;exact(YbcV s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T(Ydt _ _ _ _ T(proj1 Ns)(proj2 Ns))I L N P K D Run)].
Qed.
Theorem Yblb {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->Ydj s tab(n2w 0)nl cap stride ->YKl s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->YDG s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->YRw tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YUV t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges&Low&Room&_&Width&_);pose proof Ranges as(_&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite YAb by(pose proof(w2n_lt nodes);nia);destruct(proj1 Above);nia. }
pose proof(Ybc4 s t tab nl size stride keys nodes order pos cap value key ret K SR Sep ltac:(intros j J;apply(proj1(proj1(proj2(YblX tab keys nodes order cap stride key size Ranges Above j J)))64);lia)M T V Head B Pos Lay Run)as Copy.
destruct(YbZm s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run)as(Keep&_).
pose proof Tree as(O&_&Bound&_).
assert(Field:forall i off,live i ->off<32 ->memory t(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite<-E;exact L|exact J]).
assert(Tr:YKl t nodes root bits cap live tag).
{ apply(Y2y s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold Yk5;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->Yc6 t(stored i)q=Yc6 s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite<-Eq;exact L|exact(Bound i L)]. }
split;[exact(Ybbx s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
split;[rewrite(YblY s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path&Leaf&_);destruct(YbbR s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid&_).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End QaE3.
Module QaE4.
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
Import QT QU QN Qax QAZ QQ Qil QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qaa Qad Qa1 QsX Qa6 Qbe QaZ Qao Qbb Qgn Qes Qzu Qe2 QeM QaL Qs1 QdL.
Import Qlj Q6L QkS QDv Q8x QQS Q5W QnP Q4d Q38.
Import alignment.
Import Qna QaCC Qo2 Qm0 Q7U QaAx QaCG Q8C QPQ QaBi Q8y.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBE Q6S QaAb QBN QdN QaBF.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBe QaBb QAh Qab QFb QaCX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBy QOe QQx QaCA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaCB QU9 Qsz QxY QgQ Qd4 Qg9 QaE3.
Theorem Yblc {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in YzT s tab ni size stride keys nodes order count cap ->YKq s tab nodes order root(n2w size)pos nl cap live tag -> (forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->YUV s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YRw tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->YDL s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->YvD t tab nodes order(YqN p ni root)size count cap(YkR live ni nl)(Ymb tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root&Tree&TL&Back&Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts&Query&NewBit&Earlier)Room Width Above SR Head Code Bit T L N P K Run.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&Low&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yy)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(Yb1 nodes ni(n2w off))).
{ intros off Test;apply(YbZl entry z tab nodes ni(n2w cap)d id Code eq_refl eq_refl Head Ix Ns Call);cbn[List.In];intuition congruence. }
destruct(YbYF entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call)as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:YzT pre tab ni size stride keys nodes order count cap)by exact(YacZ s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YKl pre nodes root bits cap live tag).
{ apply(Y2y s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yl2 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yl2,YfQ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:Ybc2 pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yl z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val&DomL);split;[unfold YfQ;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold YfQ;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v&E&Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(YbYc entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call)as Bytes.
pose proof Ranges as(_&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->Yc6 pre(stored i)q=Yc6 s(stored i)q).
{ intros i q B Q;change(Yc6 pre)with(Yc6 z);unfold Yc6;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YAb;pose proof(w2n_lt nodes);nia).
apply(YbYa _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YAb by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold Yk5;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(Ybbx s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located&Leaf&Part&Prefix&Opp).
assert(Witness:live witness)by(exact(proj1(YbbR pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(YvD fin tab nodes order(YqN p ni root)size count cap(YkR live ni nl)(Ymb tag ni nl d bits)stored).
apply(Ybla pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(Yc6 z key d=Some side);unfold Yc6;rewrite Bytes;[exact Query|apply(proj1(proj2(YblX tab keys nodes order cap stride key size Ranges Above(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(Yc6 pre(stored nl)q=Yc6 pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply Yat;[discriminate|exact T].
- apply YaT.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact K].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
Qed.
Theorem Ybld {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->YDY s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->YDG s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->YRw tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->YvD t tab nodes order(YqN p ni root)size count cap(YkR live ni next)(Ymb tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yo;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yo;lia).
destruct(Y70 entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbX9 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZm entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YDL pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YKl pre nodes root bits cap live tag).
{ apply(Y2y s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yl2 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yl2,YfQ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YKq pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZn entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Yblb entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&_&KeyRoom&_&Width&_).
change(YvD fin tab nodes order(YqN p ni root)size count cap(YkR live ni next)(Ymb tag ni next d bits)stored).
exact(Yblc pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret(YZ6 pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)ltac:(intro Eq;rewrite Eq in IS;lia)ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1)in IS;lia)LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact Bit])ltac:(apply Yat;[discriminate|exact T]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])ltac:(apply Yat;[discriminate|exact K])Tail).
Qed.
Theorem Yble {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->YDY s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->YRw tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YLY s nodes live tag stored bits ->YQ7 s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE1 YjI,s)=(Some(panSem.Return ret),t) ->exists p,fresh_layout t tab keys nodes order count size stride cap(ni+n2w 1)%w/\ YvD t tab nodes order(YqN p ni root)size count cap(YkR live ni next)(Ymb tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Ybat s t YjI nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydt s tab 40 nodes T ND NV)(Ydt s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YDG s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:YvD fin tab nodes order(YqN p ni root)size count cap(YkR live ni next)(Ymb tag ni next d bits)stored).
{ apply(Ybld u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(YdQ(Yj u)tab keys nodes order pos size stride cap)|change(YDY(Yj u)tab nodes order root(n2w size)pos cap live tag)|change(Ydj(Yj u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yl2(Yj u)nodes)root d p i)|change(mapped(Yj u))|change(YDG(Yj u)nodes bits live tag stored i leaf d side)|change(Yc6(Yj u)key d=Some side)|change(forall q,w2n q<w2n d ->Yc6(Yj u)key q=Yc6(Yj u)(stored leaf)q)];rewrite Fr;assumption. }
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yj u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
pose proof(Ybcg u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(Yj u));rewrite Fr;exact M)Tu Du Vu I P Tail)as Allocator.
exists p;split.
- change(fresh_layout(Yj t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite<-Final;exact Allocator.
- change(YvD(Yj t)tab nodes order(YqN p ni root)size count cap(YkR live ni next)(Ymb tag ni next d bits)stored);rewrite<-Final;exact Post.
Qed.
Theorem Yblf {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdQ s tab keys nodes order pos size stride cap ->YvD s tab nodes order root size pos cap live tag stored ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->YRw tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->Ylj size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yo7=Some(ValWord(stored leaf)) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->Ybcj t tab keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(Ybbo s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yj t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ybch pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];apply(Ybbv fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(YbbY pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(Ybbm _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
destruct(Yble pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(p&Layout&Post).
set(ni:=(next+n2w 1)%w)in*;set(count:=(pos+n2w 1)%w)in*.
split;[change(fresh_layout(Yj t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite Frame;exact Layout|].
exists(YqN p ni root),(YkR live ni next),(Ymb tag ni next d bits);split.
+change(YvD(Yj t)tab nodes order(YqN p ni root)size count cap(YkR live ni next)(Ymb tag ni next d bits)stored);rewrite Frame;exact Post.
+pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros i[Valid|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);[specialize(Before i Valid);lia|lia|lia].
Qed.
Theorem Yblg {F} (s t:state 64 F)tab keys nodes order pos size stride cap next value key ret:YwF s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->YRw tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ylj size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ybcj t tab keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye3 0)=Some len)in Read;rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye3 8)=Some str)in ReadS.
rewrite(Ydt _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybbw entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXq entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzB entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye3 32)=Some keyptr)in KR;rewrite(Ydt _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmV YqD panLang.Skip)YqM,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmV=Some(ValWord(n2w 0))).
{ cbn[YmV eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yo7=Some(ValWord(stored leaf))).
{ unfold Yo7,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Ybcj last tab keys nodes order size stride cap pos next).
apply(Yblf st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdQ(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(Ybbv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YuK(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QaE4.
Module QaE5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qax QdL.
Import asm.
Import Qmk Qbe QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qax Qek QQ Qae Qh5 Qad QN QT Qa6 Qbe Qao Qbb QoE Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QoE Qes QdN Q8C Q4d Q38 QSW QaCG QaE0 Q6S.
Theorem Yblh {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->YKq s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,Ybc2 t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5O,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YblO entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> &nodes&ord&Layout2&Stage2&Parent).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(YZ6 pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
destruct(Ybc3 pre fin tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done).
split;[exact Ret|exists nodes,ord;exact Done].
Qed.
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
Import QT QN QU Qao Qab QdL.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qek QQ Qae Qh5 Qaa Qad QN QT Qa6 Qao Qbb QoE QkS Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ Qaa QoE Qes QdN QaDy Q8C Q4d Q38 QaE0 QaE1 QaE2 QaDk QaCC Qm0 Qna QaAx.
Theorem Ybli {F}(s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->YKq s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yi9 cap stride ->YjM cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->w2n key+size+7<=w2n tab ->live n ->w2n d<w2n bits ->YUV s old bits live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists ns ord,YdQ t tab heap ns ord count size stride(2*cap) /\ YKq t tab ns ord root(n2w size)pos nl(2*cap)live tag/\ insertion_parent live tag(Yl2 t ns)root d p n/\ YUV t ns bits live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(YblO s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run)as(_&ns&ord&Lay2&Stage2&Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R&KeyLow&KeyEnd&_&Width&_&_&Ks&Ns&_&Os).
pose proof R as(HLow&NR&OR);pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Stage2 as(_& (Tree2&_) &_).
destruct(YblM s t tab heap old order idx cap stride ret(proj1 M)R(proj2 Ns)(proj2 Os)T Head Hp Lim An Ao End(proj1 Grow)Fit Large Run)as(moved&ord2&Ptr&_&_&_&_&_&_&Copy&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_& (_&Ptr2) &_);rewrite Ptr2 in Ptr;injection Ptr as<-.
assert(Keys:=YblS s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia)Lim Ak Ah(proj2 Ks) (proj1 Grow)Fit Large Run).
assert(SmallBits:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(YblP s t old ns bits live tag(fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride)n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold Yk5;destruct b;f_equal;[pose proof(Copy i 2(Bounds i V)ltac:(lia))as E|pose proof(Copy i 1(Bounds i V)ltac:(lia))as E];cbn in E;rewrite E;reflexivity.
- intros i q[V| ->]B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- unfold Yc6;f_equal;apply(YbYb _ _ _ _ _ Run).
apply(Ybk8 s t tab heap cap stride idx ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run).
assert(J:w2n d/8<size)by(apply N.Div0.div_lt_upper_bound;lia).
unfold byte_align;rewrite w2n_align,Yo by(pose proof(w2n_lt tab);lia);change((w2n key+w2n d/8)/8*8+8<=w2n tab);lia.
- exact Facts.
Qed.
End QaE6.
Module QaE7.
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
Import QT QU QN QgJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 QN QT Qa6 QaZ Qao Qbb Qgn Qs1 QdL.
Import Q6L QkS QDv Q4d Q38.
Import alignment.
Import Qna QaCC Qm0 Q7U QaAx Q8C Q8y Qli QDv QaE1 QaCG QSW QaCE QaCF.
Theorem Yblj {F}(s t:state 64 F)tab keys nodes order size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YzT s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->YKq s tab nodes order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->live n ->w2n d<w2n bits ->YUV s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YAZ tab order cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "n")ni ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->evaluate(Y5O,s)=(Some(panSem.Return ret),t) ->ret=ValWord ni/\Ybc2 t tab keys nodes order root size stride pos ni nl n p d cap live tag/\ YUV t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Stage Par Fresh Dist BL Sub Small Facts Room Width Sep Fit Id T Bit Run.
destruct(Ybc3 s t tab keys nodes order root size stride pos ni nl n p d cap live tag ret Lay Stage Par Fresh Dist BL Id T Bit Run)as(Ret&Result).
split;[exact Ret|split;[exact Result|]].
pose proof Lay as(Range&BI&_&Low&_&_&_&_&_&Ns&_).
pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Result as(_& (_& (Tree2&_) &_) &_).
destruct(Ybc1 s t tab nodes order ni cap d ret Range BI Id T Bit Ns Run)as(_&_&_&Other&_).
destruct(Ybc0 s t tab nodes ni d ret T Id Bit Ns Run)as(_&_&Writes).
assert(Bytes:forall a,YbYZ tab nodes cap(byte_align a) ->Yh4 t a=Yh4 s a).
{ intros a(_&Nodes);apply(YbYb _ _ _ _ _ Run);rewrite Writes,YVD;[reflexivity|].
intros(off&In&Eq);apply(Nodes ni off BI ltac:(cbn[List.In]in In;lia));exact Eq. }
assert(BoundD:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(YblP s t nodes nodes bits live tag stored stored n witness d nl key side Tree Tree2 Sub Small).
- intros i b V _;unfold Yk5;destruct b;rewrite Other;try reflexivity;try apply Bounds;try exact V;try solve[intro E;apply Fresh;rewrite<-E;exact V|lia].
- intros i q Valid B;assert(I:w2n i<=cap)by(destruct Valid as[V| ->];[apply Bounds;exact V|exact BL]).
unfold Yc6;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YAb;pose proof(w2n_lt nodes);nia).
apply(YbYa _ _ _ _ _ Range);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YAb by(pose proof(w2n_lt nodes);nia);lia.
- unfold Yc6;rewrite Bytes;[reflexivity|].
exact(proj1(proj2(YbZZ tab nodes order cap key size Range Sep Fit(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia)))).
- exact Facts.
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
Import QT QN QU Qao Qab Qax QdL.
Import asm.
Import Qmk Qbe QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qax Qek QQ Qae Qh5 Qad QN QT Qa6 Qbe Qao Qbb QoE Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QoE Qes QdN Q8C Q4d Q38 QSW QaCG Q6S QqH QaE6 QaE7 QaCC Qm0.
Theorem Yblk {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->YKq s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yi9 cap stride ->YjM cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->w2n key+size+7<=w2n tab ->live n ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YUV s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,Ybc2 t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag/\w2n heap+(2*cap+1)*stride<=w2n nodes/\YUV t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Space Sub Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5O,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybli entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Space Sub Small Facts Call)as(nodes&ord&Layout2&Stage2&Parent&Moved).
destruct(YacJ entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp ltac:(pose proof(proj1 Layout)as(G0&G1&G2);lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Call)as(-> &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(YZ6 pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout2 as(_&_&Room&_&Width&_).
destruct(Yblj pre fin tab heap nodes ord size stride(2*cap)root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia)Sub Small Moved Room Width(or_intror Space)ltac:(pose proof(w2n_lt tab);lia) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done&Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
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
Import QT QN QU Qao Qab Qax QdL.
Import asm.
Import Qmk Qbe QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qax Qek QQ Qae Qh5 Qad QN QT Qa6 Qbe Qao Qbb QoE Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QoE Qes QdN Q8C Q4d Q38 Qzu QQS Q5W QPQ QaE8 QaCC Qm0 QaCR.
Theorem Ybll {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->YKq s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->Yi9 cap stride ->YjM cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->w2n key+size+7<=w2n tab ->Ya s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YUV s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->exists nodes ord,YvD t tab nodes ord(YqN p idx root)size count(2*cap)(YkR live idx nl)(Ymb tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Space Key Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yblk entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Space Sub Small Facts Call)as(-> &ns&ord&Ready&AllKeys& (Located&Leaf&Part&Prefix&Opp) &Query&NewBit&Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Ready as((Range&BoundI&CPos&Low&KeyRoom&Size&_) &_).
exists ns,ord;change(YvD fin tab ns ord(YqN p idx root)size count(2*cap)(YkR live idx nl)(Ymb tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(YbcW pre fin tab heap ns ord root size stride pos idx nl n p d(2*cap)live tag key witness side ret Ready NZ ltac:(lia)ltac:(lia)Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
- exact AllKeys.
- destruct Lay as(_&_&_&_&Width&_);exact Width.
- right;exact Space.
- pose proof(w2n_lt tab);lia.
- apply Yat;[discriminate|exact T].
- apply YaT.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact Key].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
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
Import QT QU QN Qax Qek QQ Qil.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT QsX Qa6 Qbe QaZ Qao Qbb Qgn Qes QoE QqH Qzu QdN QdL QaB4 QCu QFb QSW.
Theorem Yblm {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n idx<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists ns ord,fresh_layout t tab heap ns ord pos size stride(2*cap)(idx+n2w 1)%w.
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5O,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:Yi9 cap stride/\ YjM cap stride).
{ unfold Yi9,YjM;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:Yacf entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbZ0 entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(YacJ entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold YacH in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
pose proof Lz as(Range&_&_&_&_&_&_&_&Ns&_).
destruct(YbWW pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia) (Ydt pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaT _ _ _)Bp Tail)as(Id&Dom&Hdr).
split;[exact Id|exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride(2*cap)(idx+n2w 1)%w)].
apply(Ybcd pre fin);[|exact(conj Lz Header)].
intros off w SmallOff _[D W];split;[rewrite Dom;exact D|exact(eq_trans(Hdr off SmallOff)W)].
Qed.
Theorem Ybln {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:fresh_layout s tab keys nodes order pos size stride cap ni ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->exists ns ord,fresh_layout t tab heap ns ord pos size stride(2*cap)(ni+n2w 1)%w.
Proof.
intros(Layout&Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yblm entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> &ns&ord&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof New as((Range&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye3 40)=Some(ValWord ns))by(exact(Ydt pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k YbWf ->exists i,Ya pre k i/\w2n i<=2*cap).
{ intros k[<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply YaT|lia].
- exists nl;split;[apply Yat;[discriminate|exact L]|lia].
- exists n;split;[apply Yat;[discriminate|exact N]|lia].
- exists p;split;[apply Yat;[discriminate|exact P]|lia]. }
exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride(2*cap)(ni+n2w 1)%w).
apply(Ybcd pre fin);[|exact New].
intros off w Small Keep Slot;exact(YbWo pre fin tab ns ord(2*cap)w off ret Small Keep Range Tp Read Slot Binds Tail).
Qed.
End QaEA.
Module QaEB.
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
Import QT QU QN Qax Qek QQ QaCR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qaa Qad QN QT Qa6 Qbe QaZ Qao Qbb Qgn Qes QoE Qzu Qe2 QdL.
Import Q6L Qlj QaBE QaAb QBN QdN QaBF QQS Q5W QnP Q4d Q38.
Import alignment.
Import Parameters.
Import Q8C QaCC Qm0 Qna QPQ QaE9 Qes QoE.
Theorem Yblo {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->YDY s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->YDG s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->w2n key+size+7<=w2n tab ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->exists ns ord,YvD t tab ns ord(YqN p ni root)size count(2*cap)(YkR live ni next)(Ymb tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yo;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yo;lia).
destruct(Y70 entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbX9 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZm entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YKl pre nodes root bits cap live tag).
{ apply(Y2y s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yl2 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yl2,YfQ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YKq pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZn entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(YbcX entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier(or_intror Sep)ltac:(pose proof(w2n_lt tab);lia)M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Hp2:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Gl;exact Hp).
assert(Fits:Yi9 cap stride/\YjM cap stride).
{ unfold Yi9,YjM;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
exact(Ybll pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret(YI _ _ _ _ Call M)ltac:(destruct Ranges as(_&NR&_);lia)Layout Stage Pr ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)Str Ak Ah KB Sep ltac:(apply Yat;[discriminate|exact K])ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))KF Tail).
Qed.
End QaEB.
Module QaEC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qa1 Qil QdL QZ QcG.
Import asm.
Import Qmk Qbe QaR QfR Qqm QJ.
Import alignment.
Import QU Qsv Qek Qil QZ Qae Qh5 Qad Qa1 QaA QN QT QsX Qa6 Qbe QaZ Qao Qec Qlp Qbb QoE Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QoE QaL QkN Qes QpB QaB4 QaDi QaDx QnD QaDh Qlp Qec.
Lemma Yblp {F}(s t:state 64 F)tab heap cap stride:code s=Yi ->Ya s(strlit "t")tab ->YZP s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yi9 cap stride ->YjM cap stride ->evaluate(Yt2,s)=(None,t) ->Yl t tab 32=Word heap/\exists ord stop,Yl t tab 48=Word ord/\Yn t stop/\w2n ord+(2*cap+1)*8<=w2n stop/\aligned 3 stop.
Proof.
intros Code T(Hp&Dc&Cap&Ds&St)Low Lim Fit Large E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Ybk1 en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds St Fit Large Body)as(((ns&oo&R&Below&Room&K&N&O) &_) &ord&stop&Order&Stop&Bound&Limit&Align).
split;[exact K|exists ord,stop;exact(conj Order(conj Stop(conj Bound Align)))].
Qed.
Theorem Yblq {F} (s t:state 64 F)tab heap old order idx cap stride ret:code s=Yi ->YmX tab old order cap ->Yl s tab 40=Word old ->Yl s tab 48=Word order ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 heap ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->YP7 t tab(2*cap).
Proof.
intros Code R Old OldOrd T Head Hp Lim Ah Al AO Size Grow Fit Large Run.
pose proof R as(Lo&NR&OR);assert(Low:w2n tab+88<=w2n heap)by lia.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt idx);lia).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite Yabf in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydt _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YGF=Some(ValWord(n2w 0)))by(unfold one;cbn[YGF eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye3 64)=Some n)in Read;rewrite(Ydt _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdA _ _ _ _ _(fun a b r R=>QcG.YiD(If Yy5 Yt2 panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:YZP two tab heap cap stride)by(unfold YZP;auto).
assert(Test:eval two Yy5=Some(ValWord(n2w 1))).
{ unfold Yy5;cbn[eval];rewrite(Ydt two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaT;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yt2,two)=(None,u))in Guard.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YyH _ _ _ _ Guard));exact T2).
pose proof(YacB two u tab heap cap stride 64 ltac:(auto)Code T2 H Low Lim Fit Large Guard)as K.
change(Yl u tab 64=Yl two tab 64)in K.
assert(Slot:Yao u tab 64 idx)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(YbYy two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(((nodes&ord&R2&_&_&_&NP&OP) &_) &_).
destruct(Yblp two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)as(Key&oo&stop&Order&Stop&Bound&As).
destruct(Ybk3 two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia)Fit Large Guard)as(nn&Ptr&AN&Above&Copy).
destruct(YblK two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia)ltac:(lia)Fit Large Guard)as(oo' &PtrO&AO' &_).
rewrite NP in Ptr;injection Ptr as<-;rewrite OP in Order,PtrO;injection Order as<-;injection PtrO as<-.
assert(Gl:globals finish=globals u)by(exact(globals_check_sound _ YB0 Yabd eq_refl u finish _(eq_trans(evaluate_code_invariant _ _ _ _ Guard)Code)End)).
pose proof(Ybk2 u finish tab idx ret Tu Slot End)as Keep.
assert(Hdr:forall f,f<64 ->Yl finish tab f=Yl u tab f).
{ intros f B;unfold Yl;apply Keep;intro E;apply YdC in E;[lia|change(f<18446744073709551616);lia|reflexivity]. }
change(YP7 finish tab(2*cap));exists heap,nodes,ord,stop.
rewrite !Hdr by lia;split;[exact Key|split;[exact NP|split;[exact OP|]]].
split;[exact Ah|split;[exact AN|split;[exact AO'|split;[unfold Yn;rewrite Gl;exact Stop|]]]].
exact(conj As Bound).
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
Import QT QU QN Qax Qek QQ Qil QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT QsX Qa6 Qbe QaZ Qao Qbb Qgn Qes QoE QqH Qzu QdN QdL QaB4 QCu QFb QSW QnD QaEC Qec Qlp.
Import alignment.
Import QaEA.
Definition Yblr {F}(s:state 64 F) (keys nodes order:word 64)cap:=aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\ exists hp,Yn s hp/\aligned 3 hp/\w2n order+(cap+1)*8<=w2n hp.
Lemma Ybls {F}(s:state 64 F)tab keys nodes order pos size stride cap:YdQ s tab keys nodes order pos size stride cap ->YP7 s tab cap ->Yblr s keys nodes order cap.
Proof.
intros(_&_&_&_&_&_&_& (_&K) & (_&N) &_& (_&O)) (k&n&o&hp&K0&N0&O0&Ak&An&Ao&Hp&Ah&End).
rewrite K in K0;injection K0 as<-;rewrite N in N0;injection N0 as<-;rewrite O in O0;injection O0 as<-.
exact(conj Ak(conj An(conj Ao(ex_intro _ hp(conj Hp(conj Ah End)))))).
Qed.
Lemma Yblt {F}(s:state 64 F)tab keys nodes order pos size stride cap:YdQ s tab keys nodes order pos size stride cap ->Yblr s keys nodes order cap ->YP7 s tab cap.
Proof.
intros(_&_&_&_&_&_&_& (_&K) & (_&N) &_& (_&O)) (Ak&An&Ao&hp&Hp&Ah&End).
exists keys,nodes,order,hp;auto 9.
Qed.
Lemma Yblu {F}(s t:state 64 F)tab cap:globals t=globals s ->(forall off,off=32 \/off=40 \/off=48 ->Yl t tab off=Yl s tab off) ->YP7 s tab cap ->YP7 t tab cap.
Proof.
intros G H(k&n&o&hp&K&N&O&Ak&An&Ao&Hp&Ah&End).
exists k,n,o,hp;rewrite !H by auto;unfold Yn in*;rewrite G;auto 10.
Qed.
Theorem Yblv {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n idx<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->YP7 t tab(2*cap).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Ah An Ao Bound Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5O,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:Yi9 cap stride/\ YjM cap stride).
{ unfold Yi9,YjM;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:Yacf entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbZ0 entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(YacJ entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold YacH in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
pose proof Lz as(Range&_&_&_&_&_&_&_&Ns&_).
destruct(YbWW pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia) (Ydt pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaT _ _ _)Bp Tail)as(Id&Dom&Hdr).
pose proof(Yblq entry z tab heap nodes order idx cap stride _(proj1 M)Ranges(proj2 N)(proj2 O)eq_refl Head Hp Lim Ah An Ao Bound(proj1 Grow)Fit Large Node)as At.
change(YP7 fin tab(2*cap));refine(Yblu pre fin tab(2*cap)_ _ At).
- exact(globals_check_sound _ YB0 Y5O eq_refl pre fin _ Cp Tail).
- intros off Cases;apply Hdr;lia.
Qed.
Theorem Yblw {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:fresh_layout s tab keys nodes order pos size stride cap ni ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->YP7 t tab(2*cap).
Proof.
intros(Layout&Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Ah An Ao Bound Run;pose proof(proj1 M)as Code.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(Yblv entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Ah An Ao Bound Call)as Arrays.
destruct(Yblm entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> &ns&ord&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof New as((Range&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye3 40)=Some(ValWord ns))by(exact(Ydt pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k YbWf ->exists i,Ya pre k i/\w2n i<=2*cap).
{ intros k[<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply YaT|lia].
- exists nl;split;[apply Yat;[discriminate|exact L]|lia].
- exists n;split;[apply Yat;[discriminate|exact N]|lia].
- exists p;split;[apply Yat;[discriminate|exact P]|lia]. }
assert(Final:fresh_layout fin tab heap ns ord pos size stride(2*cap)(ni+n2w 1)%w).
{ apply(Ybcd pre fin);[|exact New].
intros off w Small Keep Slot;exact(YbWo pre fin tab ns ord(2*cap)w off ret Small Keep Range Tp Read Slot Binds Tail). }
destruct(Ybls pre tab heap ns ord pos size stride(2*cap) (proj1 New)Arrays)as(Ak&Am&Ao' &stop&Hstop&As' &Space).
change(YP7 fin tab(2*cap));apply(Yblt fin tab heap ns ord pos size stride _(proj1 Final));split;[exact Ak|split;[exact Am|split;[exact Ao'|]]].
exists stop;split;[unfold Yn;rewrite(globals_check_sound _ YB0 YuZ eq_refl pre fin _(eq_trans(evaluate_code_invariant _ _ _ _ Call)Code)Tail);exact Hstop|auto].
Qed.
End QaED.
Module QaEE.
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
Import QT QU QN Qax QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qaa Qad QN QT Qa6 Qbe Qao Qbb Qgn Qzu QdL.
Import Q6L QBN.
Import alignment.
Import Parameters.
Import QFb QnD QaED.
Theorem Yblx {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:fresh_layout s tab keys nodes order pos size stride cap next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->YP7 t tab(2*cap).
Proof.
intros(Lay&Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Ah An Ao Bound Run.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y70 entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &Globals&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Heap:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Globals;exact Hp).
exact(Yblw pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YI _ _ _ _ Call M)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Ah An Ao Bound Tail).
Qed.
End QaEE.
Module QaEF.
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
Import QT QU QN Qax QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qaa Qad QN QT Qa6 Qbe Qao Qbb Qgn Qzu QdL.
Import Q6L QBN.
Import alignment.
Import Parameters.
Import QaEA QFb.
Theorem Ybly {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:fresh_layout s tab keys nodes order pos size stride cap next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->exists ns ord,fresh_layout t tab heap ns ord(pos+n2w 1)%w size stride(2*cap)((next+n2w 1)+n2w 1)%w.
Proof.
intros(Lay&Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y70 entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &Globals&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Heap:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Globals;exact Hp).
exact(Ybln pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YI _ _ _ _ Call M)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail).
Qed.
End QaEF.
Module QaEG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdL.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qek QQ Qae Qh5 Qad QN QT Qa6 Qao Qbb QoE QkS Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QoE Qes QdN QaDy Q8C Q4d Q38 QaE0 QaE1 QaE2 QaCC Qm0 Qcw.
Theorem Yblz {F}(s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->YKq s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yi9 cap stride ->YjM cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->YblT tab heap key size ->live n ->w2n d<w2n bits ->YUV s old bits live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists ns ord,YdQ t tab heap ns ord count size stride(2*cap) /\ YKq t tab ns ord root(n2w size)pos nl(2*cap)live tag/\ insertion_parent live tag(Yl2 t ns)root d p n/\ YUV t ns bits live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(YblO s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run)as(_&ns&ord&Lay2&Stage2&Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R&KeyLow&KeyEnd&_&Width&_&_&Ks&Ns&_&Os).
pose proof R as(HLow&NR&OR);pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Stage2 as(_& (Tree2&_) &_).
destruct(YblM s t tab heap old order idx cap stride ret(proj1 M)R(proj2 Ns)(proj2 Os)T Head Hp Lim An Ao End(proj1 Grow)Fit Large Run)as(moved&ord2&Ptr&_&_&_&_&_&_&Copy&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_& (_&Ptr2) &_);rewrite Ptr2 in Ptr;injection Ptr as<-.
assert(Keys:=YblS s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia)Lim Ak Ah(proj2 Ks) (proj1 Grow)Fit Large Run).
assert(SmallBits:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(YblP s t old ns bits live tag(fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride)n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold Yk5;destruct b;f_equal;[pose proof(Copy i 2(Bounds i V)ltac:(lia))as E|pose proof(Copy i 1(Bounds i V)ltac:(lia))as E];cbn in E;rewrite E;reflexivity.
- intros i q[V| ->]B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- eapply(YblV s t tab heap cap stride idx ret key size d(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run KLow).
apply N.Div0.div_lt_upper_bound;lia.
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
Import QT QN QU Qao Qab Qax QdL.
Import asm.
Import Qmk Qbe QQ QaR QfR Qqm QJ.
Import alignment.
Import Qek Qae Qh5 Qad Qa6 Qbb QoE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qes QqH QdN Q8C Q4d Q38 QSW QaCG Q6S QaCC Qm0.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qzu QQS Q5W QPQ Qcw Qg9 QaEG QaE3.
Lemma Ybm0 tab heap nodes ord cap stride key size:YblT tab heap key size ->w2n key+size<=w2n heap ->w2n heap<=w2n nodes ->w2n nodes<=w2n ord ->YRw tab heap nodes ord cap stride key size.
Proof.
intros Q End NS OS;split;[now left|intros a J]. destruct(Q a J)as(B&H).
split;[exact H|split;[left;exact B|split;left;lia]].
Qed.
Theorem Ybm1 {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->YKq s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yi9 cap stride ->YjM cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->YblT tab heap key size ->w2n key+size<=w2n heap ->live n ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YUV s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,Ybc2 t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag/\w2n heap+(2*cap+1)*stride<=w2n nodes/\YUV t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5O,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yblz entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Call)as(nodes&ord&Layout2&Stage2&Parent&Moved).
destruct(YacJ entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp ltac:(pose proof(proj1 Layout)as(G0&G1&G2);lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Call)as(-> &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(YZ6 pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout2 as(_&_&Room&_&Width&_).
destruct(YblZ pre fin tab heap nodes ord size stride(2*cap)root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia)Sub Small Moved Room Width(YblW _ _ _ _ _ _ _ _ _ _ Layout2 Foot Space)ltac:(pose proof(w2n_lt heap);lia) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done&Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
Qed.
Theorem Ybm2 {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->YKq s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->Yi9 cap stride ->YjM cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->YblT tab heap key size ->w2n key+size<=w2n heap ->Ya s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YUV s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->exists nodes ord,YvD t tab nodes ord(YqN p idx root)size count(2*cap)(YkR live idx nl)(Ymb tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Foot Space Key Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybm1 entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Call)as(-> &ns&ord&Ready&AllKeys& (Located&Leaf&Part&Prefix&Opp) &Query&NewBit&Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Ready as((Range&BoundI&CPos&Low&KeyRoom&Size&_) &_).
exists ns,ord;change(YvD fin tab ns ord(YqN p idx root)size count(2*cap)(YkR live idx nl)(Ymb tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(Ybla pre fin tab heap ns ord root size stride pos idx nl n p d(2*cap)live tag key witness side ret Ready NZ ltac:(lia)ltac:(lia)Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
- exact AllKeys.
- destruct Lay as(_&_&_&_&Width&_);exact Width.
- eapply Ybm0;[exact Foot|exact Space|lia|destruct Range as(_&NR&_);lia].
- pose proof(w2n_lt heap);lia.
- apply Yat;[discriminate|exact T].
- apply YaT.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact Key].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
Qed.
End QaEH.
Module QoK.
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
Import QT QU QN Qax Qek QQ Qil.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qaa Qad Qa1 QsX Qa6 Qbe QaZ Qao Qbb Qgn Qes QoE Qzu Qe2 QeM QaL QdL.
Import Qlj Q6L QaBE QaAb QBN QdN QaBF QQS Q5W QnP Q4d Q38.
Import alignment.
Import Parameters.
Import Q8C QaCC Qm0 Qna QPQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgQ QFb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBe Q8y QaBb QAh Qab QaBi QaCX QaEE QnD QaEF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBy QOe QQx QaCA QaCB QU9 Qsz QxY Q7U.
Import Qoc Qd4 Qcw Qg9 QaE3 QaEH.
Definition YpU tab heap keys nodes ord cap stride key size:=YblT tab heap key size/\ w2n key+size<=w2n heap/\YRw tab keys nodes ord cap stride key size.
Theorem Ybm3 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->YDY s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->YDG s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpU tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->exists ns ord,YvD t tab ns ord(YqN p ni root)size count(2*cap)(YkR live ni next)(Ymb tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yo;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yo;lia).
destruct(Y70 entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbX9 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZm entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YKl pre nodes root bits cap live tag).
{ apply(Y2y s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yl2 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yl2,YfQ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YKq pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZn entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Yblb entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier(proj2(proj2 Sep))ltac:(pose proof(w2n_lt heap);pose proof(proj1(proj2 Sep));lia)M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Hp2:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Gl;exact Hp).
assert(Fits:Yi9 cap stride/\YjM cap stride).
{ unfold Yi9,YjM;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
exact(Ybm2 pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret(YI _ _ _ _ Call M)ltac:(destruct Ranges as(_&NR&_);lia)Layout Stage Pr ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)Str Ak Ah KB(proj1 Sep) (proj1(proj2 Sep))ltac:(apply Yat;[discriminate|exact K])ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))KF Tail).
Qed.
Theorem Ybm4 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->YDY s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->YDG s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpU tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->exists ns ord,YwF t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
destruct(Ybm3 s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run)as(ns&ord&Routed).
pose proof Index as(Ranges&_&_&_&_&_&_& (_&_&Bounds&_) &_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(Ybly s t tab heap keys nodes order pos size stride cap next n p d value ret(conj Lay Head)Hp ltac:(destruct Ranges as(A&B&_);lia)Lim Min Room Pos BN BP M T Bit V N P Run)as(nodes2&order2&Layout).
pose proof Layout as((_&_&_&_&_&_&_&_& (_&NPtr) &_& (_&OPtr)) &_).
pose proof Routed as((_&_&_&_& (_&N2) & (_&O2) &_) &_).
rewrite NPtr in N2;injection N2 as<-;rewrite OPtr in O2;injection O2 as<-.
exists nodes2,order2;split;[exact Layout|exists(YqN p ni root),(YkR live ni next),(Ymb tag ni next d bits);split;[exact Routed|]].
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(NI:w2n ni=cap+1)by(unfold ni;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
intros i[Valid|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0)as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.
Theorem Ybm5 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->YDY s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpU tab heap keys nodes order cap stride key size -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YLY s nodes live tag stored bits ->YQ7 s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE1 YjI,s)=(Some(panSem.Return ret),t) ->exists ns ord,YwF t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w/\YP7 t tab(2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Ybat s t YjI nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydt s tab 40 nodes T ND NV)(Ydt s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YDG s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,YwF fin tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w).
{ apply(Ybm4 u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(Yn(Yj u)heap)|change(YdQ(Yj u)tab keys nodes order pos size stride cap)|change(YDY(Yj u)tab nodes order root(n2w size)pos cap live tag)|change(Ydj(Yj u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yl2(Yj u)nodes)root d p i)|change(mapped(Yj u))|change(YDG(Yj u)nodes bits live tag stored i leaf d side)|change(Yc6(Yj u)key d=Some side)|change(forall q,w2n q<w2n d ->Yc6(Yj u)key q=Yc6(Yj u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:YP7 fin tab(2*cap)).
{ apply(Yblx u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(Yj u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(Yn(Yj u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(Yj u));rewrite Fr;exact M. }
destruct Post as(ns&ord&Post);exists ns,ord;split;[|change(YP7(Yj t)tab(2*cap));rewrite<-Final;exact Frame];change(YwF(Yj t)tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w);rewrite<-Final;exact Post.
Qed.
Theorem Ybm6 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdQ s tab keys nodes order pos size stride cap ->YvD s tab nodes order root size pos cap live tag stored ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpU tab heap keys nodes order cap stride key size -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->Ylj size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yo7=Some(ValWord(stored leaf)) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->Ybkc t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(Ybbo s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yj t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ybch pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];apply(Ybbv fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(YbbY pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(Ybbm _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
destruct(Ybm5 pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(ns&ord&Ready&Storage).
exists ns,ord;split;[|change(YP7(Yj t)tab(2*cap));rewrite Frame;exact Storage];change(YwF(Yj t)tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem Ybm7 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap next value key ret:YwF s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpU tab heap keys nodes order cap stride key size ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ylj size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ybkc t tab heap keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye3 0)=Some len)in Read;rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye3 8)=Some str)in ReadS.
rewrite(Ydt _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybbw entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXq entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzB entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye3 32)=Some keyptr)in KR;rewrite(Ydt _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmV YqD panLang.Skip)YqM,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmV=Some(ValWord(n2w 0))).
{ cbn[YmV eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yo7=Some(ValWord(stored leaf))).
{ unfold Yo7,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Ybkc last tab heap keys nodes order size stride cap pos next).
apply(Ybm6 st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(YdQ(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(Ybbv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(Yn(Yj st0)heap);rewrite F0;exact Hp.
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
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YuK(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QoK.
Module Qhr.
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
Import QN QT QU QQ QaP Qad Qaa Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qd4 Qae Qj7 Qab QaS QgQ.
Import alignment.
Import Qjq Qoh QaE4 QoK.
Definition YIB {F} (s:state 64 F) (heap tab:word 64)size stride:=exists keys nodes order half pos next,let cap:=2*half in YwF s tab keys nodes order size stride cap pos next/\ 0<w2n next<=cap/\w2n next=2*w2n pos/\1<=half/\ aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\w2n order+(cap+1)*8<=w2n heap.
Definition YH3 {F} (s:state 64 F) (heap tab:word 64)size stride(P:word 64 ->word 64 ->word 64 ->N ->Prop) :=exists keys nodes order half pos next,let cap:=2*half in P keys nodes order cap/\ YwF s tab keys nodes order size stride cap pos next/\ 0<w2n next<=cap/\w2n next=2*w2n pos/\1<=half/\ aligned 3 keys/\aligned 3 nodes/\aligned 3 order/\w2n order+(cap+1)*8<=w2n heap.
Theorem Ybm8 {F} (s t:state 64 F)tab heap key value ret size stride lanes P:YH3 s heap tab size stride P -> (forall oldk oldn oldo cap ns ord,P oldk oldn oldo cap ->w2n heap<=w2n ns ->w2n heap<=w2n ord ->P heap ns ord(2*cap)) ->Yn s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->Ylj size ->stride=8*lanes -> (forall keys nodes ord cap pos next,YwF s tab keys nodes ord size stride cap pos next ->P keys nodes ord cap ->YpU tab heap keys nodes ord cap stride key size) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\ w2n heap<=w2n stop<=w2n Yy/\ YH3 t stop tab size stride P.
Proof.
intros(keys&nodes&order&half&pos&next&Protected&Ready&Bounds&Twice&Min&Ak&An&Ao&End)Growth Hp Ah Limit Base Width Lanes Query M T K V Run.
set(cap:=2*half)in*.
pose proof Ready as((((TL&NR&ORoom) &KL&_) &_) &_).
change(w2n Yy)with 2952790016 in ORoom.
pose proof(Query keys nodes order cap pos next Ready Protected)as Regions.
assert(Front:YaK(w2n heap)(globals s))by(exists heap;split;[exact Hp|lia]).
destruct(YHF(w2n heap)s t _ M Front Run Logic.I)as(stop&Ptr&Grows&Fits).
destruct(Y0J s t _ M(ex_intro _ heap(conj Hp Ah))Run Logic.I)as(h&Other&Al).
rewrite Ptr in Other;injection Other as<-. exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]].
assert(Next:w2n((next+n2w 1)+n2w 1)%w=w2n next+2).
{ rewrite !Yo by(change(dimword 64)with 18446744073709551616;try rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);lia. }
assert(Count:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hit:YwF t tab keys nodes order size stride cap pos next ->YH3 t stop tab size stride P).
{ intro R;exists keys,nodes,order,half,pos,next;split;[exact Protected|split];[exact R|].
repeat split;try assumption;unfold cap in*;lia. }
destruct(N.eq_dec(w2n next)cap)as[Edge|Spare].
- destruct(Ybm7 s t tab heap keys nodes order pos size stride lanes cap next value key ret Ready ltac:(lia)Edge ltac:(lia)Hp Limit ltac:(lia)Ak An Ao Ah End Lanes ltac:(unfold cap;lia)Regions M T V K Width Run)as[Same|(ns&ord&New&Storage)];[exact(Hit Same)|].
destruct(Ybkg _ _ _ _ _ _ _ _ _ _ New Storage)as(hp&HP&AK&AN&AO&Room).
unfold Yn in HP;rewrite Ptr in HP;injection HP as<-.
exists heap,ns,ord,cap,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split.
+pose proof New as((((NT&NN&NO) &NK&KN&_) &_) &_).
assert(HN:w2n heap<=w2n ns)by(exact(N.le_trans _ _ _(N.le_add_r _ _)KN)).
eapply Growth;[exact Protected|exact HN|exact(N.le_trans _ _ _ HN(N.le_trans _ _ _(N.le_add_r _ _)NN))].
+split;[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in*;lia.
- destruct(Yblg s t tab keys nodes order pos size stride cap next value key ret Ready ltac:(lia)ltac:(lia)ltac:(lia) (proj2(proj2 Regions))ltac:(pose proof(proj1(proj2 Regions));pose proof(w2n_lt heap);lia)M T V K Width Run)as[Same|New];[exact(Hit Same)|].
exists keys,nodes,order,half,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact Protected|split];[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in*;lia.
Qed.
Theorem Ybm9 {F} (s t:state 64 F)tab heap key value ret size stride lanes:YIB s heap tab size stride ->Yn s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->Ylj size ->stride=8*lanes -> (forall keys nodes ord cap pos next,YwF s tab keys nodes ord size stride cap pos next ->YpU tab heap keys nodes ord cap stride key size) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\ w2n heap<=w2n stop<=w2n Yy/\ YIB t stop tab size stride.
Proof.
intros(keys&nodes&ord&half&pos&next&Layout)Hp Ah Lim Base Width Str Query M T K V Run.
eassert(Entry:YH3 s heap tab size stride(fun _ _ _ _=>True)).
{ exists keys,nodes,ord,half,pos,next;auto. }
destruct(Ybm8 s t tab heap key value ret size stride lanes _ Entry ltac:(intros;exact Logic.I)Hp Ah Lim Base Width Str(fun k n o c p nx R _=>Query k n o c p nx R)M T K V Run)as(stop&Ptr&Al&Grows&ks&ns&os&h&p&n&_&Post).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Grows|]]].
exists ks,ns,os,h,p,n;exact Post.
Qed.
End Qhr.
Module Qat.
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
Import QN QT QU QQ QaP Qad Qaa Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qht.
Import Qhl Qgv Qd4 Qdj QdN Qes Qae Qnm Qj7 Qab QgQ.
Import alignment.
Import Qh7.
Import QGk.
Definition YU(base:word 64)bytes(other:word 64)len:=w2n base+bytes<=w2n other \/w2n other+len<=w2n base.
Definition YC(base:word 64)bytes(a:word 64) :=w2n base<=w2n a/\w2n a+8<=w2n base+bytes.
Lemma YbmA base bytes a heap:88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(heap:word 64) ->YC base bytes a ->exists out:word 64,w2n base<=w2n out+80/\w2n out+96<=w2n base+bytes/\ cells(Y0A out(n2w 0)(n2w 0))a.
Proof.
intros Low Size Room(Start&End);pose proof(w2n_lt heap)as Top;pose proof(w2n_lt a)as Fit.
destruct(N.le_gt_cases(w2n a+16)(w2n base+bytes))as[First|Last].
- exists(n2w(w2n a-80));assert(Off:w2n(n2w(w2n a-80):word 64)=w2n a-80)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|left;apply w2n_11;rewrite Yo,Off;lia]].
- exists(n2w(w2n a-88));assert(Off:w2n(n2w(w2n a-88):word 64)=w2n a-88)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|right;apply w2n_11;rewrite Yo,Off;lia]].
Qed.
Definition YoM base bytes tab keys nodes ord cap stride:=YU base bytes tab 88/\YU base bytes keys((cap+1)*stride) /\ YU base bytes nodes((cap+1)*32) /\YU base bytes ord((cap+1)*8).
Lemma YbmB {F}(s t:state 64 F)tab keys nodes ord pos size stride cap next heap key value ret base bytes:mapped s ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value -> ((Yep s tab/\Ydj s tab(n2w 0)next cap stride/\w2n next<=cap/\w2n pos<cap/\ YdQ s tab keys nodes ord pos size stride cap) \/ (Ylj size/\YwF s tab keys nodes ord size stride cap pos next/\ 0<w2n next/\w2n next<=cap+1/\(w2n next<=cap ->w2n pos<cap))) ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->YoM base bytes tab keys nodes ord cap stride ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,YC base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Size Fits(HT&KS&NS&OS)Run a Own.
destruct(YbmA _ _ _ _ Base Size Fits Own)as(out&Low&End&Cell).
refine(YbkT s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia)Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+intros c Includes;destruct Includes as[->| ->];unfold YwA;rewrite Yo by(pose proof(w2n_lt heap);lia);unfold YU in KS,NS,OS;repeat split;lia.
+destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.
End Qat.
Module QNZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import Qh5 QN QT Qa6 Qao Qbb Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import QaP QGk Qcw QoK.
Definition YbmC tab keys nodes ord cap stride:footprint:=fun a=>~YwA a tab 88 \/ ~YwA a keys((cap+1)*stride) \/ ~YwA a nodes((cap+1)*32) \/ ~YwA a ord((cap+1)*8).
Lemma YbmD keys bytes key size:w2n key+size<=dimword 64 ->(forall a,YcM key size a ->YwA a keys bytes) ->w2n key+size<=w2n keys \/w2n keys+bytes<=w2n key \/bytes=0 \/size=0.
Proof.
intros Fit Apart;destruct(N.le_gt_cases(w2n key+size)(w2n keys))as[L|L];[now left|right].
destruct(N.le_gt_cases(w2n keys+bytes)(w2n key))as[R|R];[now left|right].
destruct(N.eq_dec bytes 0)as[->|B];[now left|];destruct(N.eq_dec size 0)as[->|S];[now right|exfalso].
set(b:=N.max(w2n keys)(w2n key));set(j:=b-w2n key).
assert(J:j<size/\w2n key+j=b/\w2n keys<=b<w2n keys+bytes)by(unfold j,b;lia).
specialize(Apart _(ex_intro _ j(conj(proj1 J)eq_refl)));unfold YwA in Apart.
rewrite(YoB key size j Fit(proj1 J))in Apart;lia.
Qed.
Lemma YbmE tab heap keys nodes ord cap stride key size:0<size ->size<=stride ->w2n key+size<=dimword 64 -> (forall a,YcM key size a ->w2n a+8<=w2n heap) ->YiA(YcM key size)(YbmC tab keys nodes ord cap stride) ->YpU tab heap keys nodes ord cap stride key size.
Proof.
intros Width S Fit Below Apart.
assert(Ranges:forall a,YcM key size a ->YwA a tab 88/\ YwA a keys((cap+1)*stride) /\YwA a nodes((cap+1)*32) /\YwA a ord((cap+1)*8)).
{ intros a Own;specialize(Apart a Own);unfold YbmC in Apart.
repeat split;apply NNPP;intro Bad;apply Apart;tauto. }
assert(J:size-1<size)by lia.
pose proof(Below _(ex_intro _(size-1)(conj J eq_refl)))as End.
rewrite(YoB key size(size-1)Fit J)in End.
split;[intros a Own;split;[exact(Below a Own)|exact(proj1(Ranges a Own))]|split;[lia|split;[|exact Ranges]]].
destruct(YbmD keys((cap+1)*stride)key size Fit(fun a H=>proj1(proj2(Ranges a H))))as[L|[R|[Z|Z]]];try tauto;nia.
Qed.
End QNZ.
Module Qgl.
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
Import QN QT QU QQ QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qd4 Qae Qj7 Qab.
Import alignment.
Import Qh7.
Import QGk Qhr Qat QNZ Qcw.
Definition Ywl(owns:word 64 ->N ->Prop)tab stride keys nodes ord cap:=forall base bytes,owns base bytes ->YoM base bytes tab keys nodes ord cap stride.
Lemma contained_outside base bytes a other len:YC base bytes a ->YU base bytes other len ->YwA a other len.
Proof. unfold YC,YU,YwA;intros[? ?] [?|?];[left|right];lia. Qed.
Theorem YbmF {F} (s t:state 64 F)tab heap key value ret size stride lanes(owns:word 64 ->N ->Prop):YH3 s heap tab size stride(Ywl owns tab stride) -> (forall base bytes,owns base bytes ->88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n heap) -> (forall a,YcM key size a ->exists base bytes,owns base bytes/\YC base bytes a) ->w2n key+size<=dimword 64 ->Yn s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->Ylj size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (exists stop,Yn t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yy/\ YH3 t stop tab size stride(Ywl owns tab stride)) /\ forall base bytes a,owns base bytes ->YC base bytes a ->memory t a=memory s a.
Proof.
intros Entry Bounds Query Fit Hp Ah Limit Base Width Str M T K V Run.
split.
- eapply Ybm8;[exact Entry| |exact Hp|exact Ah|exact Limit|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+intros ks ns os cap ns' os' Sep Nodes Order b len Hb.
destruct(Sep b len Hb)as(Header&_);destruct(Bounds b len Hb)as(_&_&End).
split;[exact Header|split;[left;exact End|split;left;lia]].
+intros ks ns os cap pos next Ready Sep.
pose proof Ready as(((_&_&_&_&Small&_) &_) &_).
apply YbmE;[unfold Ylj in Width;lia|exact Small|exact Fit| |].
*intros a H;destruct(Query a H)as(b&len&Hb& [_ End]);specialize(Bounds b len Hb);lia.
*intros a H;destruct(Query a H)as(b&len&Hb&Own).
destruct(Sep b len Hb)as(A&B&C&D);unfold YbmC.
pose proof(contained_outside _ _ _ _ _ Own A);pose proof(contained_outside _ _ _ _ _ Own B);pose proof(contained_outside _ _ _ _ _ Own C);pose proof(contained_outside _ _ _ _ _ Own D);tauto.
- intros b len a Hb Cell;destruct Entry as(ks&ns&os&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
destruct(Bounds b len Hb)as(Low&Size&Below).
pose proof Ready as((((Floor&NR&ORoom) &_) &_) &_).
eapply YbmB with(tab:=tab)(heap:=heap)(keys:=ks)(nodes:=ns)(ord:=os)(cap:=2*half)(stride:=stride)(pos:=pos)(size:=size)(next:=next)(key:=key)(value:=value); [exact M|exact Hp|lia|exact Limit| |exact T|exact K|exact V| |exact Low|exact Size|exact Below|exact(Sep b len Hb)|exact Run|exact Cell].
+lia.
+right;split;[exact Width|split;[exact Ready|]];lia.
Qed.
End Qgl.
Module Qd6.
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
Import QN QT QU QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG.
Import Qhl Qgv Qd4 QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qat Qcw.
Section ProtectedUnion.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N) (owns:word 64 ->N ->Prop).
Definition Yca key:=w2n key+size<=dimword 64/\ forall a,YcM key size a ->exists b len,owns b len/\YC b len a.
Definition YbmG(s:state 64 F) :=forall t:state 64 F,memaddrs t=memaddrs s -> (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) ->YblH t src Yca.
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")src.
Hypothesis Dst:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:Ylj size.
Hypothesis Str:stride=8*lanes.
End ProtectedUnion.
End Qd6.
Module Qpc.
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
Import QN QT QaP Qad Qaa Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QjA Qj7 Qab QgQ.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qat Qd6 QZ QeM QaL Qcw.
Lemma YbmH(keys leaf:word 64)size stride lanes cap:aligned 3 keys ->stride=8*lanes ->size<=stride ->w2n leaf<=cap ->w2n keys+(cap+1)*stride<dimword 64 ->let key:=(keys+leaf*n2w stride)%w in w2n key+size<=dimword 64/\ forall a,YcM key size a ->YC keys((cap+1)*stride)a.
Proof.
intros A Step Width Index End key.
assert(I:w2n leaf*stride+stride<=(cap+1)*stride)by nia.
assert(E:w2n key=w2n keys+w2n leaf*stride).
{ unfold key;rewrite<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w,Yo by lia;reflexivity. }
apply aligned_iff in A;change(w2n keys mod 8=0)in A.
assert(R:((cap+1)*stride)mod 8=0)by(rewrite Step;replace((cap+1)*(8*lanes))with(((cap+1)*lanes)*8)by ring;apply N.mod_mul;discriminate).
split;[lia|]. intros a(j&J& ->);unfold YC;rewrite(YoB key size j)by lia.
lia.
Qed.
Theorem YbmI {F} (s:state 64 F)src keys nodes ord size stride lanes cap pos next(owns:word 64 ->N ->Prop):YwF s src keys nodes ord size stride cap pos next ->w2n next<=cap ->aligned 3 keys ->stride=8*lanes ->owns src 88 ->owns keys((cap+1)*stride) ->owns ord((cap+1)*8) ->YbmG src size owns s.
Proof.
intros((Lay&_) &root&live&tag& (Index&_) &Live)Next Al Step Header KeyArray OrdArray.
destruct Lay as((NR&ORoom&Fit) &Tab&Nodes&Pc&Small&_&Str&Ks&_&Count&Order).
destruct Index as(_&_&_&_&_&_&_&_&Rows).
change(w2n Yy)with 2952790016 in Fit.
intros t Dom Same.
assert(Slot:forall off v,off<=48 ->Yao s src off v ->Yao t src off v).
{ intros off v B[D V];split;[rewrite Dom;exact D|unfold Yl;rewrite(Same src 88 _ Header);[exact V|]].
unfold YC;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists pos;split;[apply Slot;[lia|exact Count]|]. intros i In;destruct(Rows i In)as(leaf&Read&Valid).
specialize(Live leaf Valid);exists keys,(n2w stride),ord,leaf.
split;[apply Slot;[lia|exact Ks]|split;[apply Slot;[lia|exact Str]|split;[apply Slot;[lia|exact Order]|split]]].
- rewrite(Same ord((cap+1)*8)_ OrdArray);[exact Read|].
unfold YC,YfR;rewrite<-(n2w_w2n i)at 1 2;rewrite !word_mul_n2w,!Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YbmH keys leaf size stride lanes cap Al Step Small ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia))as(End&Words).
split;[exact End|intros a H;exists keys,((cap+1)*stride);auto].
Qed.
End Qpc.
Module QjC.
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
Import QN QT QaP Qaa Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qd4 QdN QjA Qj7 Qab QgQ.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qat Qd6 QaL Qpc Qe2 Qmw Qh3 QnP Qo2 Qna Qli Qm0 QkS QZ.
Definition Ytf tab ks ns ord cap stride(b:word 64)len:= (b=tab/\len=88) \/ (b=ks/\len=(cap+1)*stride) \/ (b=ns/\len=(cap+1)*32) \/(b=ord/\len=(cap+1)*8).
Theorem YbmJ {F}(s t:state 64 F)tab ks ns ord size stride lanes cap pos next:YwF s tab ks ns ord size stride cap pos next ->w2n next<=cap ->aligned 3 ks ->stride=8*lanes ->Ylj size ->memaddrs t=memaddrs s ->be t=be s -> (forall b len a,Ytf tab ks ns ord cap stride b len ->YC b len a ->memory t a=memory s a) ->YwF t tab ks ns ord size stride cap pos next.
Proof.
intros((Layout&Head) &root&live&tag& (Idx&Part&Prefix) &Bound)Nx Al Step Width Dom Endian Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Slot:forall off v,off<=80 ->Yao s tab off v ->Yao t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|unfold Yl;rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold YC;rewrite Yo by(pose proof(w2n_lt ns);lia);lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(Yb1 ns i(n2w off))=memory s(Yb1 ns i(n2w off))).
{ intros i off Live O;pose proof(Bound i Live)as Valid;apply(Same ns((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold YC;rewrite(Ysb ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),Of;lia. }
split.
- split.
+pose proof(proj1 Layout)as Range;unfold YdQ;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
- exists root,live,tag;split;[|exact Bound].
pose proof Idx as(_&_&_&_&_&_&Root&Tree&Rows).
split.
+split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(Y2y s t ns ns root _ cap live tag Tree);intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In)as(i&Read&Alive);exists i;split;[|exact Alive].
rewrite(Same ord((cap+1)*8));[exact Read|right;right;right;auto|].
unfold YC;rewrite(YOJ ord j cap OR ltac:(lia));lia.
+set(bits:=n2w(size*8):word 64)in*.
assert(Tree0:YqH s ns bits live tag)by(unfold bits;rewrite<-word_mul_n2w;exact(proj1 Tree)).
apply(YbbS s t ns ns bits live tag Tree0(fun i=>Qm0.slot_address ks i stride)(fun i=>Qm0.slot_address ks i stride));[| |exact Part|exact Prefix].
*intros i side Alive _;unfold Yk5;destruct side;rewrite Node by(assumption||lia);reflexivity.
*intros i q Alive Tag Cut;pose proof(Bound i Alive)as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(YbmH ks i size stride lanes cap Al Step Small ltac:(lia)Fit)as(_&Cells).
assert(A:Qm0.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qm0.slot_address,byte_offset;rewrite<-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
unfold Yc6,Yh4,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto].
Qed.
End QjC.
Module Qc8.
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
Import QN QT QU QQ QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qdj QdN Qes Qae QjA Qj7 Qab.
Import alignment.
Import Qfu Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qgl Qat Qhr.
Definition YAM {F}(s:state 64 F) (heap tab:word 64)size stride(owns:word 64 ->N ->Prop):=exists ks ns ord half,let cap:=2*half in YdQ s tab ks ns ord(n2w 0)size stride cap/\ Ydj s tab(n2w 0)(n2w 1)cap stride/\Yep s tab/\1<=half/\ aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n heap/\ Ywl owns tab stride ks ns ord cap.
Theorem YbmK {F}(s t:state 64 F)tab heap size stride owns key value ret:YAM s heap tab size stride owns -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n heap) ->Yn s heap ->w2n heap<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yn t heap/\YH3 t heap tab size stride(Ywl owns tab stride) /\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)Bounds Hp Limit M T K V Run.
set(cap:=2*half)in*.
destruct(YbXD s t tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word value)ret M T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Run)as(G&Ready).
split;[unfold Yn;rewrite G;exact Hp|split].
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split;[exact Sep|split].
+apply Ybd2;[lia|exact Ready].
+repeat split;try assumption;change(2<=2*half);lia.
- intros b len a O Own;destruct(Bounds _ _ O)as(Low&Size&Fits).
pose proof Lay as((Floor&NR&ORoom) &_).
eapply YbmB with(tab:=tab)(heap:=heap)(pos:=n2w 0)(next:=n2w 1)(size:=size) (keys:=ks)(nodes:=ns)(ord:=ord)(cap:=cap)(stride:=stride)(key:=key)(value:=value); [exact M|exact Hp|lia|exact Limit|unfold cap;lia|exact T|exact K|exact V| |exact Low|exact Size|exact Fits|exact(Sep b len O)|exact Run|exact Own].
left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
Qed.
End Qc8.
Module QuS.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panProps.
Import Ast.
Import QT QU QN QAZ Qil QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QaI Qa1 QaA Qh4 QsX Qa6 Qbe Qao Qbb Qgn Qe2 QeM QaL Qs1 QdL QaAV QaAU.
Lemma YbmL {F} (s t:state 64 F)a e addr w:eval s a=Some(ValWord addr) ->eval s e=Some(Val w) ->evaluate(panLang.Store a e,s)=(None,t) ->memaddrs s addr/\ memory t addr=w/\ (forall x,x<>addr ->memory t x=memory s x).
Proof.
intros A W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,W in E.
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec(pred_set.IN addr(memaddrs s)))as[inside|];[|discriminate E].
injection E as<-. split;[exact inside|]. cbn[memory set_memory].
split;[rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence|].
intros x X;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma YbmM {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret value:YmX tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->Yao s tab 48 order ->memory s(Yb1 nodes idx(n2w 8))=value ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->memory t(Yb1 nodes idx(n2w 8))=value.
Proof.
intros R Ix P T B I K LP[D O]Pos Run.
destruct(YaZT _ _ _ _ _ _ R Ix P)as(A&B' &C&E&_).
pose proof(YbWp s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run)as Mem.
rewrite Mem;[exact Pos|apply YbWd;[reflexivity|reflexivity|discriminate]| |].
- destruct R as(Low&NR&OR);change(w2n Yy)with 2952790016 in OR.
intro Eq;apply(f_equal w2n)in Eq;rewrite(Ysb nodes idx(n2w 8)cap ltac:(change(dimword 64)with 18446744073709551616;lia)Ix ltac:(reflexivity))in Eq.
unfold YfR,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64))with 8 in Eq;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply(YaYA tab nodes cap idx(n2w 8));[destruct R as(Lo&NR&OR);unfold Ywe;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.
Theorem YbmN {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:YmX tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->Yao s tab 40 nodes ->Yao s tab 24 pos ->Yao s tab 48 order ->evaluate(YaZD,s)=(Some(panSem.Return ret),t) ->memory t(Yb1 nodes idx(n2w 8))=value.
Proof.
intros Layout Ix Bound T I K V(Dn&Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(Ye3 40)=Some v)in Read;rewrite(Ydt _ _ _ _ T Dn Mn)in Read;injection Read as<-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in*.
assert(B:Ya one(strlit "nodes")nodes)by apply YaT.
assert(I1:Ya one(strlit "n")idx)by(apply Yat;[discriminate|exact I]).
destruct(YcV _ _ _ _ _ _ Body)as(u&S0&Tail).
pose proof(YacS one u tab nodes order idx cap(n2w 0) (panLang.Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu&Du&Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcV _ _ _ _ _ _ Tail)as(z&S8&More).
destruct(YacS u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz&Dz&Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v&fin&Read&Writes& ->).
change(eval z(Ye3 24)=Some v)in Read.
assert(CountZ:Yao z tab 24 pos).
{ destruct Count as(D&C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydt _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as<-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in*.
assert(P:Ya pre(strlit "pos")pos)by apply YaT.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcV _ _ _ _ _ _ Writes)as(endst&S16&Mark).
destruct(YacS pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le&De&He).
assert(OrdE:Yao endst tab 48 order).
{ destruct Ord as(D&C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yl z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Value:memory z(Yb1 nodes idx(n2w 8))=value).
{ exact(proj1(proj2(YbmL u z _(Var Local(strlit "value"))_ _(YDB u _ _ _(n2w 8)Bu Iu)Vu S8))). }
destruct(YbQ pre endst _(Var Local(strlit "pos"))_ _(YDB pre _ _ _(n2w 16)Bp Ip)P S16)as(_&_&Other).
change(memory fin(Yb1 nodes idx(n2w 8))=value).
eapply(YbmM endst fin tab nodes idx bytes pos order cap ret value Layout Ix Bound);try exact Mark;try exact OrdE.
all:try(unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply YbWd;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem YbmO {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->YzT s tab idx size stride keys nodes order pos cap ->evaluate(Y1O,s)=(Some(panSem.Return ret),t) ->memory t(Yb1 nodes idx(n2w 8))=value.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydt _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaT]).
destruct(YdA _ _ _ _ _(Ynh YaZB eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZC two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaT _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yao s tab f x ->Yao u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact(YbmN u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores).
Qed.
End QuS.
Module Q9H.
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
Import QT QU QN Qax QAZ QQ QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qaa Qad QaI Qa1 QaA Qa6 Qbe QaZ Qao Qbb QpB Qgn Qes Qe2 QeM QaL Qs1 QdN QdL QBN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxY Qdj Qsz Qab.
Import QuS.
Theorem YbmP {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdQ s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(Yb1 nodes next(n2w 8))=value.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y1P in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YDL entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(YbX2 entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yao s tab off w ->Yao pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply YdC in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydj pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdQ pre tab keys nodes order pos size stride cap).
{ unfold YdQ;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:YzT pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as(R&KL&KR&W&S&L&StrideSlot&KeySlot&NodeSlot&LengthSlot&OrderSlot).
assert(Times:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold YzT;repeat first[assumption|split|lia]. }
pose proof(YbmO pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaT _ _ _)Vp Ready Tail)as Result.
exact Result.
Qed.
Lemma YbmQ {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdQ s tab keys nodes order pos size stride cap ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->memory t(Yb1 nodes idx(n2w 8))=value.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y70 entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
pose proof(YbmP entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as Cell.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(YcV _ _ _ _ _ _ Tail)as(fin&Store&End).
pose proof(Yp4 _ _ _ End)as EndState.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Lp:Ya pre(strlit "nl")idx)by apply YaT.
destruct(YbQ pre fin _(Var Local(strlit "nl"))_ _(Ybg pre _ _(n2w 56)Tp)Lp Store)as(_&_&Other).
change(memory u(Yb1 nodes idx(n2w 8))=value);rewrite EndState;change(memory fin(Yb1 nodes idx(n2w 8))=value).
rewrite Other;[exact Cell|].
destruct Layout as((Low&NR&OR) &_);intro Eq;apply(f_equal w2n)in Eq.
rewrite(Ysb nodes idx(n2w 8)cap ltac:(pose proof(w2n_lt order);lia)Ix ltac:(reflexivity)),Yo in Eq by(pose proof(w2n_lt order);lia).
change(w2n(n2w 8:word 64))with 8 in Eq;lia.
Qed.
Theorem YbmR {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yep s tab ->Ydj s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdQ s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t(Yb1 nodes idx(n2w 8))=value.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZJ entry z tab val eq_refl Empty Call)as ->.
pose proof(YzB entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 YmV=Some(ValWord(n2w 1)))by(cbn[YmV eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If YmV YqD panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YqD,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaO st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yl;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdQ st0 tab keys nodes order pos size stride cap)by(change(YdQ z tab keys nodes order pos size stride cap);unfold YdQ,Yao,Yl;rewrite Dom,Mem;exact Layout).
exact(YbmQ st0 fin tab idx size stride keys nodes order pos cap value ret(YI _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End Q9H.
Module Qbk.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT.
Open Scope N_scope.
Import Ast.
Import string.
Import Qeg QaX QG Qab.
Definition local_destination(dst:option varname):option(varkind*varname):=match dst with Some n=>Some(Local,n)|None=>None end.
Definition YE8 {F}(s:state 64 F)(dst:option varname)(ret:panSem.v 64):=match dst with Some n=>locals s|+ (n,ret)|None=>locals s end.
Lemma Ydi {F}(s t:state 64 F)dst f args:evaluate(Call(Some(local_destination dst,None))f args,s)=(None,t) ->exists body ls sh ret u,QJ.entry_call s f args body ls sh/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\ Yj t=Yj u/\locals t=YE8 s dst ret.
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
End Qbk.
Module Qyr.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Import QjA.
Local Abbreviation YbmS:= (Yh guestFn_htab_new).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YbmT:prog 64:=Call(Some(Some(Local,strlit "binner"),None))(strlit "htab_new") [panLang.Const(n2w 32);panLang.Const(n2w 8)].
Definition YbmU:prog 64:=Call(Some(None,None))(strlit "htab_set") [Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")].
Definition Y3E:=Seq YbmT YbmU.
End Qyr.
Module Q5J.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import string.
Import Qnx Qeg QjA QaX.
Import asm.
Import Qyr.
Local Abbreviation Yin:=(Yh guestFn_merge_tx_into_block).
Definition YbmV:prog 64:=panLang.Call(Some(None,None))(strlit "htab_union_into") [Var Local(strlit "binner");RField 2(Var Local(strlit "s"))].
Definition YJw:exp 64:=Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)).
Definition Y1s:prog 64:=panLang.Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))).
Definition Y0E:=panLang.Seq(If YJw Y3E Y1s)YbmV.
Local Opaque Yi evaluate.
End Q5J.
Module Q0V.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import string.
Import Qnx Qeg QjA QaX.
Import asm.
Import Q5J Qab.
Local Abbreviation Yin:=(Yh guestFn_merge_tx_into_block).
Local Abbreviation Yp8:=(Yh guestFn_htab_get).
Definition YbmW:=Dec(strlit "binner")One(panLang.Const(n2w 0))Y0E.
Definition get_outer:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get") [Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]YbmW.
Example get_decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yp8,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End Q0V.
Module QaEI.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT.
Open Scope N_scope.
Fixpoint local_returns(p:prog 64):option(list(exp 64)):=match p with|Skip=>Some[] |panLang.Return e=>Some[e] |Seq a b|If _ a b=>match local_returns a,local_returns b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end|Dec _ _ _ p|DecCall _ _ _ _ p=>local_returns p|_=>None end.
Local Opaque evaluate.
Theorem YbmX {F} p xs:local_returns p=Some xs ->forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists expr st,List.In expr xs/\ reached root start(panLang.Return expr)st/\eval st expr=Some ret.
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
End QaEI.
Module QGI.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT.
Open Scope N_scope.
Import Ast.
Import string.
Import Qnx Qeg QjA QaX.
Import asm.
Import Q5J Qab Q0V QaEI Qil.
Local Abbreviation Yp8:=(Yh guestFn_htab_get).
Local Abbreviation Yin:=(Yh guestFn_merge_tx_into_block).
Definition YbmY:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition YbmZ:exp 64:=Op Add[Ye3 40;Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)].
Definition Ybma:exp 64:=panLang.RStruct[panLang.Const(n2w 1);panLang.Load One YbmZ].
Example lookup_returns:local_returns Yp8=Some[YbmY;YbmY;Ybma].
Proof. reflexivity. Qed.
Lemma Ybmb {F} p(s t:state 64 F)ret:local_returns p=Some[YbmY;YbmY;Ybma] ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists st val,reached p s(panLang.Return Ybma)st/\ eval st(panLang.Load One YbmZ)=Some val/\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof.
intros Returns Run;destruct(YbmX _ _ Returns p s s t ret(reached_root _ _)Run)as(e&st& [<-|[<-|[<-|[]]]] &At&Read);try solve[left;injection Read as<-;reflexivity].
right;change(eval st(panLang.RStruct[panLang.Const(n2w 1);panLang.Load One YbmZ])=Some ret)in Read.
remember(panLang.Load One YbmZ)as expr in Read;cbn[eval extra.OPT_MMAP]in Read.
destruct(eval st expr)as[v|]eqn:Val in Read;[|discriminate Read];subst expr.
injection Read as<-;exists st,v;auto.
Qed.
Lemma YLQ {F}(s t:state 64 F)ret:evaluate(Yp8,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists st val,reached Yp8 s(panLang.Return Ybma)st/\ eval st(panLang.Load One YbmZ)=Some val/\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof. exact(Ybmb Yp8 s t ret lookup_returns). Qed.
End QGI.
Module QaEJ.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import QeX Qav.
Import string.
Import QaDs Qeg QH8 QaX.
Import asm.
Import Qab Q0V QGI QaDs QeX QH8 Qsz Qeg.
Local Abbreviation Yp8:=(Yh guestFn_htab_get).
Definition Ybmc:=match Yp8 with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition Ybmd(f:mlstring):=bool_decide(f=strlit "memeq").
Definition Ybme(p:prog 64):=match p with panLang.Return(panLang.RStruct[panLang.Const one;panLang.Load One _])=>bool_decide(one=n2w 1)|_=>false end.
Example hit_frame_checks:forallb(YaF Ybme Ybmd)(functions guestAst)=true/\ local_path_check(strlit "t")Ybmd Ybmc=true/\local_path_check(strlit "leaf")Ybmd Ybmc=true/\ checked_frame_control(fun _=>false)Ybmd Ybmc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybmf {F}(start st:state 64 F):code start=Yi ->reached Ybmc start(panLang.Return Ybma)st ->FLOOKUP(locals st)(strlit "t")=FLOOKUP(locals start)(strlit "t") /\ FLOOKUP(locals st)(strlit "leaf")=FLOOKUP(locals start)(strlit "leaf") /\Yj st=Yj start.
Proof.
intros Code At;destruct hit_frame_checks as(Closed&T&Leaf&Frame).
split;[exact(Ybkn Ybme Ybmd _ _ _ Closed Code T _ _ At eq_refl)|split].
- exact(Ybkn Ybme Ybmd _ _ _ Closed Code Leaf _ _ At eq_refl).
- refine(Ybkm Ybme Ybmd Ybmd Ybmc start(fun s=>s=Yj start)Closed(fun _ x=>x)Code _ _ _ Frame eq_refl At eq_refl).
intros f vs p ls rt H L entry finish v Reach Run Initial.
apply bool_decide_spec in H;subst f;lookup_merge_table_body L(Yh guestFn_memeq).
rewrite(YZw entry finish _(YJ _ _ Code _ _ Reach)Run);exact Initial.
Qed.
End QaEJ.
Module Q0c.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import string.
Import Qeg QU QaX.
Import asm.
Import Qab Q0V QGI Qeg QaBb QaEJ Qax.
Import lemmas.
Import Qdj.
Local Abbreviation Yp8:= (Yh guestFn_htab_get).
Local Abbreviation find_body:= (Yh guestFn_htab_find_leaf).
Local Opaque evaluate Yi.
Lemma Ybmg {F}(s t:state 64 F)tab key ret:code s=Yi ->Ya s(strlit "key")key ->Ya s(strlit "t")tab ->Yep s tab ->evaluate(Yp8,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Proof.
intros C K T Empty Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(YaZJ en z tab v eq_refl Empty Call)as ->.
lazymatch type of Tail with evaluate(_,?x)=_=>set(cont:=x)in*end.
assert(L:Ya cont(strlit "leaf")(n2w 0))by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite L in Tail.
change(evaluate(panLang.Return YbmY,cont)=(Some(panSem.Return ret),u))in Tail||idtac.
rewrite(evaluate_eqn(panLang.Return _))in Tail.
change((Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])),empty_locals cont)=(Some(panSem.Return ret),u))in Tail.
now injection Tail.
Qed.
End Q0c.
Module QaEK.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import string.
Import Qeg QU QaX.
Import asm.
Import Qab Q0V QGI Qsz Qeg Qh3 QaBb QaEJ QsX QaCB Qax QaL Qe2.
Import lemmas.
Local Abbreviation Yp8:= (Yh guestFn_htab_get).
Local Abbreviation find_body:= (Yh guestFn_htab_find_leaf).
Local Opaque Yi evaluate.
Lemma Ybmh {F}(s:state 64 F)tab nodes leaf result:Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->Yao s tab 40 nodes ->eval s(panLang.Load One YbmZ)=Some(ValWord result) ->memory s(Yb1 nodes leaf(n2w 8))=Word result.
Proof.
intros T L[D N]Read.
assert(A:eval s YbmZ=Some(ValWord(Yb1 nodes leaf(n2w 8)))).
{ unfold YbmZ;cbn[eval extra.OPT_MMAP];rewrite(Ydt _ _ _ _ T D N),L.
change(Some(ValWord(nodes+(leaf*n2w 32+(n2w 8+n2w 0)))%w)=Some(ValWord(Yb1 nodes leaf(n2w 8))));rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn[eval]in Read;rewrite A in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
destruct(classical_dec _)in Read;[|discriminate Read];destruct(memory s(Yb1 nodes leaf(n2w 8)))eqn:H;injection Read as<-;reflexivity.
Qed.
Lemma Ybmi next stop a b:lookup_path next stop a b ->stop b.
Proof. intro Path;induction Path;assumption. Qed.
Theorem Ybmj {F}(s t:state 64 F)tab key bytes nodes root live tag ptr:code s=Yi ->Ya s(strlit "key")key ->Ya s(strlit "t")tab ->Yao s tab 0 bytes ->Yao s tab 40 nodes ->Yao s tab 56 root ->YqH s nodes(bytes*n2w 8)%w live tag ->live root ->(forall i,live i ->i<>n2w 0) ->evaluate(Yp8,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),t) ->exists leaf,live leaf/\tag leaf=(bytes*n2w 8)%w/\ memory s(Yb1 nodes leaf(n2w 8))=Word ptr.
Proof.
intros C K T B N R Tree Top NZ Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&ret&z&u&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct(Ybbw en z tab bytes nodes root live tag key ret eq_refl eq_refl B N R Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Ybmi _ _ _ _ Path)as[Zero|Terminal];[contradiction(NZ leaf Valid)|].
pose proof(YzB en z _ C Call)as Frame.
set(cont:=set_var(strlit "leaf")(ValWord leaf)(set_locals(locals s)z))in*.
assert(InitialFrame:Yj cont=Yj s)by exact Frame.
change(evaluate(Ybmc,cont)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),u))in Tail.
destruct(Ybmb Ybmc cont u _ eq_refl Tail)as[Bad|(st&val&Site&Read&Eq)];[discriminate Bad|injection Eq as<-].
destruct(Ybmf cont st(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Site)as(Tst&Leaf&Fr).
assert(Tab:Ya st(strlit "t")tab)by(unfold Ya;rewrite Tst;unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(L:Ya st(strlit "leaf")leaf)by(unfold Ya;rewrite Leaf;unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Slot:Yao st tab 40 nodes)by(change(Yao(Yj st)tab 40 nodes);rewrite Fr,InitialFrame;exact N).
exists leaf;split;[exact Valid|split;[exact Terminal|]];pose proof(Ybmh st tab nodes leaf ptr Tab L Slot Read)as Cell.
change(memory(Yj st)(Yb1 nodes leaf(n2w 8))=Word ptr)in Cell;rewrite Fr,InitialFrame in Cell;exact Cell.
Qed.
End QaEK.
Module QwA.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import QeX.
Import string.
Import Qnx Qeg QjA QU QaX.
Import asm.
Import Q5J Qab Q0V QGI QeX Qsz Qeg Qur Qh3 QaBb QaEJ QaL Qe2.
Import lemmas.
Import Q0c Qdj QaEK QbL.
Local Abbreviation Yp8:=(Yh guestFn_htab_get).
Local Abbreviation Yin:=(Yh guestFn_merge_tx_into_block).
Definition Ybmk(f:mlstring):=bool_decide(f=strlit "htab_find_leaf" \/f=strlit "memeq").
Lemma Ywu {F}(s t:state 64 F)v:code s=Yi ->evaluate(Yp8,s)=(Some(panSem.Return v),t) ->Yj t=Yj s.
Proof.
intros C Run;refine(YNu Yp8 s(fun st=>st=Yj s)C(fun _=>false)Ybmk _ ltac:(intros p H;discriminate H)Yp8 eq_refl s t _(reached_root _ _)Run I eq_refl).
intros f vs p ls rt H L entry finish r At E Initial;apply bool_decide_spec in H as[->| ->].
- lookup_merge_table_body L(Yh guestFn_htab_find_leaf).
rewrite(YzB entry finish _(YJ _ _ C _ _ At)E);exact Initial.
- lookup_merge_table_body L(Yh guestFn_memeq).
rewrite(YZw entry finish _(YJ _ _ C _ _ At)E);exact Initial.
Qed.
Definition Ybml {F}(s:state 64 F)(t:word 64)(owns:word 64->Prop):=exists bytes nodes root live tag,Yao s t 0 bytes/\Yao s t 40 nodes/\ Yao s t 56 root/\YqH s nodes(bytes*n2w 8)%w live tag/\live root/\ (forall i,live i ->i<>n2w 0) /\ forall i v,live i ->tag i=(bytes*n2w 8)%w ->memory s(Yb1 nodes i(n2w 8))=Word v ->owns v.
Lemma Ybmm {F}(s t:state 64 F)tab key value owns:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ybml s tab owns ->evaluate(Yp8,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),t) ->owns value.
Proof.
intros C T K(bytes&nodes&root&live&tag&B&N&R&Tree&Top&NZ&Row)Run.
destruct(Ybmj s t tab key bytes nodes root live tag value C K T B N R Tree Top NZ Run)as(i&Valid&Terminal&Read);exact(Row i value Valid Terminal Read).
Qed.
Definition YpR {F}(s:state 64 F)tab owns:=Yep s tab \/Ybml s tab owns.
Lemma YNP {F}(s t:state 64 F)tab key value owns:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->YpR s tab owns ->evaluate(Yp8,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),t) ->owns value.
Proof.
intros C T K[Empty|Rows]Run;[pose proof(Ybmg s t tab key _ C K T Empty Run);discriminate|].
exact(Ybmm s t tab key value owns C T K Rows Run).
Qed.
Local Opaque evaluate Yi.
End QwA.
Module Qp0.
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
Import QN QT QaP Qh5 Qeg Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qj7 Qab QgQ.
Import alignment.
Import Qh7.
Import Qe2 QwA.
Definition YuH {F}(s:state 64 F) (nodes bits next:word 64) (owns:word 64 ->Prop):=forall i v,0<w2n i<w2n next ->YfQ s nodes i 24 bits ->YfQ s nodes i 8 v ->owns v.
Lemma Ybmn {F}(s:state 64 F)tab ks ns ord size stride cap pos next owns:YwF s tab ks ns ord size stride cap pos next ->YuH s ns(n2w(size*8))next owns ->Ybml s tab owns.
Proof.
intros(_&root&live&tag& (Index&_) &Bound)Rows.
destruct Index as(_&_&Len&_&Nodes&_&Root& (Tree&Top&NZ&_) &_).
exists(n2w size),ns,root,live,tag;split;[exact Len|split;[exact Nodes|split;[exact Root|split;[exact Tree|split;[exact Top|]]]]].
split;[intros i L E;specialize(Bound i L);subst i;change(0<0<w2n next)in Bound;lia|].
intros i v L Term Value;apply(Rows i v(Bound i L));[|exact Value].
rewrite<-word_mul_n2w,<-Term;exact(proj1(proj1(Tree i L))).
Qed.
Lemma Ybmo {F}(s t:state 64 F)old new bits next owns:YuH s old bits next owns -> (forall i lane,0<w2n i<w2n next ->(lane=1 \/lane=3) ->memory t(Yb1 new i(n2w(8*lane)))=memory s(Yb1 old i(n2w(8*lane)))) ->YuH t new bits next owns.
Proof.
intros Rows Copy i v I Tag Val;apply(Rows i v I);unfold YfQ in*.
- pose proof(Copy i 3 I(or_intror eq_refl))as H;change(8*3)with 24 in H;congruence.
- pose proof(Copy i 1 I(or_introl eq_refl))as H;change(8*1)with 8 in H;congruence.
Qed.
Lemma Ybmp {F}(s:state 64 F)nodes bits next(after:word 64)owns:w2n after=w2n next+1 ->YuH s nodes bits next owns -> (forall v,YfQ s nodes next 24 bits ->YfQ s nodes next 8 v ->owns v) ->YuH s nodes bits after owns.
Proof.
intros End Rows New i v Bound Tag V;destruct(N.eq_dec(w2n i)(w2n next))as[E|E].
- apply w2n_11 in E;subst i;auto.
- apply(Rows i v);[lia|exact Tag|exact V].
Qed.
End Qp0.
Module QaEL.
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
Import QN QT QU QaP Qh5 Qeg Qbe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qae Qj7 Qab.
Import alignment.
Import Qh7.
Import Qe2 Qp0 QPz Q6z Q5i QCu Qzu Qil.
Lemma Ybmq tab nodes order cap ni nl n p i off v:YmX tab nodes order cap ->w2n i<=cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap -> (off=24 \/(off=8/\ i<>ni/\ i<>p)) -> ~List.In(Yb1 nodes i(n2w off),v)(YR4 tab nodes ni nl n p).
Proof.
intros(Floor&Room&End)I Ni Nl Nn P Fields Writes.
assert(O:off<32)by lia.
assert(H:forall j k,w2n j<=cap ->k<32 ->Yb1 nodes j(n2w k)=Yb1 nodes i(n2w off) ->i=j/\off=k).
{ intros j k J K Eq;exact(YbYD nodes order cap i j off k Room I J O K(eq_sym Eq)). }
assert(Sep:Ywe tab nodes cap)by(unfold Ywe;pose proof(w2n_lt order);split;[lia|split;[lia|now left]]).
assert(Dtab:(tab+n2w 56)%w<>Yb1 nodes i(n2w off)).
{ apply(YAh tab nodes cap i _ 56 Sep I);[rewrite w2n_n2w,N.mod_small;[lia|change(off<18446744073709551616);lia]|lia]. }
cbn[YR4 List.In]in Writes.
repeat destruct Writes as[Pair|Writes];try contradiction;pose proof(f_equal(@fst(word 64)(word 64))Pair)as Eq;cbn[fst]in Eq;first[exact(Dtab Eq)|match type of Eq with Yb1 _ ?j(n2w ?k)=_=>destruct(H j k ltac:(assumption)ltac:(lia)Eq);intuition congruence end].
Qed.
Theorem Ybmr {F}(s t:state 64 F)tab nodes order cap ni nl n p ret bits next owns:YmX tab nodes order cap ->w2n next<=cap+1 ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap -> ~YfQ s nodes ni 24 bits ->(p=n2w 0 \/~YfQ s nodes p 24 bits) ->YuH s nodes bits next owns ->Ya s(strlit "t")tab ->eval s(Ye3 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuZ,s)=(Some(panSem.Return ret),t) ->YuH t nodes bits next owns.
Proof.
intros R Bound Ni Nl Nn P New Parent Rows T Read Bi Bl Bn Bp Run i v Id Tag V.
pose proof(YbYK s t tab nodes ni nl n p ret T Read Bi Bl Bn Bp Run)as Effect.
assert(Keep:forall off,(off=24 \/(off=8/\ i<>ni/\ i<>p)) ->memory t(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off))).
{ intros off Field;destruct(Effect(Yb1 nodes i(n2w off)))as[Same|(w&_&Write)];[exact Same|].
exfalso;exact(Ybmq tab nodes order cap ni nl n p i off w R ltac:(lia)Ni Nl Nn P Field Write). }
unfold YfQ in Tag,V;rewrite(Keep 24(or_introl eq_refl))in Tag.
apply(Rows i v Id Tag);unfold YfQ;rewrite<-Keep;[exact V|right;split;[reflexivity|]].
split;intro E;subst i;[exact(New Tag)|destruct Parent as[Z|Diff];[subst p;change(0<0<w2n next)in Id;lia|exact(Diff Tag)]].
Qed.
End QaEL.
Module QaEM.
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
Import QN QT QU QQ QaP Qad Qaa Qh5 Qeg Qbe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QdN Qes Qae Qj7 Qab.
Import alignment.
Import Qh7.
Import QaL.
Import QoE Qp0 Q9H QaBE QaDy Qek QAZ Qes QDv QZ.
Theorem Ybms {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret owns:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "value")value ->Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdQ s tab keys nodes order pos size stride cap ->YuH s nodes(n2w(size*8))next owns ->owns value ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YuH t nodes(n2w(size*8)) (next+n2w 1)%w owns.
Proof.
intros M T V Head Ix P Layout Rows New Run.
destruct(YbZm s t tab next size stride keys nodes order pos cap(Word value)ret M T V Head Ix P Layout Run)as(Old&_).
pose proof(YbmP s t tab next size stride keys nodes order pos cap(Word value)ret M T V Head Ix P Layout Run)as Stored.
pose proof Layout as((_&_&Room) &_);change(w2n Yy)with 2952790016 in Room.
apply(Ybmp t nodes(n2w(size*8))next _ owns).
- apply Yo;change(dimword 64)with 18446744073709551616;lia.
- apply(Ybmo s t nodes nodes _ next owns Rows).
intros i lane Range Case;apply Old;[lia|intro E;subst i;lia|lia].
- intros v _ R;unfold YfQ in R;rewrite Stored in R;injection R as<-;exact New.
Qed.
Theorem Ybmt {F} (s t:state 64 F)tab heap old order idx cap stride ret bits owns:code s=Yi ->YmX tab old order cap ->Yl s tab 40=Word old ->Yl s tab 48=Word order ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->Yi9 cap stride ->YjM cap stride ->w2n idx=cap+1 ->YuH s old bits idx owns ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists nodes,Yl t tab 40=Word nodes/\YuH t nodes bits idx owns.
Proof.
intros C R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Edge Rows Run.
destruct(YblM s t tab heap old order idx cap stride ret C R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run)as(nodes&ord&Ns&_&_&_&_&_&_&Copy&_).
exists nodes;split;[exact Ns|apply(Ybmo s t old nodes bits idx owns Rows)].
intros i lane Range Cases;apply Copy;lia.
Qed.
Theorem Ybmu {F}(s t:state 64 F)tab nodes order next cap bit bits ret owns:YmX tab nodes order cap ->w2n next<=cap ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->YDL s tab next(n2w cap) ->Yao s tab 40 nodes ->YuH s nodes bits next owns ->bit<>bits ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->YuH t nodes bits(next+n2w 1)%w owns.
Proof.
intros R Ix C T B Head Ns Rows Diff Run.
destruct(YbYF s t tab nodes order next cap bit ret R Ix C T B Head Ns Run)as(_&Tag&_&Old&_).
destruct R as(_&_&Room);change(w2n Yy)with 2952790016 in Room.
apply(Ybmp t nodes bits next _ owns).
- apply Yo;change(dimword 64)with 18446744073709551616;lia.
- apply(Ybmo s t nodes nodes _ next owns Rows).
intros i lane Range Case;apply Old;[lia|intro E;subst i;lia|lia].
- intros v E;unfold YfQ in Tag,E;congruence.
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
Import QT QU QN Qax QAZ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qaa Qad QN QT QsX Qa6 Qbe Qao Qbb Qgn Qzu Qs1 QdL.
Import Q6L Qlj QDv Q4d Q38 QaEL QaEM Qp0.
Theorem Ybmv {F}(s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret owns:let bits:=(n2w size*n2w 8)%w in YzT s tab ni size stride keys nodes order count cap ->YKl s nodes root bits cap live tag ->w2n nl<=cap ->~live ni ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->YDL s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->YuH s nodes bits ni owns ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->YuH t nodes bits(ni+n2w 1)%w owns.
Proof.
intros bits Layout Tree BL Fresh Sub Par Strict Head Code Bit T L N P Rows Run.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&_&_&_&_&_&_&Ns&_).
pose proof Tree as(Ordered&Top&Bound&_).
assert(Small:w2n d<w2n bits)by(pose proof(proj1(proj2(Ordered n Sub)));lia).
destruct(YbYF entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call)as(-> &Internal&Header&Other&_).
pose proof(Ybmu entry z tab nodes order ni cap d bits(ValWord ni)owns Ranges BI Code eq_refl eq_refl Head Ns Rows ltac:(intro E;rewrite E in Small;lia)Call)as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bound p Valid)]).
pose proof Ranges as(_&_&End);change(w2n Yy)with 2952790016 in End.
apply(Ybmr pre fin tab nodes order cap ni nl n p ret bits(ni+n2w 1)%w owns Ranges ltac:(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia)BI BL(Bound n Sub)BP).
- change(~YfQ z nodes ni 24 bits);unfold YfQ in Internal;intro E;unfold YfQ in E;rewrite Internal in E;injection E as Eq;rewrite Eq in Small;lia.
- destruct Par as[(-> &_)|(Valid&Cut&_)];[now left|right].
pose proof(proj1(proj1(Ordered p Valid)))as Tag;change(~YfQ z nodes p 24 bits);unfold YfQ.
rewrite Other by(first[exact BP|intro E;subst p;contradiction|lia]);change(~YfQ s nodes p 24 bits);unfold YfQ in Tag|- *;rewrite Tag;intro E;injection E as Eq;rewrite Eq in Cut;lia.
- exact Kept.
- apply Yat;[discriminate|exact T].
- apply(Ydt pre tab 40 nodes ltac:(apply Yat;[discriminate|exact T]));[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|change(Yl z tab 40=Word nodes);rewrite Header by lia;exact(proj2 Ns)].
- apply YaT.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.
End QaEN.
Module QaEO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qax QdL QZ.
Import asm.
Import Qmk Qbe QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qax Qek QQ QZ Qae Qh5 Qaa Qad QN QT Qa6 Qbe Qao Qbb QoE Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ Qaa QoE QaL Qes QdN Q8C Q4d Q38 QSW QaE0 Q6S QaEM Qp0 QaCF.
Theorem Ybmw {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret bits owns:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->YKq s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yi9 cap stride ->YjM cap stride ->w2n idx=cap+1 ->YuH s old bits idx owns ->d<>bits ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->exists nodes,Yao t tab 40 nodes/\YuH t nodes bits(idx+n2w 1)%w owns.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Edge Rows Diff Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5O,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YblO entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> &nodes&ord&Layout2&Stage2&Parent).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(YZ6 pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout as(Ranges&_&_&_&_&_&_&_& [_ Old] &_& [_ Ord]).
destruct(Ybmt entry z tab heap old order idx cap stride(ValWord idx)bits owns C Ranges Old Ord eq_refl Head Hp Lim Al AO End ltac:(lia)Fit Large Edge Rows Call)as(ns&Stored&Kept).
pose proof Layout2 as(R2&_&_&_&_&_&_&_&Slot&_).
assert(Same:ns=nodes)by(pose proof(proj2 Slot)as S;change(Yl z tab 40=Word nodes)in S;congruence).
subst ns.
destruct(Ybc1 pre fin tab nodes ord idx(2*cap)d ret R2 ltac:(lia) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Slot Tail)as(_&Tag&Header&Other&_).
exists nodes;split.
- change(Yao fin tab 40 nodes);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Slot)|rewrite Header by lia;exact(proj2 Slot)].
- apply(Ybmp fin nodes bits idx _ owns).
+apply Yo;destruct R2 as(_&_&B);change(w2n Yy)with 2952790016 in B;change(dimword 64)with 18446744073709551616;lia.
+apply(Ybmo pre fin nodes nodes bits idx owns Kept);intros i lane I Case;apply Other;[lia|intro E;subst i;lia|lia].
+intros v E;unfold YfQ in E,Tag;congruence.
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
Import QT QN QU Qao Qab QdL.
Import asm.
Import Qmk Qbe QaR QfR Qqm QJ.
Import alignment.
Import QU Qh5 QN QT QsX Qa6 Qbe Qao Qbb Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import QaCG Qp0 QaEL Qzu.
Theorem Ybmx {F}(s t:state 64 F)tab keys nodes ord root size stride pos ni nl n p d cap live tag next owns ret:let bits:=(n2w size*n2w 8)%w in Ybc2 s tab keys nodes ord root size stride pos ni nl n p d cap live tag ->live n ->w2n d<w2n bits ->w2n next<=cap+1 ->w2n nl<=cap ->YuH s nodes bits next owns ->Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuZ,s)=(Some(panSem.Return ret),t) ->YuH t nodes bits next owns.
Proof.
intros bits((R&BI&_&_&_&_&_&_&_&NS&_) & (_& (Tree&Top&Bounds&_) &_) &Parent& (Node&_) &_)Live Strict End BL Rows T I L N P Run.
assert(BP:w2n p<=cap)by(destruct Parent as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
apply(Ybmr s t tab nodes ord cap ni nl n p ret bits next owns R End BI BL(Bounds n Live)BP).
- intro E;unfold YfQ in Node,E;rewrite Node in E;injection E as Eq;rewrite Eq in Strict;lia.
- destruct Parent as[(-> &_)|(Valid&Cut&_)];[now left|right].
pose proof(proj1(proj1(Tree p Valid)))as Tag;unfold YfQ in Tag;intro E;unfold YfQ in E;rewrite Tag in E;injection E as Eq;rewrite Eq in Cut;lia.
- exact Rows.
- exact T.
- exact(Ydt s tab 40 nodes T(proj1 NS)(proj2 NS)).
- exact I.
- exact L.
- exact N.
- exact P.
- exact Run.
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
Import QT QN QU Qao Qab Qax QdL.
Import asm.
Import Qmk Qbe QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qax Qek QQ Qae Qh5 Qaa Qad QN QT Qa6 Qbe Qao Qbb QoE QkS Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae Qlj QQ Qaa QoE Qes QdN Q8C Q4d Q38 Qzu QQe QaE5 Q9l QQS Q5W QaEO QaEP Qp0.
Theorem Ybmy {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret owns:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->YKq s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->Yi9 cap stride ->YjM cap stride ->w2n idx=cap+1 ->YuH s old(n2w size*n2w 8)%w idx owns ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->exists nodes ord,YuH t nodes(n2w size*n2w 8)%w(idx+n2w 1)%w owns/\YDY t tab nodes ord(YqN p idx root)(n2w size)count(2*cap)(YkR live idx nl)(Ymb tag idx nl d(n2w size*n2w 8)%w).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Edge Rows Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]YuZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yblh entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> &moved&ord&Layout& (Root&Tree&Leaf&Back&Entries) &Parent&Internal&D8&D16).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(D:w2n d<w2n((n2w size:word 64)*n2w 8)%w)by(pose proof Stage as(_& (Tr&_) &_);pose proof(proj1(proj2(Tr n Sub)));lia).
destruct(Ybmw entry z tab heap keys old order root size pos nl idx cap stride live tag p n d(ValWord idx) (n2w size*n2w 8)%w owns M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Edge Rows ltac:(intros E;rewrite E in D;lia)Call)as(ns&S&Kept).
assert(NS:ns=moved)by(destruct Layout as(_&_&_&_&_&_&_&_&_& [_ X] &_);destruct S as[_ Y];rewrite X in Y;now injection Y).
subst ns;exists moved,ord;split.
{ apply(Ybmx pre fin tab heap moved ord root size stride pos idx nl n p d(2*cap)live tag(idx+n2w 1)%w owns ret).
- exact(conj Layout(conj(conj Root(conj Tree(conj Leaf(conj Back Entries))))(conj Parent(conj Internal(conj D8 D16))))).
- exact Sub.
- exact D.
- destruct Layout as((_&_&Room) &_);change(w2n Yy)with 2952790016 in Room;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- lia.
- exact Kept.
- apply Yat;[discriminate|exact T].
- apply YaT.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail. }
change(YDY fin tab moved ord(YqN p idx root)(n2w size)count(2*cap)(YkR live idx nl)(Ymb tag idx nl d(n2w size*n2w 8)%w)).
apply(Yba4 pre fin tab moved ord heap size stride(2*cap)root count idx nl n p d live tag ret Layout Root Tree NZ ltac:(lia)ltac:(intro E;rewrite E in Bound;lia)IZ LZ Fresh Free Sub Parent Strict Internal Leaf).
- change(w2n(Yk5 z moved nl 16)<=2*cap);rewrite(link_value _ _ _ _ _ Back);lia.
- exact D8.
- exact D16.
- exact Entries.
- apply Yat;[discriminate|exact T].
- apply YaT.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.
End QaEQ.
Module QaER.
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
Import QT QU QN Qax QAZ Qek QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qaa Qad QN QT Qa6 Qbe QaZ Qao Qbb Qgn Qes QoE Qzu Qe2 QaL Qs1 QdL.
Import Q6L Qlj QaBE Q6S QaAb QBN QdN QaBF QnP Q4d Q38.
Import alignment.
Import Parameters.
Import Q8C Qes QoE QaCX QaEF QaCW QaEN QaEQ QaEM Qp0.
Theorem Ybmz {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap root next n p d live tag value ret owns:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in YdQ s tab keys nodes order pos size stride cap ->YDY s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next<=cap ->w2n pos<cap ->2<=cap -> (forall i,live i ->0<w2n i<w2n next) ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "value")value ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->YuH s nodes bits next owns ->owns value ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->Yao t tab 64(ni+n2w 1)%w/\exists ns,Yao t tab 40 ns/\YuH t ns bits(ni+n2w 1)%w owns.
Proof.
intros ni count bits Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Bound Pos Min Before Sub Par Strict Hp Lim KB An Ao End M T Bit V N P Rows New Run.
assert(Free:~live next)by(intro H;specialize(Before next H);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i H E;specialize(Before i H);subst i;change(0<0<w2n next)in Before;lia).
assert(LZ:next<>n2w 0)by(intro E;rewrite E in Bound;change(0<0<=cap)in Bound;lia).
split.
{ pose proof(Before n Sub)as BN;assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
assert(Floor:w2n tab+88<=w2n heap)by(destruct Ranges as(Floor&NR&OR);lia).
assert(Header:exists c,Ydj t tab(n2w 0)(ni+n2w 1)%w c stride).
{ destruct(N.eq_dec(w2n next)cap)as[Edge|Spare].
- destruct(Ybly s t tab heap keys nodes order pos size stride cap next n p d(Word value)ret(conj Lay Head)Hp Floor Lim Min Edge Pos ltac:(lia)BP M T Bit V N P Run)as(ns&ord&_&Done);eauto.
- destruct(Ybcg s t tab keys nodes order pos size stride cap next n p d(Word value)ret(conj Lay Head)ltac:(lia)Pos ltac:(lia)BP M T Bit V N P Run)as(_&Done);eauto. }
destruct Header as(c&H);apply H;right;left;reflexivity. }
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yo;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yo;lia).
destruct(Y70 entry z tab next size stride keys nodes order pos cap(Word value)id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbX9 entry z tab next size stride keys nodes order pos cap(Word value)_ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZm entry z tab next size stride keys nodes order pos cap(Word value)_ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YKl pre nodes root bits cap live tag).
{ apply(Y2y s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yl2 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yl2,YfQ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YKq pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZn entry z tab next size stride keys nodes order pos cap(Word value)_ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Ybms entry z tab next size stride keys nodes order pos cap value(ValWord next)owns M eq_refl eq_refl Head B Pos Lay ltac:(rewrite<-word_mul_n2w;exact Rows)New Call)as More.
change(YuH pre nodes(n2w(size*8))ni owns)in More;rewrite<-word_mul_n2w in More.
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Hp2:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Gl;exact Hp).
destruct(N.eq_dec(w2n next)cap)as[Edge|Spare].
- assert(Fits:Yi9 cap stride/\YjM cap stride).
{ unfold Yi9,YjM;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
destruct(Ybmy pre fin tab heap keys nodes order root size pos next ni cap stride live tag p n d ret owns(YI _ _ _ _ Call M)ltac:(destruct Ranges as(_&NR&_);lia)Layout Stage Pr ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)ltac:(lia)More Tail)as(ns&ord&Done&_&_&_&_&Node&_).
exists ns;split;[exact Node|exact Done].
- assert(S:YzT pre tab ni size stride keys nodes order count cap)by(apply YZ6;[exact Layout|lia]).
assert(H:YDL pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(Code:code pre=Yi)by exact(proj1(YI _ _ _ _ Call M)).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
pose proof(Ybcf pre fin tab keys nodes order count size stride cap ni next n p d ret(conj Layout Next)ltac:(lia)B(Bounds n Sub)BP Code Tp Dp(YaT _ _ _)Np Pp Tail)as((_&_&_&_&_&_&_&_&Ns&_) &_).
exists nodes;split;[exact Ns|].
exact(Ybmv pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret owns S Tr B ltac:(intro I;specialize(Before ni I);lia)Sub Pr Strict H Code Dp Tp(YaT _ _ _)Np Pp More Tail).
Qed.
End QaER.
Module Qor.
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
Import Qae Qh5 Qad QsX Qa6 Qao Qbb Qgn Qes Qzu QaL QdL.
Import Qlj Q6L Q4d Q38.
Import alignment.
Import Qna Qm0 QaBi Q8y.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdN.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBe QaBb QAh Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaER Qp0.
Definition YhN {F}(s:state 64 F)tab bits owns:=exists nodes next,Yao s tab 40 nodes/\Yao s tab 64 next/\YuH s nodes bits next owns.
Theorem Ybn0 {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret owns:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->YDY s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "value")value ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YLY s nodes live tag stored bits ->YQ7 s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->YuH s nodes bits next owns ->owns value ->evaluate(YE1 YjI,s)=(Some(panSem.Return ret),t) ->YhN t tab bits owns.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Rows New Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Ybat s t YjI nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydt s tab 40 nodes T ND NV)(Ydt s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:Ya u(strlit "value")value)by(unfold Ya;rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Post:YhN fin tab bits owns).
{ assert(Result:Yao fin tab 64(ni+n2w 1)%w/\exists ns,Yao fin tab 40 ns/\YuH fin ns bits(ni+n2w 1)%w owns).
{ apply(Ybmz u fin tab heap keys nodes order pos size stride cap root next i p d live tag value ret owns);try assumption;try lia.
all:first[change(YdQ(Yj u)tab keys nodes order pos size stride cap)|change(YDY(Yj u)tab nodes order root(n2w size)pos cap live tag)|change(Ydj(Yj u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yl2(Yj u)nodes)root d p i)|change(mapped(Yj u))|change(Yn(Yj u)heap)|change(YuH(Yj u)nodes bits next owns)];rewrite Fr;assumption. }
destruct Result as(Next&ns&Slot&Keep);exists ns,(ni+n2w 1)%w;auto. }
change(YhN(Yj t)tab bits owns);rewrite<-Final;exact Post.
Qed.
End Qor.
Module QaES.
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
Import QN QT QU QaP Qh5 Qeg Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qj7 Qab.
Import alignment.
Import Qh7.
Import Qe2 Qp0 QPz Qil Qam QaBs QuS QQx.
Theorem Ybn1 {F}(s t:state 64 F) (nodes order:word 64)cap idx value ret bits next owns:w2n nodes+(cap+1)*32<=w2n order ->w2n next<=cap+1 ->w2n idx<=cap ->eval s(Ye3 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->Ya s(strlit "value")value ->YuH s nodes bits next owns ->owns value ->evaluate(YQa,s)=(Some(panSem.Return ret),t) ->YuH t nodes bits next owns.
Proof.
intros Room Bound Ix Nodes Leaf V Rows New Run.
change(evaluate(Seq(Store YbbM(Var Local(strlit "value"))) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YcV _ _ _ _ _ _ Run)as(u&Write&Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;destruct(_<=?_)in Done;[injection Done as _<-|discriminate Done].
assert(A:eval s YbbM=Some(ValWord(Yb1 nodes idx(n2w 8)))).
{ unfold YbbM;cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
destruct(YbmL s u YbbM(Var Local(strlit "value"))_(Word value)A V Write)as(_&Written&Old).
change(YuH u nodes bits next owns);intros i v I Tag Val;unfold YfQ in*.
destruct(decide(Yb1 nodes i(n2w 8)=Yb1 nodes idx(n2w 8)))as[Eq|Diff].
- rewrite Eq,Written in Val;injection Val as<-;exact New.
- apply(Rows i v I);unfold YfQ.
+rewrite<-Old;[exact Tag|]. intro E.
destruct(YbYD nodes order cap i idx 24 8 Room ltac:(lia)Ix ltac:(lia)ltac:(lia)E);discriminate.
+rewrite<-Old by exact Diff;exact Val.
Qed.
End QaES.
Module QaET.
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
Import Qae Qh5 Qad QsX Qa6 Qbe Qao Qbb Qgn Qes QdL.
Import Q6L.
Import alignment.
Import Qm0 QPQ Q8y.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdN.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBb Qab QaCX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QOe QQx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qd4 Qp0 Qor QaES.
Theorem Ybn2 {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next live tag value key leaf ret owns:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdQ s tab keys nodes order pos size stride cap ->YvD s tab nodes order root size pos cap live tag stored ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "value")value ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->Ylj size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yo7=Some(ValWord(stored leaf)) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->YuH s nodes bits next owns ->owns value ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->YhN t tab bits owns.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M T V Key Len Width Leaf Live Tag A Path Rows NewValue Run.
destruct(Ybbo s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Lp:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vp:Ya pre(strlit "value")value)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(Ybch pre fin tab keys nodes order pos size stride cap next leaf(Word value)ret(conj Lay Head)ltac:(lia)Tp Lp Vp Up)as(Layout&Header).
pose proof Layout as(_&_&_&_&_&_&_&_&Ns&_).
pose proof Lay as((_&NR&_) &_&_&_&_&_&_&_&Os&_).
change(YhN(Yj t)tab bits owns);rewrite Frame.
exists nodes,next;split;[exact Ns|split;[apply Header;right;left;reflexivity|]].
exact(Ybn1 pre fin nodes order cap leaf value ret bits next owns NR ltac:(lia)ltac:(lia) (Ydt pre tab 40 nodes Tp(proj1 Os)(proj2 Os))Lp Vp Rows NewValue Up).
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(Ybbm _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:Ya pre(strlit "value")value)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
change(YhN(Yj t)tab bits owns);rewrite Frame.
exact(Ybn0 pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret owns Lay Index Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path Rows NewValue New).
Qed.
End QaET.
Module QaEU.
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
Import QT QU QN Qax QQ Qil.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad Qa1 QsX Qa6 Qbe Qao Qbb Qgn Qes QeM QaL QdL.
Import Q6L.
Import alignment.
Import Qm0 Q7U Q8y.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdN.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaBb Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QOe QQx QaCA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaCB QU9 Qsz QxY QgQ Qd4 Qp0 Qor QaET.
Theorem Ybn3 {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next value key ret owns:YwF s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "value")value ->Ya s(strlit "key")key ->Ylj size ->YuH s nodes(n2w size*n2w 8)%w next owns ->owns value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YhN t tab(n2w size*n2w 8)%w owns.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Min Hp Limit Base An Ao BeforeEnd M T V K Width Rows New Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye3 0)=Some len)in Read;rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye3 8)=Some str)in ReadS.
rewrite(Ydt _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybbw entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXq entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzB entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye3 32)=Some keyptr)in KR;rewrite(Ydt _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmV YqD panLang.Skip)YqM,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmV=Some(ValWord(n2w 0))).
{ cbn[YmV eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yo7=Some(ValWord(stored leaf))).
{ unfold Yo7,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(YhN last tab(n2w size*n2w 8)%w owns).
apply(Ybn2 st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret owns).
- change(YdQ(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(Ybbv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(Yn(Yj st0)heap);rewrite F0;exact Hp.
- exact Limit.
- exact Base.
- exact An.
- exact Ao.
- exact BeforeEnd.
- exact Before.
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold Ya,st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YuK(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- change(YuH(Yj st0)nodes(n2w size*n2w 8)%w next owns);rewrite F0;exact Rows.
- exact New.
- exact End.
Qed.
End QaEU.
Module QsK.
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
Import QN QT QU QQ QaP Qad Qh5 Qeg Qbe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qd4 Qae QjA Qj7 Qab.
Import alignment.
Import Qfu Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qgl Qhr Q9H Qp0 Qor QaEU Qc8 QaL QwA.
Lemma Ybn4 {F}(s:state 64 F)tab ns next bits owns:Yao s tab 40 ns ->Yao s tab 64 next ->YhN s tab bits owns ->YuH s ns bits next owns.
Proof.
intros[_ N] [_ H] (other&bound& [_ A] & [_ B] &Rows).
rewrite N in A;rewrite H in B;injection A as<-;injection B as<-;exact Rows.
Qed.
Lemma Ybn5 {F}(s:state 64 F)tab hp size stride P owns:YH3 s hp tab size stride P ->YhN s tab(n2w size*n2w 8)%w owns ->YpR s tab owns.
Proof.
intros(ks&ns&ord&half&pos&next&Sep&Ready&_)Rows;right.
pose proof Ready as(((_&_&_&_&_&_&_&_&Ns&_) &Head) &_).
apply(Ybmn s tab ks ns ord size stride(2*half)pos next owns Ready).
rewrite<-word_mul_n2w;apply(Ybn4 s tab ns next _ owns Ns);[apply Head;right;left;reflexivity|exact Rows].
Qed.
Theorem Ybn6 {F}(s t:state 64 F)tab heap size stride segments key value ret owns: (YAM s heap tab size stride segments \/ (YH3 s heap tab size stride(Ywl segments tab stride) /\ YhN s tab(n2w size*n2w 8)%w owns)) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Ylj size ->owns value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YhN t tab(n2w size*n2w 8)%w owns.
Proof.
intros[Empty|(Table&Rows)]Hp Limit Base M T K V Width New Run.
- destruct Empty as(ks&ns&ord&half&Lay&Head&Empty&Min&_).
set(cap:=2*half)in*.
destruct(YbXD s t tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word value)ret M T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Run)as(_&Layout&Done&_).
pose proof(YbmR s t tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word value)ret M T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Run)as Stored.
destruct Layout as(_&_&_&_&_&_&_&_&Ns&_).
exists ns,(n2w 2);split;[exact Ns|split;[apply Done;right;left;reflexivity|]].
intros i v I Tag Val;change(0<w2n i<2)in I;assert(E:i=n2w 1)by(apply word_eq_w2n;change(w2n i=1);lia).
subst i;unfold YfQ in Val;rewrite Stored in Val;injection Val as<-;exact New.
- destruct Table as(ks&ns&ord&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
pose proof Ready as(((_&Floor&_&_&_&_&_&_&Ns&_) &Head) &_).
exact(Ybn3 s t tab heap ks ns ord pos size stride(2*half)next value key ret owns Ready ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Limit ltac:(lia)An Ao End M T V K Width(Ybn4 s tab ns next _ owns Ns(Head 64 next(or_intror(or_introl eq_refl)))Rows)New Run).
Qed.
End QsK.
Module QZg.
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
Import QN QT QU QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG.
Import Qhl Qgv Qd4 QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qc8 QUd.
Section UnionLifecycle.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N) (owns:word 64 ->N ->Prop).
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")src.
Hypothesis Dst:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:Ylj size.
Hypothesis Str:stride=8*lanes.
End UnionLifecycle.
End QZg.
Module Qqz.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qc8 QsK QZg Qor.
Lemma Ybn7 {F}(s:state 64 F)tab bits(P Q:word 64 ->Prop): (forall ptr,P ptr ->Q ptr) ->YhN s tab bits P ->YhN s tab bits Q.
Proof.
intros Move(ns&next&N&H&Rows);exists ns,next;split;[exact N|split;[exact H|]].
intros i v I Tag Value;apply Move;exact(Rows i v I Tag Value).
Qed.
End Qqz.
Module Qzl.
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
Import QN QT QU QQ QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qae QjA Qj7 Qab Qhu.
Import alignment.
Import QnD Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qat Qc8 Qhu.
Theorem Ybn8 {F}(s t:state 64 F)tab size stride half ret(owns:word 64 ->N ->Prop):let cap:=2*half in mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ya s(strlit "key_len")(n2w size) ->Ya s(strlit "cap")(n2w cap) ->1<=half ->(cap+1)*32<dimword 64 ->table_stride(n2w size)=n2w stride ->size<=stride -> (cap+1)*stride<dimword 64 ->(forall b len,owns b len ->w2n b+len<=w2n tab) ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\exists stop,Yn t stop/\aligned 3 stop/\ w2n tab<=w2n stop/\YAM t stop tab size stride owns.
Proof.
intros cap M Hp Base Limit A K C Min Fit Str Width Room Before Run.
assert(Cap:2<=cap)by(unfold cap;lia).
assert(Norm:N.max 2(w2n(n2w cap:word 64))=cap)by(rewrite w2n_n2w,N.mod_small,N.max_r by lia;reflexivity).
destruct(YbX1 s t tab size stride cap ret M Hp Base Limit((proj1(aligned_iff 3 tab))A)K C Cap Fit Str Width Room Run)as(Id&ks&ns&ord&Lay&Head&Empty).
pose proof(Ybd7 s t tab _ _ ret(proj1 M)Hp Limit K C ltac:(rewrite Norm;exact Fit)Run)as Storage.
rewrite Norm in Storage;destruct Storage as(k&n&o&stop&K0&N0&O0&Ak&An&Ao&Ptr&Al&End).
pose proof Lay as((Low&NR&ORoom) &KF&KN&_&_&_&_& [_ Ks] & [_ Ns] &_& [_ Os]).
rewrite Ks in K0;rewrite Ns in N0;rewrite Os in O0;injection K0 as<-;injection N0 as<-;injection O0 as<-.
split;[exact Id|exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]]].
exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
intros b len O;specialize(Before b len O);unfold YoM;repeat split;left;lia.
Qed.
End Qzl.
Module QmQ.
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
Import QN QT QaP Qaa Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qdj QdN QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 QaL Qpc QZ QjC Qc8 Qqz QsK.
Lemma table_segments_fit {F}(s:state 64 F)tab ks ns ord pos size stride cap(heap:word 64):YdQ s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->forall b len,Ytf tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros((Nfloor&Nodes&_) &KeyFloor&Keys&_)End b len Cases;destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma Ybn9 {F}(s t:state 64 F) (hp stop tab:word 64)size stride owns:YAM s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YAM t stop tab size stride owns.
Proof.
intros(ks&ns&ord&h&Layout&Head&Empty&Min&Ak&An&Ao&End&Sep)Grows Dom Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Cell:forall off,off<=80 ->Yl t tab off=Yl s tab off).
{ intros off O;unfold Yl;apply Same;rewrite Yo by(pose proof(w2n_lt ns);lia);lia. }
assert(Slot:forall off v,off<=80 ->Yao s tab off v ->Yao t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout)as Range;unfold YdQ;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold Yep;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.
End QmQ.
Module QaEV.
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
Import QT QU QN QQ QgJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qaa QN QT Qa6 Qao Qbb Qgn QdL.
Import Q6L.
Import alignment.
Import Parameters.
Import Q8y QaBb Qab QgQ QFb Qd4 QgJ Qdj QoR Qfu Qu1 QiV Qux Qh7 Qaa.
Definition YJs {F}(s:state 64 F)tab keys nodes order cap rows:= (rows=0/\ Yep s tab/\fresh_layout s tab keys nodes order(n2w 0)32 32 cap(n2w 1)) \/exists pos next,YwF s tab keys nodes order 32 32 cap pos next/\ 1<=w2n pos<=rows/\w2n next=2*w2n pos.
Theorem YbnA {F}(s t:state 64 F)tab keys nodes order cap rows total key value ret:YJs s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->YAZ tab order cap key 32 ->w2n key+32<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YJs t tab keys nodes order cap(rows+1) /\ (forall cell,Y39 tab order cap cell ->memory t cell=memory s cell).
Proof.
intros Index Row Capacity Fits Sep Addr M T V K Run;destruct Index as[(-> &Empty&Lay&Head)|(pos&next&Ready&Count&Frontier)].
- destruct(YbXD s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Lay Run)as(_&One).
split;[right;exists(n2w 1),(n2w 2);split;[apply(Ybd2 t tab keys nodes order 32 32 cap ltac:(lia)One)|change((1<=1<=0+1) /\2=2*1);lia]|].
exact(Ybcs s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Lay Run).
- assert(Width:Ylj 32)by(right;reflexivity).
split;[|exact(Ybd0 s t tab keys nodes order pos 32 32 cap next value key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Sep Addr M T V K Width Run)].
right;destruct(Ybcl s t tab keys nodes order pos 32 32 cap next value key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Sep Addr M T V K Width Run)as[Same|New].
+exists pos,next;split;[exact Same|lia].
+exists(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact New|].
assert(P:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yo;lia).
assert(N:w2n(next+n2w 1)%w=w2n next+1)by(apply Yo;lia).
rewrite P,Yo by lia;lia.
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
Import QT QN QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qaa Qad QN QT Qa6 QaZ Qao Qbb Qgn Qe2 QdL.
Import Q6L Qlj QkS.
Import alignment.
Import Qna Qo2 Qm0 Q7U Q6E Q8y QgQ QFb Q6L Qmw Qbb Qli.
Theorem YbnB {F} (s t:state 64 F)tab keys nodes order size stride cap pos next buf bytes:YwF s tab keys nodes order size stride cap pos next -> (YbZV order cap buf \/w2n buf+bytes<=w2n tab) ->YdV s t(w2n buf)bytes ->memaddrs t=memaddrs s ->be t=be s ->YwF t tab keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag& (Index&Part&Prefix) &Before)Above Outside Dom Endian.
pose proof Lay as((Lo&NR&OR) &Low&Room&P&Width&_);unfold YbZV in Above.
assert(Frame:forall a,indexed_cell tab nodes order cap a ->memory t a=memory s a).
{ intros a Cell;apply Outside;destruct Cell as[off B|i off BI B|j J].
- rewrite Yo by(pose proof(w2n_lt nodes);lia);lia.
- rewrite(Ysb nodes i(n2w off)cap ltac:(pose proof(w2n_lt order);lia)BI ltac:(rewrite w2n_n2w,N.mod_small;[exact B|change(off<18446744073709551616);lia])).
rewrite w2n_n2w,N.mod_small by(change(off<18446744073709551616);lia);lia.
- rewrite(YOJ order j cap OR J);lia. }
assert(New:YDY t tab nodes order root(n2w size)pos cap live tag)by(apply(YbXx s t _ _ _ _ _ _ _ _ _ Index);intros a C;split;[apply Frame;exact C|rewrite Dom;auto]).
split.
- apply(Ybcd s t);[|exact(conj Lay Head)];intros off w B _(D&V);split;[rewrite Dom;exact D|unfold Yl;rewrite Frame;[exact V|apply indexed_header;exact B]].
- exists root,live,tag;split;[split;[exact New|]|exact Before].
pose proof Index as(_&_&_&_&_&_&_& (Tree&_&Bounds&_) &_);rewrite word_mul_n2w in Tree.
apply(YbbS s t nodes nodes(n2w(size*8))live tag Tree(fun i=>slot_address keys i stride)(fun i=>slot_address keys i stride));try assumption.
+intros i b V H;unfold Yk5;rewrite Frame;[reflexivity|apply indexed_node;[exact(Bounds i V)|destruct b;reflexivity]].
+intros i q V Leaf Q;pose proof(Bounds i V)as B;pose proof(N.mul_le_mono_r _ _ stride B)as Prod.
assert(SS:size*8<dimword 64)by(change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;nia).
rewrite w2n_n2w,N.mod_small in Q by exact SS.
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Slot:w2n(slot_address keys i stride)=w2n keys+w2n i*stride)by(unfold slot_address;apply YAb;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(slot_address keys i stride)j)=w2n(slot_address keys i stride)+j)by(apply YAb;pose proof(w2n_lt nodes);nia).
assert(Cell:memory t(byte_align(byte_offset(slot_address keys i stride)j))=memory s(byte_align(byte_offset(slot_address keys i stride)j))).
{ apply Outside;unfold byte_align;rewrite w2n_align;change(w2n(byte_offset(slot_address keys i stride)j)/8*8+8<=w2n buf \/w2n buf+bytes<=w2n(byte_offset(slot_address keys i stride)j)/8*8);lia. }
unfold Yc6,Yh4,mem_load_byte;rewrite Dom,Endian;fold j;change(byte_offset(slot_address keys i stride)j)with(slot_address keys i stride+n2w j)%w in Cell;rewrite Cell;reflexivity.
Qed.
Theorem YbnC {F} (s t:state 64 F)tab keys nodes order size stride cap pos next buf bytes:YwF s tab keys nodes order size stride cap pos next ->YbZV order cap buf ->YdV s t(w2n buf)bytes ->memaddrs t=memaddrs s ->be t=be s ->YwF t tab keys nodes order size stride cap pos next.
Proof.
intros Ready Above;apply YbnB;[exact Ready|left;exact Above].
Qed.
End QaEW.
Module QaEX.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qv9 QaP QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:YbDA(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets/\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->forall frame,YiA(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y5F frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YbDH _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.
Import QaZ QaY Qgn QfR QbB QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8Q QJH Qi6 Qa8R.
Lemma YbnD {F} (s:state 64 F)n i:Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n<dimword 64 ->eval s(fst(fst Ya14))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;change(eval s(Cmp NotLower(local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn[eval];rewrite(Ybg _ _ _ _ I),N,word_add_n2w;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n((i+136)mod dimword 64)),(N.leb_spec((i+136)mod dimword 64)n);try lia;reflexivity.
Qed.
Theorem YbnE {F} (s t:state 64 F)base n i:code s=Yi ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(Y1C,s)=(None,t) ->exists end_,Ya t(strlit "i")(n2w end_) /\end_<=n/\n-end_<136/\ (forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ forall frame,YiA(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
remember(clock s)as remaining eqn:Rank;revert s t i Rank.
induction remaining as[remaining IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->C Nw I B Le Fit E;unfold Y1C in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YbnD s n i Nw I Le Fit)in E;destruct(N.leb_spec((i+136)mod dimword 64)n)as[More|Done].
2:{ injection E as<-;exists i;pose proof(N.mod_le(i+136)(dimword 64)ltac:(discriminate));split;[exact I|split;[exact Le|split;[lia|auto]]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Cl;[discriminate E|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Ytm hash_step eq_refl _ _ _ Body)as Flow;destruct r;contradiction||discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";YGH]) (Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u))in Body.
destruct(Ya2 _ _ _ _ Body)as(v&Call&Next).
pose proof(Yig _ _ _ _ Call)as Lv.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
destruct(YcZ _ _ _ _ Next)as(w&V& ->);rewrite(Ybg _ _ _ _ Iv),word_add_n2w in V;injection V as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136)))v)in*.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence||reflexivity. }
assert(Inext:Ya next(strlit "i")(n2w(i+136)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock next<=clock s-1)in Fuel.
set(j:=(i+136)mod dimword 64)in*.
assert(J:Ya next(strlit "i")(n2w j))by(unfold j;rewrite<- (@w2n_n2w 64(i+136)),n2w_w2n;exact Inext).
destruct(IH(clock next)ltac:(lia)next t j eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)ltac:(unfold Ya;rewrite Names by discriminate;exact Nw)J ltac:(unfold Ya;rewrite Names by discriminate;exact B)More Fit E)as(k&Id&Bound&Small&Later&Keep).
exists k.
split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(YbIk(dec_clock s)v(local_arg "stp")YGH base C B Call frame D Own).
Qed.
End QaEX.
Module QCX.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaP QT QN QU.
Open Scope N_scope.
Import QaY Qgn QfR Qa1 QaD QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaA Qi6 Qrl Qbb.
Import QeZ ProtectedGlobal Qa2.
Import alignment.
Import Qgc Qa8S QN Qv1 QaEX.
Lemma YbnF {F} (s t:state 64 F)st pad out n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ya1D,s)=(Some(panSem.Return ret),t) ->forall frame,Yy6 frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(YdA Y1C Ya1A entry last ret(fun a b v R=>Ytm Y1C eq_refl a b _ R)Body)as(u&Loop&Tail).
assert(S:Ya entry(strlit "stp")st)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbnE entry u st n 0 C Ns Z S ltac:(lia)Fit Loop)as(blocks&Idx&Le&Small&Other&W).
pose proof(YbN(strlit "keccak_pad")_(@YbK F _ 6)Y1C eq_refl entry u None C Loop)as Gu.
refine(YbJ9 u last st pad out n _ ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) (eq_trans Gu Pad)_ _ _ Idx Le ltac:(lia)Small Al Rs Rp Ro Tail frame P _).
- unfold Ya;rewrite Other by discriminate;exact S.
- unfold Ya;rewrite Other by discriminate;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Other by discriminate;exact Ns.
- exact(W frame(YbIy frame st Rs(proj1 P))Own).
Qed.
Theorem YbnG {F} (s t:state 64 F)st pad out n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->forall frame,Yy6 frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with(Dec(strlit "stp")One(Var Global(strlit "keccak_st")) (Seq Ya0l Ya1D))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value&last&V&Body& ->).
cbn[eval]in V;rewrite St in V;injection V as<-.
set(entry:=set_var(strlit "stp")(ValWord st)s)in*.
destruct(YaE Ya0l _ entry last ret eq_refl Body)as(u&Clear&Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st))by(unfold entry;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbJ7 entry u(local_arg "stp")200 st C S eq_refl eq_refl As Rs Clear)as(Gu&W).
pose proof(Yig _ _ _ _ Clear)as Lu.
refine(YbnF u last st pad out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)_ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold Ya;rewrite Lu;exact S.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(YbIn entry u _ _ W frame(proj1 P)Own).
Qed.
End QCX.
Module QXo.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaP QT QN QU.
Open Scope N_scope.
Import QaY Qgn QfR QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaA Qrl Qbb.
Import QeZ ProtectedGlobal.
Import alignment.
Import Qgc QN QaP QCX.
Lemma YbnH {F} (s t:state 64 F)src len dst st pad out(n:word 64):code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->forall frame,Yy6 frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw As Ap Rs Rp Ro E frame P Own.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&R&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Out,Nw in Args;destruct(eval s src)as[v|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(YbnG entry mid st pad out(w2n n)rv C St Pad _ _(w2n_lt n)As Ap Rs Rp Ro R frame P Own)end.
all:rewrite ?n2w_w2n;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YbnI {F} (s t:state 64 F)src len dst st pad out n a:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n out ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
apply(YbnH s t src len dst st pad out n C St Pad D L As Ap ltac:(lia)ltac:(lia)Fit E(Yja a(memory s a))).
- unfold Yy6,YiA,YnO;cbn[Yja cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QXo.
Module QaEY.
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
Import QT QN QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qaa QN QT Qa6 QaZ Qao Qbb Qgn QdL.
Import Q6L.
Import alignment.
Import Parameters.
Import Q8y QaBb Qab QFb Qdj Qh7 Qaa QZ QaY Qgc QaEV QaEW Qbb QXo QaP QeZ.
Lemma YbnJ {F}(s t:state 64 F)tab keys nodes order cap rows:YJs s tab keys nodes order cap rows ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n tab<=w2n a ->memory t a=memory s a) ->YJs t tab keys nodes order cap rows.
Proof.
intros Index Dom Endian Keep;destruct Index as[(Rows&Empty&Lay)|(pos&next&Ready&Count)].
- left;split;[exact Rows|];pose proof(proj1(proj1 Lay))as(Lo&R&Hi).
assert(Header:forall off,off<88 ->Yl t tab off=Yl s tab off).
{ intros off O;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt nodes);lia);lia. }
split;[unfold Yep;rewrite Header by lia;exact Empty|].
apply(Ybcd s t tab keys nodes order(n2w 0)32 32 cap(n2w 1));[|exact Lay].
intros off w Small _(D&V);split;[rewrite Dom;exact D|rewrite(Header off Small);exact V].
- right;exists pos,next;split;[|exact Count].
apply(YbnB s t tab keys nodes order 32 32 cap pos next(n2w 0)(w2n tab)Ready); [right;change(0+w2n tab<=w2n tab);lia|intros a[Bad|Good];[change(w2n a+8<=0)in Bad;lia|apply Keep;exact Good]|exact Dom|exact Endian].
Qed.
Lemma YbnK {F}(s t:state 64 F)src len dst st pad out n a:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad Out Len As Ap S P O Hash;pose proof(w2n_lt a)as Limit.
apply(YbnH s t src len dst st pad out n C St Pad Out Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash(Yja a(memory s a))).
- unfold Yy6,YiA,YnO;cbn[Yja cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem YbnL {F}(s t:state 64 F)tab keys nodes order cap rows src len dst st pad out n:YJs s tab keys nodes order cap rows ->code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+32<=w2n tab ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->YJs t tab keys nodes order cap rows.
Proof.
intros Index C St Pad Out Len As Ap S P O Hash;destruct(evaluate_invariants _ _ _ _ Hash)as(D&_&B&_).
apply(YbnJ s t tab keys nodes order cap rows Index D B);intros a Above.
exact(YbnK s t src len dst st pad out n a C St Pad Out Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash).
Qed.
End QaEY.
Module QaEZ.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qmj Qap Qbf Qa09.
Definition Yzs:=match Ya6E with DecCall _ _ _ _(Dec _ _ _(Seq(While g b)_))=>(g,b)|_=>(panLang.Const(n2w 0),panLang.Skip)end.
Import Parameters SourceSemantics.
Import Qbt.
Definition row_work:=4621034542786344334083133964418385287093167.
Lemma YbnM {F}:@Yb9 F YE(snd Yzs)row_work.
Proof. apply(Yeg Yamz Yan0);vm_compute;reflexivity. Qed.
End QaEZ.
Module QaEa.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QOd Qap Qa09 QaEZ.
Import Parameters SourceSemantics.
Import QQ Qdx QfC QhE Qbt.
Lemma YbnN {F} guard body base key scale stride byte b: (forall(s t:state 64 F)r,evaluate(body,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->exists v,eval s(Ya7J byte(indexed_address base key scale))=Some v) ->nested_stride base body=Some 0 ->nested_stride key body=Some stride ->0<stride*scale<=32 -> @Yb9 F YE body b ->let cost:=YE(While guard body)in @Yb9 F YE(While guard body) (cost+(cost+b)*Yj3(stride*scale)).
Proof.
intros read base_fixed step range price cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+Y3H base key scale stride st).
assert(bound:h<=cost+(cost+b)*rank s).
{ eapply(Yn7 YE guard body(fun st k=>mapped st/\ k=rank st)b); [|split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u[Map ->]G nz clk B nt.
split;[intros j;exact(price(dec_clock st)res u j Map B nt)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
all:destruct(read _ _ _ B ltac:(auto))as[val V];destruct(Ya7K _ _(dec_clock st)_(proj2 Map)V)as(w&A&inside);destruct(Ya7I _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(Yhy _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(Yhy _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(Yhy _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|reflexivity]].
unfold rank,Y3H;rewrite(YuY _ _ _ _ _ scale p' i'),Ya9h.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya25;assumption.
}
unfold rank,Y3H in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold Yj3;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Yxq;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Lemma YbnO {F}(s t:state 64 F)r:evaluate(snd Yzs,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->exists v,eval s(Ya7J false(indexed_address(strlit "slice_arr")(strlit "i")16))=Some v.
Proof.
intros E Active;change(snd Yzs)with(match snd Yzs with Seq a b=>Seq a b|p=>p end)in E.
lazymatch type of E with _=>set(a:=match snd Yzs with Seq a _=>a|_=>panLang.Skip end);set(b:=match snd Yzs with Seq _ b=>b|_=>panLang.Skip end);change(evaluate(Seq a b,s)=(r,t))in E end.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn a)in E;unfold a in E;cbn[snd Yzs Ya6E Yh guestFn_nodedb_build body evaluate_body extra.OPT_MMAP]in E.
destruct(eval s(Ya7J false(indexed_address(strlit "slice_arr")(strlit "i")16)))as[v|]eqn:V;[eauto|].
change(eval s(panLang.Load One(indexed_address(strlit "slice_arr")(strlit "i")16))=None)in V.
change(eval s(panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]))=None)in V;rewrite V in E;destruct Active as[->| ->];discriminate.
Qed.
Lemma YbnP {F}:let g:=fst Yzs in let b:=snd Yzs in @Yb9 F YE(While g b) (YE(While g b)+(YE(While g b)+row_work)*Yj3 16).
Proof.
apply(YbnN _ _(strlit "slice_arr")(strlit "i")16 1 false row_work); [apply YbnO|reflexivity|reflexivity|split;reflexivity||discriminate|apply YbnM].
Qed.
End QaEa.
Module QaEb.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap QaEZ.
Import Parameters SourceSemantics.
Import QcW QQ Qdx QfC Qbt Qaz QaEa Qaa.
Definition row_loop:=While(fst Yzs)(snd Yzs).
Definition counted_database_work n:=YE row_loop+(YE row_loop+row_work)*N.min n(Yj3 16).
Theorem counted_database_rows {F}(s t:state 64 F)total r k:mapped s ->Ya s(strlit "n")total ->evaluate(row_loop,s)=(r,t) ->r<>Some panSem.TimeOut ->source_work YE row_loop s=Some k ->k<=counted_database_work(w2n total).
Proof.
intros M Len E Nt W.
set(rank:=fun st:state 64 F=>w2n total-Yva w2n st(strlit "i")).
assert(P:k<=YE row_loop+(YE row_loop+row_work)*rank s).
{ refine(Yn7 YE _ _(fun st j=>mapped st/\Ya st(strlit "n")total/\j=rank st)row_work _ _ s r t(conj M(conj Len eq_refl))E Nt k W).
intros st j v res u(Map&Size& ->)Test NZ Fuel Run Ok;split;[intros h;apply(YbnM(dec_clock st)res u h Map Run Ok)|].
destruct(lower_true st(strlit "i")(Var Local(strlit "n"))v Test NZ)as(i&top&Ix&Top&Lt).
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord top))in Top;rewrite Size in Top;injection Top as<-.
pose proof(Yhy(strlit "n")(snd Yzs)0 eq_refl(dec_clock st)total Size)as Same.
pose proof(Yhy(strlit "i")(snd Yzs)1 eq_refl(dec_clock st)i Ix)as Step.
rewrite Run,(proj1 WORD_ADD_0)in Same;rewrite Run in Step.
unfold rank;rewrite(Yxd _ _ _ _ Ix).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(w2n total-w2n(i+n2w 1)%w);split.
- rewrite Yo by(pose proof(w2n_lt total);lia);lia.
- split;[exact(YI _ _ _ _ Run Map)|];split;[exact Same|rewrite(Yxd _ _ _ _ Step);reflexivity]. }
pose proof(@YbnP F s r t k M E Nt W)as Window.
unfold counted_database_work;destruct(N.min_spec(w2n total)(Yj3 16))as[(_& ->)|(_& ->)];[|exact Window].
eapply N.le_trans;[exact P|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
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
Import QT QU QN QQ QgJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 QaA QN QT Qa6 Qao Qbb Qgn QdL.
Import Q6L.
Import alignment.
Import Parameters.
Import Q8y QaBb Qab QgJ QoR Qh7 QaY QaEV Qbb QaP QaEY QaA Qa0B.
Theorem YbnQ {F}(s t:state 64 F)tab keys nodes order cap rows total key value tab_exp key_exp val_exp:YJs s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->YAZ tab order cap key 32 ->w2n key+32<=dimword 64 ->mapped s ->eval s tab_exp=Some(ValWord tab) ->eval s key_exp=Some(ValWord key) ->eval s val_exp=Some(Val value) ->evaluate(discard "htab_set"[tab_exp;key_exp;val_exp],s)=(None,t) ->YJs t tab keys nodes order cap(rows+1) /\ (forall cell,Y39 tab order cap cell ->memory t cell=memory s cell).
Proof.
intros Index Row Room Cap Sep Fit M T K V E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&p&ls&rt&rv&z&Args&Look&Call&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite T,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1(proj2 database_declarations))in Look.
destruct(_&&_)%bool in Look;[injection Look as P L R;subst p ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(LocalT:Ya entry(strlit "t")tab)by reflexivity.
assert(LocalV:FLOOKUP(locals entry)(strlit "value")=Some(Val value))by reflexivity.
assert(LocalK:Ya entry(strlit "key")key)by reflexivity.
destruct(YbnA entry z tab keys nodes order cap rows total key value rv ltac:(apply(YbnJ s entry tab keys nodes order cap rows Index);reflexivity)Row Room Cap Sep Fit M LocalT LocalV LocalK Call)as(New&Frame).
split;[apply(YbnJ z _ tab keys nodes order cap(rows+1)New);reflexivity|exact Frame].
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 QaA QN QT Qa6 QaZ Qao Qbb Qgn QdL.
Import Q6L.
Import alignment.
Import Parameters.
Import Q8y QaBb Qab Qh7 QaY QaEV Qbb QaP QaEY QaA QaEc QaEZ QhE QaZ Qa2 Qdb QU QbB.
Definition YbnR:=indexed_address(strlit "slice_arr")(strlit "i")16.
Definition db_src:=panLang.Load One YbnR.
Definition db_len:=panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]):exp 64.
Definition db_key:=Var Global(strlit "mpt_hash_scratch"):exp 64.
Definition YbnS:=discard "keccak256"[db_src;db_len;db_key].
Definition db_set:=discard "htab_set"[Var Local(strlit "t");db_key;YbnR].
Definition YbnT:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Example db_row_shape:snd Yzs=Seq YbnS(Seq db_set YbnT).
Proof. reflexivity. Qed.
Theorem YbnU {F}(s t:state 64 F)tab keys nodes order cap rows total base st pad out:YJs s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")base ->Ya s(strlit "i")(n2w rows) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->evaluate(snd Yzs,s)=(None,t) ->YJs t tab keys nodes order cap(rows+1) /\ (forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a).
Proof.
intros Index Row Room Cap M T Base I St Pad Out As Ap S P O E;rewrite db_row_shape in E.
destruct(Ya2 _ _ _ _ E)as(mid&Hash&Rest);destruct(Ya2 _ _ _ _ Rest)as(z&Hset&Inc).
destruct(YbM _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&rt&v&w&Args&_&_&_&Eq).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s db_src);[|discriminate Args];destruct(eval s db_len)as[len|]eqn:L;[|discriminate Args].
destruct(Yg4 _ _ _ L)as(n& ->).
pose proof(YbnL s mid tab keys nodes order cap rows db_src db_len db_key st pad out n Index(proj1 M)St Pad Out L As Ap S P ltac:(lia)Hash)as Im.
pose proof(f_equal(@locals 64 F)Eq)as Loc;change(locals mid=locals s)in Loc.
assert(Key:eval mid db_key=Some(ValWord out)).
{ change(FLOOKUP(globals mid)(strlit "mpt_hash_scratch")=Some(ValWord out)).
rewrite(YbN(strlit "mpt_hash_scratch")_(YbK(strlit "mpt_hash_scratch")6)YbnS eq_refl s mid _(proj1 M)Hash);exact Out. }
pose proof(w2n_lt tab)as Limit;destruct(YbnQ mid z tab keys nodes order cap rows total out(panSem.Word(YgU base(n2w rows)16)) (Var Local(strlit "t"))db_key YbnR Im Row Room Cap ltac:(right;lia)ltac:(lia) (YI _ _ _ _ Hash M)ltac:(cbn[eval];rewrite Loc;exact T)Key ltac:(apply YuY;unfold Ya;rewrite Loc;assumption)Hset)as(New&Outside).
destruct(YcZ _ _ _ _ Inc)as(value&_& ->).
split;[apply(YbnJ z _ tab keys nodes order cap(rows+1)New);reflexivity|].
intros a S0 P0 O0 Before;change(memory z a=memory s a);rewrite(Outside a(or_introl Before)).
exact(YbnK s mid db_src db_len db_key st pad out n a(proj1 M)St Pad Out L As Ap S0 P0 O0 Hash).
Qed.
End QaEd.
Module QzO.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QfR QdO.
Lemma YbnV {F}(P:state 64 F->Prop)g body:ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) -> (forall s t,P s ->evaluate(body,s)=(None,t) ->P t) ->forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Tick Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Inv Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact Inv].
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in Run.
- pose proof(YfF body Safe _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
exact(IH(clock u)ltac:(lia)u eq_refl t(Step _ _(Tick _ Inv)B)Run).
Qed.
End QzO.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 QN QT Qa6 Qao Qbb Qgn QdL.
Import Q6L.
Import alignment.
Import Parameters.
Import Q8y QaBb Qab Qh7 QaEV Qbb QaP QaEZ Qa2 QU QsC QaEd QaEb Qdx QcW QdO.
Theorem YbnW {F}(s t:state 64 F)tab keys nodes order cap total base st pad out a:mapped s ->YJs s tab keys nodes order cap 0 ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")total ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")base ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->2*w2n total+2<=cap ->cap<dimword 64 ->evaluate(row_loop,s)=(None,t) ->memory t a=memory s a/\ YJs t tab keys nodes order cap(w2n total).
Proof.
intros Map Index Zero Count Tab Base St Pad Out Ast Apad S P O Before Room Cap Run.
set(Inv:=fun(z:state 64 F)i=>mapped z/\ YJs z tab keys nodes order cap i/\ Ya z(strlit "i")(n2w i) /\ Ya z(strlit "n")total/\ Ya z(strlit "t")tab/\ Ya z(strlit "slice_arr")base/\ FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\ FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ memory z a=memory s a).
assert(Start:Inv s 0)by(unfold Inv;repeat first[assumption|reflexivity|apply conj];assumption||reflexivity).
assert(Loop:forall z u i,Inv z i ->i<=w2n total ->evaluate(row_loop,z)=(None,u) ->memory u a=memory s a/\ YJs u tab keys nodes order cap(w2n total)).
{ intros z;remember(clock z)as fuel;revert z Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros z ->u i(M&Idx&Ix&Nn&T&B&Ks&Kp&Ko&Mem)Li E.
unfold row_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval z(fst Yzs))as[[[v]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E.
- destruct(clock z=?0)eqn:Fuel in E;[discriminate|apply N.eqb_neq in Fuel].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd Yzs,dec_clock z))as[[r|]mid]eqn:R in E.
{ pose proof(YfF(snd Yzs)eq_refl _ _ _ R)as Flow;destruct r;try discriminate;contradiction. }
assert(Lt:i<w2n total).
{ destruct(lower_true z(strlit "i")(Var Local(strlit "n"))v G ltac:(intro Eq;subst v;discriminate On))as(j&n&J&Nw&H).
unfold Ya in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n))in Nw.
rewrite Ix in J;rewrite Nn in Nw;injection J as<-;injection Nw as<-;rewrite w2n_n2w,N.mod_small in H by(pose proof(w2n_lt total);lia);exact H. }
destruct(YbnU(dec_clock z)mid tab keys nodes order cap i(w2n total)base st pad out Idx Lt Room Cap M T B Ix Ks Kp Ko Ast Apad ltac:(lia)ltac:(lia)ltac:(lia)R)as(New&Earlier).
pose proof(evaluate_clock _ _ _ _ R)as C;change(clock mid<=clock z-1)in C.
apply(IH(clock mid)ltac:(lia)mid eq_refl u(i+1));[|lia|exact E].
unfold Inv;refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(_)))))))))).
+exact(YI _ _ _ _ R M).
+exact New.
+pose proof(Yhy(strlit "i") (snd Yzs)1 eq_refl(dec_clock z)_ Ix)as A;rewrite R,word_add_n2w in A;exact A.
+pose proof(Yhy(strlit "n") (snd Yzs)0 eq_refl(dec_clock z)_ Nn)as A;rewrite R,(proj1 WORD_ADD_0)in A;exact A.
+pose proof(Yhy(strlit "t") (snd Yzs)0 eq_refl(dec_clock z)_ T)as A;rewrite R,(proj1 WORD_ADD_0)in A;exact A.
+pose proof(Yhy(strlit "slice_arr") (snd Yzs)0 eq_refl(dec_clock z)_ B)as A;rewrite R,(proj1 WORD_ADD_0)in A;exact A.
+rewrite(YbN _ _(YbK(strlit "keccak_st")6) (snd Yzs)eq_refl(dec_clock z)mid None(proj1 M)R);exact Ks.
+rewrite(YbN _ _(YbK(strlit "keccak_pad")6) (snd Yzs)eq_refl(dec_clock z)mid None(proj1 M)R);exact Kp.
+rewrite(YbN _ _(YbK(strlit "mpt_hash_scratch")6) (snd Yzs)eq_refl(dec_clock z)mid None(proj1 M)R);exact Ko.
+rewrite(Earlier a S P O Before);exact Mem.
- injection E as<-;split;[exact Mem|].
assert(Not:i=w2n total).
{ apply Bool.negb_false_iff in On;apply bool_decide_spec in On;subst v.
destruct(YPx z(Var Local(strlit "i"))(Var Local(strlit "n"))G)as(x&y&X&Y&Ge).
change(FLOOKUP(locals z)(strlit "i")=Some(ValWord x))in X;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord y))in Y.
rewrite Ix in X;rewrite Nn in Y;injection X as<-;injection Y as<-;rewrite w2n_n2w,N.mod_small in Ge by(pose proof(w2n_lt total);lia);lia. }
subst i;exact Idx. }
exact(Loop s t 0 Start ltac:(lia)Run).
Qed.
End QaEe.
Module QaEf.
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
Import Qam QN QT.
Open Scope N_scope.
Import Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QaD Qaa QQ Qaj QcZ QcG.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 QaN Qgn QfR QtJ QbL Qdz Qgb.
Import Qge Qax Qad Qh5 Qae Qbe.
Lemma YbnX {F} vs pc ls rt(s t:state 64 F)ret:lookup_code Yi(strlit "alloc")vs=Some(pc,(ls,rt)) ->code s=Yi ->evaluate(pc,set_locals ls s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros L C Run;pose proof L as Shape;unfold lookup_code in Shape;rewrite Yez in Shape.
destruct(_&&_)%bool eqn:B in Shape;[|discriminate];apply Bool.andb_true_iff in B as[_ OK];apply bool_decide_spec in OK.
inversion OK as[|? arg ? rest Eq Nil];subst;inversion Nil;subst;destruct arg as[[bytes]| |];try discriminate Eq.
injection Shape as<- <- <-;lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdX st t bytes ret C eq_refl Run)as(p&_&_&_&_&Mem&_);exact Mem end.
Qed.
Definition YbnY {F}(p:prog 64):=forall(s t:state 64 F)tab ret,mapped s ->Ya s(strlit "t")tab ->w2n tab+88<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Lemma YbnZ {F} e:@YbnY F(panLang.Return e).
Proof.
intros s t tab ret M T Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate];destruct(_<=? _)in E;[injection E as _<-;reflexivity|discriminate].
Qed.
Lemma Ybna {F} k sh e q:k<>strlit "t" ->@YbnY F q ->@YbnY F(Dec k sh e q).
Proof.
intros Ne IH s t tab ret M T Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&z&_&Body& ->).
exact(IH(set_var k v s)z tab ret M(Yat _ _ _ _ _ Ne T)Fit Body).
Qed.
Lemma Ybnb {F} k sh args q:k<>strlit "t" ->@YbnY F q ->@YbnY F(DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne IH s t tab ret M T Fit E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L;pose proof(YbnX _ _ _ _(dec_clock s)_ _ L(proj1 M)Call)as Mem.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "t")tab)by(apply Yat;[exact Ne|exact T]).
intros cell Low;change(memory last cell=memory s cell);rewrite(IH bound last tab ret(YI _ _ _ _ Call M)Tb Fit Body cell Low);change(memory mid cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Lemma prefix_store {F} e off q:off<88 ->@YbnY F q -> @YbnY F(Seq(Store(increment(strlit "t")(n2w off))e)q).
Proof.
intros Off IH s t tab ret M T Fit Run cell Low;destruct(YcV _ _ _ _ _ _ Run)as(u&Put&Tail).
destruct(Ybm _ _ _ _ Put)as(Lu&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
rewrite(IH u t tab ret(YI _ _ _ _ Put M)Tu Fit Tail cell Low).
eapply(Ys6 s u _ _(tab+n2w off)%w(w2n tab)M(Ybg _ _ _ _ T));[rewrite Yo by lia;lia|exact Put|lia].
Qed.
Lemma prefix_read {F} a q:falls_through a=true ->Ymw no_reads a=true ->QaO.framed(strlit "t")a=true -> @YbnY F q ->@YbnY F(Seq a q).
Proof.
intros Flow Read Frame IH s t tab ret M T Fit E;destruct(YaE _ _ _ _ _ Flow E)as(u&A&B).
pose proof(Ygp _(@YhH F)_ Read _ _ _(proj1 M)A)as MG.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(QaO.Ybf _ _ Frame _ _ _ A Logic.I);exact T).
intros cell Low;rewrite(IH u t tab ret(YI _ _ _ _ A M)Tu Fit B cell Low),(f_equal fst MG:memory u=memory s);reflexivity.
Qed.
Lemma Ybnc {F}:@YbnY F constructor_tail.
Proof.
unfold constructor_tail,Yh;cbn[guestFn_htab_new body].
repeat first[apply YbnZ|apply Ybna;[discriminate|]|apply Ybnb;[discriminate|]|lazymatch goal with|- YbnY(Seq(Store(Op asm.Add[_;Const(n2w ?off)])?e)?q)=>apply(prefix_store e off q);[vm_compute;reflexivity|]end|apply prefix_read;[reflexivity|reflexivity|reflexivity|]].
Qed.
Theorem Ybnd {F}(s t:state 64 F)tab ret:mapped s ->Yn s tab ->w2n tab<=w2n Yy ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Hp Fit E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdX st mid(n2w 88)val(proj1 M)eq_refl Call)as(p&Ptr&Room&Lim& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n tab+88<=w2n(Yab tab(n2w 88)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
intros cell Low;change(memory last cell=memory s cell);rewrite(Ybnc bound last tab ret(YI _ _ _ _ Call M) (YaT _ _ _)ltac:(pose proof(w2n_lt(Yab tab(n2w 88)));lia)Body cell Low).
change(memory mid cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End QaEf.
Module QEb.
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
Import QN QT QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEf QaS.
Definition Ybne {F}(p:prog 64):=forall(s t:state 64 F)a,mapped s ->YaK(w2n a+8)(globals s) ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma Ybnf {F} kind key f args:(f=strlit "htab_new" \/f=strlit "alloc") -> @Ybne F(Call(Some(Some(kind,key),None))f args).
Proof.
intros Fn s t a M(hp&Hp&Low&Hi)E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
assert(Mem:memory z a=memory s a).
{ rewrite(proj1 M)in L;destruct Fn as[-> | ->].
- assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[|discriminate L]. injection L as P _ _;subst pc.
exact(Ybnd(set_locals ls(dec_clock s))z hp _ M Hp Hi Run a Low).
- rewrite(YbnX vs pc ls rt(dec_clock s)z _ L(proj1 M)Run);reflexivity. }
destruct kind;exact Mem.
Qed.
Lemma Ybng {F} key e:@Ybne F(Assign Global key e).
Proof.
intros s t a M Hp Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e);[|discriminate Run].
destruct(is_valid_value _ _ _ _);[injection Run as<-;reflexivity|discriminate Run].
Qed.
End QEb.
Module Qfl.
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
Import QN QT QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qad QaS QnT Qbr QcG QaD Qdz Qaa QEb Qag.
Definition YT6(f:funname):=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "trap_with")||bool_decide(f=strlit "htab_new").
Definition YRF key w:exp 64:=Op Add[Var Global key;panLang.Const w].
Definition Ybnh {F}(key:varname)(p:prog 64):=forall(s t:state 64 F)(a ptr:word 64),mapped s ->YaK(w2n a+8)(globals s) ->FLOOKUP(globals s)key=Some(ValWord ptr) ->w2n a+8<=w2n ptr ->w2n ptr<=w2n Yy ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma Ybni {F} key p:@Ybne F p ->@Ybnh F key p.
Proof. intros P s t a ptr M F0 K Lo Hi Run;exact(P s t a M F0 Run). Qed.
Lemma Ybnj {F} key w e:w2n w<128 ->@Ybnh F key(Store(YRF key w)e).
Proof.
intros Small s t a ptr M H K Low High E.
apply(Ys6 s t(YRF key w)e(ptr+w)%w(w2n ptr)M).
- unfold YRF;cbn[eval extra.OPT_MMAP];rewrite K;change(Some(ValWord(ptr+(w+n2w 0))%w)=Some(ValWord(ptr+w)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite<- (n2w_w2n w)at 1;rewrite Yo;[lia|change(w2n Yy)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia].
- exact E.
- lia.
Qed.
Definition Ybnk {F} key(p:prog 64):=forall(s t:state 64 F)(a ptr:word 64)ret,mapped s ->YaK(w2n a+8)(globals s) ->FLOOKUP(globals s)key=Some(ValWord ptr) ->w2n a+8<=w2n ptr ->w2n ptr<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma Ybnl {F} key e:@Ybnk F key(panLang.Return e).
Proof. intros s t a ptr ret M H K L B E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _<-;reflexivity. Qed.
Lemma Ybnm {F} key head tail:falls_through head=true ->arena_check Ybd8 head=true ->List.forallb(entry_ok key YT6)(functions guestAst)=true ->keeps_key key YT6 head=true ->@Ybnh F key head -> @Ybnk F key tail ->@Ybnk F key(Seq head tail).
Proof.
intros Fall Check Closed Key Head Tail s t a ptr ret M Floor K L Hi E.
destruct(YaE head tail s t ret Fall E)as(u&H&T).
rewrite(Tail u t a ptr ret(YI _ _ _ _ H M) (Y4S s u head _ _ Check M Floor H(or_introl eq_refl))ltac:(rewrite(Yap key _ Closed(head,s) (proj1 M)Key _ _ H);exact K)L Hi T).
exact(Head s u a ptr M Floor K L Hi H).
Qed.
Fixpoint after_global_alloc key(p:prog 64):option(prog 64):=match p with|Seq a b=>match a with Call(Some(Some(Global,k),None))f _=>if bool_decide(k=key/\f=strlit "alloc")then Some b else after_global_alloc key b|_=>after_global_alloc key b end|Dec _ _ _ b|DecCall _ _ _ _ b=>after_global_alloc key b|_=>None end.
Definition YCo:=match after_global_alloc(strlit "bs")(Yh guestFn_state_init)with Some p=>p|_=>panLang.Skip end.
Example block_state_unchanged_by_tables:List.forallb(entry_ok(strlit "bs")YT6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybnn {F}:@Ybnk F(strlit "bs")YCo.
Proof.
unfold YCo,after_global_alloc,Yh;cbn[guestFn_state_init body].
repeat first[apply Ybnl|apply Ybnm;[reflexivity|vm_compute;reflexivity|exact block_state_unchanged_by_tables|vm_compute;reflexivity|first[apply Ybnj;vm_compute;reflexivity|apply Ybni;first[apply Ybng|apply Ybnf;first[left;reflexivity|right;reflexivity]]]|]].
Qed.
End Qfl.
Module Qce.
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
Import QN QT QU QQ QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qae QjA Qj7 Qab QaS.
Import alignment.
Import QnD Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qbk QnT Qyr QmQ.
Definition YBh(_:word 64)(_:N):Prop:=False.
Definition Ybno size stride half:=let cap:=2*half in bool_decide(1<=half/\(cap+1)*32<dimword 64/\table_stride(n2w size)=n2w stride/\ size<=stride/\(cap+1)*stride<dimword 64).
Definition YHS size half:list(exp 64):=[panLang.Const(n2w size);panLang.Const(n2w(2*half))].
Definition Ybnp size half:prog 64:=panLang.Call(Some(Some(Local,strlit "t"),None))(strlit "htab_new")(YHS size half).
Definition YyF {F}(s:state 64 F)tab stop size stride:=Yn s stop/\aligned 3 stop/\ w2n tab+88<=w2n stop<=w2n Yy/\ YAM s stop tab size stride YBh.
Theorem Y4F {F}(s t:state 64 F)tab size stride half ret:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ybno size stride half=true ->Ya s(strlit "key_len")(n2w size) ->Ya s(strlit "cap")(n2w(2*half)) ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\exists stop,YyF t tab stop size stride.
Proof.
intros M Hp Base Limit Al Ok K C Run;apply bool_decide_spec in Ok as(Min&Fit&Str&W&Size).
destruct(Ybn8 s t tab size stride half ret YBh M Hp Base Limit Al K C Min Fit Str W Size ltac:(intros b len X;contradiction)Run)as(Id&stop&Ptr&A&Grow&Empty).
pose proof Empty as(ks&ns&ord&h& ((Floor&NR&_) &_) &_&_&_&_&_&_&End&_).
assert(Credit:YaK(w2n tab)(globals t)).
{ apply(Y4S s t(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M);[exists tab;split;[exact Hp|lia]|exact Run|right;exists ret;reflexivity]. }
destruct Credit as(q&P&Low&Fits);rewrite Ptr in P;injection P as<-.
split;[exact Id|exists stop;split;[exact Ptr|split;[exact A|split;[lia|exact Empty]]]].
Qed.
Lemma Ybnq {F}(s t:state 64 F)tab size stride half:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ybno size stride half=true ->evaluate(Ybnp size half,s)=(None,t) ->Ya t(strlit "t")tab/\(exists stop,YyF t tab stop size stride) /\ forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M Hp Low Hi Al Ok Run;destruct(Ydi s t(Some(strlit "t"))_ _ Run)as(p&ls&sh&ret&fin& (vs&A&Lookup&Tick) &E&Frame&Loc).
cbn[YHS extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>set(en:=st)in E end.
destruct(Y4F en fin tab size stride half ret M Hp Low Hi Al Ok eq_refl eq_refl E)as(-> &stop&New).
split;[unfold Ya;rewrite Loc;cbn[YE8];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exists stop;change(YyF(Yj t)tab stop size stride);rewrite Frame;exact New.
- intros a Fits;change(memory(Yj t)a=memory s a);rewrite Frame;exact(Ybjo en fin tab _ a M Hp Hi Fits E).
Qed.
End Qce.
Module QaT.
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
Import QN QT QU QaP Qaa Qh5 Qeg QaN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qdj QdN QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ QuS Qfl Qce QZ QaL.
Lemma YPF {F}(s t:state 64 F) (hp stop tab:word 64)size stride owns:YAM s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s -> (forall off,off<=80 ->Yl t tab off=Yl s tab off) ->YAM t stop tab size stride owns.
Proof.
intros(ks&ns&ord&h&Layout&Head&Empty&Min&Ak&An&Ao&End&Sep)Grows Dom Cell.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Slot:forall off v,off<=80 ->Yao s tab off v ->Yao t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout)as Range;unfold YdQ;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold Yep;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.
Record record_table:= {
record_offset:N;record_key_size:N;record_stride:N;record_half:N }.
Definition Ybnr record row:=panLang.Store(YRF record(n2w(record_offset row))) (Var Local(strlit "t")).
Definition YBP {F}(s:state 64 F)(record tab endp:word 64)(row:record_table) :=Yao s record(record_offset row)tab/\w2n tab+88<=w2n endp/\ YAM s endp tab(record_key_size row)(record_stride row)YBh.
Lemma Ybns {F}(s t:state 64 F)record name tab endp width row:FLOOKUP(globals s)name=Some(ValWord record) ->Ya s(strlit "t")tab ->record_offset row+8<=width ->w2n record+width<=w2n tab ->YyF s tab endp(record_key_size row)(record_stride row) ->evaluate(Ybnr name row,s)=(None,t) ->YBP t record tab endp row/\globals t=globals s/\locals t=locals s/\ forall a,a<>(record+n2w(record_offset row))%w ->memory t a=memory s a.
Proof.
intros Rec T Off Base(Hp&Al&Bounds&Layout)Run.
assert(Addr:eval s(YRF name(n2w(record_offset row)))=Some(ValWord(record+n2w(record_offset row))%w)).
{ unfold YRF;cbn[eval extra.OPT_MMAP];rewrite Rec;change(Some(ValWord(record+(n2w(record_offset row)+n2w 0))%w)=Some(ValWord(record+n2w(record_offset row))%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YbmL s t _(Var Local(strlit "t"))_(Word tab)Addr T Run)as(D&Cell&Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(UG:locals t=locals s/\globals t=globals s)by(exact(Ybm _ _ _ _ Run)).
split;[split;[split;[rewrite Dom;exact D|exact Cell]|split;[lia|]]|tauto].
apply(YPF s t endp endp tab _ _ _ Layout ltac:(lia)Dom).
intros k K;unfold Yl;apply Other;intro E;apply(f_equal w2n)in E.
rewrite !Yo in E by(pose proof(w2n_lt endp);lia);lia.
Qed.
End QaT.
Module QeK.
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
Import QN QT QaP Qad Qaa Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qae QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ Qce QZ QaT.
Fixpoint records_in_order {F}(s:state 64 F)(base lo hi:word 64)(rows:list record_table):Prop:=match rows with|[]=>w2n lo<=w2n hi|r::more=>exists tab stop,w2n lo<=w2n tab/\YBP s base tab stop r/\ w2n stop<=w2n hi/\records_in_order s base stop hi more end.
Definition Ybnt(base a:word 64)(rows:list record_table):=forall r,List.In r rows ->a<>(base+n2w(record_offset r))%w.
Definition Ybnu {F}(s t:state 64 F)(base initial last:word 64)rows:=Yn t last/\aligned 3 last/\w2n initial<=w2n last<=w2n Yy/\ records_in_order t base initial last rows/\ forall a,w2n a+8<=w2n initial ->Ybnt base a rows ->memory t a=memory s a.
Lemma Ybnv {F}(s u t:state 64 F)base tab stop last width row rows: (forall r,List.In r(row::rows) ->record_offset r+8<=width) -> (forall r,List.In r rows ->record_offset r<>record_offset row) ->w2n base+width<=w2n tab ->YBP u base tab stop row ->memaddrs t=memaddrs u -> (forall a,w2n a+8<=w2n tab ->a<>(base+n2w(record_offset row))%w ->memory u a=memory s a) ->Ybnu u t base stop last rows ->Ybnu s t base tab last(row::rows).
Proof.
intros Size Fresh Before(Slot&Range&Layout)Dom Prefix(Hp&Al&End&Built&Frame).
pose proof(Size row(or_introl eq_refl))as Off.
pose proof(w2n_lt tab)as Fit.
assert(Field:memory t(base+n2w(record_offset row))%w=memory u(base+n2w(record_offset row))%w).
{ apply Frame;[rewrite Yo by lia;lia|].
intros r Member E;specialize(Fresh r Member);specialize(Size r(or_intror Member));apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia. }
assert(Head:forall k,k<=80 ->Yl t tab k=Yl u tab k).
{ intros k K;unfold Yl;apply Frame;[rewrite Yo by(pose proof(w2n_lt stop);lia);lia|].
intros r Member E;specialize(Size r(or_intror Member));apply(f_equal w2n)in E;rewrite !Yo in E by(pose proof(w2n_lt stop);lia);lia. }
split;[exact Hp|split;[exact Al|split;[lia|split]]].
- exists tab,stop;split;[lia|split;[|split;[lia|exact Built]]].
split;[destruct Slot as(D&C);split;[rewrite Dom;exact D|unfold Yl;rewrite Field;exact C]|split;[exact Range|]].
exact(YPF u t stop stop tab _ _ _ Layout ltac:(lia)Dom Head).
- intros a Low Apart;rewrite Frame;[apply Prefix;[exact Low|apply(Apart row);now left]|lia|intros r I;apply(Apart r);now right].
Qed.
End QeK.
Module QxW.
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
Import QN QT QU QQ QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qae QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ Qce QaT QaD Qam QeK Qag Qfl.
Definition Ybnw name row tail:prog 64:=Seq(Ybnp(record_key_size row)(record_half row))(Seq(Ybnr name row)tail).
Definition Ybnx {F}(name:varname)width rows(p:prog 64):=forall(s t:state 64 F)(base hp:word 64)ret,mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n base+width<=w2n hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists stop,Ybnu s t base hp stop rows.
Definition Ybny n:=n=strlit "ts" \/n=strlit "bs".
Lemma Ybnz n:Ybny n ->forallb(entry_ok n YT6)(functions guestAst)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Lemma Ybo0 {F} name width rows(row:record_table)tail: (forall r,List.In r(row::rows) ->record_offset r+8<=width) -> (forall r,List.In r rows ->record_offset r<>record_offset row) -> @Ybnx F name width rows tail ->forall(s t:state 64 F)base tab hp ret,mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->Ya s(strlit "t")tab ->sourceBase<=w2n tab ->w2n base+width<=w2n tab ->YyF s tab hp(record_key_size row)(record_stride row) ->evaluate(Seq(Ybnr name row)tail,s)=(Some(panSem.Return ret),t) ->exists stop,Ybnu s t base tab stop(row::rows).
Proof.
intros Width Dist IH s t base tab hp ret M G T Low Room Created E.
destruct(YcV _ _ _ _ _ _ E)as(u&Write&Tail).
destruct(Ybns s u base name tab hp width row G T(Width row(or_introl eq_refl))Room Created Write)as(Stored&Globals&Loc&Other).
destruct Created as(Ptr&Al&End&_).
destruct(IH u t base hp ret(YI _ _ _ _ Write M)ltac:(rewrite Globals;exact G)ltac:(unfold Yn in*;rewrite Globals;exact Ptr)Al ltac:(lia)ltac:(lia)ltac:(lia)Tail)as(stop&Post).
exists stop;exact(Ybnv s u t base tab hp stop width row rows Width Dist Room Stored(proj1(evaluate_invariants _ _ _ _ Tail)) (fun a _ X=>Other a X)Post).
Qed.
Lemma Ybo1 {F} name width rows(row:record_table)tail:Ybny name ->Ybno(record_key_size row)(record_stride row)(record_half row)=true -> (forall r,List.In r(row::rows) ->record_offset r+8<=width) -> (forall r,List.In r rows ->record_offset r<>record_offset row) -> @Ybnx F name width rows tail ->@Ybnx F name width(row::rows)(Ybnw name row tail).
Proof.
intros Name Ok Width Dist IH s t base hp ret M G Ptr Al Low Room Limit Run.
unfold Ybnw in Run.
destruct(YaE(Ybnp(record_key_size row)(record_half row))_ _ _ _ eq_refl Run)as(mid&New&Tail).
destruct(Ybnq s mid hp _ _ _ M Ptr Low Limit Al Ok New)as(T& (endp&Created) &Old).
assert(Gmid:FLOOKUP(globals mid)name=Some(ValWord base)).
{ rewrite(Yap name YT6(Ybnz name Name) (Ybnp(record_key_size row)(record_half row),s)(proj1 M)eq_refl _ _ New);exact G. }
destruct(Ybo0 name width rows row tail Width Dist IH mid t base hp endp ret(YI _ _ _ _ New M)Gmid T Low Room Created Tail)as(stop&H&A&E&Tables&Frame).
exists stop;split;[exact H|split;[exact A|split;[exact E|split;[exact Tables|]]]].
intros a B X;rewrite Frame by assumption;exact(Old a B).
Qed.
End QxW.
Module Qdi.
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
Import QN QT QaB Qax QQ QaP Qh5 Qeg Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ Qce QaT QeK Qag Qfl QxW.
Definition Ybo2 name row tail:prog 64:=DecCall(strlit "t")One(strlit "htab_new")(YHS(record_key_size row)(record_half row))(Seq(Ybnr name row)tail).
Lemma Ybo3 {F}(s t:state 64 F)base lo hi rows:Yj s=Yj t ->records_in_order s base lo hi rows ->records_in_order t base lo hi rows.
Proof.
intros Eq;revert lo;induction rows as[|r rs IH];intros lo H;[exact H|].
destruct H as(tab&stop&Begin&Stored&Bound&Tail).
exists tab,stop;split;[exact Begin|split;[|split;[exact Bound|exact(IH stop Tail)]]].
change(YBP(Yj t)base tab stop r);rewrite<-Eq;exact Stored.
Qed.
Lemma Ybo4 {F} name width rows(row:record_table)tail:Ybny name ->Ybno(record_key_size row)(record_stride row)(record_half row)=true -> (forall r,List.In r(row::rows) ->record_offset r+8<=width) -> (forall r,List.In r rows ->record_offset r<>record_offset row) -> @Ybnx F name width rows tail ->@Ybnx F name width(row::rows)(Ybo2 name row tail).
Proof.
intros Name Ok Width Dist IH s t base hp ret M G Ptr Al Low Room Limit Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&mid&fin&A&L&New&Tail& ->).
cbn[YHS extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Y4F en mid hp _ _ _ value M Ptr Low Limit Al Ok eq_refl eq_refl New)as(-> &endp&Created).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in Tail end.
assert(Binding:FLOOKUP(globals pre)name=Some(ValWord base)).
{ change(FLOOKUP(globals mid)name=Some(ValWord base));rewrite(Yap name YT6(Ybnz name Name)(Yh guestFn_htab_new,en)(proj1 M)ltac:(vm_compute;reflexivity)_ _ New);exact G. }
destruct(Ybo0 name width rows row tail Width Dist IH pre fin base hp endp ret(YI _ _ _ _ New M)Binding(YaT _ _ _)Low Room Created Tail)as(stop&H&A&E&Tables&Frame).
exists stop;split;[exact H|split;[exact A|split;[exact E|split;[exact(Ybo3 fin(YcU s fin(strlit "t"))base hp stop _ eq_refl Tables)|]]]].
intros a B X;change(memory fin a=memory s a);rewrite Frame by assumption;exact(Ybjo en mid hp _ a M Ptr Limit B New).
Qed.
Fixpoint plan_fields_ok width(rows:list record_table):bool:=match rows with|[]=>true|r::rs=>Ybno(record_key_size r)(record_stride r)(record_half r) && (record_offset r+8<=?width) &&forallb(fun k=>negb(record_offset k=?record_offset r))rs&&plan_fields_ok width rs end.
Lemma Yjg width rows:plan_fields_ok width rows=true ->forall r,List.In r rows ->record_offset r+8<=width.
Proof.
induction rows as[|h tl IH];intros Check r In;[contradiction|];cbn[plan_fields_ok]in Check;repeat rewrite andb_true_iff in Check;destruct Check as(((_&B) &_) &C).
destruct In as[<-|In];[now apply N.leb_le|exact(IH C r In)].
Qed.
Lemma Ybo5 width row rows:plan_fields_ok width(row::rows)=true ->Ybno(record_key_size row)(record_stride row)(record_half row)=true/\ (forall r,List.In r(row::rows) ->record_offset r+8<=width) /\ (forall r,List.In r rows ->record_offset r<>record_offset row) /\plan_fields_ok width rows=true.
Proof.
intros C;pose proof(Yjg width _ C)as Bound;cbn[plan_fields_ok]in C;repeat rewrite andb_true_iff in C.
destruct C as(((Ok&_) &Different) &Good);split;[exact Ok|split;[exact Bound|split;[|exact Good]]].
rewrite forallb_forall in Different;intros r In;specialize(Different r In);apply negb_true_iff,N.eqb_neq in Different;exact Different.
Qed.
Theorem Ybo6 {F} name width rows tail:Ybny name ->plan_fields_ok width rows=true ->@Ybnx F name width[]tail -> @Ybnx F name width rows(fold_right(Ybnw name)tail rows).
Proof.
intros Name;induction rows as[|r rs IH];intros Check End;[exact End|].
destruct(Ybo5 width r rs Check)as(Ok&B&D&More).
apply(Ybo1 name width rs r _ Name Ok B D);exact(IH More End).
Qed.
End Qdi.
Module QGC.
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
Import QN QT QQ QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qae QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ Qce QaT QaD Qam QeK Qag Qfl QxW Qdi.
Theorem Ybo7 {F} name width rows tail(s t:state 64 F)base hp ret:Ybny name ->plan_fields_ok width rows=true ->mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n base+width<=w2n hp ->w2n hp<=w2n Yy ->evaluate(fold_right(Ybnw name)tail rows,s)=(Some(panSem.Return ret),t) ->exists mid stop,Ybnu s mid base hp stop rows/\mapped mid/\memaddrs mid=memaddrs s/\ FLOOKUP(globals mid)name=Some(ValWord base) /\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
intros Name;revert s hp;induction rows as[|row rows IH];intros s hp Good M G Ptr Al Low Room Limit Run.
- exists s,hp;split;[split;[exact Ptr|split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]]]|auto].
- destruct(Ybo5 _ _ _ Good)as(Ok&Width&Fresh&Checked).
change(evaluate(Ybnw name row(fold_right(Ybnw name)tail rows),s)=(Some(panSem.Return ret),t))in Run.
unfold Ybnw in Run;destruct(YaE(Ybnp _ _)_ _ _ _ eq_refl Run)as(after&C&Rest).
destruct(YcV _ _ _ _ _ _ Rest)as(u&Write&More).
destruct(Ybnq s after hp _ _ _ M Ptr Low Limit Al Ok C)as(T& (hi&Created) &Old).
assert(Ga:FLOOKUP(globals after)name=Some(ValWord base)).
{ rewrite(Yap name YT6(Ybnz name Name) (Ybnp(record_key_size row)(record_half row),s)(proj1 M)eq_refl _ _ C);exact G. }
destruct(Ybns after u base name hp hi width row Ga T(Width row(or_introl eq_refl))Room Created Write)as(Stored&Globals&Loc&Other).
destruct Created as(H&Align&Limit2&_).
destruct(IH u hi Checked(YI _ _ _ _ Write(YI _ _ _ _ C M))ltac:(rewrite Globals;exact Ga)ltac:(unfold Yn in*;rewrite Globals;exact H)Align ltac:(lia)ltac:(lia)ltac:(lia)More)as(mid&stop&Post&Mm&Dom&Gm&Tail).
exists mid,stop;split.
+apply(Ybnv s u mid base hp hi stop width row rows Width Fresh Room Stored Dom);[|exact Post].
intros a B X;rewrite Other by exact X;exact(Old a B).
+split;[exact Mm|split;[rewrite Dom,(proj1(evaluate_invariants _ _ _ _ Write)),(proj1(evaluate_invariants _ _ _ _ C));reflexivity|auto]].
Qed.
End QGC.
Module Qbl.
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
Import QN QT QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QjA Qj7 Qab.
Import alignment.
Import Qjq Qda Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ Qce QaT QaD QeK Qag QEb Qfl QnT Qfx QcG QxW Qdi QGC Qjq Qbr.
Definition block_rows:list record_table:=[Build_record_table 8 20 24 128;Build_record_table 16 20 24 128;Build_record_table 24 52 56 128;Build_record_table 32 20 24 32;Build_record_table 40 52 56 32;Build_record_table 48 32 32 32].
Definition YaJ:=Build_record_table 72 20 24 128.
Definition Ybo8 off:prog 64:=panLang.Store(YRF(strlit "bs")(n2w off))(panLang.Const(n2w 0)).
Definition Ybo9 key e:prog 64:=panLang.Call(Some(Some(Global,strlit key),None))(strlit "alloc")[e].
Definition journal_tail:prog 64:=Seq(Ybo9 "sk_buf" (panLang.Const(n2w 64))) (Seq(Assign Global(strlit "journal_cap")(panLang.Const(n2w 524288))) (Seq(Ybo9 "journal" (Panop Mul[Var Global(strlit "journal_cap");panLang.Const(n2w 32)])) (Seq(Assign Global(strlit "journal_n")(panLang.Const(n2w 0))) (Seq(Assign Global(strlit "ts")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0))))))).
Definition YboA:=Seq(Ybo8 56)(Seq(Ybo8 64)(Ybnw(strlit "bs")YaJ journal_tail)).
Example block_initializer_shape:YCo=Seq(panLang.Store(YRF(strlit "bs")(n2w 0))(Var Global(strlit "ws"))) (fold_right(Ybnw(strlit "bs"))YboA block_rows).
Proof. reflexivity. Qed.
Example block_rows_checked:plan_fields_ok 80 block_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YboB {F} p q:falls_through p=true ->arena_check YNk p=true ->arena_check Ybd8 p=true ->keeps_key(strlit "bs")YT6 p=true ->@Ybne F p -> @Ybnx F(strlit "bs")80[]q ->@Ybnx F(strlit "bs")80[](Seq p q).
Proof.
intros Fall Align Floor Stable Keep IH s t base hp ret M G Ptr Al Low Room Limit Run.
destruct(YaE p q s t ret Fall Run)as(mid&Head&Tail).
destruct(Y4S s mid p None(w2n hp)Floor M ltac:(exists hp;split;[exact Ptr|lia])Head(or_introl eq_refl))as(h&H&B&End).
destruct(Ypr _ Y6W _ Ybkf p Align s mid None M(ex_intro _ hp(conj Ptr Al))Head Logic.I)as(h2&P&Ah).
rewrite H in P;injection P as<-.
destruct(IH mid t base h ret(YI _ _ _ _ Head M)ltac:(rewrite(Yap _ _ block_state_unchanged_by_tables(p,s)(proj1 M)Stable _ _ Head);exact G)H Ah ltac:(lia)ltac:(lia)End Tail)as(stop&P&A&E&_&Frame).
exists stop;split;[exact P|split;[exact A|split;[lia|split;[change(w2n hp<=w2n stop);lia|]]]].
intros a Bound X;rewrite Frame by(first[lia|exact X]);apply(Keep s mid a M);[exists hp;split;[exact Ptr|lia]|exact Head].
Qed.
Theorem YboC {F}:@Ybnx F(strlit "bs")80[]journal_tail.
Proof.
unfold journal_tail,Ybo9;repeat first[apply YboB;[reflexivity|reflexivity|reflexivity|reflexivity|first[apply Ybng|apply Ybnf;now right]|]].
intros s t base hp ret M G Ptr Al Low Room Limit Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;injection Run as _<-.
exists hp;split;[exact Ptr|split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]]].
Qed.
End Qbl.
Module QaEg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav QG QkC Qcj QfT.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcj.
Import Parameters.
Import Qav Qad.
Import alignment.
Import Qw3 Qax.
Import panLang.
Import QlG QaCn Qvw QhQ QbL.
Section FixedBuffer.
Variable key:mlstring.
Variable bytes:N.
Hypothesis sized:bytes<=scratchStart.
Definition YboD:prog 64:=Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w bytes)].
Definition YboE(p:prog 64):=match p with|Call(Some(Some(Global,k),None))f[Const n]=>bool_decide(k=key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w bytes) |_=>false end.
Lemma YboF:YboE YboD=true.
Proof. unfold YboE,YboD;repeat rewrite Bool.andb_true_iff;repeat split;apply bool_decide_spec;reflexivity. Qed.
Definition YboG(p:prog 64):=negb(YbfD p)&&negb(keeps_key key(fun _=>true)p)&&negb(YboE p).
Hypothesis buffer_only_update:forallb(YaF YboG(fun _=>true))(functions guestAst)=true.
Hypothesis buffer_alloc_heap_observer:forallb(YaF YboE writer_family)(functions guestAst)=true/\ forallb(YaF YboE YjX)(functions guestAst)=true.
Hypothesis buffer_alloc_callees:forallb(entry_ok key writer_family)(functions guestAst)=true.
Lemma YboH p:YboE p=true ->p=YboD.
Proof.
intro Q;unfold YboE in Q;solve_mark_match Q;repeat rewrite Bool.andb_true_iff in Q;destruct Q as((K&Fn) &N);apply bool_decide_spec in K,Fn,N;subst;reflexivity.
Qed.
Definition YboI(gs:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP gs key=Some(ValWord w) /\w2n w+bytes<=scratchStart.
Lemma YboJ {F}(s:state 64 F):code s=Yi ->YgH s ->YZO YboI 0 YboD s.
Proof.
intros C(hp&Hp&Lo&Fit&Align)r t Run Ok Low(old&Old&OldRange).
unfold YboD in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in Run.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)])as[[p[ls rt]]|]eqn:L;[|injection Run as<- <-;contradiction].
destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res fin]eqn:Body.
unfold lookup_code in L;rewrite C,Yez in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(G:FLOOKUP(globals fin)key=Some(ValWord old)).
{ lazymatch type of Body with evaluate(?body,?entry)=_=>rewrite(Yap _ _ buffer_alloc_callees(body,entry)C ltac:(apply(YazV _ _ _ _ _ _ buffer_alloc_callees Yez);reflexivity)_ _ Body);exact Old end. }
destruct res as[[| | | |v|tag ex|event]|];try solve[injection Run as<- <-;contradiction|| (exists old;split;assumption)].
destruct(negb _)in Run;[injection Run as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<- <-|injection Run as<- <-;contradiction].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(YdX entry fin(n2w bytes)v C eq_refl Body)as(ptr&Start&Space&End& -> &_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Start;rewrite Hp in Start;injection Start as<-.
exists hp;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence|].
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(unfold scratchStart in sized;change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in End;lia.
Qed.
Theorem YboK {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YboI(globals start) ->forall p s,reached QG.entry_call start p s ->YboI(globals s).
Proof.
intros M Base Initial;apply(YbfF[key]YboI).
- intros g h Same(w&W&Bound);exists w;rewrite(Same _(or_introl eq_refl));auto.
- exact(proj1 M).
- intros p s At Simple;pose proof(YaU YboG(fun _=>true)buffer_only_update QG.entry_call start p s(proj1 M)eq_refl At)as Good.
unfold YboG in Good;rewrite Simple in Good;cbn[negb andb]in Good.
destruct(keeps_key key(fun _=>true)p)eqn:Safe;[left;intros k[<-|[]];exact Safe|right].
assert(Mark:YboE p=true)by(destruct(YboE p);[reflexivity|discriminate Good]).
apply YboH in Mark;subst p;apply YboJ;[exact(YJ _ _(proj1 M)_ _ At)|].
exact(YCH YboE(proj1 buffer_alloc_heap_observer)(proj2 buffer_alloc_heap_observer)eq_refl eq_refl eq_refl start s YboD M Base YboF At).
- exact Initial.
Qed.
Hypothesis starts_zero:declared_literal key(n2w 0)false guestAst=true.
Lemma YboL {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->YboI(globals t).
Proof. intro D;exists(n2w 0);split;[apply(YbfA key _ guestAst s t false);[discriminate|exact D|exact starts_zero]|change(0+bytes<=scratchStart);exact sized]. Qed.
End FixedBuffer.
End QaEg.
Module Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav QG QkC QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qav.
Import alignment.
Import panLang.
Import QaCn QhQ QbL QaEg.
Definition sk_key:=strlit "sk_buf".
Definition YboM:=YboD sk_key 64.
Definition YboN:=YboE sk_key 64.
Definition YboO:=YboG sk_key 64.
Example sk_only_update:forallb(YaF YboO(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sk_alloc_heap_observer:forallb(YaF YboN writer_family)(functions guestAst)=true/\ forallb(YaF YboN YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example sk_alloc_callees:forallb(entry_ok sk_key writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YboP:=YboI sk_key 64.
Theorem YboQ {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YboP(globals start) ->forall p s,reached QG.entry_call start p s ->YboP(globals s).
Proof. apply(YboK sk_key 64 ltac:(change(64<=2952790016);lia)sk_only_update sk_alloc_heap_observer sk_alloc_callees). Qed.
Lemma YboR {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->YboP(globals t).
Proof. apply(YboL sk_key 64 ltac:(change(64<=2952790016);lia)eq_refl). Qed.
End Qby.
Module QAu.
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
Import QT QN Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qcs Qrl QJ Qbp QaCm QyT Qec Qam Qh4 Qlp.
Import extra.
Lemma YboS {F}(s:state 64 F)de se le dst size addr:code s=Yi ->eval s de=Some(ValWord dst) ->eval s le=Some(ValWord(n2w size)) ->size+32<dimword 64 ->w2n dst+size<=w2n addr ->YNj addr(copy_call de se le)s.
Proof.
intros C D Len Fit Cap q t R;destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(b&u&Edge&Inside)];[exact Logic.I|].
unfold copy_call in Edge;inversion Edge;subst.
match goal with E:entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&Tick)end.
cbn[OPT_MMAP]in Args;rewrite D,Len in Args;destruct(eval s se)as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inside with reached _ ?en _ _=>pose proof(Ybet en dst size addr eq_refl eq_refl Fit Cap)as(Word&Byte)end.
destruct q;cbn[Ybek];try exact Logic.I;[intros dst0 v0;apply(Word _ _ _ dst0 v0 Inside)|intros dst0;apply(Byte _ _ _ dst0 Inside)].
Qed.
Theorem YboT {F}(s:state 64 F)buf addr:code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n addr ->Yft(Yh guestFn_sk_make)s addr.
Proof.
intros C Buf Cap;assert(Fit:w2n buf+20<dimword 64)by(pose proof(w2n_lt addr);lia).
apply Ybel;change(YNj addr(Seq Yabu(Seq Yabv Yabw))s).
apply Y8V;[exact(YboS s(Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20))buf 20 addr C Buf eq_refl ltac:(vm_compute;reflexivity)ltac:(lia))|].
intros u One;pose proof(Qlp.globals_check_sound _ YB0 Yabu eq_refl _ _ _ C One)as G.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ One)C).
apply Y8V;[|intros v Two;apply Y2C;[exact Logic.I|intros q t Bad;inversion Bad]].
apply(YboS u _ _ _(buf+n2w 20)%w 32 addr Cu);[apply YdJ;rewrite G;exact Buf|reflexivity|vm_compute;reflexivity|rewrite Yo by lia;lia].
Qed.
End QAu.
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
Import QT QU QaN QN Qbb QaZ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qcs Qrl QJ QaCm.
Import list.
Definition field_source {F}(s:state 64 F)src key:=eval s(Var src key).
Definition YboU {F} (width:varkind->varname->option N)(s:state 64 F):=forall src key count v,width src key=Some count ->field_source s src key=Some v ->list.LENGTH(flatten v)=count.
Lemma YboV(words:list(word_lab 64))dst addr:w2n dst+8*list.LENGTH words<=w2n addr ->misses_words addr dst words.
Proof.
revert dst;induction words as[|w tail IH];intros dst Bound;[exact Logic.I|].
cbn[list.LENGTH]in Bound;split;[intro Eq;subst;lia|].
apply IH;change byte.bytes_in_word with(n2w 8:word 64).
rewrite Yo by(pose proof(w2n_lt addr);lia);lia.
Qed.
Fixpoint packed_fields(base:varname) (size:N) (width:varkind->varname->option N)(p:prog 64):bool:=match p with|Seq(Store(Op Add[Var Local k;Const off])(Var src key))tail=>bool_decide(k=base) &&(match width src key with Some count=>w2n off+8*count<=?size|None=>false end)&&packed_fields base size width tail|panLang.Return _=>true|_=>false end.
Lemma YboW {F} base size width p:packed_fields base size width p=true ->forall(s:state 64 F)ptr addr,Ya s base ptr ->YboU width s ->w2n ptr+size<=w2n addr ->YNj addr p s.
Proof.
induction p;intro Check;try discriminate Check;intros s ptr addr Ptr Fields Bound.
2:{ apply Y2C;[exact Logic.I|intros q t Bad;inversion Bad]. }
cbn[packed_fields]in Check;repeat match type of Check with context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Check|fail 1]end.
repeat rewrite Bool.andb_true_iff in Check;destruct Check as((Eq&Fit) &Tail);apply bool_decide_spec in Eq;subst.
lazymatch type of Fit with context[match ?lookup with _=>_ end]=>destruct lookup as[count|]eqn:Width in Fit;[|discriminate Fit]end.
apply N.leb_le in Fit;apply Y8V.
- apply Y2C;[|intros q t Bad;inversion Bad].
intros dst val D V;match type of D with eval _(Op Add[_;Const ?i])=_=>change(eval s(increment base i)=Some(ValWord dst))in D;rewrite(Ybg _ _ _ _ Ptr)in D;injection D as<-;rewrite<-(n2w_w2n i)end.
apply YboV;rewrite Yo by(pose proof(w2n_lt addr);lia);rewrite(Fields _ _ _ val Width V);lia.
- intros u E;destruct(Ybm _ _ _ _ E)as(L&G).
apply(IHp2 Tail u ptr addr);[unfold Ya;rewrite L;exact Ptr| |exact Bound].
intros source name count' value W;unfold field_source;destruct source;cbn[eval];rewrite L||rewrite G;exact(Fields _ _ _ value W).
Qed.
End QaEh.
Module QC4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp QG QkC Qaq QfT.
Import QN QJ Qcs Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import Qw3 Qax.
Import panLang.
Import QaCn QhQ QbL QaEh QaCm QbJ Qak QEB.
Import list.
Import extra.
Definition YboX:=(match Yh guestFn_acct_new with DecCall _ _ _ _ b=>b|_=>Skip end).
Definition YboY(src:varkind)(key:varname):option N:=match src with|Local=>if decide(key=strlit "balance")then Some 4 else if bool_decide(key=strlit "nonce")||bool_decide(key=strlit "code_hash")then Some 1 else None|Global=>if decide(key=strlit "empty_trie_root")then Some 1 else None end.
Example account_fields_fit:packed_fields(strlit "a")56 YboY YboX=true.
Proof. vm_compute;reflexivity. Qed.
Definition YboZ(p:prog 64):=match p with DecCall k One f[Const n]_=>bool_decide(k=strlit "a")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 56)|_=>false end.
Example account_alloc_writers:forallb(YaF YboZ writer_family)(functions guestAst)=true/\forallb(YaF YboZ YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yboa:=[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "code_hash",One)].
Example account_declaration:FLOOKUP Yi(strlit "acct_new")=Some(Yboa,(Yh guestFn_acct_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ybob {F}(s:state 64 F)args ls rt p:code s=Yi ->lookup_code(code s)(strlit "acct_new")args=Some(p,(ls,rt)) ->exists(nonce balance hash:panSem.v 64),FLOOKUP ls(strlit "nonce")=Some nonce/\FLOOKUP ls(strlit "balance")=Some balance/\FLOOKUP ls(strlit "code_hash")=Some hash/\ shape_of nonce=One/\shape_of balance=Comb[One;One;One;One] /\shape_of hash=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,account_declaration in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
cbv[Yboa]in Shapes;repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
do 3 eexists;repeat split;reflexivity||symmetry;assumption.
Qed.
Local Opaque YboX Yh Yi evaluate.
Theorem Yboc {F}(start s:state 64 F)site args p ls rt addr:mapped start ->base_addr start=n2w sourceBase ->Yiq start(strlit "empty_trie_root") ->reached QG.entry_call start site s ->YN site(strlit "acct_new")args ->QJ.entry_call s(strlit "acct_new")args p ls rt ->scratchStart<=w2n addr ->Yft p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Trie At Here Enter Floor;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&A&L&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ C account_declaration L)as ->.
destruct(Ybob _ _ _ _ _ C L)as(nonce&balance&hash&N&B&H&Sn&Sb&Sh).
set(en:=set_locals ls(dec_clock s));assert(Site:reached QG.entry_call start(Yh guestFn_acct_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(YCH YboZ(proj1 account_alloc_writers)(proj2 account_alloc_writers)eq_refl eq_refl eq_refl start en(Yh guestFn_acct_new)M Base eq_refl Site)as(hp&Hp&Lo&Hi&Align).
pose proof(YrR _ _ _ _ _ Site Trie)as TE.
apply Ybel;intros q t Path.
assert(Form:Yh guestFn_acct_new=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]YboX)by reflexivity.
rewrite Form in Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(b&u&Edge&More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(av&AA&LL&_);injection AA as<- end.
all:unfold lookup_code in LL;rewrite C in LL||change(code en)with(code s)in LL;try rewrite C in LL;rewrite Yez in LL;destruct(_&&_)%bool in LL;[injection LL as<- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(YaU Y29 YbRp dispatch_readers_closed(Yh guestFn_alloc)st q t C ltac:(vm_compute;reflexivity)More)as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
- lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(YdX st z(n2w 56)v C eq_refl E)as(ptr&Old&Room&End&Ret&_)end.
subst val.
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return _),?z) |- _=>pose proof(YtR _ st _ _(strlit "empty_trie_root")TE E)as(zero&Z)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Hi);change(w2n(n2w 56:word 64))with 56 in Room;change(w2n Yy)with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>eapply(YboW _ _ _ _ account_fields_fit st hp addr)end;[reflexivity| |lia|exact More].
intros src key count val Width Read;unfold YboY in Width;unfold field_source in Read.
destruct src.
+cbn[eval set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(key=strlit "balance"))as[->|Diff].
*injection Width as<-;change(FLOOKUP ls(strlit "balance")=Some val)in Read;rewrite B in Read;injection Read as<-.
rewrite length_flatten_eq_size_of_shape,Sb;[reflexivity|rewrite Sb;reflexivity].
*destruct(_||_)%bool eqn:Name in Width;[injection Width as<-|discriminate Width].
apply Bool.orb_true_iff in Name as[K|K];apply bool_decide_spec in K;subst key; [change(FLOOKUP ls(strlit "nonce")=Some val)in Read;rewrite N in Read;injection Read as<-;destruct(YfD _ Sn)as(w& ->) |change(FLOOKUP ls(strlit "code_hash")=Some val)in Read;rewrite H in Read;injection Read as<-;destruct(YfD _ Sh)as(w& ->)];reflexivity.
+destruct(decide(key=strlit "empty_trie_root"))as[->|Diff];[injection Width as<-|discriminate Width].
cbn[eval set_var set_locals globals]in Read;rewrite Z in Read;injection Read as<-;reflexivity.
Qed.
End QC4.
Module QaEi.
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
Import Qzk.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QhQ Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import QTE.
Import SourceSemantics Parameters.
Definition account_remaining f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_set";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Lemma Ybod f:account_writer f=true ->f=strlit "acct_new" \/f=strlit "sk_make" \/account_remaining f=true.
Proof.
unfold account_writer;rewrite existsb_exists;intros(g&In&Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto;right;right;reflexivity.
Qed.
End QaEi.
Module QVn.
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
Import QdL QaR Qli Qab.
Import byte alignment.
Import QaB2 Qbb.
Lemma Yboe {F} (s t:state 64 F)dst rhs a w:eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->evaluate(StoreByte dst rhs,s)=(None,t) ->Yh4 t a=Some(w2w w) /\forall other,other<>a ->Yh4 t other=Yh4 s other.
Proof.
intros D V Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite D,V in Run.
cbn[ValWord]in Run;unfold mem_store_byte in Run;destruct(memory s(byte_align a))as[old]eqn:Old.
destruct(classical_dec(pred_set.IN(byte_align a)(memaddrs s)))as[Dom|];[|discriminate Run].
injection Run as<-;unfold Yh4,mem_load_byte;cbn[memory set_memory be memaddrs];split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[|Bad];[|contradiction];destruct(classical_dec _)as[|Bad];[rewrite get_byte_set_byte by(change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Same|];[|reflexivity];rewrite<-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply YbYn;congruence]]|reflexivity].
Qed.
Definition Ybof {F} (s:state 64 F)(addr:word64):=exists w,Yh4 s addr=Some w/\w2n w<16.
Lemma Ybog {F} (s t:state 64 F)dst rhs a w:eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n w<16 ->evaluate(StoreByte dst rhs,s)=(None,t) ->Ybof t a/\forall b,b<>a ->Ybof s b ->Ybof t b.
Proof.
intros D V Size W;destruct(Yboe s t dst rhs a w D V W)as(Here&Keep);split.
- exists(w2w w);split;[exact Here|unfold w2w;rewrite w2n_n2w,N.mod_small;[exact Size|change(w2n w<256);lia]].
- intros b Diff(u&B&Small);exists u;rewrite Keep by exact Diff;auto.
Qed.
Lemma Yboh {F} (s:state 64 F)addr:Ybof s addr ->exists i,i<16/\eval s(LoadByte(panLang.Const addr))=Some(ValWord(n2w i)).
Proof.
intros(w&Read&Small);exists(w2n w);split;[exact Small|cbn[eval ValWord];fold(Yh4 s addr);rewrite Read;reflexivity].
Qed.
End QVn.
Module QaEj.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdL QaR Qab.
Import byte alignment.
Import wordLang.
Import Qbb.
Definition Yboi hi(w:word 64):=if hi:bool then wordLang.word_sh ast.Lsr w 4 else wordLang.word_op asm.And[w;n2w 15].
Definition Yboj hi i:=match Yboi hi(n2w(N.of_nat i))with Some w=>w2n w<?16|None=>false end.
Example nibble_values_checked:forallb(Yboj true)(List.seq 0 256) &&forallb(Yboj false)(List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybok hi w:w2n w<256 ->exists n,Yboi hi w=Some n/\w2n n<16.
Proof.
intro Small;destruct(proj1(andb_true_iff _ _)nibble_values_checked)as[H L].
assert(Table:forallb(Yboj hi)(List.seq 0 256)=true)by(destruct hi;assumption).
rewrite forallb_forall in Table;specialize(Table(N.to_nat(w2n w))ltac:(apply in_seq;lia)).
unfold Yboj in Table;rewrite N2Nat.id,n2w_w2n in Table;destruct(Yboi hi w)as[v|];[exists v;split;[reflexivity|apply N.ltb_lt,Table]|discriminate].
Qed.
Definition Ybol hi k:panLang.exp 64:=if hi:bool then panLang.Shift ast.Lsr(panLang.Var Local k)(panLang.Const(n2w 4))else panLang.Op asm.And[panLang.Var Local k;panLang.Const(n2w 15)].
Lemma Ybom {F} (s:state 64 F)k w hi:Ya s k w ->w2n w<256 ->exists n,eval s(Ybol hi k)=Some(ValWord n) /\w2n n<16.
Proof.
intros K Small;destruct(Ybok hi w Small)as(n&Calc&B);exists n;split;[|exact B].
destruct hi;cbn[Ybol eval extra.OPT_MMAP];rewrite K; [change(option_map ValWord(Yboi true w)=Some(ValWord n))|change(option_map ValWord(Yboi false w)=Some(ValWord n))];rewrite Calc;reflexivity.
Qed.
Lemma Ybon {F} (s:state 64 F)e v:eval s(panLang.LoadByte e)=Some v ->exists w,v=ValWord w/\w2n w<256.
Proof.
cbn[eval];destruct(eval s e)as[[[a]| | ]|];try discriminate;lazymatch goal with|-context[match ?opt with Some _=>_|None=>_ end]=>destruct opt as[b|]end;try discriminate.
intros[= <-];exists(w2w b);split;[reflexivity|unfold w2w;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt b)as Bound;change(w2n b<256)in Bound;[exact Bound|change(w2n b<18446744073709551616);lia]].
Qed.
End QaEj.
Module QAn.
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
Import QT QU QaB QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdL QaR Qab.
Import byte alignment.
Import QbB QwU QaEj QVn Qbb Qef QaZ.
Definition YyN {F} (s:state 64 F)dst count:=forall j,j<count ->Ybof s(dst+n2w j)%w.
Lemma Yboo {F} (s t:state 64 F)dst j a rhs w:YyN s dst j ->j<dimword 64 ->eval s a=Some(ValWord(dst+n2w j)%w) ->eval s rhs=Some(ValWord w) ->w2n w<16 ->evaluate(StoreByte a rhs,s)=(None,t) ->YyN t dst(j+1).
Proof.
intros Old Room A V B W;destruct(Ybog s t a rhs _ w A V B W)as(New&Keep).
intros i I;destruct(N.eq_dec i j)as[->|Diff];[exact New|apply Keep].
- intro E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by lia;lia.
- apply Old;lia.
Qed.
Inductive nibble_pairs d:N->prog 64->Prop:= |pairs_end:nibble_pairs d(2*d)(Assign Local(strlit "i")(increment(strlit "i")(n2w d))) |pairs_next off key src p:key<>strlit "out" ->key<>strlit "i" ->off+2<=2*d ->nibble_pairs d(off+2)p ->nibble_pairs d off(Dec key One(LoadByte src)(Seq(StoreByte(YaGI off)(Ybol true key)) (Seq(StoreByte(YaGI(off+1))(Ybol false key))p))).
Lemma Ybop:nibble_pairs 4 0 YaGA/\nibble_pairs 1 0 YaGK.
Proof. split;repeat first[apply pairs_end|eapply pairs_next;[discriminate|discriminate|lia|]]. Qed.
Lemma Yboq {F} d off p:nibble_pairs d off p ->forall(s t:state 64 F)dst x,Ya s(strlit "out")dst ->Ya s(strlit "i")(n2w x) ->2*(x+d)<=dimword 64 ->YyN s dst(2*x+off) ->evaluate(p,s)=(None,t) ->YyN t dst(2*(x+d)).
Proof.
induction 1 as[|off key src p Dk Ik Limit Pair IH];intros s t dst x D X Room Prefix Run.
- destruct(YcZ _ _ _ _ Run)as(w&_& ->);replace(2*(x+d))with(2*x+2*d)by lia;exact Prefix.
- destruct(YdW _ _ _ _ _ _ Run)as(v&z&Read&Steps& ->).
destruct(Ybon s src v Read)as(w& -> &Small).
set(entry:=set_var key(ValWord w)s)in Steps.
assert(Keys:Ya entry key w/\Ya entry(strlit "out")dst/\Ya entry(strlit "i")(n2w x)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K&O&I);destruct(Ya2 _ _ _ _ Steps)as(u&A&Tail).
destruct(Ya2 _ _ _ _ Tail)as(y&B&End).
destruct(Ybom entry key w true K Small)as(hi&Hi&HSmall).
pose proof(Yboo entry u dst(2*x+off)_ _ hi Prefix ltac:(lia) (YaGJ entry dst x off O I)Hi HSmall A)as P1.
pose proof(Yb9U _ _ _ _ A)as L1;pose proof(Yb9U _ _ _ _ B)as L2.
assert(Keys:Ya u key w/\Ya u(strlit "out")dst/\Ya u(strlit "i")(n2w x))by(unfold Ya;rewrite L1;auto).
destruct Keys as(Ku&Ou&Iu);destruct(Ybom u key w false Ku Small)as(lo&Lo&LSmall).
replace(2*x+off+1)with(2*x+(off+1))in P1 by lia.
pose proof(Yboo u y dst(2*x+(off+1))_ _ lo P1 ltac:(lia) (YaGJ u dst x(off+1)Ou Iu)Lo LSmall B)as P2.
replace(2*x+(off+1)+1)with(2*x+(off+2))in P2 by lia.
apply(IH y z dst x);[unfold Ya;rewrite L2;exact Ou|unfold Ya;rewrite L2;exact Iu|exact Room|exact P2|exact End].
Qed.
End QAn.
Module QaEk.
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
Import QT QU QN Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qcs Qrl QJ Qbp QaCm QwU Qdx Qbb QAn.
Lemma Ybor {F} d p:nibble_chunk d p ->forall(s:state 64 F)dst x size addr,Ya s(strlit "out")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->YNj addr p s.
Proof.
induction 1;intros s dst x size addr D X Fit Room Beyond.
- apply Y2C;[exact Logic.I|intros q t Bad;inversion Bad].
- intros q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(b&u&Step&More)];[exact Logic.I|].
inversion Step;subst;lazymatch type of More with reached _ ?st _ _=>eapply(IHnibble_chunk st dst x size addr)end;try eassumption;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- pose proof(YaGJ s dst x k D X)as A.
assert(B:w2n dst<=w2n(dst+n2w(2*x+k))%w<w2n dst+2*size)by(rewrite Yo by lia;lia).
apply Y8V.
+apply Y2C;[|intros q t Bad;inversion Bad].
intros v V;rewrite A in V;injection V as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(2*x+k))%w/8*8)in Eq;lia.
+intros t Put;pose proof(proj1(YF4 _ _ _ _ _ _ _ A B Put))as L.
apply(IHnibble_chunk t dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.
Lemma Ybos {F} dst size addr full d p:nibble_chunk d p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->forall x(s:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->Ya s(strlit "out")dst ->YNj addr(While(chunk_guard(strlit "i")(strlit "n")d full)p)s.
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond x;remember(size-x)as rem;revert x Heqrem.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x ->s Bound Cur D q t At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
pose proof(Y1b s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as<-;contradiction]. }
inversion Edge;subst.
- eapply(Ybor d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue|- _=>assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Y3e p Ordinary(dec_clock s)_ _ B)as Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I&Narg).
pose proof(Yhy _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;rewrite word_add_n2w in NI.
pose proof(Yhy _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(Yhy _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.
Theorem Ybot {F}(s:state 64 F)dst n addr:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=w2n addr ->Yft(Yh guestFn_key_to_nibbles)s addr.
Proof.
intros D Nw Fits Beyond;pose proof(w2n_lt addr)as Max;apply Ybel;intros q t At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a&u&Step&More)];[exact Logic.I|].
inversion Step;subst;match goal with H:eval s(Const _)=Some _|- _=>injection H as<- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(DS:Ya en(strlit "out")dst)by(unfold Ya,en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor en(strlit "i")(strlit "n")0(w2n n))by(unfold cursor,Ya,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
eapply Y8V;[| |exact More].
- exact(Ybos dst(w2n n)addr true 4 YaGA(proj1 YaGL)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits ltac:(lia)Beyond 0 en ltac:(lia)Cur DS).
- intros mid Wide;destruct(YaGN true 4 YaGA(w2n n)dst(proj1 YaGL)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits ltac:(lia)0 en mid ltac:(lia)Cur DS Wide)as(x&Bound&C&DM&_).
apply Y8V.
+apply(Ybos dst(w2n n)addr false 1 YaGK(proj2 YaGL)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(auto)ltac:(lia)ltac:(lia)Beyond x mid Bound C DM).
+intros z End;apply Y2C;[exact Logic.I|intros cmd u Bad;inversion Bad].
Qed.
End QaEk.
Module Qxq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav QG Qah Qaw QkC Qaq QfT.
Import QN QJ Qcs Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qaq Qav QY.
Import alignment.
Import QhA.
Import panLang.
Import QaCn QhQ QbL QaEg QaEk.
Import SourceSemantics.
Definition YQM:=strlit "mpt_nib_scratch".
Example nibble_global_sources:forallb(YaF(YboG YQM 64)(fun _=>true))(functions guestAst)=true/\ (forallb(YaF(YboE YQM 64)writer_family)(functions guestAst)=true/\ forallb(YaF(YboE YQM 64)YjX)(functions guestAst)=true) /\ forallb(entry_ok YQM writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ybou:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global YQM].
Definition Ybov(p:prog 64):=match p with Call _ f args|DecCall _ _ f args _=>bool_decide(f=strlit "key_to_nibbles") &&negb(match args with[Var Local key;Const n;Var Global buf]=>bool_decide(key=strlit "key_hash32") &&bool_decide(n=n2w 32)&&bool_decide(buf=YQM)|_=>false end)|_=>false end.
Example dispatch_key_arguments:forallb(YaF Ybov Ype)(functions guestAst)=true/\ excludes_site Ybov Ype YaM=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ybow {F}(en s:state 64 F)p args:code en=Yi ->reached YaM en p s ->YN p(strlit "key_to_nibbles")args ->args=Ybou.
Proof.
intros C At Here;pose proof(YaU Ybov Ype(proj1 dispatch_key_arguments)_ _ _ _ C(proj2 dispatch_key_arguments)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[Ybov]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YQM)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qah.
Local Opaque guestAst.
Theorem Ybox input ctxt s0 k en site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM en ->reached YaM en site s ->YN site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->Yft b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here(vs&A&L&Tick)Floor.
assert(M:mapped start).
{ split.
- change(code s0=Yi);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(YQ guestAst _ s0 D). }
destruct nibble_global_sources as(Only&Observe&Callees);pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(Ybow en s site args(YJ _ _(proj1 M)_ _ Root)At Here)as ->.
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(YboL YQM 64 Small eq_refl _ _ D)as Init.
destruct(YboK YQM 64 Small Only Observe Callees start M(Yac _ _ _ D)Init site s All)as(buf&Buf&End).
cbn[Ybou extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ All),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(Ybot _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End Qxq.
Module QaEl.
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
Import Qzk.
Open Scope N_scope.
Import QZ QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qc2 Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import Qi0 QhQ Qdu Qao Qdg Qca QiF QV9 Qa9t Qlo Qav Qbp.
Definition Y8r f:=YbRG f&&negb(bool_decide(f=strlit "depth0_prepare")).
Example nested_reservoir_exclusion:forallb(YaF YbR5 Y8r)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yboy:=match Ya1 with Seq _(Dec _ _ _ b)=>b|_=>Skip end.
Definition Yboz:=Dec(strlit "msg")One(YgZ 112)Yboy.
Example depth_message_origin:Ya1=Seq Skip Yboz.
Proof. reflexivity. Qed.
Example reservoir_message_scope:scoped_slot(strlit "msg")YbR5 Y8r Yboy=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yboy.
Lemma Ybp0 {F}(en s:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->reached Ya1 en YbR3 s ->Ya s(strlit "msg")msg.
Proof.
intros C E D Cell At;rewrite depth_message_origin in At.
destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(a&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(other&mid&Edge' &_)];[discriminate Bad|inversion Edge'].
- match goal with R:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(b&v&Step&Tail)];[discriminate Bad|].
unfold Yboz in Step;inversion Step;subst.
pose proof(Ye4 en ev 112 msg E D Cell)as Read.
match goal with R:eval en _=Some _|- _=>rewrite Read in R;injection R as<- end.
unfold Ya;rewrite(YbRC(strlit "msg")YbR5 Y8r nested_reservoir_exclusion Yboy reservoir_message_scope(set_var(strlit "msg")(ValWord msg)en)s YbR3 C Tail eq_refl).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Ybp1 {F}(en:state 64 F)ev rec msg:mapped en ->YqA en ev rec ->Yd9 ev ->Yl en ev 112=panSem.Word msg -> (rec+n2w 16)%w<>(msg+n2w 48)%w ->YbR8 en ev rec.
Proof.
intros M Root(_&Cells)V Away s local At _ L.
assert(D:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply Cells;try lia;reflexivity).
pose proof(Ybp0 en s ev msg(proj1 M)(proj1 Root)D V At)as Local.
unfold Ya in L,Local;rewrite Local in L;injection L as<-;exact Away.
Qed.
End QaEl.
Module QOq.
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
Import Qzk.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import Qaq QhQ Qdu Qao Qdg Qav Qbp QbH.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QaEl Qav.
Definition Ybp2(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "prepare_dispatch")|_=>false end.
Example inside_depth_excludes_dispatch:forallb(YaF Ybp2 Y8r)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Paths.
Context {F:Type}(en:state 64 F)(addr:word 64).
Definition Ybp3 p:=forall s t,reached Ya1 en p s ->evaluate(p,s)=(None,t) ->memory t addr=memory s addr.
Fixpoint Ybp4(p:prog 64):Prop:=if excludes_site Ybp2 Y8r p then True else match p with|Dec _ _ _ b=>Ybp4 b|Seq a b=>Ybp4 a/\Ybp4 b/\ (excludes_site Ybp2 Y8r b=false ->Ybp3 a) |Call(Some(None,None))f _=>Y8r f=true|_=>False end.
Local Opaque Yi evaluate.
Lemma Ybp5 p:Ybp4 p ->forall s site t,code s=Yi ->reached Ya1 en p s ->reached p s site t ->Ybp2 site=true ->memory t addr=memory s addr.
Proof.
induction p;intros Check st site fin C At R Mark;cbn[Ybp4]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];try contradiction;destruct(Ya5 _ _ _ _ R)as[(_& ->)|(x&u&E&Tail)];try reflexivity;pose proof(YfB _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L&Right&Fr);inversion E;subst.
+eapply IHp1;eassumption.
+rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with|- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(YaU _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check)as Off end.
pose proof(YaU _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Definition depth_authorizations:=match Ya1 with Seq _(Dec _ _ _(Dec _ _ _(Seq a _)))=>a|_=>Skip end.
Lemma skip_prefix:Ybp3 Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as<-;reflexivity. Qed.
Lemma Ybp6:Ybp3 depth_authorizations ->Ybp4 Ya1.
Proof.
intro Auth;change(True/\ (True/\ (True/\ ((Y8r(strlit "prepare_dispatch")=true) /\ True/\ (true=false ->Ybp3(Call(Some(None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->Ybp3 Skip)) /\ (false=false ->Ybp3 depth_authorizations)) /\ (false=false ->Ybp3 Skip)).
repeat split;intros;try discriminate;try exact Auth;apply skip_prefix.
Qed.
End Paths.
Theorem Ybp7 {F}(en s:state 64 F)ev msg site args:code en=Yi ->Yl en ev 112=panSem.Word msg ->Ybp3 en(ev+n2w 112)%w depth_authorizations ->reached Ya1 en site s ->YN site(strlit "prepare_dispatch")args ->Yl s ev 112=panSem.Word msg.
Proof.
intros C Init Auth At Here;assert(Mark:Ybp2 site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
unfold Yl;rewrite(Ybp5 en _ Ya1(Ybp6 en _ Auth)en site s C(reached_root _ _)At Mark);exact Init.
Qed.
End QOq.
Module Qu2.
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
Import Qzk.
Open Scope N_scope.
Import Qam QZ QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qc2 Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qaj Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qak Qag Qck QbA Qcs QbD Qaq QhQ Qac Qdz Qdu Qbc QcZ Qao QaI Qdg Qca QV9 Qaa.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QOq QaEl.
Definition Ybp8 f:=bool_decide(f=strlit "set_delegation")||bool_decide(f=strlit "frame_state_gas_used").
Example authorization_plan:Ye8 Y1l Ybp8 depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_keeps_active:keeps_key(strlit "ev")Ynj Ya1=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybp9 {F}(en:state 64 F)ev msg:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd9 ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n ev -> (forall p s args b ls rt,reached Ya1 en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->Yft b(set_locals ls(dec_clock s))(ev+n2w 112)%w) ->Ybp3 en(ev+n2w 112)%w depth_authorizations.
Proof.
intros M Ev Cells Value Ext Floor Delegate initial final At Run.
set(addr:=(ev+n2w 112)%w). set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
assert(Same:forall s t:state 64 F,Yx t=Yx s ->P s ->P t).
{ intros s t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory s);auto. }
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
assert(Act:Yej Ya1 en P depth_authorizations).
{ refine(YzA Ya1 en P Same Y1l Ybp8 _ _ _ authorization_plan).
- intros p Q s r t Visit Prior E Flow;unfold Y1l in Q;apply orb_true_iff in Q as[Pure|Q].
+exact(Same _ _(YdD _(@YhH F)p Pure s t r(YJ _ _(proj1 M)_ _ Visit)E)Prior).
+pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)depth_keeps_active Visit))as Global.
assert(Active:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Global Ev).
destruct(YbR6 p Q)as[Eq|[Eq|Eq]];subst p;pose proof(YLW _ _ _ _ _ E Flow)as ->;unfold P in*.
*rewrite(Ys6 _ _ _ _ _(w2n ev+200)Ms(YdJ s _ ev 200 Active)ltac:(rewrite Yo by(pose proof(proj1 Cells);lia);lia)E); [exact Prior|unfold addr;rewrite Yo by(pose proof(proj1 Cells);lia);lia].
*rewrite(Ys6 _ _ _ _ _(w2n ev+192)Ms(YdJ s _ ev 192 Active)ltac:(rewrite Yo by(pose proof(proj1 Cells);lia);lia)E); [exact Prior|unfold addr;rewrite Yo by(pose proof(proj1 Cells);lia);lia].
*pose proof(Ybp0 en s ev msg(proj1 M)Ev Dom Value Visit)as Local.
destruct(Yl s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(YbQ s t _ _ _ _(Ybg s _ msg(n2w 48)Local) (Ye4 s ev 72 w Active D W)E)as(_&_&Keep).
rewrite Keep;[exact Prior|intro Eq;apply(f_equal w2n)in Eq;unfold addr in Eq;rewrite !Yo in Eq by(pose proof(proj1 Cells);unfold scratchStart in Ext;change(dimword 64)with 18446744073709551616 in*;lia);lia].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold Ybp8 in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;pose proof(YJ _ _(proj1 M)_ _ Visit)as C;pose proof Enter as(vs&_&L&_).
+assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Yh guestFn_set_delegation,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(st:=set_locals ls(dec_clock s))in*;unfold P in*;rewrite(YhE _ st addr C(Delegate _ _ _ _ _ _ Visit Here Enter) (_,st) (reached_root _ _)ltac:(vm_compute;reflexivity)r t E);exact Prior.
+assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(Same _ _(YdD _(@YhH F) (Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))t r C E)Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.
End Qu2.
Module QxB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qdx Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav QG QkC QfT.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav Qad.
Import alignment.
Import Qw3 QbP Qax.
Import panLang.
Definition YcA:=Yh guestFn_set_delegation.
Definition YWR:=strlit "code".
Definition YbpA(i:N):exp 64:=if i=?0 then Var Local YWR else increment YWR(n2w i).
Definition prefix_byte i n:prog 64:=StoreByte(YbpA i)(Const(n2w n)).
Definition copy_args:list(exp 64):=[YbpA 3;panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)].
Definition YbpB:prog 64:=Call(Some(None,None))(strlit "memcpy")copy_args.
Definition YVX:prog 64:=Call(Some(None,None))(strlit "set_code")[Var Local(strlit "authority");Var Local YWR;Const(n2w 23)].
Definition copy_tail:=Seq YbpB YVX.
Definition YbpC:=Seq(prefix_byte 2 0)copy_tail.
Definition YbpD:=Seq(prefix_byte 1 1)YbpC.
Definition first_tail:=Seq(prefix_byte 0 239)YbpD.
Definition YbpE:=DecCall YWR One(strlit "alloc")[Const(n2w 24)]first_tail.
Definition YbpF(p:prog 64):=match p with DecCall k One f[Const n]_=>bool_decide(k=YWR)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition YbpG i(e:exp 64):=match e with|Var Local k=>bool_decide(k=YWR)&&(i=?0) |Op Add[Var Local k;Const w]=>bool_decide(k=YWR)&&bool_decide(w=n2w i) |_=>false end.
Definition YbpH i n(p:prog 64):=match p with StoreByte e(Const v)=>YbpG i e&&bool_decide(v=n2w n)|_=>false end.
Definition copy_mark(p:prog 64):=match p with Call _ f[e;_;Const n]=>bool_decide(f=strlit "memcpy")&&YbpG 3 e&&bool_decide(n=n2w 20)|_=>false end.
Definition YbpI(m:prog 64->bool)(p:prog 64):=match p with Seq a _=>m a|_=>false end.
Example allocation_sources:forallb(YaF YbpF writer_family)(functions guestAst)=true/\ forallb(YaF YbpF YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example header_parents:YqB(YbpI(YbpH 0 239))YbpE/\YqB(YbpI(YbpH 1 1))first_tail/\ YqB(YbpI(YbpH 2 0))YbpD/\YqB(YbpI copy_mark)YbpC/\ YqB(YbpH 0 239)first_tail/\YqB(YbpH 1 1)YbpD/\ YqB(YbpH 2 0)YbpC/\YqB copy_mark copy_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition code_buffer {F}(s:state 64 F):=exists dst,Ya s YWR dst/\w2n dst+24<=scratchStart.
Lemma YbpJ {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start first_tail s ->code_buffer s.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(YkS _ _ _ _ _(proj1 header_parents)C At eq_refl)as(en&Alloc&Step).
pose proof(YCH YbpF(proj1 allocation_sources)(proj2 allocation_sources)eq_refl eq_refl eq_refl start en YbpE M Base eq_refl Alloc)as(hp&Pointer&Lo&Hi&Align).
unfold YbpE in Step;inversion Step;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite(YJ _ _ C _ _ Alloc),Yez in L;destruct(_&&_)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(YdX st z(n2w 24)v(YJ _ _ C _ _ Alloc)eq_refl H)as(dst&Old&Space&End& -> &_)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64))with 24 in Space;change(w2n Yy)with scratchStart in End;lia.
Qed.
Import Qdx.
Section Header.
Context {F:Type}(start:state 64 F).
Definition YbpK p:=forall s,reached QG.entry_call start p s ->code_buffer s.
Context(C:code start=Yi).
Lemma YbpL m a b:YqB m(Seq a b) ->m b=true ->a<>b ->nested_stride YWR a=Some 0 ->YbpK(Seq a b) ->YbpK b.
Proof.
intros Parents Mark Ne Fr Buf s At;destruct(YkS _ _ _ _ _ Parents C At Mark)as(en&Visit&Edge).
destruct(Buf en Visit)as(dst&D&End);inversion Edge;subst;try congruence.
exists dst;split;[|exact End].
match goal with H:evaluate(_,_)=(None,_) |- _=>pose proof(Yhy _ _ _ Fr en _ D)as Keep;rewrite H,(proj1 WORD_ADD_0)in Keep;exact Keep end.
Qed.
Lemma YbpM m a b:YqB m(Seq a b) ->m a=true ->a<>b ->YbpK(Seq a b) ->YbpK a.
Proof.
intros Parents Mark Ne Buf s At;destruct(YkS _ _ _ _ _ Parents C At Mark)as(en&Visit&Edge).
inversion Edge;subst;[exact(Buf _ Visit)|congruence].
Qed.
Lemma YbpN:mapped start ->base_addr start=n2w sourceBase ->YbpK(prefix_byte 0 239) /\YbpK(prefix_byte 1 1) /\YbpK(prefix_byte 2 0) /\YbpK YbpB.
Proof.
intros M Base;destruct header_parents as(P0&P1&P2&P3&A&B&D&E).
assert(First:YbpK first_tail)by(intros s R;exact(YbpJ start s M Base R)).
assert(Second:YbpK YbpD)by(exact(YbpL _ _ _ P1 eq_refl ltac:(discriminate)eq_refl First)).
assert(Third:YbpK YbpC)by(exact(YbpL _ _ _ P2 eq_refl ltac:(discriminate)eq_refl Second)).
assert(Copy:YbpK copy_tail)by(exact(YbpL _ _ _ P3 eq_refl ltac:(discriminate)eq_refl Third)).
repeat split;first[exact(YbpM _ _ _ A eq_refl ltac:(discriminate)First)|exact(YbpM _ _ _ B eq_refl ltac:(discriminate)Second)|exact(YbpM _ _ _ D eq_refl ltac:(discriminate)Third)|exact(YbpM _ _ _ E eq_refl ltac:(discriminate)Copy)].
Qed.
End Header.
End QxB.
Module Qye.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qaa Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB QG QkC Qaq.
Import QN QJ Qcs Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq.
Import alignment.
Import QyT QbP.
Import panLang.
Import QxB.
Definition YbpO a v:=YbpH 0 239(StoreByte a v)||YbpH 1 1(StoreByte a v)||YbpH 2 0(StoreByte a v).
Lemma YbpP {F} mark a b(start s:state 64 F)p:YqB mark(Seq a b) ->mark b=false ->code start=Yi ->reached QG.entry_call start p s ->mark p=true ->p=a.
Proof.
intros Parent Off C At On;destruct(YkS _ _ _ _ _ Parent C At On)as(en&Visit&Edge).
inversion Edge;subst;congruence.
Qed.
Lemma YbpQ {F}(start s:state 64 F)a e dst addr:mapped start ->base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->reached QG.entry_call start(StoreByte a e)s ->YbpO a e=true ->eval s a=Some(ValWord dst) ->addr<>byte_align dst.
Proof.
intros M Base Floor At Mark Dest.
destruct(YbpN start(proj1 M)M Base)as(First&Second&Third&Copy).
destruct header_parents as(_&_&_&_&A&B&D&_).
unfold YbpO in Mark;repeat rewrite Bool.orb_true_iff in Mark;destruct Mark as[[H|H]|H].
all:first[pose proof(YbpP _ _ _ _ _ _ A eq_refl(proj1 M)At H)as Eq|pose proof(YbpP _ _ _ _ _ _ B eq_refl(proj1 M)At H)as Eq|pose proof(YbpP _ _ _ _ _ _ D eq_refl(proj1 M)At H)as Eq].
all:rewrite Eq in At;injection Eq as -> ->;first[destruct(First s At)as[buf[Ptr Bound]]|destruct(Second s At)as[buf[Ptr Bound]]|destruct(Third s At)as[buf[Ptr Bound]]].
- change(FLOOKUP(locals s)YWR=Some(ValWord dst))in Dest;unfold Ya in Ptr;rewrite Ptr in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n buf/8*8)in Eq;lia.
- change(eval s(increment YWR(n2w 1))=Some(ValWord dst))in Dest;rewrite(Ybg s _ buf _ Ptr)in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 1)%w/8*8)in Eq;rewrite Yo in Eq by(unfold scratchStart in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
- change(eval s(increment YWR(n2w 2))=Some(ValWord dst))in Dest;rewrite(Ybg s _ buf _ Ptr)in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 2)%w/8*8)in Eq;rewrite Yo in Eq by(unfold scratchStart in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YbpR {F}(start s:state 64 F)site args b ls rt addr:mapped start ->base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->reached QG.entry_call start site s ->copy_mark site=true ->YN site(strlit "memcpy")args ->QJ.entry_call s(strlit "memcpy")args b ls rt ->Yft b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Floor At Mark Here(vs&Args&L&Tick).
destruct header_parents as(_&_&_&_&_&_&_&Parent).
pose proof(YbpP _ _ _ _ _ _ Parent eq_refl(proj1 M)At Mark)as ->.
destruct Here as(_& <-);destruct(YbpN start(proj1 M)M Base)as(_&_&_&Copy).
destruct(Copy s At)as(buf&Ptr&Bound).
change(extra.OPT_MMAP(eval s)[increment YWR(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite(Ybg s _ buf _ Ptr)in Args;destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(Ybet _(buf+n2w 3)%w 20 addr);try reflexivity;rewrite Yo by(unfold scratchStart in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qye.
Module QF5.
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
Import Qzk.
Open Scope N_scope.
Import Qam QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QbJ.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag Qck Qcs Qaq QbJ QhQ Qdu Qao Qav.
Import asm.
Import panLang.
Import Q7o.
Import Parameters.
Import QrL Qv5 QY QNJ Qby QAu QC4 QbJ Qah Qaw.
Import SourceSemantics Parameters.
Import QxB Qye.
Lemma YTt {F}(s:state 64 F)f args b ls rt ev addr:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) -> (forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->Yp2 f=true ->QJ.entry_call s f args b ls rt ->Yft b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Away Fee Enter;assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(YeP YbRs fee_member fee_store_table s f args b ls rt C Enter Member)as Region.
assert(NoChange:keeps_key(strlit "ev")Ynj b=true).
{ apply(YBv _ _(proj1 active_writer_table)_ _ _ _ _ _ C Enter).
unfold Yp2 in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s))in*;split.
- intros a e q dst v At D V;pose proof(YaU _ _ fee_store_table _ en _ q C Region At)as Check.
change(negb(YbRr a e)=false)in Check;apply Bool.negb_false_iff in Check.
destruct(YbRt a e Check)as(i&I& -> &Sc);destruct(Yaej _ _ _ Sc V)as(w& ->).
pose proof(proj2(Yai _ _(proj1 active_writer_table)_ en _ _ C NoChange At))as G.
rewrite(YdJ q _ ev i(eq_trans G Ev))in D;injection D as<-;split;[|exact Logic.I].
exact(Away i I).
- intros a e q dst At;pose proof(YaU _ _ fee_store_table _ en _ q C Region At)as Bad;discriminate Bad.
Qed.
Definition YbpS f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_new";"htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Definition YbpT f:=Yp2 f||bool_decide(f=strlit "acct_new")||bool_decide(f=strlit "sk_make")||YbpS f.
Definition YbpU p f:=if bool_decide(f=strlit "memcpy")then copy_mark p else bounded_writers YbpT 12 f.
Example delegation_cut_checked:site_writer_check(fun _ _=>false)YbpO YbpU YcA=true.
Proof. vm_compute;reflexivity. Qed.
Example delegation_keeps_active:keeps_key(strlit "ev")Ynj YcA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbpV input ctxt s0 k en ev addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcA en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n addr ->(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) -> (forall site s f args b ls rt,reached YcA en site s ->YN site f args ->YbpS f=true ->QJ.entry_call s f args b ls rt ->Yft b(set_locals ls(dec_clock s))addr) ->Yft YcA en addr.
Proof.
intros D start Root Ev Floor Away Data.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
apply(YbRj(fun _ _=>false)YbpO YbpU YcA en addr delegation_cut_checked).
- intros site s f args b ls rt At Here Good Enter;unfold YbpU in Good;destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
+apply bool_decide_spec in Eq;subst f;exact(YbpR start s site args b ls rt addr M Base Floor(reached_trans _ _ _ _ _ _ Root At)Good Here Enter).
+refine(Ybf1 YbpT YcA en addr C _ 12 site s f args b ls rt At Here Good Enter).
intros p u g xs q loc sh Visit Call Class Entry.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
unfold YbpT in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[[Fee|Acct]|Sk]|Other].
*pose proof(proj2(Yai _ _(proj1 active_writer_table)_ en _ _ C delegation_keeps_active Visit))as G.
exact(YTt u g xs q loc sh ev addr(YJ _ _ C _ _ Visit) (eq_trans G Ev)Away Fee Entry).
*apply bool_decide_spec in Acct;subst g.
assert(G:Yiq start(strlit "empty_trie_root")).
{ change(Yiq s0(strlit "empty_trie_root"));eapply(Y3K _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(Yboc start u p xs q loc sh addr M Base G All Call Entry Floor).
*apply bool_decide_spec in Sk;subst g.
destruct(YboQ start M Base(YboR _ _ D)p u All)as(buf&Buf&End).
destruct Entry as(vs&A&L&Tick);pose proof(YJ _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(YboT(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
*exact(Data _ _ _ _ _ _ _ Visit Call Other Entry).
- intros a e st dst v Visit Bad;discriminate Bad.
- intros a e st dst Visit Mark Dest;exact(YbpQ start st a e dst addr M Base Floor(reached_trans _ _ _ _ _ _ Root Visit)Mark Dest).
Qed.
End QF5.
Module QRD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qaa Qgb.
Import Parameters.
Local Opaque Yi.
Import Qs0.
Local Opaque Yi.
Import QaM QvB Qav Qbp QG QkC Qaq QfT.
Import QN QJ Qcs Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import Qw3 Qax.
Import panLang.
Import QaCn QhQ QbL QaCm Qak QEB.
Import list.
Import extra.
Import QbH Q2l Qa9t Qa9w Q7o.
Definition table_fields:=match Yh guestFn_htab_new with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition header_key:=strlit "t".
Definition YbpW(p:prog 64):=match p with Store(Op Add[Var Local k;Const off])_=>bool_decide(k=header_key)&&(w2n off<=?80)|_=>false end.
Definition YbpX:YbRU:=(FEMPTY|+ (strlit "key_len",One)) |+ (strlit "cap",One).
Example table_field_checks:forallb(YaF YbpW YbRp)(functions guestAst)=true/\ scoped_slot header_key YbpW YbRp table_fields=true/\ scalar_store_scope YbpW YbRp YbpX table_fields=true/\ YbRk(fun a e=>YbpW(Store a e))(fun _ _=>false)YbRp table_fields=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma field_offset a e:YbpW(Store a e)=true ->exists i,w2n i<=80/\a=increment header_key i.
Proof. intro Q;unfold YbpW in Q;solve_mark_match Q;apply andb_true_iff in Q as(K&B);apply bool_decide_spec in K;subst;apply N.leb_le in B;eauto. Qed.
Lemma YbpY {F}(s:state 64 F)t addr:code s=Yi ->Ya s header_key t ->YbRV YbpX s ->w2n t+88<=w2n addr ->Yft table_fields s addr.
Proof.
intros C Ptr Lex End;destruct table_field_checks as(Closed&Scope&Shapes&Direct).
apply(YbRl _ _ _ _ _ _ Direct).
- intros p u f xs b ls rt At Here Read Enter.
pose proof(YJ _ _ C _ _ At)as Cu.
pose proof(YeP Y29 YbRp dispatch_readers_closed u f xs b ls rt Cu Enter Read)as Z.
split;intros a e st dst;[intros v Visit|intro Visit];pose proof(YaU Y29 YbRp dispatch_readers_closed _(set_locals ls(dec_clock u))_ st Cu Z Visit)as Bad;discriminate Bad.
- intros a e u dst v At Mark D V.
destruct(YMc _ _ Closed _ _ Shapes s u a e C Lex At Mark v V)as(w& ->).
pose proof(YbRC header_key _ _ Closed table_fields Scope s u _ C At Mark)as Same.
destruct(field_offset _ _ Mark)as(i&B& ->);rewrite(Ybg u _ t _(eq_trans Same Ptr))in D;injection D as<-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;rewrite<-(n2w_w2n i),Yo in Eq by(pose proof(w2n_lt addr);lia);lia.
- intros a e st dst At Bad;discriminate Bad.
Qed.
Definition YbpZ(p:prog 64):=match p with DecCall k One f[Const n]_=>bool_decide(k=header_key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 88)|_=>false end.
Example table_alloc_sources:forallb(YaF YbpZ writer_family)(functions guestAst)=true/\forallb(YaF YbpZ YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ybpa:=[(strlit "key_len",One);(strlit "cap",One)].
Example table_decl:FLOOKUP Yi(strlit "htab_new")=Some(Ybpa,(Yh guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ybpb {F}(s:state 64 F)args ls rt p:code s=Yi ->lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->exists(l c:panSem.v 64),FLOOKUP ls(strlit "key_len")=Some l/\ FLOOKUP ls(strlit "cap")=Some c/\shape_of l=One/\shape_of c=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,table_decl in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
cbv[Ybpa]in Shapes;repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
do 2 eexists;repeat split;reflexivity||symmetry;assumption.
Qed.
Lemma Ybpc {F}(s:state 64 F)args ls rt p:code s=Yi ->lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->YbRV YbpX(set_locals ls s).
Proof.
intros C L;destruct(Ybpb s args ls rt p C L)as(l&c&Len&Cap&Sl&Sc).
intros key sh;unfold YbpX;rewrite !FLOOKUP_UPDATE;destruct(decide(key=strlit "cap"))as[->|N];[|destruct(decide(key=strlit "key_len"))as[->|N2]];intro E.
- injection E as<-;unfold YKo;change(option_map(@shape_of 64) (FLOOKUP ls(strlit "cap"))=Some One);rewrite Cap;cbn;congruence.
- injection E as<-;unfold YKo;change(option_map(@shape_of 64) (FLOOKUP ls(strlit "key_len"))=Some One);rewrite Len;cbn;congruence.
- rewrite FLOOKUP_EMPTY in E;repeat match type of E with context[if ?x then _ else _]=>destruct x end;congruence.
Qed.
Local Opaque table_fields Yh Yi evaluate.
Theorem Ybpd {F}(start s:state 64 F)site args p ls rt addr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start site s ->YN site(strlit "htab_new")args ->QJ.entry_call s(strlit "htab_new")args p ls rt ->scratchStart<=w2n addr ->Yft p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At Here Enter Floor;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&A&L&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ C table_decl L)as ->.
pose proof(Ybpc _ _ _ _ _ C L)as Lex.
set(en:=set_locals ls(dec_clock s));assert(Site:reached QG.entry_call start(Yh guestFn_htab_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(YCH YbpZ(proj1 table_alloc_sources)(proj2 table_alloc_sources)eq_refl eq_refl eq_refl start en(Yh guestFn_htab_new)M Base eq_refl Site)as(hp&Hp&Lo&Hi&Align).
apply Ybel;intros q t Path.
assert(Form:Yh guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[Const(n2w 88)]table_fields)by reflexivity.
rewrite Form in Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(b&u&Edge&More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(av&AA&LL&_);injection AA as<- end.
all:unfold lookup_code in LL;rewrite C in LL||change(code en)with(code s)in LL;try rewrite C in LL;rewrite Yez in LL;destruct(_&&_)%bool in LL;[injection LL as<- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(YaU Y29 YbRp dispatch_readers_closed(Yh guestFn_alloc)st q t C ltac:(vm_compute;reflexivity)More)as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
- lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(YdX st z(n2w 88)v C eq_refl E)as(ptr&Old&Room&End&Ret&_)end.
subst val.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Hi);change(w2n(n2w 88:word 64))with 88 in Room;change(w2n Yy)with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>assert(Fields:Yft table_fields st addr)end.
{ lazymatch goal with|-Yft _ ?st _=>apply(YbpY st hp addr)end; [exact(YfB _ en _ _ C Edge)|reflexivity| |lia].
intros key sh Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold YKo;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;repeat match goal with|-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key sh Known). }
destruct Fields as(W&B);destruct q;try exact Logic.I; [intros dst v;exact(W _ _ _ dst v More)|intro dst;exact(B _ _ _ dst More)].
Qed.
End QRD.
Module QRM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav QG Qah Qaw QkC Qaq.
Import QN QJ Qcs Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav QY.
Import alignment.
Import panLang.
Import QaCn QhQ QbL QaEg QaEk.
Import SourceSemantics.
Import Qxq QxB QaEl.
Example delegation_key_arguments:forallb(YaF Ybov Y8r)(functions guestAst)=true/\ excludes_site Ybov Y8r YcA=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ybpe {F}(en s:state 64 F)p args:code en=Yi ->reached YcA en p s ->YN p(strlit "key_to_nibbles")args ->args=Ybou.
Proof.
intros C At Here;pose proof(YaU Ybov Y8r(proj1 delegation_key_arguments)_ _ _ _ C(proj2 delegation_key_arguments)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[Ybov]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YQM)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qah.
Local Opaque guestAst.
Theorem Ybpf input ctxt s0 k en site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcA en ->reached YcA en site s ->YN site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->Yft b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here(vs&A&L&Tick)Floor.
assert(M:mapped start).
{ split.
- change(code s0=Yi);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(YQ guestAst _ s0 D). }
destruct nibble_global_sources as(Only&Observe&Callees);pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(Ybpe en s site args(YJ _ _(proj1 M)_ _ Root)At Here)as ->.
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(YboL YQM 64 Small eq_refl _ _ D)as Init.
destruct(YboK YQM 64 Small Only Observe Callees start M(Yac _ _ _ D)Init site s All)as(buf&Buf&End).
cbn[Ybou extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ All),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(Ybot _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End QRM.
Module QZT.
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
Import Qzk.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag Qck Qcs Qaq Qi0 QhQ Qdu Qao Qdg Qca Qaa.
Import asm.
Import panLang.
Import Parameters.
Import QY Qah Qaw.
Import SourceSemantics Parameters.
Import Qu2 QF5 QRD QRM QxB.
Definition Ybpg f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256"]).
Lemma Ybph f:YbpS f=true ->f=strlit "htab_new" \/f=strlit "key_to_nibbles" \/Ybpg f=true.
Proof.
unfold YbpS;rewrite existsb_exists;intros(g&In&Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Theorem Ybpi input ctxt s0 k en ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya1 en ->YqA en ev rec ->w2n rec+104<=w2n ev ->Yd9 ev ->scratchStart<=w2n rec ->w2n msg+176<=scratchStart ->Yl en ev 112=panSem.Word msg -> (forall entry,reached Ya1 en YcA entry ->forall site s f args b ls rt,reached YcA entry site s ->YN site f args ->Ybpg f=true ->QJ.entry_call s f args b ls rt ->forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->Yft b(set_locals ls(dec_clock s))addr) -> (forall site s args b ls rt,reached Ya1 en site s ->YN site(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->Yft b(set_locals ls(dec_clock s))(ev+n2w 112)%w/\ (YqA s ev rec ->Yft b(set_locals ls(dec_clock s))(rec+n2w 16)%w)).
Proof.
intros D start Depth Root Gap Cells Floor Ext Value Delegate.
intros site s args b ls rt At Here Enter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ Depth)as C.
pose proof(YJ _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcA,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&L&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Body:reached Ya1 en YcA entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_trans _ _ _ _ _ _ Depth Body)as BodyAt.
pose proof(proj2(Yai _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
assert(W:forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->Yft YcA entry addr).
{ intros addr Choice;assert(FloorA:scratchStart<=w2n addr).
{ destruct Choice as[Eq|Eq];rewrite Eq;rewrite Yo by(pose proof(proj1 Cells);lia);lia. }
apply(YbpV input ctxt s0 k entry ev addr D BodyAt(eq_trans G(proj1 Root))FloorA).
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Choice as[Eq|Eq];rewrite Eq in Bad;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in Bad by(pose proof(proj1 Cells);lia);lia.
- intros p u f xs q loc sh Visit Call Class H;pose proof(reached_trans _ _ _ _ _ _ BodyAt Visit)as All.
destruct(Ybph f Class)as[Eq|[Eq|Other]];[subst f|subst f|exact(Delegate _ Body _ _ _ _ _ _ _ Visit Call Other H addr Choice)].
+exact(Ybpd start u p xs q loc sh addr M(Yac _ _ _ D)All Call H FloorA).
+exact(Ybpf input ctxt s0 k entry p u xs q loc sh addr D BodyAt Visit Call H FloorA). }
split;[apply W;left;reflexivity|intro _Root;apply W;right;reflexivity].
Qed.
End QZT.
Module QDl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaY Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp Qan QlY Qcr QlJ QG QkC Qaq QfT.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import QtW Qan QlY Qcr Qw3 QhA QbP Qax.
Import panLang.
Import QtW QhQ.
Definition Ybpj:list(exp 64):=[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")].
Definition YLz:=Call(Some(None,None))(strlit "keccak256")Ybpj.
Definition hash_site(p:prog 64):=match p with Call(Some(None,None))f[Var Local a;Const n;Var Local h]=>bool_decide(f=strlit "keccak256")&&bool_decide(a=strlit "addr")&&bool_decide(n=n2w 20)&&bool_decide(h=strlit "h")|_=>false end.
Definition hash_tail:=match Yh guestFn_ws_account_leaf with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ b))=>b|_=>Skip end.
Definition hash_seq:=Seq YLz hash_tail.
Definition Ybpk:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]hash_seq.
Definition Ybpl(p:prog 64):=match p with Seq a _=>hash_site a|_=>false end.
Definition Ybpm(p:prog 64):=match p with DecCall _ _ _ _ b=>Ybpl b|_=>false end.
Example hash_sources:YqB hash_site hash_seq/\YqB Ybpl Ybpk.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example hash_alloc_sources:forallb(YaF Ybpm writer_family)(functions guestAst)=true/\ forallb(YaF Ybpm YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ybpn(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "keccak256")&&negb(hash_site p)|_=>false end.
Example only_dispatch_hash:forallb(YaF Ybpn Ype)(functions guestAst)=true/\ excludes_site Ybpn Ype YaM=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ybpo {F}(en s:state 64 F)p args:code en=Yi ->reached YaM en p s ->YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaU _ _(proj1 only_dispatch_hash)_ _ _ _ C(proj2 only_dispatch_hash)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with Ybpn ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Local Opaque hash_tail.
Lemma Ybpp {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YLz s ->exists dst,Ya s(strlit "h")dst/\w2n dst+32<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(YkS _ _ _ _ _(proj1 hash_sources)C At eq_refl)as(mid&Visit&Edge).
change(child_run(Seq YLz hash_tail)mid YLz s)in Edge;inversion Edge;subst.
destruct(YkS _ _ _ _ _(proj2 hash_sources)C Visit eq_refl)as(en&Alloc&Step).
pose proof(YCH Ybpm(proj1 hash_alloc_sources) (proj2 hash_alloc_sources)eq_refl eq_refl eq_refl start en Ybpk M Base eq_refl Alloc)as(hp&Pointer&Lo&Hi&Align).
unfold Ybpk in Step;inversion Step;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite(YJ _ _ C _ _ Alloc),Yez in L;destruct(_&&_)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(YdX st z(n2w 32)v(YJ _ _ C _ _ Alloc)eq_refl H)as(dst&Old&Space&End& -> &_)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 32:word 64))with 32 in Space;change(w2n Yy)with scratchStart in End;lia.
Qed.
Example early_hash_exclusion:forallb(YaF hash_site YKO)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybpq {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site hash_site YKO a=true ->hash_site p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ early_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Ybpr {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->hash_site p=true ->reached QG.entry_call s p u ->Yb6 u Yc1 Yc0 YG.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ybpq YgB _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ybpq Ynl _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ybpq YnR _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y94 entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import QaP.
End QDl.
Module QaEm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaY Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qan QG QkC Qaq.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq QY.
Import alignment.
Import Qan QhA.
Import panLang.
Import Qye QhQ QDl QCX QeZ Qgc QaP QaY QlW QaU.
Import list.
Import extra.
Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybps {F}(start en s t:state 64 F)p args b ls rt r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaM en ->reached YaM en p s ->YN p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(YJ _ _(proj1 M)_ _ All)as C.
pose proof(Ybpo en s p args(YJ _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(YbpP _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yn2 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Ybpp start s M Base All)as(out&Out&Fit).
destruct(Ybpr start s YLz M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)Ybpj=Some vs)in A;cbn[Ybpj extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(YbnG entry t Yc1 Yc0 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold Yy6,YiA,YnO;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End QaEm.
Module QWM.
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
Import Qzk.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qaj Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qak QbA Qcs QbD Qaq QhQ QfZ Qdu Qbc QcZ Qao.
Import asm.
Import panLang.
Import Parameters.
Import QNJ.
Import SourceSemantics Parameters.
Import QNJ.
Section Calls.
Variables(semantic spatial:funname->bool) (write_depth:nat).
Fixpoint call_frame_check(n:nat)(f:funname):bool:=if semantic f then true else if bounded_writers spatial write_depth f then true else match n with O=>false|S k=>match FLOOKUP Yi f with|Some(_,(body,_))=>Ye8 Yme(call_frame_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64)(C:code start=Yi).
Variable initial:word_lab 64.
Definition Ynp(s:state 64 F):=memory s addr=initial.
Hypothesis Semantic:forall site f args,semantic f=true ->YN site f args ->YcR root start Ynp site f args.
Hypothesis Spatial:forall site s f args b ls rt,reached root start site s ->YN site f args ->spatial f=true ->QJ.entry_call s f args b ls rt ->Yft b(set_locals ls(dec_clock s))addr.
Local Opaque Yi guestAst evaluate.
Lemma Yx2(s t:state 64 F):Yx t=Yx s ->Ynp s ->Ynp t.
Proof. intros Eq;unfold Ynp;rewrite(f_equal fst Eq:memory t=memory s);auto. Qed.
Theorem Ybpt fuel:forall p f args,call_frame_check fuel f=true ->YN p f args ->YcR root start Ynp p f args.
Proof.
induction fuel as[|fuel IH];intros p f args Good Here;cbn[call_frame_check]in Good.
all:destruct(semantic f)eqn:Sem.
1,3:exact(Semantic p f args Sem Here).
all:destruct(bounded_writers spatial write_depth f)eqn:W.
2:discriminate Good.
all:intros s b ls rt r t At Prior Enter E Flow;pose proof(YJ _ _ C _ _ At)as Cs.
1,2:pose proof(Ybf1 spatial root start addr C Spatial write_depth p s f args b ls rt At Here W Enter)as Foot;unfold Ynp in*;rewrite(YhE _(set_locals ls(dec_clock s))addr Cs Foot(_,_) (reached_root _ _) (QbA.checked_callee _ _ _ _ _ _ Cs Enter)r t E);exact Prior.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good].
pose proof Enter as(vs&A&L&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Body:Yej root start Ynp body).
{ refine(YzA root start Ynp Yx2 Yme(call_frame_check fuel)_ IH body Good).
intros q Pure u o z Site In Run _;apply(Yx2 u z);[|exact In].
exact(YdD _(@YhH F)q Pure u z o(YJ _ _ C _ _ Site)Run). }
apply(Body _ _ _ Inside Prior E).
destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
End Calls.
End QWM.
Module QaEn.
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
Import Qzk.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QhQ Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QF5 QxB QWM QaP.
Definition Ybpu f:=bool_decide(f=strlit "keccak256").
Definition Ybpv f:=Ybpu f||bool_decide(f=strlit "decode_account_from_leaf").
End QaEn.
Module QaEo.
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
Import Qzk.
Open Scope N_scope.
Import Qam QZ QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qag Qck QbA Qcs QbD Qaq QaU QhQ Qac QfZ Qdu Qbc QcZ Qao Qca Qav Qaa.
Import asm.
Import panLang.
Import QhA Q2l.
Import Parameters.
Import QEB Qv5 QxD QY QNQ QTE Qah Qaw.
Import SourceSemantics Parameters.
Import QF5 QxB QWM QaP.
Definition Ybpw(p:prog 64):=Yme p||Ybew p||match p with Store a e=>YbRq a e|_=>false end.
Definition Ybpx f:=existsb(fun g=>bool_decide(f=g))Ybf6.
Definition Ybpy f:=YbRp f||Yp2 f||bool_decide(f=strlit "compute_jumpdests") ||Ybpx f.
Example semantic_dispatch_check:Ye8 Ybpw Ybpy YaM=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybpz ev addr:Yd9 ev ->w2n addr<w2n ev ->forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w.
Proof.
intros Cells Below i Small _ Eq;apply(f_equal w2n)in Eq.
rewrite Yo in Eq by(pose proof(proj1 Cells);lia);lia.
Qed.
Lemma Ybq0 {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd9 ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr -> (forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) ->reached YaM en(Store a e)s ->YbRq a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRq in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(YbRh en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YMc Y5t Ype dispatch_frame_nested YaM FEMPTY dispatch_frame_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRm a e Frame)as(i&Inside& ->).
pose proof(proj2(Yai _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(YfH(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdJ s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Away;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YDz _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Theorem Ybq1 input ctxt s0 k en ev msg addr r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd9 ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->(forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) -> (forall p args,YN p(strlit "compute_jumpdests")args ->YcR YaM en(Ynp addr(memory en addr))p(strlit "compute_jumpdests")args) -> (forall p f args,List.In f Ybf6 ->YN p f args ->YcR YaM en(Ynp addr(memory en addr))p f args) ->evaluate(YaM,en)=(r,t) ->Yah r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@Ynp F addr(memory en addr))end.
assert(Keep:Yej YaM en P YaM).
{ refine(YzA _ _ P(Yx2 addr(memory en addr))Ybpw Ybpy _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold Ybpw in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+exact(Yx2 _ _ _ _(YdD _(@YhH _)p Pure s z o(YJ _ _ C _ _ Visit)E)Val).
+apply Ybf3 in Copy;subst p.
refine(YbNA YaM en P(Yx2 addr(memory en addr))None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(Ybf0 start u b ls rt addr M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Root At)Enter Floor)as Foot.
pose proof(YJ _ _ C _ _ At)as Cu;unfold P,Ynp in*;rewrite(YhE b(set_locals ls(dec_clock u))addr Cu Foot(_,_) (reached_root _ _) (QbA.checked_callee _ _ _ _ _ _ Cu Enter)rr v Body);exact Prior.
+destruct p;try discriminate Direct;unfold P,Ynp in*;rewrite(Ybq0 en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor Away Visit Direct E);exact Val.
- intros p f args H Here;unfold Ybpy in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+intros s b ls rt o z At Prior Enter E _;pose proof(YJ _ _ C _ _ At)as Cu.
pose proof(YeP Y29 YbRp dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:Yft b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(YaU Y29 YbRp dispatch_readers_closed _(set_locals ls(dec_clock s))_ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,Ynp in*;rewrite(YhE b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _) (QbA.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+intros s b ls rt o z At Prior Enter E _;pose proof(YJ _ _ C _ _ At)as Cu.
pose proof(proj2(Yai _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply Away;lia. }
pose proof(YTt s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,Ynp in*;rewrite(YhE b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _) (QbA.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+unfold Ybpx in Query;apply existsb_exists in Query as(g&In&Eq);apply bool_decide_spec in Eq;subst g;exact(Data p f args In Here). }
apply(Keep _ r _(reached_root _ _)eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
Theorem Ybq2 input ctxt s0 k en ev msg addr r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd9 ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->w2n addr<w2n ev -> (forall p args,YN p(strlit "compute_jumpdests")args ->YcR YaM en(Ynp addr(memory en addr))p(strlit "compute_jumpdests")args) -> (forall p f args,List.In f Ybf6 ->YN p f args ->YcR YaM en(Ynp addr(memory en addr))p f args) ->evaluate(YaM,en)=(r,t) ->Yah r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Below Bitmap Data Run Flow.
exact(Ybq1 input ctxt s0 k en ev msg addr r t D Root Ev Cells Value Ext Floor(Ybpz ev addr Cells Below)Bitmap Data Run Flow).
Qed.
End QaEo.
Module QaEp.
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
Import Qzk.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QhQ Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QF5 QxB QWM QaP QlW.
Example bitmap_no_error:evm_safe_callee 6(strlit "compute_jumpdests")=true.
Proof. vm_compute;reflexivity. Qed.
End QaEp.
Module QaEq.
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
Import Qzk.
Open Scope N_scope.
Import QN QT Qap.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qaj Qab.
Local Opaque evaluate.
Import QuL QaH Qaf.
Import SourceSemantics.
Import Qak QbD Qaq Qb1 QuL Qi0 QhQ Qac QQY Qa9q Qdu Qbc QcZ Qao Qrj Qdg Qca QV9.
Definition Ybq3 {F}(en:state 64 F)ev rec:=forall p f args,YEu f=true ->YN p f args ->YcR Ya1 en(fun s=>root_credit s ev rec YWw)p f args.
Theorem Ybq4 {F}(en t:state 64 F)ev rec rv:mapped en ->YqA en ev rec ->w2n rec+104<=w2n ev ->Yd9 ev ->YbR8 en ev rec ->Ybq3 en ev rec ->evaluate(Ya1,en)=(Some(panSem.Return rv),t) ->YqA t ev rec.
Proof.
intros M Root Gap Cells Reservoir Calls Run.
set(P:=fun s:state 64 F=>root_credit s ev rec YWw).
assert(Plan:Yej Ya1 en P Ya1).
{ refine(YzA Ya1 en P(fun s t Eq=>Yz2 s t ev rec YWw Eq)Y1l YbR7 _ _ Ya1 direct_prepare_plan).
- intros p H;unfold Y1l in H;apply orb_true_iff in H as[Pure|H];[exact(YbQU _ _ _ _ _ _(proj1 M)Pure)|].
apply YbR6 in H;intros s r z At Fund E Flow;apply YbNJ;apply YbNJ in Fund.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct H as[H|[H|H]];subst p;pose proof(YLW _ _ _ _ _ E Flow)as ->.
+exact(YbR9 200 _ s z ev rec Ms Fund Gap Cells ltac:(lia)E).
+exact(YbR9 192 _ s z ev rec Ms Fund Gap Cells ltac:(lia)E).
+exact(YbRA en s z ev rec Ms Fund Cells Reservoir At E).
- intros p f args H Here;apply orb_true_iff in H as[Helper|Reader].
+exact(Calls p f args Helper Here).
+apply bool_decide_spec in Reader;subst f;intros s b ls rt r z At Fund(vs&_&L&_)E Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _ C Fn L)as ->.
set(st:=set_locals ls(dec_clock s))in*.
exact(Yz2 st z ev rec YWw(YdD _(@YhH F) (Yh guestFn_frame_state_gas_used)eq_refl st z r C E) (Yz2 s st ev rec YWw eq_refl Fund)). }
apply YbNJ;exact(Plan en _ t(reached_root _ _) (proj1(YbNJ en ev rec)Root)Run Logic.I).
Qed.
Lemma Ybq5 {F}(u s:state 64 F)ev rec:mapped u ->YqA u ev rec ->w2n rec+104<=w2n ev ->Yd9 ev -> (forall en,reached preparation u Ya1 en ->Yx en=Yx u ->YbR8 en ev rec/\ Ybq3 en ev rec) ->evaluate(preparation,u)=(None,s) ->YqA s ev rec.
Proof.
intros M Root Gap Cells Sites Run;pose proof(proj1 M)as Cu.
destruct(Qaz.YaC YE preparation u)as(j&W).
destruct(YCB u s j Cu Run W)as[(Eq&_)|(en&z&value&i&Ce&Mu&Call&Work&Mt&Cost&_&Edge)].
- exact(YbQD u s ev rec Eq Root).
- destruct(Sites en Edge Mu)as(Reservoir&Calls).
exact(YbQD z s ev rec Mt(Ybq4 en z ev rec value(path_mapped _ _ _ _ M Edge) (YbQD u en ev rec Mu Root)Gap Cells Reservoir Calls Call)).
Qed.
End QaEq.
Module Qp4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN Qax Qc5 Qa1 Qkb ProtectedGlobal QcQ QU Qam QaN QdF QpZ Qak QT Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ybq6 {F}(s:state 64 F):=FLOOKUP(globals s)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "scratch_ptr").
Lemma Ybq7 {F}(s t:state 64 F)rec ret:Ya s(strlit "rec")rec ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord rec) ->evaluate(YaXW,s)=(Some(panSem.Return ret),t) ->Ybq6 t.
Proof.
intros R G E;unfold YaXW,YaMg in E.
unfold Ya in R.
do 4(let u:=fresh "u" in destruct(YcV _ _ _ _ _ _ E)as(u&Store&Tail);destruct(Ybm _ _ _ _ Store)as(L&Gl);rewrite<-L in R;rewrite<-Gl in G;clear E Store L Gl;rename Tail into E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval _ _)as[v|]in E;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[|discriminate].
lazymatch type of E with evaluate(_,?st)=_=>apply(YaXY _ _ _ st _ _ _ R)in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;[|discriminate].
destruct(_<=?_)in E;[|discriminate];injection E as _<-.
unfold Ybq6;cbn[globals empty_locals set_locals set_var set_kvar set_global set_globals];rewrite !FLOOKUP_UPDATE;cbn;congruence.
Qed.
Definition Ybq8(gs:fmap mlstring(panSem.v 64)):=exists rec,FLOOKUP gs(strlit "cur_cont")=Some(ValWord rec) /\Yeq(w2n rec)gs.
Theorem Ybq9 {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Ybq6 t/\ Ybq8(globals t).
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&z&P&B& ->).
destruct(Ybc _ _ _ _ _ _ _ _ B)as(vs&pc&ls&sh&val&u&last&_&_&New&Tail& ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C).
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(args&b&loc&shape&rv&a&final&Args&L&Alloc&Body& ->).
injection Args as<-;unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite Cu,Yz4 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(alloc_entry:=st)in Alloc end.
destruct(Yzk(n2w 104)alloc_entry _ _ Cu eq_refl Alloc)as(old&fp&_&Fp&Below&_& -> &_&Gl).
set(rec:=YqL(n2w 104)old)in*.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(R:Ya entry(strlit "rec")rec)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yrk _ _ _ entry final _ Body)as(vv&pp&ll&ss&value&cleared&_&Lookup&Zero&Finish).
pose proof(Yak _ _ _ _ _ _ _ _ _(Ca:code entry=Yi)YYE Lookup)as ->.
pose proof(YbSW(set_locals ll(dec_clock entry))cleared _ Ca Zero)as G.
set(mid:=set_locals(locals entry)cleared)in Finish.
assert(Ps:FLOOKUP(globals mid)(strlit "scratch_ptr")=Some(ValWord rec)).
{ change(FLOOKUP(globals cleared)(strlit "scratch_ptr")=Some(ValWord rec));rewrite G;change(FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord rec));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Cursor:Ybq6 final)by exact(Ybq7 mid final rec ret R Ps Finish).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)Ca).
assert(Kept:forall k,k=strlit "scratch_ptr" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals final)k=FLOOKUP(globals mid)k).
{ intros k[->| ->];refine(globals_check_sound _ _(YuO _ 0)YaXW _ mid final _ Cm Finish);vm_compute;reflexivity. }
split;[exact Cursor|];exists rec;split;[rewrite Cursor,(Kept _(or_introl eq_refl));exact Ps|].
change(Yeq(w2n rec)(globals final));exists fp,rec;rewrite(Kept _(or_intror eq_refl)),(Kept _(or_introl eq_refl));split.
- change(FLOOKUP(globals cleared)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite G;change(FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gl,FLOOKUP_UPDATE;exact Fp.
- split;[exact Ps|lia].
Qed.
End Qp4.
Module QaEr.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QJ QbP Qdg QaH Qoz QcC.
Definition YbqA p:=match Yb5x p with Some child_pair=>true|_=>false end.
Definition YbqB:=match YkP with|Seq(If _ yes _)_=>yes|_=>Skip end.
Definition YbqC:=match YkP with Seq test _=>test|_=>Skip end.
Definition YbqD:=Yjw YbqA.
Definition YbqE:=Yjw YbqD.
Definition YbqF:=Yjw YbqE.
Definition YbqG:=Yjw YbqF.
Definition YbqH:=Yjw YbqG.
Definition YbqI:=Yjw YbqH.
Definition YbqJ:=Yjw YbqI.
Definition YbqK:=Yjw YbqJ.
Example checked_child_restore_parents:YqB YbqA YbqB/\ YqB YbqD YbqC/\ YqB YbqE YkP/\ YqB YbqF YKI/\ YqB YbqG YbAW/\ YqB YbqH YbAX/\ YqB YbqI Y84/\ YqB YbqJ preparation/\ YqB YbqK after_open_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaEr.
Module QRE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaB QfR Qgn Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnS Qak Qbv QaM QaH QJ Qgb.
Local Opaque Ybe YdR Yk0 evaluate Yi guestAst.
Import QCk QGe QaZ QrZ.
Local Opaque create_branch YCT Ytv evaluate Yi.
Lemma YA6 {F} key f args(s t:state 64 F):evaluate(Call(Some(Some(Local,key),None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[p[ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem YbqL {F} (s t:state 64 F)out frame:code s=Yi ->Ya s(strlit "out")out ->evaluate(create_branch,s)=(None,t) ->Ya t(strlit "frame")frame ->exists entry mid,reached create_branch s(Yh guestFn_process_create_message)entry/\ evaluate(Yh guestFn_process_create_message,entry)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya t(strlit "out")out/\memory t=memory mid.
Proof.
intros C O E Fm;rewrite creation_shape in E;pose proof E as Orig.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&b&ls&rt&v&z&u&Args&Look&Body&Tail& ->).
set(after:=set_var(strlit "dep")v(set_locals(locals s)z))in*.
assert(Entry:QJ.entry_call s(strlit "account_deployable")YEs b ls rt).
{ exists vs;split;[exact Args|split;[exact Look|intro Z;rewrite evaluate_eqn in Orig;cbn[evaluate_body]in Orig;rewrite Args,Look,Z in Orig;discriminate]]. }
assert(Shapes:shape_of v=One/\shape_of v=rt).
{ rewrite evaluate_eqn in Orig;cbn[evaluate_body]in Orig;rewrite Args,Look in Orig;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,Body in Orig;destruct(_&&_)%bool eqn:V;[|discriminate];apply Bool.andb_true_iff in V as(A&B);apply bool_decide_spec in A,B;auto. }
destruct(Ya2 _ _ _ _ Tail)as(a&Cond&Call).
assert(Eq:a=after).
{ rewrite evaluate_eqn in Cond;cbn[evaluate_body]in Cond;destruct(eval after YCT)as[[[w]| |]|];try discriminate Cond.
destruct(negb(bool_decide(w=n2w 0)));[exfalso;exact(Y5w Ytv eq_refl _ _ Cond)|].
rewrite evaluate_eqn in Cond;injection Cond;auto. }
subst a;destruct(Yql _ _ _ _ _ Call)as(vals&p&binds&sh&ret&m&A&L&Run& ->).
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(D:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(Yh guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Ca D L)as ->.
unfold Ya,YcU in Fm;cbn[set_locals locals]in Fm;rewrite FLOOKUP_pan_res_var_thm in Fm;cbn[set_var set_locals locals]in Fm;rewrite FLOOKUP_UPDATE in Fm;injection Fm as ->.
exists(set_locals binds(dec_clock after)),m;split.
- rewrite creation_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Body|exact(proj1 Shapes)|exact(proj2 Shapes)]]|apply seq_right_run;exact Cond]|].
unfold creation_call;eapply(called_run _ _ _ _ _ binds sh);exists vals;split;[exact A|split;[exact L|]].
exact(YA6 _ _ _ _ _ Call).
- split;[exact Run|split;[|reflexivity]]. apply Ycy;[discriminate|].
unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
Qed.
End QRE.
Module QaEs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfR Qgn Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnS QkU Qak Qbv QzN QaM QaH QJ Qgb.
Local Opaque Ybe YdR Yk0 evaluate Yi guestAst.
Theorem YbqM {F} (s t:state 64 F)rv:code s=Yi ->eval s YM3=Some(ValWord(n2w 0)) ->evaluate(YdR,s)=(Some(panSem.Return rv),t) ->exists entry mid out frame,Ya s(strlit "out")out/\reached YdR s Yco entry/\ evaluate(Yco,entry)=(Some(panSem.Return(ValWord frame)),mid) /\ forall scratch saved,Yl mid frame 208=panSem.Word scratch ->Yl mid frame 224=panSem.Word saved -> (forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->alignment.aligned 3 scratch ->YYZ scratch saved ->YbS8 t out scratch rv.
Proof.
intros C Guard E;rewrite(proj2 YrY)in E.
set(sel:=If YM3 create_branch YLb).
assert(Route:evaluate(sel,s)=evaluate(YLb,s))by(unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(YLb,s))as[[r|]u]eqn:Call.
{ injection E as -> ->;exfalso;exact(QcG.YiD YLb eq_refl _ _ _ Call). }
destruct(Yql _ _ _ _ _ Call)as(vs&p&ls&rt&ret&mid&Args&Look&Exec& ->).
assert(D:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yco,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(Clock:clock s<>0)by(intro Z;unfold YLb in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s))in*;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid))in*.
destruct(YbDN post t rv E)as(out&frame&Out&Frame).
assert(Ret:ret=ValWord frame)by(unfold post,Ya in Frame;cbn[set_var set_locals locals]in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached YdR s Yco entry).
{ rewrite(proj2 YrY);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ Yco ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
intros scratch saved S A Sep Align Safe.
exact(YbSB post t out frame scratch saved rv(eq_trans(evaluate_code_invariant _ _ _ _ Exec)C)Out Frame S A Sep Align Safe E).
Qed.
End QaEs.
Module QaEt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QfR Qgn Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnS Qbv QaM QaH QJ Qgb.
Local Opaque Ybe YdR Yk0 evaluate Yi guestAst.
Import Qad Qaa.
Import SourceSemantics.
Import HostMemory.
Lemma YbqN(out frame:word 64) :w2n out+96<=w2n Yy ->w2n Yy<=w2n frame ->w2n frame+280<=dimword 64 ->forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w.
Proof.
intros Out Low End i j I J E;pose proof(w2n_lt Yy);apply(f_equal w2n)in E.
cbn[List.In]in I;rewrite !Yo in E by lia;lia.
Qed.
End QaEt.
Module QaEu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QfR Qgn Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnS QkU Qbv QzN QaM QaH QJ Qgb.
Local Opaque Ybe YdR Yk0 evaluate Yi guestAst.
Import QCk QGe.
Local Opaque create_branch YCT Ytv evaluate Yi.
Import Qad.
Definition YbqO {F} (s t:state 64 F)out ret body:=exists entry mid frame,reached YdR s body entry/\evaluate(body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\ forall scratch saved,w2n Yy<=w2n frame ->w2n frame+280<=dimword 64 ->Yl mid frame 208=panSem.Word scratch ->Yl mid frame 224=panSem.Word saved ->alignment.aligned 3 scratch ->YYZ scratch saved ->YbS8 t out scratch ret.
End QaEu.
Module QCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QfR Qgn Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa5 QnS Qbv QaM QaH QJ Qgb.
Local Opaque Ybe YdR Yk0 evaluate Yi guestAst.
Import Qfv QbL Qao QcU.
Definition YfN:=Yh guestFn_frame_open.
Example process_open_site:prefix_target(YoX(strlit "frame_open"))[]Yco=Some(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YaA).
Proof. reflexivity. Qed.
Example YbqP:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(YfN,One)).
Proof. vm_compute;reflexivity. Qed.
Example process_decl:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yco,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YbqQ {F} root(start s t:state 64 F)tail ret:=exists body_start last,reached root start tail body_start/\memory body_start=memory s/\ evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Definition YbqR {F} root(start mid:state 64 F)frame:=exists entry opened,reached root start YfN entry/\ evaluate(YfN,entry)=(Some(panSem.Return(ValWord frame)),opened) /\ YbqQ root start opened mid YaA(ValWord frame).
Lemma YbqS {F} root(start s t:state 64 F)frame:code start=Yi ->reached root start Yco s ->evaluate(Yco,s)=(Some(panSem.Return(ValWord frame)),t) ->YbqR root start t frame.
Proof.
intros C Site Run;destruct(YbSG root start s t _ _ _ _ _ _ _(eq_trans(YlT _ _ _ _ Site)C)Site process_open_site YbqP(proj2 child_return_checks)Run)as(child&entry&mid&b&z&Ret&Visit&Body&At&M&Q&T);injection Ret as<-.
exists entry,mid;split;[exact Visit|split;[exact Body|exists b,z;auto]].
Qed.
Theorem YbqT {F} root(start s t:state 64 F)frame:code start=Yi ->reached root start creation_body s ->evaluate(creation_body,s)=(Some(panSem.Return(ValWord frame)),t) ->exists mid,YbqR root start mid frame/\YbqQ root start mid t Yjc(ValWord frame).
Proof.
intros C Site Run;destruct(YbSG root start s t _ _ _ _ _ _ _(eq_trans(YlT _ _ _ _ Site)C)Site creation_child_site process_decl creation_returns_child Run)as(child&entry&mid&b&z&Ret&Visit&Body&At&M&Q&T);injection Ret as<-.
exists mid;split;[exact(YbqS root start entry mid frame C Visit Body)|exists b,z;auto].
Qed.
End QCQ.
Module QaEv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdg Qp4 Qc9 QbP QcC QaEr Qaf Qaq QaW Qf0 QaH Qak QCQ.
Definition YbqU(p:prog 64):=match p with|Seq Skip(Dec k One _(Dec l One _ _))=>bool_decide(k=strlit "msg") &&bool_decide(l=strlit "te") |_=>false end.
Definition YbqV(f:funname):=bool_decide(f=strlit "depth0_prepare").
Definition YbqW(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>YbqV f|_=>false end.
Example depth_origins:YAU YbqU Ymt YbqV/\ YeM YbqW QG.entry_call=[YKI].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Lemma YbqX {F}(s t:state 64 F)v:evaluate(YbAR,s)=(Some(panSem.Return v),t) ->globals t=globals s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem YGi {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Ya1 en ->Ybq6 en/\ Ybq8(globals en).
Proof.
intros C Site;destruct depth_origins as((D&P) &Only).
destruct(Ygi _ _ _ D P QG.entry_call start en Ya1 C eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:YbqW p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc3 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(YkS _ _ _ _ _ A C Seen eq_refl)as(u5&P5&X5).
destruct(YkS _ _ _ _ _ B C P5 eq_refl)as(u6&P6&X6).
destruct(YkS _ _ _ _ _ D1 C P6 eq_refl)as(u7&P7&X7).
destruct(YkS _ _ _ _ _ E C P7 eq_refl)as(u8&P8&X8).
destruct(YkS _ _ _ _ _ G C P8 eq_refl)as(u9&P9&X9).
destruct preparation_origins as(_&Prep&Cont).
destruct(YkS _ _ _ _ _ Prep C P9 eq_refl)as(u10&P10&X10).
destruct(YkS _ _ _ _ _ Cont C P10 eq_refl)as(u11&P11&X11).
assert(G5:globals s=globals u5)by(unfold YbAW in X5;inversion X5;subst;reflexivity).
assert(G6:globals u5=globals u6)by(unfold YbAX in X6;inversion X6;subst;reflexivity).
assert(G7:globals u6=globals u7).
{ pose proof(YJ _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAR,One)))by(vm_compute;reflexivity).
unfold Y84 in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(YbqX _ _ _ H)end. }
assert(G8:globals u7=globals u8)by(inversion X8;subst;reflexivity).
assert(G9:globals u8=globals u9)by(inversion X9;subst;reflexivity).
assert(G10:globals u9=globals u10).
{ unfold YP0 in X10;inversion X10;subst;match goal with H:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in H;injection H as<-;reflexivity end. }
change(Ybq6 s/\ Ybq8(globals s));unfold Ybq6;rewrite G5,G6,G7,G8,G9,G10.
pose proof(YJ _ _ C _ _ P11)as Cu.
unfold root_open in X11;inversion X11;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct En as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cu YbqP L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?t)|-_=>exact(Ybq9 st t v Cu H)end.
Qed.
End QaEv.
Module QaEw.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaq Qav Qlo Qdg QmR.
Open Scope N_scope.
Definition YbqY f(args:list(exp 64)):=bool_decide(f=strlit "scratch_release") &&negb(YbM0 args).
Definition YbqZ(p:prog 64):=match p with|Call _ f args|DecCall _ _ f args _=>YbqY f args||bool_decide(f=strlit "frame_mem_release" \/f=strlit "mem_init") |_=>false end.
Example depth_release_check:forallb(YaF YbqZ YbRG)(functions guestAst)=true/\ excludes_site YbqZ YbRG Ya1=true/\check_live false Ya1=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybqa {F}(en s:state 64 F)p args:code en=Yi ->reached Ya1 en p s ->YN p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros C At Here;destruct depth_release_check as(Table&Body&_).
pose proof(YaU _ _ Table _ en _ _ C Body At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change((true&&negb(YbM0 args)) ||false=false)in Good;destruct args as[|x[|y tail]];try discriminate Good;destruct x;try discriminate Good;match goal with k:varkind|-_=>destruct k end;try discriminate Good;unfold YbM0 in Good;destruct(bool_decide _)eqn:Eq in Good;try discriminate Good;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
End QaEw.
Module QYC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaq Qaf Ql7 Qvw QaEw Qlo Qdg Qv2 ProtectedGlobal Qq4 QcQ Qkb QaA Qbw QmR QA2 QkZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ybqb(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init" \/f=strlit "frame_mem_alloc" \/f=strlit "frame_mem_release")|_=>false end.
Example no_frame_reset:forallb(YaF Ybqb YbRG)(functions guestAst)=true/\ excludes_site Ybqb YbRG Ya1=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition cursor_keys:=map strlit["frame_mem_ptr";"scratch_ptr"].
Lemma Ybqc cap g h:(forall k,List.In k cursor_keys ->FLOOKUP h k=FLOOKUP g k) ->Yeq cap g ->Yeq cap h.
Proof. intros Eq(fp&sp&Fp&Sp&O);exists fp,sp;rewrite !Eq by(cbn[cursor_keys List.map List.In];auto);auto. Qed.
Definition Ybqd {F}(en:state 64 F)cap lower:=forall st shape tail,reached Ya1 en(DecCall mark_key shape(strlit "scratch_mark")[]tail)st ->lower<clock st ->Yeq cap(globals st).
Lemma Ybqe {F}(en:state 64 F)cap lower p s q u:code en=Yi ->Ybqd en cap lower ->reached Ya1 en p s ->YbLq p s q u ->YZO(Yeq cap)lower q u.
Proof.
intros C Prior Site(f&args&ls&sh&In&Here&Enter& ->)r t Run Ok Low Ord.
pose proof(YJ _ _ C _ _ Site)as Cs;pose proof Enter as(vs&Args&Look&Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold YbLr in Ex;rewrite D in Ex;pose proof(Yb2p _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(Ybqc cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold Yaze in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k YJJ)by(right;exact K).
exact(Yazc 8 k _(All k A) (set_locals ls(dec_clock s))t tag x Cs Run). }
assert(No:f<>strlit "mem_init" /\ f<>strlit "frame_mem_alloc" /\ f<>strlit "frame_mem_release").
{ destruct no_frame_reset as(Table&Root);pose proof(YaU _ _ Table _ en _ _ C Root Site)as Clean.
clear - Here Clean. destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Ybqb]in Clean;assert(Bad:~(f=strlit "mem_init" \/f=strlit "frame_mem_alloc" \/f=strlit "frame_mem_release"))by(intro Yes;apply(proj2(bool_decide_spec _))in Yes;congruence);tauto. }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try solve[exfalso;destruct No as(A&B&D0);first[exact(A eq_refl)|exact(B eq_refl)|exact(D0 eq_refl)]].
1,2:apply(Ybqc cap(globals s));try exact Ord;intros k[<-|[<-|[]]];refine(YuO _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(Yeb _ _ _ _ _ _ _ _ Yz4 Look)as(n&_&N& ->).
destruct(Yzk n(set_locals ls(dec_clock s))t v Cs N Run)as(old&low&S&Fp&Above&Room&_&_&G).
destruct Ord as(fp&sp&Fg&Sg&O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as<-;rewrite Fg in Fp;injection Fp as<-;specialize(Room(proj1 O)).
exists fp,(YqL n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(Yeb _ _ _ _ _ _ _ _ QaA.release_lookup Look)as(w& -> &W& ->).
pose proof(Ybqa en s p args C Site Here)as ->.
destruct(YbMH Ya1 en s p _ ls sh w C(proj2(proj2 depth_release_check))Site Here Enter W)as(st&shape&tail&Mark&Earlier&Frame&Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp&sp&Fg&Sg&O);rewrite Sg in Saved;injection Saved as<-.
destruct(YaCt _ _ _ s t sp v Look Run)as(G&_).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)YZK=Some(ValWord fp));rewrite Frame;exact Fg|auto].
Qed.
End QYC.
