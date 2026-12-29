From Candidate Require Import ProofBatch0064 ProofBatch0011 ProofBatch0044 ProofBatch0039 ProofBatch0007 ProofBatch0012 ProofBatch0059 ProofBatch0000 ProofBatch0013 ProofBatch0025 ProofBatch0045 ProofBatch0003 ProofBatch0058 ProofBatch0029 ProofBatch0006 ProofBatch0040 ProofBatch0051 ProofBatch0002 ProofBatch0010 ProofBatch0063 ProofBatch0021 ProofBatch0054 ProofBatch0047 ProofBatch0024 ProofBatch0028 ProofBatch0032 ProofBatch0018 ProofBatch0023 ProofBatch0038 ProofBatch0034 ProofBatch0004 ProofBatch0035 ProofBatch0014 ProofBatch0041 ProofBatch0036 ProofBatch0046 ProofBatch0005 ProofBatch0037 ProofBatch0001 ProofBatch0042 ProofBatch0053 ProofBatch0056 ProofBatch0055 ProofBatch0009 ProofBatch0060 ProofBatch0061 ProofBatch0052 ProofBatch0062 ProofBatch0022 ProofBatch0017 ProofBatch0049 ProofBatch0050 ProofBatch0043 ProofBatch0026 ProofBatch0020 ProofBatch0057 ProofBatch0031 ProofBatch0008 ProofBatch0030 ProofBatch0027 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qamt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamY QamC QamB QamA Qald Qalb Qamm Qad QamN QamL QamK QamZ QamH QamM Q4L Qamg Qamf Qamd QYa QMn Qal5 Qal4 Qaml QalX QBC Qal7 Qal9 QbH Qai QJ Qaf Qa2 QQ QG Qaa Qao QN QT QdZ QcH QU Qci Qae Qamq Qcn Qhw QsP Qamr Qams Qfu QPA Qam QaVG Qac.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition YWT:=Call(Some(None,None))(strlit "htab_set")[loc "cache";RField 1(loc "s2");Const(n2w 1)].
Definition Yds0:=Call(Some(Some(Local,strlit "sr2"),None))(strlit "cache_get_root")[loc "cache";loc "addr3"].
Local Example cached_root_decl:FLOOKUP Yi(strlit "cache_get_root")=
Some([(strlit "cache",One);(strlit "addr",One)],(Yh guestFn_cache_get_root,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example writers:List.filter ProofBatch0064.QamB.Ydop(subs account_tail)=[YWT;Ydon;Yds0].
Proof. vm_compute;reflexivity. Qed.

Theorem Yds1 {F}(start en s:state 64 F)h out sec:
mapped start ->base_addr start=n2w sourceBase ->YgD start ->
reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->
YQH account_tail s(fun st=>YN1 st h out sec)YWT ->
Qams.optional_account_frame account_tail s(fun st=>YN1 st h out sec) ->
Ydoq s h out sec/\Ydor s h out sec.
Proof.
intros M B Sites Outer Visit H Table Optional.
assert(Code:code s=Yi)by exact(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ Outer)Visit).
split.
- intros p Mark caller t At Own Run.
assert(In:List.In p(List.filter ProofBatch0064.QamB.Ydop(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite writers in In;destruct In as[<-|[<-|[<-|[]]]].
+exact(Table caller t At Own Run).
+exact(Ydrv start en s h out sec M B Sites Outer Visit H caller t At Own Run).
+destruct(Yq6 _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&Args&Lookup&Body& ->).
pose proof(Yc2 _ _ _ _ Code At)as C.
pose proof(Yai _ _ _ _ _ _ _ _ _ C cached_root_decl Lookup)as ->.
assert(R:reached account_tail s(Yh guestFn_cache_get_root)(set_locals ls(dec_clock caller))).
{ eapply reached_child;[exact(Yac _ _ _ _ At)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Lookup|eapply YEB;exact Run]]]. }
apply(Ydrz(set_locals ls(dec_clock caller))z val(fun st=>YN1 st h out sec)C).
*intros a b Eq;exact(ProofBatch0064.QamB.account_frame a b h out sec Eq).
*intros a b v Reach;exact(Optional a b v(Yn _ _ _ _ _ _ R Reach)).
*exact Own.
*exact Body.
- intros key sh args tail caller u At Edge Own.
pose proof(Yc2 _ _ _ _ Code At)as C.
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>pose proof Enter as(vs&_&Lookup&_)end.
pose proof(Yai _ _ _ _ _ _ _ _ _ C(proj1 ProofBatch0064.Qams.storage_frame_decls)Lookup)as Eq;subst.
match goal with Enter:QJ.entry_call caller _ _ _ _ ?rt|- _=>
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ At)
(bound_run key(shape_of val)_ args tail caller _ ls rt Enter))as Inner end.
exact(Optional _ u0 val Inner H9 Own).
Qed.
End Qamt.

Module Qamu.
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
Import QU QN QT QZ Qac Qaw Qec QaH Qbf Qn8 QaZ QgM.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Import QaE4.
Lemma Yds2 {F}(s t:state 64 F)ret:
evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);key;value].
Proof.
change(evaluate(Seq(If Ybkf Ybkg Skip)Ybkb,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);key;value]).
intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body]in Run;destruct(eval s Ybkf)as[[[test]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body Ybkg eval extra.OPT_MMAP]in Run;injection Run as<- _;now left.
- rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
do 4(let v:=fresh "v" in let u:=fresh "u" in let R:=fresh "R" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&_&R& ->);clear Run;rename R into Run).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in Run;rewrite !FLOOKUP_UPDATE in Run;cbn in Run.
destruct(_<=?_)in Run;[injection Run as<- _;right;do 2 eexists;reflexivity|discriminate Run].
Qed.
End Qamu.

Module Qamv.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qoo Qal1 Qamt QamB Qalc Qci QcH Qel Qa2 QdZ Qm6 QJ QaE4 Qamu QaI Qas Qako Qakl Qaks.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation args:=([Var Local(strlit "sw");Var Local(strlit "i")]:list(exp 64)).
Definition Yds3:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "cache");Var Local(strlit "addr");Const(n2w 1)].
Local Definition Yds4(p:prog 64):=match p with Call _ f[_;Var Local k;_]=>bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "addr")|_=>false end.
Local Definition Yds5(p:prog 64):=match p with Dec k _(RField 1(Var Local x))_=>bool_decide(k=strlit "addr") &&bool_decide(x=strlit "s")|_=>false end.
Local Definition Yds6(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "s") &&bool_decide(f=strlit "htab_item")|_=>false end.
Definition Yds7:=Eval vm_compute in List.hd Skip(List.filter Yds6(subs replay)).
Definition Yds8:=Eval vm_compute in List.hd Skip(List.filter Yds5(subs replay)).
Definition Yds9:=match Yds7 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YdsA:=match Yds8 with Dec _ _ _ q=>q|_=>Skip end.
Local Example key_origin_checks:
inside_mark Yds5 Yds4 replay=true/\List.filter Yds5(subs replay)=[Yds8] /\
inside_mark Yds6 Yds5 replay=true/\List.filter Yds6(subs replay)=[Yds7] /\
keeps_local(strlit "s")Yds9&&nobind(strlit "s")Yds9=true/\
keeps_local(strlit "addr")YdsA&&nobind(strlit "addr")YdsA=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example item_proto:FLOOKUP Yi(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(Yh guestFn_htab_item,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YdsB:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "new_roots");Var Local(strlit "addr");Var Local(strlit "root")].
Import QaM.
Theorem YdsC(roots:bool){F}(en caller:state 64 F)fence key:
mapped en ->lreach replay en(if roots then YdsB else Yds3)caller ->Ya caller(strlit "addr")key ->
(forall s,lreach replay en Yds7 s ->clock caller<=clock s ->exists row,Ya s(strlit "sw")(Yx row) /\Ybe s fence row/\Yau row=20) ->
w2n key+20+7<=w2n fence.
Proof.
intros M Site Key Source;destruct key_origin_checks as(EncA&SitesA&EncI&SitesI&KeepS&KeepA).
destruct(Y1f Yds5 Yds4 replay en caller _ EncA Site ltac:(destruct roots;reflexivity))as(q&a&Mark&A&Path).
assert(In:List.In q(List.filter Yds5(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ A)|exact Mark]).
rewrite SitesA in In;destruct In as[<-|[]].
destruct(lreach_dec(strlit "addr")One(RField 1(Var Local(strlit "s")))YdsA a _ caller Path)
as[(Bad&_)|(v&Read&Rest)];[destruct roots;discriminate Bad|].
unfold Ya in Key;rewrite(YiH _ _ _ _ _ KeepA Rest)in Key;cbn[set_var set_locals locals]in Key;rewrite FLOOKUP_UPDATE in Key;injection Key as ->.
destruct(Y1f Yds6 Yds5 replay en a Yds8 EncI A eq_refl)as(q&s&MarkI&At&PathI).
assert(In:List.In q(List.filter Yds6(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact MarkI]).
rewrite SitesI in In;destruct In as[<-|[]].
destruct(Source s At ltac:(pose proof(YaE _ _ _ _(Yac _ _ _ _ PathI))as Earlier;pose proof(YaE _ _ _ _(Yac _ _ _ _ Path))as Later;lia))as(row&R&Ready&Size);pose proof(Yc2 _ _ _ _(proj1 M)At)as Code.
destruct(YmY(strlit "s")(Comb[One;One;One])(strlit "htab_item")args Yds9 s _ a PathI)
as[(Bad&_)|(body&ls&rt&val&z&Enter&Body&_&Tail)];[discriminate Bad|].
destruct(Ydh s _ args body ls rt _ _ _ 0%nat _ _ Code Enter item_proto eq_refl eq_refl)
as(tab& -> &Addr&T);change(Ya s(strlit "sw")tab)in Addr;unfold Ya in Addr,R;rewrite R in Addr;injection Addr as<-.
destruct(Ydh s _ args _ ls rt _ _ _ 1%nat _ _ Code Enter item_proto eq_refl eq_refl)as(idx&_&_&I).
pose proof(YiH _ _ _ _ _ KeepS Tail)as Same.
cbn[eval]in Read;rewrite Same in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(Yds2 _ _ _ Body)as[->|(k&v&Eq)];subst.
- cbn[empty_item]in Read;injection Read as<-;destruct Ready as(Base&_&_&_&_&_&_&End&pos&nx&live&slots& ((Tn&No&Eo) &_) &_).
change sourceBase with 2701131776 in Base;change(w2n(n2w 0:word 64))with 0;lia.
- change(Some k=Some(ValWord key))in Read;injection Read as ->.
set(entry:=set_locals ls(dec_clock s));assert(Re:Ybe entry fence row)by exact(Ydi2 s entry fence row Ready eq_refl eq_refl eq_refl).
pose proof(Ydih entry z fence row idx key v Re T I Body)as Bound;now rewrite Size in Bound.
Qed.
Theorem YdsD(roots:bool){F}(en caller:state 64 F)fence key:
mapped en ->lreach replay en(if roots then YdsB else Yds3)caller ->Ya caller(strlit "addr")key ->
(forall s,lreach replay en Yds7 s ->exists row,Ya s(strlit "sw")(Yx row) /\Ybe s fence row/\Yau row=20) ->
w2n key+20+7<=w2n fence.
Proof. intros M At K Source;exact(YdsC roots en caller fence key M At K(fun s Reach _=>Source s Reach)). Qed.
End Qamv.

Module Qamw.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal1 Qamt QamB Qalc Qci QcH Qel Qa2 QdZ Qm6 QJ QaE4 Qamu QaI Qas Qako Qakl Qaks.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation args:=([Var Local(strlit "sw");Var Local(strlit "i")]:list(exp 64)).
Local Definition YdsE(p:prog 64):bool:=match p with DecCall key _ f _ _=>
bool_decide(key=strlit "s2") &&bool_decide(f=strlit "htab_item")|_=>false end.
Local Definition cache_site(p:prog 64):bool:=match p with Call _ f[_;RField 1(Var Local k);_] =>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "s2")|_=>false end.
Definition YdsF:=Eval vm_compute in List.hd Skip(List.filter YdsE(subs replay)).
Definition YdsG:=match YdsF with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example item_encloses:inside_mark YdsE cache_site replay=true/\List.filter YdsE(subs replay)=[YdsF] /\
keeps_local(strlit "s2")YdsG&&nobind(strlit "s2")YdsG=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example item_proto:FLOOKUP Yi(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(Yh guestFn_htab_item,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QaM.
Theorem YdsH {F}(en caller:state 64 F)fence key:
mapped en ->lreach replay en YWT caller ->eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord key) ->
(forall s,lreach replay en YdsF s ->clock caller<=clock s ->exists row,Ya s(strlit "sw")(Yx row) /\Ybe s fence row/\Yau row=20) ->
w2n key+20+7<=w2n fence.
Proof.
intros M Site Key Source.
destruct(Y1f YdsE cache_site replay en caller YWT(proj1 item_encloses)Site eq_refl)as(q&s&Mark&At&Path).
assert(In:List.In q(List.filter YdsE(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 item_encloses))in In;destruct In as[<-|[]].
destruct(Source s At ltac:(exact(YaE _ _ _ _(Yac _ _ _ _ Path))))as(row&R&Ready&Size);pose proof(Yc2 _ _ _ _(proj1 M)At)as Code.
destruct(YmY(strlit "s2")(Comb[One;One;One])(strlit "htab_item")args YdsG s _ caller Path)
as[(Bad&_)|(body&ls&rt&val&z&Enter&Body&_&Tail)];[discriminate Bad|].
destruct(Ydh s _ args body ls rt _ _ _ 0%nat _ _ Code Enter item_proto eq_refl eq_refl)
as(tab& -> &Addr&T);change(Ya s(strlit "sw")tab)in Addr;unfold Ya in Addr,R;rewrite R in Addr;injection Addr as<-.
destruct(Ydh s _ args _ ls rt _ _ _ 1%nat _ _ Code Enter item_proto eq_refl eq_refl)as(idx&_&_&I).
pose proof(YiH _ _ _ _ _(proj2(proj2 item_encloses))Tail)as Same.
cbn[eval]in Key;rewrite Same in Key;cbn[set_var set_locals locals]in Key;rewrite FLOOKUP_UPDATE in Key.
destruct(Yds2 _ _ _ Body)as[->|(k&v&Eq)];subst.
- cbn[empty_item]in Key;injection Key as<-;destruct Ready as(Base&_&_&_&_&_&_&End&pos&nx&live&slots& ((Tn&No&Eo) &_) &_).
change sourceBase with 2701131776 in Base;change(w2n(n2w 0:word 64))with 0;lia.
- change(Some k=Some(ValWord key))in Key;injection Key as ->.
set(entry:=set_locals ls(dec_clock s));assert(Re:Ybe entry fence row)by exact(Ydi2 s entry fence row Ready eq_refl eq_refl eq_refl).
pose proof(Ydih entry z fence row idx key v Re T I Body)as Bound;now rewrite Size in Bound.
Qed.

Theorem YdsI {F}(en caller:state 64 F)fence key:
mapped en ->lreach replay en YWT caller ->eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord key) ->
(forall s,lreach replay en YdsF s ->exists row,Ya s(strlit "sw")(Yx row) /\Ybe s fence row/\Yau row=20) ->
w2n key+20+7<=w2n fence.
Proof. intros M At K Source;exact(YdsH en caller fence key M At K(fun s Reach _=>Source s Reach)). Qed.
End Qamw.

Module Qamx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamY QamC QamB QamA Qald Qalb Qamm Qad QamN QamL QamK QamZ QamH QamM Q4L Qamg Qamf Qamd QYa QMn Qal5 Qal4 Qaml QalX QBC Qal7 Qal9 QbH Qai QJ Qaf Qa2 QQ QG Qaa Qao QN QT QdZ QcH QU Qci Qae.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YdsJ {F}(start:state 64 F):Prop:=forall en s h out,
reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->
Ydoq s h out(n2w 1) /\ Ydor s h out(n2w 1).

Lemma YdsK {F}(start en caller:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->Ydq7 start ->YdsJ start ->
reached QG.entry_call start replay en ->lreach replay en p caller ->Ydot p=true ->
exists h out,Ya caller(strlit "state_mpt")h/\YN1 caller h out(n2w 1).
Proof.
intros M B P S Registry Frames Outer At Target.
destruct(Registry en Outer)as(ws&hp&lo&hi&Floor&Space&Heap&Lim&Fit&Hi&Ws&Layout&Calls).
destruct(Ydpq start en caller ws hp lo hi p M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Calls At Target)
as(s&h&out&Visit&Tail&H&Init).
destruct(Frames en s h out Outer Visit H)as(Plain&Optional).
exists h,out;split.
- unfold Ya;assert(K:keeps_local(strlit "state_mpt")account_tail&&nobind(strlit "state_mpt")account_tail=true)by(vm_compute;reflexivity);rewrite(YiH _ _ _ _ _ K Tail);exact H.
- exact(Ydov start en s caller h out(n2w 1)p M B Outer Visit H Plain Optional Init Tail Target).
Qed.

Local Definition YdsL(p:prog 64):=match p with
|Call _ f(Var Local m::_)=>bool_decide(f=strlit "mpt_set") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Example actual_accounts:List.filter YdsL(subs replay)=
[account_insert_site(RField 1(loc "s2"))(strlit "enc")(strlit "n");Ydon;account_insert_site(loc "addr3")(strlit "enc2")(strlit "n2")].
Proof. vm_compute;reflexivity. Qed.

Theorem YdsM {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->Ydq7 start ->YdsJ start ->
Ydrj start.
Proof.
intros M B P S Registry Frames en caller kind a b c d Outer At.
pose proof(lreach_sub _ _ _ _ At)as In.
match type of In with List.In ?p _=>assert(Seen:List.In p(List.filter YdsL(subs replay)))by(apply filter_In;split;[exact In|reflexivity])end.
rewrite actual_accounts in Seen;destruct Seen as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <- <- <- <-.
2:{ destruct(YdsK start en caller _ M B P S Registry Frames Outer At eq_refl)as(h&out&H&hp&root&live&kinds&G&_).
exists h;split;[exact H|apply Ydq6;do 6 eexists;exact G]. }
all:destruct(YdmW start en caller _ _ _ M B Outer At)as(st&site&hp&Parent&Heap&Value);
destruct(YdsK start en st _ M B P S Registry Frames Outer Parent eq_refl)as(h&out&H&ptr&root&live&kinds&G&_);
pose proof(proj1 G)as Hp;unfold Yo in Hp,Heap;rewrite Hp in Heap;injection Heap as<-;
destruct(Value h out root(n2w 1)live kinds H G)as(n&_&_&_&Handle&End&_);
exists h;split;[exact Handle|apply Ydq6;do 6 eexists;exact End].
Qed.
End Qamx.

Module Qamy.
Import Base.
Import words.
Import panSem.
Import Qal6 Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QamA Qalv QalX QN QT Qaf.
Theorem YdsN {F}(s t:state 64 F)h hp out root sec live kinds next p r:
Ymf s h hp out root sec live kinds ->
YgE s(w2n hp)(OutsideInterval(Ygs out)(w2n h)(w2n h+16))live kinds ->
aligned 3 hp ->Yo t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(r,t) ->
(forall a,Ygs out<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YN1 t h out sec.
Proof.
intros Graph Paths Al Next Rise Hash Run Keep.
pose proof Graph as(_&_&Room&Low&Above&_&Blocks&_&_&_&_&Stored&_).
set(writes:=fun a:word 64=>~(Ygs out<=w2n a/\w2n a+8<=w2n hp)).
assert(Nodes:Yij(cells(YMZ h hp kinds live))writes).
{ intros a(n&In&L&R)W;apply W;specialize(Above n In);pose proof(proj1 Blocks n In);lia. }
assert(Head:Yij(cells(Y8z h root sec))writes).
{ intros a[->| ->]W;apply W;[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Slices:Yij(Ydk5 s live kinds)writes).
{ intros a At W;apply W;split;[exact(proj1(YdnG _ _ _ _ _ _ _ _ Paths At))|].
destruct At as(n&key&len&In&K&P&L&Cell).
destruct(Stored n In K)as(k&l&P' &L' &Sl&_).
rewrite P in P';injection P' as<-;rewrite L in L';injection L' as<-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i&Bound&_);change(i<0)in Bound;lia|].
pose proof(YcF0 key len _ a Fit(w2n_lt hp)Cell)as Small.
destruct Cell as(i&_& ->);unfold byte_align in*;rewrite w2n_align in*.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(key+n2w i)%w/8*8+8<=w2n hp);change(w2n(key+n2w i)%w/8*8<w2n hp)in Small;lia. }
assert(Change:YvJ writes(memory s)(memory t)).
{ intros a Off;apply Keep;unfold writes in Off;lia. }
pose proof(Ydk6 s t h hp next out root sec live kinds p r writes Graph Next Rise Hash Run Change Nodes Head Slices)as End.
exists next,root,live,kinds;split;[exact End|split;[destruct End as(_&_&_&_&_&_&_&_&_&_&_&E&_);exact E|]].
intros n In K key len P L a Cell.
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;refine(Nodes(n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;cbn[Ydl]in Fit|-*;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L.
exact(proj2 Paths n In K key len P L a Cell).
Qed.
End Qamy.

Module Qamz.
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
Import QaKS Qjb ProtectedGlobal Qah Qax QcG Ql3 Qeq QaS Qdx QcY.
Import QcB.
Theorem YdsO {F}(s t:state 64 F)hp ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists buf hash,FLOOKUP(globals t)YaH=Some(ValWord buf) /\ FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord hash) /\w2n buf+64<=w2n hash/\YaJ(w2n buf+64)(globals t).
Proof.
intros C H Hi E;change(evaluate(allocation_prefix YcSw(Seq(Ylk YaH 64)YcSx),s)=(Some(panSem.Return ret),t))in E.
pose proof(YcEh YcSw _ s t hp ret eq_refl C H Hi E)as First.
destruct(allocation_result YcSw hp(globals s))as[buf gs].
destruct First as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaD(Ylk YaH 64)YcSx u t ret eq_refl Tail)as(b&Alloc&Rest).
destruct(Ysj u b YaH 64 buf Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(nh:=Yab buf(n2w 64))in*.
assert(Hb:Yo b nh)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaD YcEk _ b t ret eq_refl Rest)as(v&Hash&Next).
destruct(Ysj b v _ 40 nh Cb Hb High eq_refl Hash)as(Rh&Vh&_&Gv).
set(kh:=Yab nh(n2w 40))in*.
assert(Hv:Yo v kh)by(unfold Yo;rewrite Gv,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cb)as Cv.
destruct(YaD YcEl _ v t ret eq_refl Next)as(z&Key&End).
destruct(Ysj v z _ 16 kh Cv Hv Vh eq_refl Key)as(Rk&Zk&_&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cv)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcEj=true ->
FLOOKUP(globals t)k=FLOOKUP(globals z)k)by(intros k Q;exact(YbG k _(Ybx k 6)_ Q z t _ Cz End)).
exists buf,nh;split;[rewrite(G _ eq_refl),Gz,Gv,Gb,!FLOOKUP_UPDATE;reflexivity|].
split;[rewrite(G _ eq_refl),Gz,Gv,!FLOOKUP_UPDATE;reflexivity|split;[exact Room|]].
exists(Yab kh(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qamz.

Module Qan0.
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
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 Qam QdE QcB Qdu Qbv QcU Qdx QcY Qaf Qamz QU.

Import QaVG QuX QiY QfM.
Local Definition leaf_call(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_account_leaf")|_=>false end.
Local Example leaf_heap_checks:forallb(YaG leaf_call writer_family)(functions guestAst)=true/\
forallb(YaG leaf_call Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdsP {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YFr s ->Ygd s.
Proof. intros M B At;destruct leaf_heap_checks as(W&I);exact(YBN leaf_call W I eq_refl eq_refl eq_refl start s YFr M B eq_refl At). Qed.
Lemma YdsQ {F} a b(s u:state 64 F):List.forallb(YaG leaf_call YGt)(functions guestAst)=true ->code s=Yi ->
leaf_call(Seq a b)=false ->excludes_site leaf_call YGt a=true ->
reached(Seq a b)s YFr u ->exists t,evaluate(a,s)=(None,t) /\reached b t YFr u.
Proof.
intros Early C Off Clean Path;assert(Mark:leaf_call YFr=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem YdsR {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YFr u ->
forall out,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) ->
forall nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->w2n nib+64<=w2n out.
Proof.
intros M Base Path.
assert(Early:List.forallb(YaG leaf_call YGt)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YfX(Seq Yml(Seq YmS(Seq mpt_ssz_start(Seq YCF YEz)))))entry YFr u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YdsQ YfX _ entry u Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(YxV entry a M0 Base Mem)as Aa.
destruct(YdsQ Yml _ a u Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YdsQ YmS _ b u Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YdsQ mpt_ssz_start _ c u Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YdsQ YCF _ d u Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy0 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(YvZ _ YIj ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Yml a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmS b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf hash,FLOOKUP(globals e)YaH=Some(ValWord buf) /\FLOOKUP(globals e)(strlit "mpt_hash_scratch")=Some(ValWord hash) /\w2n buf+64<=w2n hash).
{ destruct(YbC _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
destruct(YdsO(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval)as(buf&hash&N&H&Order&_).
exists buf,hash;auto. }
destruct Init as(buf&hash&Nib&Hash&Order).
intros out Out nib N;destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite(proj2(Yak _ _ Closed _ _ _ _ Ce Safe T5)),Hash in Out;injection Out as<-.
unfold YcC in N;cbn[List.fold_left]in N;fold entry in N;rewrite Mem in N;cbn[snd]in N;rewrite Sha in N;cbn[snd]in N;
rewrite Sponge in N;cbn[snd]in N;rewrite SSZ in N;cbn[snd]in N;rewrite Mpt in N;cbn[snd]in N;rewrite Nib in N;injection N as<-;exact Order.
Qed.
End Qan0.

Module QcR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QG QJ Qaf Qaa Qao QaCv QbX Qkn QnV Qd1 QaX Qak.

Open Scope N_scope.

 
Inductive ep_lchild {F}:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
|ep_l_dec x sh e p s val:eval s e=Some val ->sh=shape_of val ->ep_lchild(Dec x sh e p)s p(set_var x val s)
|ep_l_seql p q s:ep_lchild(Seq p q)s p s
|ep_l_seqr p q s u:evaluate(p,s)=(None,u) ->ep_lchild(Seq p q)s q u
|ep_l_branch g p q s w:eval s g=Some(ValWord w) ->ep_lchild(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s
|ep_l_wbody g p s w:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->ep_lchild(While g p)s p(dec_clock s)
|ep_l_wnext g p s w r u:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
ep_lchild(While g p)s(While g p)u
|ep_l_handler dst tag key h f args s body ls rt exn u sh:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->FLOOKUP(eshapes s)tag=Some sh ->shape_of exn=sh ->
is_valid_value s Local key exn=true ->ep_lchild(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s h(set_var key exn(set_locals(locals s)u))
|ep_l_cont key sh f args q s body ls rt val u:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->
ep_lchild(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).


Lemma YdsS {F} p(s:state 64 F)q u:child_run p s q u ->
ep_lchild p s q u \/exists f args ls rt,YN p f args/\entry_call s f args q ls rt/\u=set_locals ls(dec_clock s).
Proof.
destruct 1;try(left;econstructor;eassumption).
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
Qed.
Inductive ep_lreach {F}(root:prog 64)(start:state 64 F):prog 64 ->state 64 F ->Prop:=
|ep_lr0:ep_lreach root start root start
|ep_lrs p s q u:ep_lreach root start p s ->ep_lchild p s q u ->ep_lreach root start q u.


Fixpoint ep_subs(p:prog 64):list(prog 64):=p::match p with
|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>ep_subs b
|Seq a b|If _ a b=>ep_subs a++ep_subs b
|panLang.Call(Some(_,Some(_,(_,h))))_ _=>ep_subs h
|_=>[]end.
Lemma YdsT p:In p(ep_subs p).
Proof. destruct p;left;reflexivity. Qed.
Lemma YdsU:forall p q r,In q(ep_subs p) ->In r(ep_subs q) ->In r(ep_subs p).
Proof.
fix IH 1;intros p q r Iq Ir;destruct p;cbn[ep_subs]in Iq|-*;destruct Iq as[<-|Iq];try exact Ir;right;
try match goal with o:option _|- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-*end;
first[exact(IH _ _ _ Iq Ir)|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ Iq Ir))].
Qed.
Lemma YdsV {F} p(s:state 64 F)q u:ep_lchild p s q u ->In q(ep_subs p).
Proof.
destruct 1;cbn[ep_subs];try(right;apply YdsT);try(right;apply in_app_iff;left;apply YdsT);try(right;apply in_app_iff;right;apply YdsT).
- destruct(negb _);right;apply in_app_iff;[left|right];apply YdsT.
- left;reflexivity.
Qed.


Fixpoint ep_callees(p:prog 64):list funname:=match p with
|Dec _ _ _ b|While _ b=>ep_callees b
|Seq a b|If _ a b=>ep_callees a++ep_callees b
|DecCall _ _ g _ b=>g::ep_callees b
|panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>ep_callees h|_=>[]end
|_=>[]end.
Lemma YdsW:forall p q f args,In q(ep_subs p) ->YN q f args ->In f(ep_callees p).
Proof.
fix IH 1;intros p q f args Iq Here;destruct p;cbn[ep_subs]in Iq;cbn[ep_callees];destruct Iq as[<-|Iq];
try(cbn[YN]in Here;try contradiction;destruct Here as[->_];left;reflexivity);
try match goal with o:option _|- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-*end;
first[exact(IH _ _ _ _ Iq Here)|(right;exact(IH _ _ _ _ Iq Here))|destruct Iq
|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ _ Iq Here))].
Qed.
Definition Ynw(f:funname):prog 64:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Lemma YDz {F}(s:state 64 F)f args b ls rt:code s=Yi ->entry_call s f args b ls rt ->b=Ynw f.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L;unfold Ynw.
destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_&&_)%bool;[injection L as<- _ _;reflexivity|discriminate L].
Qed.



 
Theorem reached_split {F} root(start:state 64 F)q u:reached root start q u ->
ep_lreach root start q u \/exists p x f args body ls rt,ep_lreach root start p x/\YN p f args/\
QJ.entry_call x f args body ls rt/\reached body(set_locals ls(dec_clock x))q u.
Proof.
induction 1 as[|p s q u R IH Step];[left;apply ep_lr0|].
destruct IH as[A|(p0&x&f&args&body&ls&rt&A&Here&En&Rb)].
- destruct(YdsS p s q u Step)as[L|(f&args&ls&rt&Here&En& ->)].
+left;exact(ep_lrs _ _ _ _ _ _ A L).
+right;exists p,s,f,args,q,ls,rt;split;[exact A|split;[exact Here|split;[exact En|apply reached_root]]].
- right;exists p0,x,f,args,body,ls,rt;split;[exact A|split;[exact Here|split;[exact En|exact(reached_child _ _ _ _ _ _ Rb Step)]]].
Qed.

Lemma YbK {F} root(s:state 64 F)p x f args body ls rt:reached root s p x ->YN p f args ->
QJ.entry_call x f args body ls rt ->reached root s body(set_locals ls(dec_clock x)).
Proof.
intros R H E;destruct p;try contradiction H;destruct H as[-> ->];
(eapply reached_child;[exact R|econstructor;exact E]).
Qed.

 










Local Opaque Yi evaluate Ynw.

 






 
End QcR.

Module Qan1.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa2 QcH QY QJ Qaf QN QT QU QaS Qae Qaw Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YdsX span f(args:list(exp 64)):bool:=
bool_decide(f=strlit "alloc") &&
match args with[Const n]=>bool_decide(w2n n=span)|_=>false end.

Fixpoint retains_allocated_buffer(key:varname)span(target:prog 64->bool)live(p:prog 64):bool:=
(negb(target p) ||live) &&
match p with
|Seq a b|If _ a b=>retains_allocated_buffer key span target live a&&retains_allocated_buffer key span target live b
|While _ b=>retains_allocated_buffer key span target live b
|Dec k _ _ b=>negb(bool_decide(k=key)) &&retains_allocated_buffer key span target live b
|DecCall k _ f args b=>
if bool_decide(k=key)then retains_allocated_buffer key span target(YdsX span f args)b
else retains_allocated_buffer key span target live b
|Call(Some(_,Some(_,(k,b))))_ _=>negb(bool_decide(k=key)) &&retains_allocated_buffer key span target live b
|_=>true
end.

Definition YNJ {F}(s:state 64 F)key span floor:Prop:=
exists addr,Ya s key addr/\floor<=w2n addr/\w2n addr+span<=w2n Yz.

Local Lemma YdsY {F}(s t:state 64 F)floor span f args body ls sh ret key:
code s=Yi ->YaJ floor(globals s) ->YdsX span f args=true ->
entry_call s f args body ls sh ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
YNJ(set_var key ret(set_locals(locals s)t))key span floor.
Proof.
intros Code(hp&Heap&Fit&Limit)Check(vs&Args&Lookup&_)Run.
apply andb_true_iff in Check as(Name&Size);apply bool_decide_spec in Name;subst f.
destruct args as[|a rest];[discriminate Size|destruct rest;[|destruct a;discriminate Size]].
destruct a;try discriminate Size;apply bool_decide_spec in Size.
cbn[OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Code,Yew in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct(YdT entry t w ret Code eq_refl Run)as(old&Old&Grow&Max& -> &_&_).
change(Yo s old)in Old;unfold Yo in Old;rewrite Heap in Old;injection Old as<-.
exists hp;split.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact Fit|specialize(Grow Limit);lia].
Qed.

Theorem YdsZ {F}(root:prog 64)(start:state 64 F)
key span floor target p s:
code start=Yi ->keeps_local key root=true ->
retains_allocated_buffer key span target false root=true ->
(forall p' s',lreach root start p' s' ->
match p' with DecCall k _ f args _=>k=key ->YdsX span f args=true ->
YaJ floor(globals s')|_=>True end) ->
lreach root start p s ->target p=true ->
YNJ s key span floor.
Proof.
intros Code Safe Check Heaps At Target.
assert(Track:exists live,retains_allocated_buffer key span target live p=true/\
keeps_local key p=true/\(live=true ->YNJ s key span floor)).
{ clear Target;induction At as[|p0 s0 p1 s1 At(live&Q&Keep&Buffer)Edge].
- exists false;split;[exact Check|split;[exact Safe|discriminate]].
- pose proof(Yc2 root start p0 s0 Code At)as C.
assert(Frame:forall(u:state 64 F),FLOOKUP(locals u)key=FLOOKUP(locals s0)key ->
live=true ->YNJ u key span floor).
{ intros u Eq Live;destruct(Buffer Live)as(addr&Val&Lo&Hi).
exists addr;split;[unfold Ya;rewrite Eq;exact Val|exact(conj Lo Hi)]. }
pose proof(Heaps p0 s0 At)as Bounded.
destruct Edge;cbn[retains_allocated_buffer keeps_local]in Q,Keep;
apply andb_true_iff in Q as[Watch Q];
repeat rewrite andb_true_iff in Q;repeat rewrite andb_true_iff in Keep.
+destruct Q as[Ne Next];exists live;split;[exact Next|split;[exact Keep|]].
apply Frame;apply Ygt;intro Eq;apply(YcLR x key Ne);symmetry;exact Eq.
+exists live;exact(conj(proj1 Q)(conj(proj1 Keep)Buffer)).
+exists live;split;[exact(proj2 Q)|split;[exact(proj2 Keep)|]].
apply Frame;exact(YeG key(p,s) (proj1 Keep)_ _ H(or_introl eq_refl)).
+destruct(negb(bool_decide(w=n2w 0)));exists live;[exact(conj(proj1 Q)(conj(proj1 Keep)Buffer))|
exact(conj(proj2 Q)(conj(proj2 Keep)Buffer))].
+exists live;split;[exact Q|split;[exact Keep|exact(Frame(dec_clock s)eq_refl)]].
+exists live;split.
*cbn[retains_allocated_buffer];apply andb_true_iff;exact(conj Watch Q).
*split;[exact Keep|].
apply Frame;apply(YeG key(p,dec_clock s)Keep _ _ H2).
destruct H3 as[L|R];[now left|right;now right].
+destruct Q as[Ne Next];exists live;split;[exact Next|split;[tauto|]].
apply Frame;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key0=key))as[Eq|Other];[exfalso;apply(YcLR key0 key Ne);symmetry;exact Eq|reflexivity].
+destruct(bool_decide(key0=key))eqn:Is.
*apply bool_decide_spec in Is;subst key0.
destruct(YdsX span f args)eqn:Allocation.
-- exists true;split;[exact Q|split;[exact Keep|intros _]].
exact(YdsY s u floor span f args body ls rt val key C
(Bounded eq_refl eq_refl)Allocation H H0).
-- exists false;split;[exact Q|split;[exact Keep|discriminate]].
*exists live;split;[exact Q|split;[exact Keep|]].
apply Frame;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key0=key))as[Eq|Other];[rewrite(proj2(bool_decide_spec _)Eq)in Is;discriminate Is|reflexivity]. }
destruct Track as(live&Q&_&Owned).
destruct p;cbn[retains_allocated_buffer]in Q;apply andb_true_iff in Q as[Needed _];
rewrite Target in Needed;exact(Owned Needed).
Qed.
End Qan1.

Module Qan2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QcG Qcs Ql3 QbN Qft QfO Qao QaS QJ Qaf QN QT Qdn.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Definition Ydsa(p:prog 64):=
List.existsb(fun f=>invokes_name(strlit f)p)
["alloc";"htab_new";"htab_copy";"mpt_from_witness";"htab_set";"ws_storage_root_of";
"ws_get_account_optional";"cache_get_root";"mpt_set";"mpt_root";
"u256_to_be_min";"rlp_encode_bytes";"memcpy";"encode_account"].

Local Example replay_heap_observers_checked:
YjS[]replay_body=true/\YhI replay_body=true/\
excludes_site YlQ Yl2 replay_body=true/\
List.forallb(YaG Ydsa writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ydsb {F}(en s:state 64 F)floor p:
code en=Yi ->YaJ floor(globals en) ->
reached replay_body en p s ->Ydsa p=true ->
YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct replay_heap_observers_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached replay_body en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Ym9 replay_body en floor Code NoReset Ydsa
Table Marks Pure Alloc p s Site Observer).
Qed.
End Qan2.

Module Qan3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QxK Qzs QT QcH Qan1 Qaf QJ QaS Qan2 Qaa QN Qa2.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Local Lemma Ydsc {F}(en entry caller:state 64 F)root p floor span key target:
code en=Yi ->YaJ floor(globals en) ->
reached replay_body en root entry ->
keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->
lreach root entry p caller ->target p=true ->
YNJ caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YP _ _ Code _ _ From)as EntryCode.
refine(YdsZ root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(Ydsb en state floor _ Code Alloc
(Yn _ _ _ _ _ _ From(Yac _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.

Theorem Ydsd {F}(en entry caller:state 64 F)floor p:
code en=Yi ->YaJ floor(globals en) ->
reached replay_body en(Yh guestFn_ws_account_leaf)entry ->
lreach(Yh guestFn_ws_account_leaf)entry p caller ->hash_site p=true ->
YNJ caller(strlit "h")32 floor.
Proof.
intros Code Alloc From Here Mark.
exact(Ydsc en entry caller _ p floor 32(strlit "h")hash_site
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.

Theorem Ydse {F}(en entry caller:state 64 F)floor p:
code en=Yi ->YaJ floor(globals en) ->
reached replay_body en(Yh guestFn_ws_get_account_optional)entry ->
lreach(Yh guestFn_ws_get_account_optional)entry p caller ->YG5 p=true ->
YNJ caller(strlit "a")56 floor.
Proof.
intros Code Alloc From Here Mark.
exact(Ydsc en entry caller _ p floor 56(strlit "a")YG5
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.
End Qan3.

Module Qan4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QxK Qzs QT QcH Qan1 Qaf QJ QaS Qan2 Qaa QN Qa2.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_body:=(Yh guestFn_ws_get_account_optional).
Import Qax QcG Qcs Ql3 QbN Qft QfO Qao Qdn.
Local Example optional_checks:
YjS[]optional_body=true/\YhI optional_body=true/\
excludes_site YlQ Yl2 optional_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydsf {F}(en s:state 64 F)floor p:
code en=Yi ->YaJ floor(globals en) ->
reached optional_body en p s ->Ydsa p=true ->
YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct optional_checks as(Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached optional_body en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Ym9 optional_body en floor Code NoReset Ydsa
(proj2(proj2(proj2 Qan2.replay_heap_observers_checked)))Marks Pure Alloc p s Site Observer).
Qed.

Local Lemma Ydsg {F}(en entry caller:state 64 F)root p floor span key target:
code en=Yi ->YaJ floor(globals en) ->
reached optional_body en root entry ->
keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->
lreach root entry p caller ->target p=true ->
YNJ caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YP _ _ Code _ _ From)as EntryCode.
refine(YdsZ root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(Ydsf en state floor _ Code Alloc
(Yn _ _ _ _ _ _ From(Yac _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.

Theorem Ydsh {F}(en entry caller:state 64 F)floor p:
code en=Yi ->YaJ floor(globals en) ->
reached optional_body en(Yh guestFn_ws_account_leaf)entry ->
lreach(Yh guestFn_ws_account_leaf)entry p caller ->hash_site p=true ->
YNJ caller(strlit "h")32 floor.
Proof.
intros Code Alloc From Here Mark.
exact(Ydsg en entry caller _ p floor 32(strlit "h")hash_site
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.

Theorem Ydsi {F}(en entry caller:state 64 F)floor p:
code en=Yi ->YaJ floor(globals en) ->
reached optional_body en(Yh guestFn_ws_get_account_optional)entry ->
lreach(Yh guestFn_ws_get_account_optional)entry p caller ->YG5 p=true ->
YNJ caller(strlit "a")56 floor.
Proof.
intros Code Alloc From Here Mark.
exact(Ydsg en entry caller _ p floor 56(strlit "a")YG5
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.
End Qan4.

Module Qan5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzs Qm6 QT Qa3 Qan QaO Qa1 Qex QfE Qcb Qan1 QQ Qaf QJ QaS Qaku Qan3 Qaa QN Qa2 QG Qae QyZ.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Abbreviation account_leaf_body:=(Yh guestFn_ws_account_leaf).

Local Example replay_leaf_keccak_decl:
FLOOKUP Yi(strlit "keccak256")=
Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yur,One)).
Proof. vm_compute;reflexivity. Qed.

Import Qakx Qan4.
Theorem Ydsj {F}(local:bool)(start en entry caller fin:state 64 F)ws hi body ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(YdiS local)en ->
YaJ(w2n ws)(globals en) ->reached(YdiS local)en account_leaf_body entry ->
lreach account_leaf_body entry YJN caller ->
w2n YG<=hi ->
QJ.entry_call caller(strlit "keccak256")YbpD body ls rt ->
YpR en ws hi caller ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),fin) ->
YpR en ws hi fin.
Proof.
intros Map Base From Alloc Scope Visit Low Enter((hp&Heap&Ws&Limit) &Keep)Run.
pose proof(YP _ _(proj1 Map)_ _ From)as Code.
pose proof(Yn _ _ _ _ _ _ From
(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _ Visit)))as Actual.
pose proof(YP _ _(proj1 Map)_ _ Actual)as CallerCode.
assert(Placed:YNJ caller(strlit "h")32(w2n ws)).
{ destruct local;[exact(Ydsh en entry caller _ _ Code Alloc Scope Visit eq_refl)|
exact(Ydsd en entry caller _ _ Code Alloc Scope Visit eq_refl)]. }
destruct Placed as(out&At&Fresh&Extent).
destruct(YbpL start caller YJN Map Base eq_refl Actual)
as(St&Pad&AlignedSt&AlignedPad&StRoom&PadRoom).
destruct(Ydh caller(strlit "keccak256")YbpD body ls rt _ _ _
2%nat(strlit "out")(Var Local(strlit "h"))CallerCode Enter replay_leaf_keccak_decl eq_refl eq_refl)
as(dst& -> &Addr&Destination).
change(eval caller(Var Local(strlit "h"))=Some(ValWord out))in At.
rewrite At in Addr;injection Addr as<-.
destruct(Ydh caller(strlit "keccak256")YbpD _ ls rt _ _ _
1%nat(strlit "n")(Const(n2w 20))CallerCode Enter replay_leaf_keccak_decl eq_refl eq_refl)
as(n&_& [= <-] &Len).
set(z:=set_locals ls(dec_clock caller))in*.
assert(Width:w2n YG<dimword 64)by apply w2n_lt.
split.
- exists hp;split;[|lia].
rewrite(YbG(strlit "heap_ptr")_(@Ybx F _ 6)Yur
ltac:(vm_compute;reflexivity)z fin _ CallerCode Run).
exact Heap.
- intros a Above Below.
set(frame:=YiB a(memory en a)).
assert(Own:holds frame(memory z))by exact(Keep a Above Below).
refine(Ybml z fin Yc8 Yc7 out 20 ret
CallerCode St Pad Destination Len ltac:(vm_compute;reflexivity)AlignedSt AlignedPad
ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt Yz);lia)Run frame _ Own).
unfold YxW,Yij,Yny;repeat split;intros cell Member Over;
change(cell=a)in Member;subst cell;lia.
Qed.
End Qan5.

Module Qan6.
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
Import Qvt QT Qah Qax Qbl QdE QcT QQ Qdn Qao QJ Qj2 Qjb QN QG QjX.

Local Opaque evaluate Yi.
Local Definition Ydsk(p:prog 64):=
invokes_name(strlit "encode_account")p||invokes_name(strlit "key_to_nibbles")p.
Local Definition Ydsl:=[YfX;Yml;YmS;mpt_ssz_start;YCF].
Local Definition Ydsm stages tail:=List.fold_right(@Seq 64)tail stages.

Local Example workspace_use_after_initializers:
forallb(YaG Ydsk YGt)(functions guestAst)=true/\
forallb(excludes_site Ydsk YGt)Ydsl=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma Ydsn {F}(en caller:state 64 F)stages tail p:
code en=Yi ->
forallb(excludes_site Ydsk YGt)stages=true ->
Ydsk p=true ->
reached(Ydsm stages tail)en p caller ->
let ready:=List.fold_left(fun s q=>snd(evaluate(q,s)))stages en in
code ready=Yi/\reached tail ready p caller.
Proof.
revert en;induction stages as[|q rest IH];[auto|].
intros en Code Checks Mark At;cbn[forallb]in Checks;apply andb_true_iff in Checks as(Q&Rest).
change(reached(Seq q(Ydsm rest tail))en p caller)in At.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(body&u&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 workspace_use_after_initializers)_ _ _ _ Code Q Within)as Impossible.
rewrite Mark in Impossible;discriminate Impossible.
- cbn[List.fold_left];lazymatch goal with H:evaluate(q,en)=(None,u)|-_=>rewrite H;
exact(IH u(eq_trans(evaluate_code_invariant _ _ _ _ H)Code)Rest Mark Within)end.
Qed.

Local Lemma Ydso {F}(start caller:state 64 F)p:
mapped start ->reached QG.entry_call start p caller ->
Ydsk p=true ->
code(YcC start)=Yi/\
reached YEz(YcC start)p caller.
Proof.
intros Map At Mark.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(body&entry&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Map),entry_declaration in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
change(reached(Ydsm Ydsl YEz)(set_locals FEMPTY(dec_clock start))p caller)in Within.
destruct(Ydsn(set_locals FEMPTY(dec_clock start))caller Ydsl YEz p
(proj1 Map)(proj2 workspace_use_after_initializers)Mark Within)as(Code&Rest).
change(reached YEz(YcC start)p caller)in Rest.
change(code(YcC start)=Yi)in Code.
exact(conj Code Rest).
Qed.

Theorem Ydsp {F}(start caller:state 64 F)p args:
mapped start ->reached QG.entry_call start p caller ->
YN p(strlit "encode_account")args ->
FLOOKUP(globals caller)(strlit "mpt_hash_scratch")=
FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch").
Proof.
intros Map At Here.
assert(Mark:Ydsk p=true).
{ unfold Ydsk;apply orb_true_iff;left.
unfold invokes_name;destruct p;cbn[YN]in Here;try contradiction;
destruct Here as[->_];reflexivity. }
destruct(Ydso start caller p Map At Mark)as(Code&Rest).
destruct mpt_scratch_checks as(Closed&Safe&_).
exact(proj2(Yak _ _ Closed _ _ _ _ Code Safe Rest)).
Qed.

Local Example nibble_workspace_kept:
forallb(entry_ok(strlit "mpt_nib_scratch")YsP)(functions guestAst)=true/\
keeps_key(strlit "mpt_nib_scratch")YsP YEz=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Ydsq {F}(start caller:state 64 F)p args:
mapped start ->reached QG.entry_call start p caller ->
YN p(strlit "key_to_nibbles")args ->
FLOOKUP(globals caller)(strlit "mpt_nib_scratch")=
FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch").
Proof.
intros Map At Here.
assert(Mark:Ydsk p=true).
{ unfold Ydsk;apply orb_true_iff;right.
unfold invokes_name;destruct p;cbn[YN]in Here;try contradiction;
destruct Here as[->_];reflexivity. }
destruct(Ydso start caller p Map At Mark)as(Code&Rest).
destruct nibble_workspace_kept as(Closed&Safe).
exact(proj2(Yak _ _ Closed _ _ _ _ Code Safe Rest)).
Qed.
End Qan6.

Module Qan7.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB Qm6 QT QU Qhw QdE QQ QcB Qbc Qaf Qao QJ Qac QaS Qan6 Qaku Qaa QN QG Qam QO8 Qae.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition Ydsr:=Var Global(strlit "mpt_nib_scratch"):exp 64.
Local Definition nibble_args:=[loc "key_hash32";Const(n2w 32);Ydsr].
Local Definition Ydss:=Call(Some(None,None))(strlit "key_to_nibbles")nibble_args.
Local Definition Ydst:=Call None(strlit "trie_walk")[loc "root";Ydsr;Const(n2w 64)].

Local Example replay_lookup_checked:
Yh guestFn_trie_lookup=Seq Ydss Ydst.
Proof. reflexivity. Qed.

Local Example replay_nibble_decl:
FLOOKUP Yi(strlit "key_to_nibbles")=
Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],
(Yh guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.

Local Definition Ydsu f:=bool_decide(f=strlit "trie_walk").
Local Lemma Ydsv {F}:@Ya8g F _(fun s=>s)Ydsu.
Proof.
unfold Ydsu;intros f Name;apply bool_decide_spec in Name;subst f.
eapply(YaIH _[(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)]
(Yh guestFn_trie_walk)(Comb[One;One;One])).
- vm_compute;reflexivity.
- exact(@YB9 F _(fun s=>s)YaIG YaIJ
(Yh guestFn_trie_walk)ltac:(vm_compute;reflexivity)).
Qed.

Local Lemma Ydsw {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Ydst,s)=(Some(panSem.Return ret),t) ->
Yl t=Yl s.
Proof.
intros Code Run;unfold Ydst in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]in Run;[|discriminate Run].
rewrite Code in Run;destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:E in Run;
[destruct r|];try discriminate Run.
destruct(negb _)in Run;[discriminate Run|].
injection Run as _<-.
exact(@Ydsv F(strlit "trie_walk")eq_refl vs body ls rt Lookup
(set_locals ls(dec_clock s))mid(Some(panSem.Return v))Code E).
Qed.

Theorem Ydsx {F}(start en s t:state 64 F)ws hi ret:
mapped start ->reached QG.entry_call start(Yh guestFn_trie_lookup)s ->
(forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->
w2n p+64<=hi) ->
hi<=w2n ws ->YpR en ws hi s ->
evaluate(Yh guestFn_trie_lookup,s)=(Some(panSem.Return ret),t) ->
YpR en ws hi t.
Proof.
intros Map Scope Workspace Hi((hp&Heap&Ws&Limit) &Keep)Run.
pose proof(YP _ _(proj1 Map)_ _ Scope)as Code.
rewrite replay_lookup_checked in Scope,Run.
destruct(YaD Ydss Ydst s t ret eq_refl Run)as(u&Fill&Walk).
assert(Here:YN Ydss(strlit "key_to_nibbles")nibble_args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Scope(seq_left_run _ _ _))as Site.
pose proof(Ydsq start s Ydss nibble_args Map Site Here)as Binding.
destruct(call_none _ _ _ _ Fill)as(body&ls&rt&value&mid&Enter&Body& ->).
destruct(Ydh s(strlit "key_to_nibbles")nibble_args
body ls rt _ _ _ 2%nat(strlit "out")Ydsr Code Enter replay_nibble_decl eq_refl eq_refl)
as(dst& -> &Addr&Dst).
change(FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord dst))in Addr.
rewrite Binding in Addr;pose proof(Workspace dst Addr)as End.
destruct(Ydh s(strlit "key_to_nibbles")nibble_args
_ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 32))Code Enter replay_nibble_decl eq_refl eq_refl)
as(n&_& [= <-] &Len).
assert(Room:w2n dst+64<=dimword 64)by(pose proof(w2n_lt Yz);lia).
destruct(YaGP _ mid dst(n2w 32)value Dst Len
ltac:(vm_compute;reflexivity)ltac:(change(w2n dst+64<=dimword 64);exact Room)Body)
as(Globals&Outside).
pose proof(YP _ _(proj1 Map)_ _
(reached_child _ _ _ _ _ _ Scope(seq_right_run _ _ _ _ Fill)))as MidCode.
pose proof(Ydsw(set_locals(locals s)mid)t ret MidCode Walk)as Data.
assert(G:globals t=globals mid)by exact(f_equal(@globals 64 F)Data).
assert(M:memory t=memory mid)by exact(f_equal(@memory 64 F)Data).
split;[exists hp;rewrite G,Globals;auto|].
intros a L U;rewrite M,Outside;[exact(Keep a L U)|right;change(w2n dst+64<=w2n a);lia].
Qed.
End Qan7.

Module Qan8.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzs QDP QaB QT QU QcR Qhw Qan Qdy QdE QQ Qab QaD QaI1 Qaf Qao QJ Qag QaS Qaky Qan5 Qaku Qan7 Qaa QN Qa2 QG Qam.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Abbreviation leaf_body:=(Yh guestFn_ws_account_leaf).
Local Abbreviation lookup_body:=(Yh guestFn_trie_lookup).
Local Definition loc x:=Var Local(strlit x):exp 64.

Local Definition Ydsy:prog 64:=Seq Yc4t(panLang.Return(loc "r")).
Local Definition Ydsz:prog 64:=
DecCall(strlit "r")(Comb[One;One;One])(strlit "trie_lookup")
[panLang.Load One(Op Add[Var Global(strlit "ws");Const(n2w 24)]);loc "h"]Ydsy.
Local Definition Ydt0:prog 64:=
DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)](Seq YJN Ydsz).
Local Definition Ydt1:prog 64:=
DecCall(strlit "mark")One(strlit "heap_mark")[]Ydt0.

Local Example replay_leaf_shape:leaf_body=Ydt1.
Proof. reflexivity. Qed.

Local Example replay_leaf_trie_decl:
FLOOKUP Yi(strlit "trie_lookup")=
Some([(strlit "root",One);(strlit "key_hash32",One)],(lookup_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Lemma Ydt2 {F} key shape f args tail(s t:state 64 F)ret:
evaluate(DecCall key shape f args tail,s)=(Some(panSem.Return ret),t) ->
exists body ls rt value mid last,QJ.entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) /\
let next:=set_var key value(set_locals(locals s)mid)in
lchild(DecCall key shape f args tail)s tail next/\
evaluate(tail,next)=(Some(panSem.Return ret),last) /\t=YcQ s last key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:S;[|discriminate];apply andb_true_iff in S as(X&Y);apply bool_decide_spec in X,Y.
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact R|]].
split;[exact(l_cont key shape f args tail s b ls rt v z Enter R X Y)|auto].
Qed.

Local Lemma Ydt3 {F}(s t:state 64 F)ret:
code s=Yi ->
evaluate(Yh guestFn_heap_mark,s)=(Some(panSem.Return ret),t) ->
Yy t=Yy s.
Proof.
exact(Yf5(fun _=>false)ltac:(intros f No;discriminate No)
(Yh guestFn_heap_mark)eq_refl s t _).
Qed.

Import Qakx.
Theorem Ydt4 {F}(local:bool)(start en s t:state 64 F)ws hi ret:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(YdiS local)en ->reached(YdiS local)en leaf_body s ->
YaJ(w2n ws)(globals en) ->w2n YG<=hi ->hi<=w2n ws ->
(forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->
w2n p+64<=hi) ->
YpR en ws hi s ->
evaluate(leaf_body,s)=(Some(panSem.Return ret),t) ->
YpR en ws hi t.
Proof.
intros Map Base From Scope Alloc Sponge Hi Nibbles P0 Total.
pose proof(path_mapped _ _ _ _ Map From)as EntryMap.
pose proof(YP _ _(proj1 EntryMap)_ _ Scope)as Code.
assert(Preserve:forall a b:state 64 F,Yy b=Yy a ->
YpR en ws hi a ->YpR en ws hi b)
by(intros a b Frame Own;exact(YdiK en a b ws hi Frame Own)).
pose proof Total as Run;rewrite replay_leaf_shape in Run.
destruct(Ydt2 _ _ _ _ _ s t ret Run)
as(body&ls&rt&value&mid&last&Enter&Mark&AllocEdge&AllocRun&Output).
pose proof Enter as(vs&Args&Look&Time).
pose proof(Yai _ _ _ _ _ _ _ _ _ Code YOn Look)as ->.
lazymatch type of AllocRun with evaluate(_,?state)=_=>set(pre:=state)in*end.
assert(AtAlloc:lreach leaf_body s Ydt0 pre).
{ rewrite replay_leaf_shape;exact(lrs _ _ _ _ _ _(lr0 _ _)AllocEdge). }
pose proof(Ydt3(set_locals ls(dec_clock s))mid value Code Mark)as Same.
assert(Ppre:YpR en ws hi pre)by exact(Preserve s pre Same P0).
destruct(Ydt2 _ _ _ _ _ pre last ret AllocRun)
as(callee&ls2&rt2&ptr&malloc&last2&Enter2&AllocBody&HashEdge&HashRun&Exit).
pose proof(YdiX local en ws hi Ydt0(strlit "alloc")[Const(n2w 32)]
EntryMap eq_refl pre callee ls2 rt2 _ malloc
(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _ AtAlloc))Ppre Enter2 AllocBody Logic.I)as Palloc.
lazymatch type of HashRun with evaluate(_,?state)=_=>set(h:=state)in*end.
assert(HashPrefix:lreach leaf_body s(Seq YJN Ydsz)h)
by exact(lrs _ _ _ _ _ _ AtAlloc HashEdge).
destruct(YaD YJN Ydsz h last2 ret eq_refl HashRun)
as(read&Hash&TrieRun).
assert(HashSite:lreach leaf_body s YJN h)
by exact(lrs _ _ _ _ _ _ HashPrefix(l_seql YJN Ydsz h)).
destruct(call_none _ _ _ _ Hash)as(hashfn&hls&hrt&hval&hashed&EntHash&HashBody& ->).
pose proof(Ydsj local start en s h hashed ws hi hashfn hls hrt hval
Map Base From Alloc Scope HashSite Sponge EntHash Palloc HashBody)as Phash.
set(lookup:=set_locals(locals h)hashed)in*.
assert(LookScope:reached(YdiS local)en Ydsz lookup).
{ apply(Yn _ _ _ _ _ _ Scope),Yac.
exact(lrs _ _ _ _ _ _ HashPrefix(l_seqr YJN Ydsz h lookup Hash)). }
destruct(Ydt2 _ _ _ _ _ lookup last2 ret TrieRun)
as(trie&tls&trt&result&walked&last3&EntTrie&Walk&DropEdge&Drop&Return).
pose proof(YbK _ _ _ _ _ _ _ _ _ LookScope(conj eq_refl eq_refl)EntTrie)as TrieAt.
pose proof(YP _ _(proj1 EntryMap)_ _ LookScope)as LookupCode.
pose proof EntTrie as(av&A&L&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ LookupCode replay_leaf_trie_decl L)as ->.
pose proof(Ydsx start en(set_locals tls(dec_clock lookup))walked ws hi result
Map(Yn _ _ _ _ _ _ From TrieAt)Nibbles Hi Phash Walk)as(_&Words).
lazymatch type of Drop with evaluate(_,?state)=_=>set(done:=state)in*end.
assert(Done:reached(YdiS local)en Ydsy done).
{ exact(reached_child _ _ _ _ _ _ LookScope(Yvb _ _ _ _ DropEdge)). }
destruct(YaD Yc4t(panLang.Return(loc "r"))done last3 ret eq_refl Drop)
as(after&Release&End).
pose proof(Yc4v done after(YP _ _(proj1 EntryMap)_ _ Done)Release)as Memory.
pose proof(YbVS _ _ _ _ End)as Final.
destruct(P0)as((old&Heap&Room) &_).
split.
- exists old;split;[exact(YbVU s t old ret Code Heap Total)|exact Room].
- intros a Above Below;rewrite Output,Exit,Return,Final.
change(memory after a=memory en a);rewrite Memory;exact(Words a Above Below).
Qed.
End Qan8.

Module Qan9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QcG Qcs Ql3 QbN Qft QfO Qao QaS QJ Qaf QN QT Qdn.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdx QcY QiY QaM.
Local Abbreviation decoder:=(Yh guestFn_decode_account_from_leaf).
Theorem Ydt5 {F}(s t:state 64 F)low ret:
code s=Yi ->YaJ low(globals s) ->
evaluate(decoder,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Init Run.
assert(Marks:YjS[]decoder=true)by(vm_compute;reflexivity).
assert(Pure:YhI decoder=true)by(vm_compute;reflexivity).
assert(NoInit:forall q y args,reached decoder s q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed decoder s _ _ C eq_refl Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdM decoder s low 0).
{ apply(YbdP decoder s low C Marks);intros lower Old k sh tail u Site Bound.
exact(YbdI decoder s lower(Yks low)C
(YZL decoder s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YbdF decoder s 0(Yks low)C(YZL decoder s low C NoInit 0 Saved)
(decoder,s)(reached_root _ _)Pure _ _ Run Logic.I(N.le_0_l _)Init).
Qed.
End Qan9.

Module QanA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QxK Qiq Qm6 QT QU Qax Qva QbI QcT QQ QC8 Qai Qcz QfM Qaf QfW Qao QJ QaS Qaku Qan3 QbH Qaa QN Qa2 QG QjX Qav Qae.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Abbreviation optional_body:=(Yh guestFn_ws_get_account_optional).

Local Example replay_decode_observer_checked:
forallb(YaG YG5 YlV)(functions guestAst)=true/\
forallb(YaG YG5 Yje)(functions guestAst)=true/\
excludes_site YG5 Yje YfX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example replay_decoder_decl:
FLOOKUP Yi(strlit "decode_account_from_leaf")=
Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],
(Yh guestFn_decode_account_from_leaf,One)).
Proof. vm_compute;reflexivity. Qed.

Import Qakx Qan4 Qan9.
Theorem Ydt6 {F}(local:bool)(start en entry caller t final:state 64 F)
ws hi lower args body ls rt ret outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start(YdiS local)en ->
evaluate(YdiS local,en)=(outcome,final) ->lower<=clock final ->
YaJ(w2n ws)(globals en) ->8<=w2n ws ->
reached(YdiS local)en optional_body entry ->
lreach optional_body entry YvO caller ->
QJ.entry_call caller(strlit "decode_account_from_leaf")args body ls rt ->
args=decode_args ->
YpR en ws hi caller ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
YpR en ws hi t.
Proof.
intros Map Base Constants Standalone Saved From Whole Low Alloc Ws Scope Visit Enter -> (Live&Keep)Run.
pose proof(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _ Visit))as Replay.
pose proof(Yn _ _ _ _ _ _ From Replay)as Actual.
pose proof(YP _ _(proj1 Map)_ _ From)as Code.
pose proof(YP _ _(proj1 Map)_ _ Actual)as CallerCode.
pose proof(Ywc _ _ _ _ Replay)as Seen;rewrite Whole in Seen.
destruct replay_decode_observer_checked as(ArenaTable&InitTable&First).
destruct(YkR YG5 start caller YvO lower
ArenaTable InitTable eq_refl eq_refl First ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)
Map Base Standalone Saved eq_refl Actual(N.le_trans _ _ _ Low Seen))as(hp&fp&sp&Ptr&Arenas).
destruct Live as(actual&Heap&Live).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in Heap.
rewrite(proj1 Ptr)in Heap;injection Heap as<-.
assert(Placed:Qan1.YNJ caller(strlit "a")56(w2n ws)).
{ destruct local;[exact(Ydsi en entry caller _ _ Code Alloc Scope Visit eq_refl)|
exact(Ydse en entry caller _ _ Code Alloc Scope Visit eq_refl)]. }
destruct Placed as(out&Out&Fresh&Extent).
destruct(Ydh caller(strlit "decode_account_from_leaf")decode_args body ls rt _ _ _
2%nat(strlit "acct_out")(Var Local(strlit "a"))CallerCode Enter replay_decoder_decl eq_refl eq_refl)
as(dst&_&Address&Destination).
change(eval caller(Var Local(strlit "a"))=Some(ValWord out))in Out.
rewrite Out in Address;injection Address as<-.
assert(Here:YN YvO(strlit "decode_account_from_leaf")decode_args)by(split;reflexivity).
assert(Fit:w2n out+56<=dimword 64)by(pose proof(w2n_lt Yz);lia).
set(z:=set_locals ls(dec_clock caller))in*.
assert(Decl:body=Yh guestFn_decode_account_from_leaf).
{ pose proof Enter as(vs&_&Lookup&_).
exact(Qam.Yai _ _ _ _ _ _ _ _ _ CallerCode replay_decoder_decl Lookup). }
split.
- subst body;refine(Ydt5 z t(w2n ws)ret CallerCode _ Run).
exists hp;split;[exact(proj1 Ptr)|exact Live].
- intros a Above Below;rewrite<-(Keep a Above Below).
refine(Ycwm start caller t YvO decode_args body ls rt ret a out Map Base Actual Here Enter Constants
Destination ltac:(lia)Fit _ Run).
exists hp,fp,sp;split;[exact Ptr|split;[exact Arenas|]];lia.
Qed.
End QanA.

Module QanB.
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
Import QxK QDP QaB QT QU QcR Qhw Qan Qva QbI QdE QQ QcB Qab Qai QaD Qaf Qao QJ Qag QaS Qan8 Qaky Qams QanA Qaku QbH Qaa QN Qa2 QG QaVG Qam.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Abbreviation leaf_body:=(Yh guestFn_ws_account_leaf).
Local Definition loc x:=Var Local(strlit x):exp 64.

Local Definition Ydt7:prog 64:=
If(Cmp Equal(RField 0(loc "leaf"))(Const(n2w 0)))(panLang.Return(Const(n2w 1)))Skip.

Local Definition Ydt8:prog 64:=
DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]
(Seq YvO(panLang.Return(loc "a"))).

Local Definition Ydt9:=Seq Ydt7 Ydt8.

Local Example replay_optional_shape:YFr=
DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[loc "addr"]Ydt9.
Proof. reflexivity. Qed.

Local Example replay_account_leaf_decl:
FLOOKUP Yi(strlit "ws_account_leaf")=
Some([(strlit "addr",One)],(leaf_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Local Lemma YdtA {F}(en s t:state 64 F)ws hi r:
code s=Yi ->YpR en ws hi s ->
evaluate(Ydt7,s)=(r,t) ->YpR en ws hi t.
Proof.
intros Code Own Run;apply(YdiK en s t ws hi);[|exact Own].
exact(Yf5(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)Ydt7
eq_refl s t r Code Run).
Qed.

Import Qakx.
Theorem YdtB {F}(local:bool)(start en final:state 64 F)ws hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start(YdiS local)en ->
evaluate(YdiS local,en)=(outcome,final) ->lower<=clock final ->
w2n YG<=hi ->
(forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=hi) ->hi<=w2n ws ->
YaJ(w2n ws)(globals en) ->
optional_account_frame(YdiS local)en(YpR en ws hi).
Proof.
intros Map Base Constants Standalone Saved From Whole Low Sponge Nibble Hi Alloc s t ret Scope Run Prior.
pose proof(path_mapped _ _ _ _ Map From)as EntryMap.
pose proof(YP _ _(proj1 EntryMap)_ _ Scope)as Code.
assert(Eight:8<=w2n YG)by(change(8<=2701132496);lia).
assert(Ws:8<=w2n ws)by lia.
rewrite replay_optional_shape in Run.
destruct(Ydt2 _ _ _ _ _ s t ret Run)
as(body&ls&rt&value&mid&last&Enter&Leaf&Edge&Tail& ->).
pose proof Enter as(vs&Args&Lookup&Time).
pose proof(Yai _ _ _ _ _ _ _ _ _ Code replay_account_leaf_decl Lookup)as ->.
assert(LeafAt:reached(YdiS local)en leaf_body(set_locals ls(dec_clock s))).
{ refine(YbK _ _ _ _ _ _ _ _ _ Scope _ Enter).
rewrite replay_optional_shape;split;reflexivity. }
assert(Nib:forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->
w2n p+64<=hi)by exact Nibble.
pose proof(Ydt4 local start en(set_locals ls(dec_clock s))mid ws hi value
Map Base From LeafAt Alloc Sponge Hi Nib Prior Leaf)as AfterLeaf.
lazymatch type of Tail with evaluate(_,?state)=_=>set(z:=state)in*end.
assert(Later:lreach YFr s Ydt9 z).
{ rewrite replay_optional_shape;exact(lrs _ _ _ _ _ _(lr0 _ _)Edge). }
pose proof(YP _ _ Code _ _(Yac _ _ _ _ Later))as CodeZ.
change(evaluate(Seq Ydt7 Ydt8,z)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(Ydt7,z))as[[r|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(YdtA en z u ws hi _ CodeZ AfterLeaf Guard).
- assert(AtAlloc:lreach YFr s Ydt8 u)
by exact(lrs _ _ _ _ _ _ Later(l_seqr Ydt7 Ydt8 z u Guard)).
pose proof(YdtA en z u ws hi _ CodeZ AfterLeaf Guard)as PriorAlloc.
unfold Ydt8 in Tail.
destruct(Ydt2 _ _ _ _ _ u last ret Tail)
as(alloc&als&art&record&allocated&last' &AllocEnter&Allocate&AllocEdge&Rest& ->).
pose proof(YdiX local en ws hi Ydt8(strlit "alloc")[Const(n2w 56)]
EntryMap eq_refl u alloc als art _ allocated
(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _ AtAlloc))
PriorAlloc AllocEnter Allocate Logic.I)as AfterAlloc.
lazymatch type of Rest with evaluate(_,?state)=_=>set(d:=state)in*end.
assert(DecodePrefix:lreach YFr s(Seq YvO(panLang.Return(loc "a")))d)
by exact(lrs _ _ _ _ _ _ AtAlloc AllocEdge).
assert(DecodeSite:lreach YFr s YvO d)
by exact(lrs _ _ _ _ _ _ DecodePrefix(l_seql YvO _ d)).
destruct(YaD YvO(panLang.Return(loc "a"))d last' ret eq_refl Rest)
as(w&Decode&End).
destruct(call_none _ _ _ _ Decode)as(decoder&dls&drt&dval&decoded&DecoderEnter&Decoder& ->).
pose proof(Ydt6 local start en s d decoded final ws hi lower decode_args decoder dls drt dval outcome
Map Base Constants Standalone Saved From Whole Low Alloc Ws Scope DecodeSite DecoderEnter eq_refl AfterAlloc Decoder)as P.
pose proof(YbVS _ _ _ _ End)as Final;subst last'.
exact P.
Qed.
End QanB.

Module QanC.
Import Base.
Import words.
Import panSem.
Import Qal6 Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QamA Qalv QalX QN QT Qaf.
Import finite_map.
Import Parameters.
Import Qamy Qan0 QanB QdE Qams Qva QbI QbH Qai QaVG Qdy Qcv Qae Qaku QaS QJ QQ QG QU Qa3 Qah ProtectedGlobal Qan Qjb Qakx Qaa Qao.
Theorem YdtC {F}(start s t:state 64 F)h out sec ret:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start YFr s ->YN1 s h out sec ->
evaluate(YFr,s)=(Some(panSem.Return ret),t) ->YN1 t h out sec.
Proof.
intros M B Constants P S At(hp&root&live&kinds&Graph&Paths)Run.
pose proof(proj1 Graph)as Hp;pose proof(proj1(proj2 Graph))as Hash.
destruct(YdsP start s M B At)as(old&Old&_&Lim&Al).
unfold Yo in Hp;rewrite Hp in Old;injection Old as<-.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact Hp|split;[lia|exact Lim]]).
set(lo:=Ygs out).
assert(Front:w2n YG<=lo)by(unfold lo,Ygs;apply N.le_max_l).
assert(Nib:forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p N;pose proof(YdsR start s M B At out Hash p N);
unfold lo,Ygs;pose proof(N.le_max_r(w2n YG)(w2n out+40));lia. }
assert(Fit:lo<=w2n hp)by(destruct Graph as(_&_&Size&Low&_);unfold lo;lia).
assert(Prior:YpR s hp lo s)by(split;[exact Alloc|intros;reflexivity]).
pose proof(YdtB true start s t hp lo 0(Some(panSem.Return ret))
M B Constants P S At Run(N.le_0_l _)Front Nib Fit Alloc s t ret(reached_root _ _)Run
Prior)as((next&Next&Rise&_) &Words).
refine(YdsN s t h hp out root sec live kinds next YFr _ Graph Paths Al Next Rise _ Run Words).
exact(Yap _ _(proj1 mpt_scratch_checks)(YFr,s)(YP _ _(proj1 M)_ _ At)eq_refl _ _ Run).
Qed.
End QanC.

Module QanD.
Import Base Classical.
Import words.
Import panSem.
Import Qal6 Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QamA Qalv QalX QN QT Qaf.
Import Ast.
Import Qyw Qas QaI Qib Qjb QU QaS QQ QJ ProtectedGlobal Qah Qa3 Qae.
Definition YBK {F}(s:state 64 F)h hp root sec live kinds a:Prop:=
cells(YMZ h hp kinds live)a \/cells(Y8z h root sec)a \/Ydk5 s live kinds a.
End QanD.

Module QanE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamY QamC QamB QamA Qald Qalb Qamm Qad QamN QamL QamK QamZ QamH QamM Q4L Qamg Qamf Qamd QYa QMn Qal5 Qal4 Qaml QalX QBC Qal7 Qal9 QbH Qai QJ Qaf Qa2 QQ QG Qaa Qao QN QT QdZ QcH QU Qci Qae Qamq Qcn Qhw QsP Qamr Qams Qfu QPA Qam QaVG Qac Qamt Qamx QanC QanD QlS QaI Qyw Qas Qm6 Qva QbI Qab QuX QiY QfM QjX Qax.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).


Local Definition YdtD(p:prog 64):=match p with Call _ f(Var Local m::_)=>bool_decide(f=strlit "htab_set") &&bool_decide(m=strlit "cache")|_=>false end.
Local Example cache_heap_checked:forallb(YaG YdtD writer_family)(functions guestAst)=true/\
forallb(YaG YdtD Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example table_decl:FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
End QanE.

Module QanF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad QaB Qac Qaw Q4L Qao QJ Qaf Qa2 Qfu Qhw QPA QbL Qel.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdtE(family:funname->bool)(p:prog 64):bool:=
match p with Skip|Assign Local _ _|panLang.Return _=>true
|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>family f|_=>false end.
Definition YdtF {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)p f args:=
forall s body ls rt ret t,lreach root en p s ->P s ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->P t.
Theorem YdtG {F} root(en:state 64 F)(P:state 64 F->Prop)family:
normal_region_check(YdtE family)family root=true ->
(forall s t,Yl t=Yl s ->P s ->P t) ->
(forall p f args,family f=true ->YN p f args ->YdtF root en P p f args) ->
P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Same Calls Initial q s Site.
assert(Atom:forall p,YdtE family p=true ->YQH root en P p).
{ intros p Mark u t At Own Run;destruct p;cbn[YdtE]in Mark;try discriminate.
- rewrite evaluate_eqn in Run;injection Run as<-;exact Own.
- destruct v;try discriminate;destruct(YcX _ _ _ _ Run)as(x&_& ->);eapply(Same u);[reflexivity|exact Own].
- destruct o as[[dst handler]|];try discriminate;destruct dst as[[scope key]|];[destruct scope|];destruct handler;try discriminate.
+destruct(Yq6 _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&Args&Lookup&Body& ->).
eapply(Same z);[reflexivity|];eapply(Calls(Call(Some(Some(Local,key),None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own);[exists vs;exact(conj Args(conj Lookup(YEB _ _ _ _ _ Run)))|exact Body].
+destruct(call_none _ _ _ _ Run)as(body&ls&rt&val&z&Enter&Body& ->).
eapply(Same z);[reflexivity|];exact(Calls(Call(Some(None,None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own Enter Body).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
assert(Bind:forall key sh f args tail(st u:state 64 F),family f=true ->lreach root en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Name At Edge Own;inversion Edge;subst.
match goal with Body:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>eapply(Same z);[reflexivity|]end;eapply(Calls(DecCall key(shape_of val)f args tail)f args Name(conj eq_refl eq_refl));eassumption. }
destruct(Ydoi root en P(YdtE family)family Same Atom Bind q s Check Initial Site)as[(_&Done)|(p&u&Leaf&At&Own&Last)];[exact Done|].
destruct(lreach_first _ _ _ _ Last)as[(_& ->)|(? & ? &Edge&_)];[exact Own|].
inversion Edge;subst;cbn[YdtE]in Leaf;try discriminate.
match type of Leaf with context[match ?dst with _=>_ end]=>destruct dst as[[sc k]|];[destruct sc|];discriminate end.
Qed.
End QanF.

Module QanG.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw Qaki Qabh QpK Qcp Qyw Qaq Qa5 QaI Qas QaS Qib.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YzB {F} primary secondary(protect:word 64->Prop)(s:state 64 F):=
exists hp r peer,Yo s hp/\w2n hp<=w2n Yz/\Yx r=primary/\Yx peer=secondary/\
Yau r=20/\Yau peer=20/\YaP s hp r/\YaP s hp peer/\Yav(YZ peer)r/\
forall a,protect a ->YdhR hp r a/\YdhR hp peer a.
Lemma YdtH {F} primary secondary protect(s:state 64 F):
YzB primary secondary protect s ->YzB secondary primary protect s.
Proof.
intros(hp&r&peer&H&L&A&B&X&Y&R&Q&Apart&P).
exists hp,peer,r;split;[exact H|split;[exact L|split;[exact B|split;[exact A|split;[exact Y|split;[exact X|split;[exact Q|split;[exact R|split;[exact(YDt _ _ Apart)|]]]]]]]]].
intros a Hit;destruct(P a Hit);auto.
Qed.
Lemma YdtI(hp stop:word 64)row a:
w2n hp<=w2n stop ->YdhR hp row a ->YdhR stop row a.
Proof.
intros Grow(b&n&Low&Sz&Top&Apart&Own);exists b,n;split;[exact Low|split;[exact Sz|split;[lia|exact(conj Apart Own)]]].
Qed.
Theorem YdtJ {F}(s t:state 64 F)primary secondary protect key value ret:
YzB primary secondary protect s ->(forall hp,Yo s hp ->aligned 3 hp) ->
w2n key+20+7<=w2n primary ->mapped s ->Ya s(strlit "t")primary ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YzB primary secondary protect t/\forall a,protect a ->memory t a=memory s a.
Proof.
intros(hp&r&peer&H&Lim& <- & <- &Size&Bytes&Row&Peer&Apart&Protect)A Fit M T K V Run.
rewrite<-Size in Fit.
split;[|intros a Hit;exact(YGT s t hp r key value ret a(proj1 Row)H Lim M T K V Run(proj1(Protect a Hit)))].
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YGk(w2n hp)s t _ M Alloc Run Logic.I)as(top&Ptr&Grow&Limit).
destruct(Yd7B s t hp r peer key value ret Row Peer Apart H(A hp H)Lim Fit M T K V Run)as(P& [Same|(nodes&ord&stop&S&Al&New&Siblings)]).
- exists top,r,peer;split;[exact Ptr|split;[exact Limit|split;[reflexivity|split;[reflexivity|split;[exact Size|split;[exact Bytes|split;[exact(YdhT _ hp top _ Same Grow)|split;[exact(YdhT _ hp top _ P Grow)|split;[exact Apart|]]]]]]]]].
intros a Hit;destruct(Protect a Hit)as(X&Y);split;apply(YdtI hp top);assumption.
- unfold Yo in S;rewrite Ptr in S;injection S as<-.
exists top,(relocated_row r hp nodes ord),peer;split;[exact Ptr|split;[exact Limit|split;[reflexivity|split;[reflexivity|split;[exact Size|split;[exact Bytes|split;[exact New|split;[exact(YdhT _ hp top _ P Grow)|split;[exact Siblings|]]]]]]]]].
intros a Hit;destruct(Protect a Hit)as(X&Y);split;[exact(YdhU t hp top r nodes ord a(proj1 New)Grow X)|exact(YdtI hp top peer a Grow Y)].
Qed.
End QanG.

Module QanH.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qaks Qal0 Qaki QbQ Qbb Qbd QaQ Qfi Qa5 QaI Qas Qcp QoX QcN Qaq Qbj Qm6 QJ Qa2 Qaky Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ypp:prog 64:=match YDs with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example new_decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YdtK {F}(en caller:state 64 F)hp cache target:
mapped en ->Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaP en hp cache ->
target<>YDs ->lreach YDs en target caller ->
exists u last roots,Yx roots=hp/\Yau roots=20/\Ya u(strlit "new_roots")hp/\
mapped u/\Yo u last/\aligned 3 last/\w2n hp+88<=w2n last<=w2n Yz/\
YaP u last cache/\YaP u last roots/\Yav(YZ cache)roots/\
lreach YDs en Ypp u/\lreach Ypp u target caller.
Proof.
intros M H Al L Cache Diff At.
destruct(ProofBatch0063.Qaks.Ydi3 _ _ _ _ Ypp en caller target Diff At)as(pc&ls&rt&val&z&Enter&Body&Step&Tail).
set(args:=[Const(n2w 20);Const(n2w 64)]:list(exp 64)).
destruct(Ydh en _ args pc ls rt _ _ _ 0%nat _ _(proj1 M)Enter new_decl eq_refl eq_refl)
as(size& -> &Sz&K);change(Some(ValWord(n2w 20:word 64))=Some(ValWord size))in Sz;injection Sz as<-.
destruct(Ydh en _ args _ ls rt _ _ _ 1%nat _ _(proj1 M)Enter new_decl eq_refl eq_refl)
as(cap&_&Cp&C);change(Some(ValWord(n2w 64:word 64))=Some(ValWord cap))in Cp;injection Cp as<-.
pose proof(proj1 Cache)as(Base&Width&Wide&Content).
assert(Top:w2n(Yx cache)+88<=w2n hp).
{ pose proof(YcA en hp _ _ _ _ Content Base Wide(Yx cache)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit);exact Fit. }
set(entry:=set_locals ls(dec_clock en))in*.
destruct(Y1S entry z hp 20 24 32 val M H ltac:(lia)L Al ltac:(vm_compute;reflexivity)K C Body)
as(-> &stop&Ptr&Az&Ext&Empty).
destruct(YcnA z hp stop YaF ltac:(lia)ltac:(apply Ycn9;apply in_or_app;right;left;reflexivity)Empty)
as(row&Addr&Bytes&Stride&BaseR&WidthR&WideR&ContentsR).
assert(New:YaP z stop row).
{ split;[exact(conj BaseR(conj WidthR(conj WideR(YJg _ _ _ _ _ _ ContentsR))))|].
left;rewrite Addr;destruct Empty as(ks&ns&ord&half&_&_&E&_);exact E. }
destruct Enter as(vs&_&Lookup&_);rewrite(proj1 M)in Lookup.
destruct(YdiW en z(strlit "htab_new")vs _ ls rt hp(ValWord hp)eq_refl M H L Lookup Body)as(_&Old).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
assert(Updated:YaP z stop cache)by exact(Ydig en z hp cache stop Cache ltac:(lia)D Byte Old).
set(u:=set_var(strlit "new_roots")(ValWord hp)(set_locals(locals en)z))in*.
exists u,stop,row;split;[exact Addr|split;[exact Bytes|split]].
- unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact(YQ _ _ _ _ Body M)|split;[exact Ptr|split;[exact Az|split;[exact Ext|split;[exact(YhG z u stop cache eq_refl eq_refl eq_refl Updated)|split;[exact(YhG z u stop row eq_refl eq_refl eq_refl New)|split;[|exact(conj Step Tail)]]]]]]].
intros b len d n Seg Target;pose proof(YcA en hp _ _ _ _ Content Base Wide b len Seg)as(_&_&Bound).
destruct(proj1 New)as(_&_&_&_&_&_&_&_&pos&next&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_).
destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;rewrite<-Addr in Bound;lia.
Qed.
End QanH.

Module QanI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw QanH Qaks QanG Qal0 Qcp QaI Qas Qaq Qyw Qa2 QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YFq(fence a:word 64):Prop:=exists b n,88<=w2n b/\24<=n/\w2n b+n<=w2n fence/\YB b n a.
Lemma YdtL {F}(en caller:state 64 F)roots target:
Ya en(strlit "new_roots")roots ->lreach Ypp en target caller ->Ya caller(strlit "new_roots")roots.
Proof.
intros R S;unfold Ya;rewrite(YiH(strlit "new_roots")Ypp en target caller ltac:(vm_compute;reflexivity)S);exact R.
Qed.
Theorem YdtM {F}(en caller:state 64 F)hp row bs target:
mapped en ->Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaP en hp row ->Yau row=20 ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yx row) ->
target<>replay ->target<>YDs ->lreach replay en target caller ->
exists copied u roots,lreach replay en YDs copied/\lreach YDs copied Ypp u/\
Ya copied(strlit "cache")hp/\Ya u(strlit "new_roots")roots/\w2n hp+88<=w2n roots/\
mapped u/\YzB hp roots(YFq hp)u/\lreach Ypp u target caller.
Proof.
intros M H Al L Row Size Bs Slot Diff D2 Visit.
destruct(Ydi4 true en caller hp row bs target(proj2 Row)M H Al L(proj1 Row)Bs Slot Diff Visit)
as(copied&c&next&Addr&Bytes&Cache&Mc&Hc&Ac&Lc&Rc&Jc&Old&Step&Rest).
pose proof Rc as(_&_&_&_&_&_&_&End&pos&nx&live&slots& ((Tn&No&Eo) &_) &_).
assert(Edge:w2n hp+88<=w2n next)by(rewrite<-Addr;lia).
destruct(YdtK copied caller next c target Mc Hc Ac Lc(conj Rc Jc)D2 Rest)
as(u&stop&roots&RootAddr&RootSize&Root&Mu&Hu&Au&Cap&C&R&Apart&Route&Tail).
exists copied,u,next;split;[exact Step|split;[exact Route|split;[exact Cache|split;[exact Root|split;[exact Edge|split;[exact Mu|split;[|exact Tail]]]]]]].
exists stop,c,roots;split;[exact Hu|split;[exact(proj2 Cap)|split;[exact Addr|split;[exact RootAddr|split;[congruence|split;[exact RootSize|split;[exact C|split;[exact R|split;[apply YDt;exact Apart|]]]]]]]]].
intros a(b&n&Low&Sz&Top&Own);split.
- eapply(Ydi6 u stop c b n a(proj1 C)Low Sz);[now rewrite Addr|exact Own].
- eapply(Ydi6 u stop roots b n a(proj1 R)Low Sz);[rewrite RootAddr;lia|exact Own].
Qed.
End QanI.

Module QanJ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition cache_site:=QanE.YdtD.


Definition YdtN {F}(en:state 64 F)cache:Prop:=
forall p s,(p=YdsF \/p=Yds7) ->lreach replay en p s ->
exists row,Ya s(strlit "sw")(Yx row) /\Ybe s cache row/\Yau row=20.


Local Lemma YLx {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.
End QanJ.

Module QanK.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qan1 Qan2 Qdn Qa2 QcH QT QN QJ Qaf QaS.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Definition YdtO(p:prog 64):=
invokes_name(strlit "u256_to_be_min")p||invokes_name(strlit "rlp_encode_bytes")p.

Definition YdtP:=invokes_name(strlit "memcpy").

Definition YdtQ key(p:prog 64):=
match p with
|DecCall _ _ name[_;_;_;_;Var Local output]_=>
bool_decide(name=strlit "encode_account") &&bool_decide(output=key)
|_=>false
end.

Local Lemma YdtR {F}(en:state 64 F)floor key span p s:
code en=Yi ->YaJ floor(globals en) ->
lreach replay_body en p s ->
match p with
|DecCall k _ f args _=>k=key ->YdsX span f args=true ->
YaJ floor(globals s)
|_=>True
end.
Proof.
intros Code Alloc Site;destruct p;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_).
apply bool_decide_spec in Name;subst m0.
refine(Ydsb en s floor _ Code Alloc(Yac _ _ _ _ Site)_).
vm_compute;reflexivity.
Qed.

Theorem YdtS {F}(en s:state 64 F)key span floor p target:
code en=Yi ->YaJ floor(globals en) ->
keeps_local key replay_body=true ->
retains_allocated_buffer key span target false replay_body=true ->
lreach replay_body en p s ->target p=true ->
YNJ s key span floor.
Proof.
intros Code Alloc Keep Check Site Mark.
exact(YdsZ replay_body en key span floor target p s Code Keep Check
(fun p0 s0 At=>YdtR en floor key span p0 s0 Code Alloc At)Site Mark).
Qed.

Theorem YdtT {F}(en s:state 64 F)floor p:
code en=Yi ->YaJ floor(globals en) ->
lreach replay_body en p s ->YdtO p=true ->
YNJ s(strlit "vbuf")96 floor.
Proof.
intros Code Alloc At Site.
exact(YdtS en s(strlit "vbuf")96 floor p YdtO Code Alloc
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
Qed.

Theorem YdtU {F}(en s:state 64 F)floor p:
code en=Yi ->YaJ floor(globals en) ->
lreach replay_body en p s ->YdtP p=true ->
YNJ s(strlit "enc")40 floor.
Proof.
intros Code Alloc At Site.
exact(YdtS en s(strlit "enc")40 floor p YdtP Code Alloc
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
Qed.

Theorem YdtV {F}(en s:state 64 F)floor p key:
code en=Yi ->YaJ floor(globals en) ->
lreach replay_body en p s ->(key=strlit "enc" \/key=strlit "enc2") ->
YdtQ key p=true ->
YNJ s key 128 floor.
Proof.
intros Code Alloc At[First|Second]Site;subst key.
- exact(YdtS en s(strlit "enc")128 floor p(YdtQ(strlit "enc"))Code Alloc
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
- exact(YdtS en s(strlit "enc2")128 floor p(YdtQ(strlit "enc2"))Code Alloc
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
Qed.
End QanK.

Module QanL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdZ Ql3 Qm6 QT QU Qax QcH Qcs QbN QcG Qan1 Qdn Qft QfO Qao QJ QaS QanK QN Qa2 Qae.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YiK:=(Yh guestFn_execute_block).
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).



Local Definition YdtW(p:prog 64):=
match p with DecCall k _ f args _=>bool_decide(k=strlit "root") &&YdsX 32 f args|_=>false end.







Local Example replay_output_decl:
FLOOKUP Yi(strlit "compute_state_root")=
Some([(strlit "out",One)],(replay_body,One)).
Proof. vm_compute;reflexivity. Qed.




Local Definition YdtX(p:prog 64):=
match p with
|panLang.Call _ f[Var Local k;Var Local dst]
|DecCall _ _ f[Var Local k;Var Local dst]_=>
bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "mpt") &&bool_decide(dst=strlit "root")
|_=>false
end.

Local Example root_output_routes:
keeps_local(strlit "root")replay_body=true/\
retains_allocated_buffer(strlit "root")32 YdtX false replay_body=true/\
keeps_local(strlit "out")replay_body&&nobind(strlit "out")replay_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YdtY {F}(en caller:state 64 F)floor p args:
code en=Yi ->YaJ floor(globals en) ->
YNJ en(strlit "out")32 floor ->
lreach replay_body en p caller ->YN p(strlit "mpt_root")args ->
exists out expr,List.nth_error args 1=Some expr/\eval caller expr=Some(ValWord out) /\
floor<=w2n out/\w2n out+32<=w2n Yz.
Proof.
intros Code Alloc External At Here.
destruct root_output_routes as(Keep&Track&Output).
pose proof(YfB _ _ _ _ _ _ At Here)as Shape.
change(In args[[Var Local(strlit "mpt");Var Local(strlit "root")];
[Var Local(strlit "state_mpt");Var Local(strlit "out")]])in Shape.
destruct Shape as[<-|[<-|[]]].
- assert(Mark:YdtX p=true).
{ unfold YdtX;destruct p;cbn[YN]in Here;try contradiction;
destruct Here as[Name Arguments];subst;reflexivity. }
destruct(YdtS en caller(strlit "root")32 floor p YdtX
Code Alloc Keep Track At Mark)as(out&Val&Low&High).
exists out,(Var Local(strlit "root"));auto.
- destruct External as(out&Val&Low&High).
assert(OutWord:Ya caller(strlit "out")out).
{ unfold Ya;rewrite(YiH _ _ _ _ _ Output At);exact Val. }
exists out,(Var Local(strlit "out"));auto.
Qed.
End QanL.

Module QeA.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag QcD QJ QT QN.
Open Scope N_scope.
Import Qaf QfF Qeu Qao Qa2.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F ->Prop).
Definition YdtZ p:=forall s t r,lreach root start p s ->
evaluate(p,s)=(r,t) ->YXH r ->P(Yl s) ->P(Yl t).
Definition YlC(allow:mlstring->bool) :=forall site caller f args body ls rt,
lreach root start site caller ->YN site f args ->allow f=true ->entry_call caller f args body ls rt ->
forall z v,evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->
P(Yl caller) ->P(Yl z).
Hypothesis Code:code start=Yi.
Lemma Ydta g b:YdtZ b ->YdtZ(While g b).
Proof.
intros Body s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r R E Good Initial;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact Initial].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact Initial].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;exact Initial|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B.
pose proof(Body _ _ _(lrs _ _ _ _ _ _ R(l_wbody _ _ _ _ G Nz C))B)as D.
pose proof(evaluate_clock _ _ _ _ B)as L;change(clock u<=clock s-1)in L.
destruct o as[[]|];try solve[injection E as<- <-;first[exact(D I Initial)|exact(D Good Initial)]].
all:refine(IH(clock u)ltac:(lia)u eq_refl t r _ E Good(D I Initial));eapply lrs;[exact R|eapply l_wnext;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma Y2x special allow:YlC allow ->
(forall p,special p=true ->YdtZ p) ->
forall p,checked_frame_control special allow p=true ->YdtZ p.
Proof.
intros Env Special p;induction p;cbn[checked_frame_control];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;
try solve[apply Ydta,IHp,Q].
all:intros st t r R E Good Initial;pose proof(Yc2 _ _ _ _ Code R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;exact Initial.
- destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;exact Initial];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;exact Initial].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(IHp Q _ _ _(lrs _ _ _ _ _ _ R(l_dec _ _ _ _ _ _ V S))B Good Initial).
- destruct v;try discriminate Q;destruct(eval st e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact Initial.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o u]eqn:L.
pose proof(IHp1 A _ _ _(lrs _ _ _ _ _ _ R(l_seql _ _ _))L)as D.
destruct o;[injection E as<- <-;exact(D Good Initial)|];apply(IHp2 B _ _ _(lrs _ _ _ _ _ _ R(l_seqr _ _ _ _ L))E Good);exact(D I Initial).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact Initial].
pose proof(lrs _ _ _ _ _ _ R(l_branch _ p1 p2 _ _ G))as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good Initial)|exact(IHp2 B _ _ _ BR E Good Initial)].
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact Initial].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact Initial].
all:destruct(clock st=?0)eqn:Cl;[injection E as<- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:B.
all:destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ _ _ _ _ _ _ R(conj eq_refl eq_refl)Q Entry _ v B)as D.
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact(D Initial).
- apply Bool.andb_true_iff in Q as[A B].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|injection E as<- <-;exact Initial].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact Initial].
destruct(clock st=?0)eqn:Cl;[injection E as<- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:Run.
destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
pose proof(Env _ _ _ _ _ _ _ R(conj eq_refl eq_refl)A Entry _ v Run)as D.
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(D Initial)];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as<- <-.
exact(IHp B _ _ _(lrs _ _ _ _ _ _ R(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Run S T))Body Good(D Initial)).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;exact Initial];destruct(_&&_)%bool;injection E as<- <-;exact Initial.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;exact Initial.
Qed.
End NormalEffects.

Import Qiz.
Lemma Ydtb {F} root(start:state 64 F)P p:YFp root start P p ->YdtZ root start P p.
Proof. intros All s t r Site;exact(All s t r(Yac _ _ _ _ Site)). Qed.
Lemma Ydtc {F} root(start:state 64 F)P allow site u f args body ls rt:
code start=Yi ->Yxc root start P allow ->
lreach root start site u ->YN site f args ->allow f=true ->entry_call u f args body ls rt ->
forall z v,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P(Yl u) ->P(Yl z).
Proof.
intros C All Visit Here A Entry;pose proof(Yac _ _ _ _ Visit)as At.
pose proof(YeU root start site u f args body ls rt At Here Entry)as Body.
destruct Entry as(vs&_&L&_);rewrite(Yc2 _ _ _ _ C Visit)in L.
intros z v E;exact(All _ _ _ _ _ A L _ _ _ Body E).
Qed.
Import QOJ QaN QaO.
Theorem Ydtd {F} root(start:state 64 F)frame special mark allow q u p s:
code start=Yi ->(forall p,special p=true ->YdtZ root start(fun st=>holds frame(memory st))p) ->YlC root start(fun st=>holds frame(memory st))allow ->
caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->
lreach root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply lrs;[exact At|apply l_dec;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head&Rest);apply(IHTrail Rest);[eapply lrs;[exact At|apply l_seqr;assumption]|].
exact(Y2x root start _ C special allow Calls Special
a Head s mid None(lrs _ _ _ _ _ _ At(l_seql _ _ _))H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+eapply lrs;[exact At|eapply l_cont;eassumption].
+exact(Calls _ _ _ _ _ _ _ At(conj eq_refl eq_refl)Allowed H0 mid v H1 Held).
Qed.
End QeA.

Module QanM.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag QcD QJ QT QN.
Open Scope N_scope.
Import Qaf QfF Qeu Qao Qa2.
Import string.
Import Ast.
Import QeA QOJ QaN QtS QmY Qafn Qb5 QSC Qak.
Theorem Ydte {F} root(start:state 64 F)(P:state 64 F->Prop)special mark allow q u p s:
code start=Yi ->(forall p,special p=true ->YdtZ root start P p) ->YlC root start P allow ->
caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->
lreach root start p s ->P(Yl s) ->P(Yl u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply lrs;[exact At|apply l_dec;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head&Rest);apply(IHTrail Rest);[eapply lrs;[exact At|apply l_seqr;assumption]|].
exact(Y2x root start _ C special allow Calls Special
a Head s mid None(lrs _ _ _ _ _ _ At(l_seql _ _ _))H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+eapply lrs;[exact At|eapply l_cont;eassumption].
+exact(Calls _ _ _ _ _ _ _ At(conj eq_refl eq_refl)Allowed H0 mid v H1 Held).
Qed.

Definition Ydtf f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";"decode_transaction";
"process_transaction";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit"]).
Definition Ydtg(p:prog 64):=match p with Assign Global key _=>bool_decide(key=strlit "bal_index")|_=>false end.
Definition Ydth:=YuS(strlit "root").


Definition Ydti:=Eval vm_compute in match first_mark_before_call Ydth(strlit "compute_state_root")YaV with Some p=>p|None=>Skip end.
End QanM.

Module QanN.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag QcD QJ QT QN.
Open Scope N_scope.
Import Qaf QfF Qeu Qao Qa2.
Import string.
Import Ast.
Import QeA QOJ QaN QtS QmY Qafn Qb5 QSC Qak QanM Qdw QOG Qdb Qay Qam Qab QQ.
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation system:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Ydtj {F}(en caller:state 64 F)site args:
mapped en ->lreach block en site caller ->YN site(strlit "compute_state_root")args ->
exists b sys before,
reached block en YaV b/\reached YaV b system sys/\
caller_path Ydth Ydti before YaV b/\lreach Ydti before site caller.
Proof.
intros M At Here.
destruct(Yyh YIh(strlit "compute_state_root")block YaV en caller site args eq_refl At Here)as(b&Prefix&Rest).
pose proof(Yac _ _ _ _(YCp _ _ _ _ _ Prefix))as Beacon.
destruct(Yyh Ydth(strlit "compute_state_root")YaV Ydti b caller site args eq_refl Rest Here)as(before&Trail&End).
pose proof Trail as Copy;rewrite(proj1 beacon_call_shape)in Copy.
inversion Copy;subst;try discriminate.
match goal with Run:evaluate(Yj2,b)=(None,?mid) |- _=>rewrite(proj2 beacon_call_shape)in Run;
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_)end.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(system,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ Beacon)Fn Look)as ->.
exists b,(set_locals ls(dec_clock b)),before;split;[exact Beacon|split;[|exact(conj Trail End)]].
rewrite(proj1 beacon_call_shape);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
rewrite(proj2 beacon_call_shape);apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YkC;eassumption]].
Qed.
End QanN.

Module QanO.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QanL Qalc Qan1 Qel QdZ QoL QcH QamM QbN QQ QoX QbJ Qdn.
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation mark:=QanL.YdtW.
Local Abbreviation target:=(invokes_name(strlit "compute_state_root")).
Definition Ydtk:=Eval vm_compute in List.hd Skip(List.filter mark(subs block)).
Local Definition following:=match Ydtk with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Definition Ydtl:prog 64:=Call(Some(None,None))(strlit "compute_state_root")[Var Local(strlit "root")].
Local Example allocation_scan:inside_mark mark target block=true/\List.filter mark(subs block)=[Ydtk] /\
allcalls(strlit "compute_state_root")following=[].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ydtm {F}(before caller:state 64 F)p args body ls rt:
mapped before ->lreach Ydtk before p caller ->YN p(strlit "compute_state_root")args ->
QJ.entry_call caller(strlit "compute_state_root")args body ls rt ->
exists upper,Yo before upper/\
let entry:=set_locals ls(dec_clock caller)in
body=replay/\Ya entry(strlit "out")upper/\Yo entry(Yab upper(n2w 32)) /\
memory entry=memory before/\memaddrs entry=memaddrs before/\be entry=be before/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n Yz ->w2n upper+32<=w2n(Yab upper(n2w 32))) /\w2n(Yab upper(n2w 32))<=w2n Yz.
Proof.
intros M Path Here Enter.
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq Ydtl following))before p caller)in Path.
destruct(YmY _ _ _ _ _ _ _ _ Path)as[(-> &_)|(pc&al&ar&value&last&Allocation&Run&_&Tail)];[discriminate(proj1 Here)|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> &_)|[Direct|(mid&_&After)]];[contradiction Here| |].
2:{ pose proof(YfB _ _ _ _ _ _ After Here)as Bad;rewrite(proj2(proj2 allocation_scan))in Bad;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(-> & ->)|(q&u&E&_)];[|inversion E].
destruct Here as[_<-].
pose proof(proj1 M)as Code.
destruct(Ydh before _ _ pc al ar _ _ _ 0%nat _ _ Code Allocation ProofBatch0064.QamM.alloc_decl eq_refl eq_refl)
as(bytes& -> &Eq&Narg).
change(Some(ValWord(n2w 32))=Some(ValWord bytes))in Eq;injection Eq as<-.
destruct(YdT(set_locals al(dec_clock before))last _ value Code Narg Run)
as(upper&Hp&Grow&Lim& -> &Mem&G).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
match type of Enter with QJ.entry_call ?st _ _ _ _ _=>set(callstate:=st)in*end.
assert(C:code callstate=Yi)by(exact(proj1(YQ _ _ _ _ Run M))).
destruct(Ydh callstate _ _ body ls rt _ _ _ 0%nat _ _ C Enter QanL.replay_output_decl eq_refl eq_refl)
as(ptr& -> &Local&Out).
change(FLOOKUP(locals callstate)(strlit "root")=Some(ValWord ptr))in Local;unfold callstate in Local;cbn[set_var set_locals locals]in Local;try rewrite FLOOKUP_UPDATE in Local;injection Local as<-.
exists upper;split;[exact Hp|split;[reflexivity|split;[exact Out|split;[|split;[exact Mem|split;[exact D|split;[exact Byte|split;[|exact(conj Grow Lim)]]]]]]]].
- unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(Yab upper(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intros k Diff;change(FLOOKUP(globals last)k=FLOOKUP(globals before)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.
End QanO.

Module QanP.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QanO QanL Qaej Qaem Qck QPt QdZ QcR.
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition shape(p:prog 64):bool:=match p with
DecCall _ _ f _(DecCall _ _ g _ _)=>bool_decide(f=strlit "htab_copy") &&bool_decide(g=strlit "htab_new")|_=>false end.
Local Definition named(f:funname):=bool_decide(f=strlit "compute_state_root").
Local Example origin_checked:
forallb(YqF shape named)(functions guestAst)=true/\
forallb(YaG(YhU shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\
YdQS(strlit "compute_state_root")=[strlit "execute_block"].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst.
Theorem Ydtn {F}(start entry:state 64 F):
code start=Yi ->reached QG.entry_call start replay entry ->
exists en site caller args ls rt,reached QG.entry_call start block en/\lreach block en site caller/\
YN site(strlit "compute_state_root")args/\QJ.entry_call caller(strlit "compute_state_root")args replay ls rt/\entry=set_locals ls(dec_clock caller).
Proof.
intros C At;destruct origin_checked as(D&Parents&Names).
destruct(Yf8 shape(fun _=>false)named D Parents QG.entry_call start entry replay C eq_refl eq_refl At eq_refl)
as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(YM2 _ _ _ _ Path)as[Local|(p&s&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(YfB _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YP _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
pose proof(YbK _ _ _ _ _ _ _ _ _ Earlier Call Act)as Visited.
pose proof(YfB _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdQT(functions guestAst)name params pc r(strlit "compute_state_root")args DF A)as Owner.
change(List.In name(YdQS(strlit "compute_state_root")))in Owner;rewrite Names in Owner;destruct Owner as[<-|[]].
rewrite(proj2 ProofBatch0060.QPt.declarations)in Decl;injection Decl as _<- _.
exists(set_locals bindings(dec_clock s)),q,u,args,ls,sh;auto.
Qed.
End QanP.

Module QanQ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QanL Qalc Qan1 Qel QdZ QoL QcH QamM QbN QQ QoX QbJ Qdn QtS QanM QanN Qb5 QSC QanP QOJ QaN QeA QmY QanO.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation system:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Ydto {F}(start entry:state 64 F)(P:state 64 F->Prop):
mapped start ->reached QG.entry_call start replay entry ->
(forall b sys,reached QG.entry_call start YaV b ->reached YaV b system sys ->P(Yl b)) ->
(forall b,reached QG.entry_call start YaV b ->forall p,Ydtg p=true ->
YdtZ YaV b P p) ->
(forall b,reached QG.entry_call start YaV b ->YlC YaV b P Ydtf) ->
exists before upper,P(Yl before) /\Yo before upper/\Ya entry(strlit "out")upper/\
Yo entry(Yab upper(n2w 32)) /\memory entry=memory before/\memaddrs entry=memaddrs before/\be entry=be before/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n Yz ->w2n upper+32<=w2n(Yab upper(n2w 32))) /\w2n(Yab upper(n2w 32))<=w2n Yz.
Proof.
intros M Visit Seed Index Calls.
destruct(Ydtn start entry(proj1 M)Visit)as(en&p&caller&args&ls&rt&Block&At&Here&Enter& ->).
destruct(Ydtj en caller p args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before&Beacon&First&Prefix&End).
pose proof(Yn _ _ _ _ _ _ Block Beacon)as Global.
pose proof(YCp _ _ _ _ _ Prefix)as Path.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Path)))as Before.
assert(Checked:contextual_prefix_check Ydtg Ydth Ydtf YaV=true)by(vm_compute;reflexivity).
pose proof(Ydte YaV b P Ydtg Ydth Ydtf _ _ _ _
(YP _ _(proj1 M)_ _ Global)(Index b Global)(Calls b Global)Prefix Checked(lr0 _ _)(Seed b sys Global First))as Held.
destruct(Ydtm before caller p args replay ls rt Before End Here Enter)as(upper&Hp&_&Facts).
exists before,upper;exact(conj Held(conj Hp Facts)).
Qed.
End QanQ.

Module QanR.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Definition Y2q {F}(start before:state 64 F)upper ws lo hi bs storage:Prop:=
w2n upper<=w2n Yz/\w2n YG<=lo/\w2n YG+16<=hi/\hi<=w2n ws/\w2n ws+8<=w2n upper/\
FLOOKUP(globals before)(strlit "ws")=Some(ValWord ws) /\You start before ws lo hi/\
FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=w2n upper/\YcG before bs/\
Yan before bs 32(Yx storage) /\Ybe before upper storage/\Yau storage=20/\hi<=w2n(Yx storage).
End QanR.

Module QanS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas QanP QanO QT QJ Qaf QU QG QQ Qcp Qaki Qaks QY Qad Qan1 QanR.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Ydtp {F}(start s entry:state 64 F)upper:
Yo s upper ->Ya entry(strlit "out")upper ->Yo entry(Yab upper(n2w 32)) ->
memory entry=memory s ->memaddrs entry=memaddrs s ->be entry=be s ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals s)k) ->
(w2n upper<=w2n Yz ->w2n upper+32<=w2n(Yab upper(n2w 32))) ->w2n(Yab upper(n2w 32))<=w2n Yz ->
(exists ws lo hi bs storage,Y2q start s upper ws lo hi bs storage) ->
exists ws lo hi bs storage upper cache,Yo entry cache/\aligned 3 cache/\w2n cache<=w2n Yz/\
Ya entry(strlit "out")upper/\YNJ entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache/\Y2q start entry upper ws lo hi bs storage.
Proof.
intros H Out Hp Mem D Byte Globals Grow Cap(ws&lo&hi&bs&storage&Lim&Floor&Room&Hi&Fit&Ws&Layout&Bs&BsFit&Index&Slot&Ready&Width&Low).
specialize(Grow Lim);set(cache:=Yab upper(n2w 32))in*.
exists ws,lo,hi,bs,storage,upper,cache;split;[exact Hp|split;[apply aligned_align|split;[exact Cap|split;[exact Out|split;[exists upper;split;[exact Out|lia]|split;[exact Grow|]]]]]].
unfold Y2q;split;[exact Lim|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[rewrite Globals by discriminate;exact Ws|split;[exact(YLK start s entry ws lo hi Layout D Byte ltac:(now rewrite Mem)ltac:(intros;now rewrite Mem))|]].
split;[rewrite Globals by discriminate;exact Bs|split;[exact BsFit|]].
assert(Slots:forall off tab,Yan s bs off tab ->Yan entry bs off tab).
{ intros off tab(Dom&V);split;[now rewrite D|unfold Yj in*;now rewrite Mem]. }
split.
- destruct Index as(old&row&Old&Field&Row&Size);unfold Yo in H,Old;rewrite H in Old;injection Old as<-.
exists cache,row;split;[exact Hp|split;[exact(Slots _ _ Field)|split;[|exact Size]]].
exact(YdhT entry upper cache row(YhG s entry upper row Mem D Byte Row)ltac:(lia)).
- exact(conj(Slots _ _ Slot)(conj(Ydi2 s entry upper storage Ready D Byte Mem)(conj Width Low))).
Qed.
End QanS.

Module QanT.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Import QanR QlS Qcp Qad QY QU.
Definition Ydtq {F}(start s:state 64 F):Prop:=exists hp ws lo hi bs storage,
Yo s hp/\Y2q start s hp ws lo hi bs storage.
Lemma Ydtr {F}(start s t:state 64 F):
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
(forall key,key<>strlit "bal_index" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
Ydtq start s ->Ydtq start t.
Proof.
intros M D B G(hp&ws&lo&hi&bs&storage&H&Limit&Floor&Room&Hi&Fit&Ws&Layout&Bs&BsFit&Index&Slot&Ready&Width&Bound).
assert(Heap:forall top,Yo s top ->Yo t top)by(intros top;unfold Yo;rewrite G by discriminate;auto).
assert(Slots:forall off tab,Yan s bs off tab ->Yan t bs off tab).
{ intros off tab(Dom&V);split;[now rewrite D|unfold Yj in*;now rewrite M]. }
exists hp,ws,lo,hi,bs,storage;split;[exact(Heap _ H)|].
unfold Y2q;split;[exact Limit|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[rewrite G by discriminate;exact Ws|split;[exact(YLK start s t ws lo hi Layout D B ltac:(now rewrite M)ltac:(intros;now rewrite M))|]].
assert(NewReady:Ybe t hp storage).
{ destruct Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yly s t hp hp _ _ _(table_lanes storage)_ Content(N.le_refl _)W eq_refl D B);intros;now rewrite M. }
split;[rewrite G by discriminate;exact Bs|split;[exact BsFit|split;[|exact(conj(Slots _ _ Slot)(conj NewReady(conj Width Bound)))]]].
destruct Index as(top&row&Old&Field&Rep&Size);exists top,row;exact(conj(Heap _ Old)(conj(Slots _ _ Field)(conj(YhG s t top row M D B Rep)Size))).
Qed.
Lemma Ydts {F}(start s t:state 64 F)e r:
evaluate(Assign Global(strlit "bal_index")e,s)=(r,t) ->Ydtq start s ->Ydtq start t.
Proof.
intros E Own;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;try exact Own.
lazymatch goal with|- Ydtq _ ?fin=>apply(Ydtr start s fin eq_refl eq_refl eq_refl);[|exact Own]end.
intros key Ne;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ydtt {F}(start s t:state 64 F):
Yl t=Yl s ->Ydtq start s ->Ydtq start t.
Proof.
intros E;apply(Ydtr start s t(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
intros key _;change(FLOOKUP(globals(Yl t))key=FLOOKUP(globals(Yl s))key);now rewrite E.
Qed.
End QanT.

Module QanU.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Import QanR QlS Qcp Qad QY QU Qbj QjI QanT QeP Qa5 Qaq QZ.
Lemma Ydtu {F}(s t:state 64 F)hp row:
Ybe s hp row ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
forall b n a,YZ row b n ->YB b n a ->memory t a=memory s a.
Proof.
intros(Base&Width&Wide&Content)Old b n a Seg Cell.
destruct(YcA s hp _ _ _ _ Content Base Wide b n Seg)as(_&_&Top).
apply Old;unfold YB in Cell;lia.
Qed.
Theorem Ydtv {F}(start s t:state 64 F)old next:
Yo s old ->Yo t next ->w2n old<=w2n next ->w2n next<=w2n Yz ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n old ->memory t a=memory s a) ->
Ydtq start s ->Ydtq start t.
Proof.
intros H N Grow Max D Byte W B Old(hp&ws&lo&hi&bs&storage&Ptr&Lim&Floor&Room&Hi&Fit&Ws&Layout&Bs&BsFit&Index&Slot&Ready&Width&Low).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Slots:forall off tab,off+8<=80 ->Yan s bs off tab ->Yan t bs off tab).
{ intros off tab Bound(Dom&V);split;[now rewrite D|unfold Yj in*;rewrite Old;[exact V|rewrite Yq by(pose proof(w2n_lt old);lia);lia]]. }
assert(Rows:forall row,YaP s old row ->YaP t next row).
{ intros row R;apply(Yqr t old next row Grow);apply(Yep s t old row R D Byte);exact(Ydtu s t old row(proj1 R)Old). }
exists next,ws,lo,hi,bs,storage;split;[exact N|]. unfold Y2q.
split;[exact Max|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[lia|]]]]].
split;[now rewrite W|split;[exact(YLK start s t ws lo hi Layout D Byte(Old ws Fit)ltac:(intros a L U;apply Old;lia))|]].
split;[now rewrite B|split;[lia|split]].
- destruct Index as(top&row&Hp&Field&Rep&Size);unfold Yo in Hp;rewrite H in Hp;injection Hp as<-.
exists next,row;exact(conj N(conj(Slots 72 _ ltac:(lia)Field)(conj(Rows row Rep)Size))).
- split;[exact(Slots 32 _ ltac:(lia)Slot)|split;[|exact(conj Width Low)]].
pose proof(Ydtu s t old storage Ready Old)as Equal.
destruct Ready as(Base&Wd&Wide&Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
exact(Yly s t old next _ _ _(table_lanes storage)_ Content Grow Wd eq_refl D Byte Equal).
Qed.
End QanU.

Module QanV.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagq Qago Qb5 QG QN QT QJ Qaf Qao Qa2 Qab QQ Qcn Qde Qai Qcz QkH QaS QaO Qad QcG QcY Qeq Qax Qeu Qac Qan Qc1 Qam Qau Qaj QbH Qiq QfM Qav Qae QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QanU QanT Qah Qm1 QaYG Qa9 QkH Qagr.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Import Ql3 QiY Qdx QfO Qft Qgi Qlm Qcv QbN Qagz Qagy QmP Qcs.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Lemma Ydtw {F}(p:prog 64)(s t:state 64 F)low ret:
code s=Yi ->YjS[]p=true ->YhI p=true ->excludes_site YlQ Yl2 p=true ->
YaJ low(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdM p s low 0).
{ apply(YbdP p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdI p s lower(Yks low)C(YZL p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YbdF p s 0(Yks low)C(YZL p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.
Theorem Ydtx {F}(start s t:state 64 F)ret:
mapped s ->Y8 s ->evaluate(decode,s)=(Some(panSem.Return ret),t) ->
Ydtq start s ->Ydtq start t.
Proof.
intros M(hp&fp&sp&Ptr&Ord)Run Own.
assert(Cap:w2n hp<=w2n Yz)by exact(proj1(proj2 Ord)).
destruct(Ydtw decode s t(w2n hp)ret(proj1 M)eq_refl eq_refl eq_refl
ltac:(exists hp;exact(conj(proj1 Ptr)(conj(N.le_refl _)Cap)))Run)as(next&Pn&Grow&Max).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
exact(Ydtv start s t hp next(proj1 Ptr)Pn Grow Max D Byte
(Yap(strlit "ws")Ynj(proj1 decoder_keeps_ws)(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)
(Yap(strlit "bs")Ydj(proj2(proj2 fresh_call_visible))(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)
(fun a Low=>YdYA s t hp fp sp a ret M Ptr Ord Low Run)Own).
Qed.
End QanV.

Module QanW.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagq Qago Qb5 QG QN QT QJ Qaf Qao Qa2 Qab QQ Qcn Qde Qai Qcz QkH QaS QaO Qad QcG QcY Qeq Qax Qeu Qac Qan Qc1 Qam Qau Qaj QbH Qiq QfM Qav Qae QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QanU QanT Qah Qm1 QaYG Qa9 QkH Qagr.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Lemma Ydty {F}(start s t:state 64 F)ret:
mapped s ->Y8 s ->evaluate(fresh,s)=(Some(panSem.Return ret),t) ->
Ydtq start s ->Ydtq start t.
Proof.
intros M(hp&fp&sp&Ptr&Ord)Run Own.
pose proof(YbDK s t ret(n2w 0)M Run hp fp sp Ptr Ord ltac:(pose proof(proj1 Ord);change(w2n(n2w 0:word 64))with 0;assert(8<=sourceBase)by(vm_compute;discriminate);lia))as(next&Pn&On&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Ydtv start s t hp next(proj1 Ptr)(proj1 Pn)Grow ltac:(change(w2n Yz)with 2952790016;exact(proj1(proj2 On)))D Byte);[| | |exact Own].
- exact(Yap(strlit "ws")Ynj(proj1 decoder_keeps_ws)(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yap(strlit "bs")Ydj(proj2(proj2 fresh_call_visible))(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Low;destruct(YbDK s t ret a M Run hp fp sp Ptr Ord Low)as(q&_&_&_&Equal);exact Equal.
Qed.
End QanW.

Module QanX.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu QfF Qac Q9b QlH QN QJ QanM QeA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint returning_frame_reader(depth:nat)f:bool:=
if bool_decide(f=strlit "trap_with")then true else match depth with
|O=>false|S d=>match FLOOKUP Yi f with
|Some(_, (p,_))=>checked_frame_control YOi(returning_frame_reader d)p|None=>false end end.
Lemma Ydtz {F} root(start:state 64 F)P depth:
code start=Yi ->Yxc root start P(returning_frame_reader depth).
Proof.
intros C;induction depth as[|d IH];intros f vs p ls rt Safe L;cbn[returning_frame_reader]in Safe;
destruct(bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply bool_decide_spec in Leaf;subst f;unfold lookup_code in L;rewrite YMR in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t ret R Run;exact(False_rect _(YOS _ _ _ Run)).
- discriminate Safe.
- destruct(FLOOKUP Yi f)as[[args[b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
intros s t ret R Run;exact(YLm root start P C YOi(returning_frame_reader d)IH(YcsO root start P)b Safe s t _ R Run Logic.I).
Qed.
Definition Ydu0 f:=Ydtf f&&negb(returning_frame_reader 8 f).
Example validation_preserves_block_state:returning_frame_reader 8(strlit "validate_block_access_list_gas_limit")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydu1 {F} root(start:state 64 F)P:
code start=Yi ->YlC root start P Ydu0 ->YlC root start P Ydtf.
Proof.
intros C Other site caller f args body ls rt At Here Mark Enter.
destruct(returning_frame_reader 8 f)eqn:Pure.
- exact(Ydtc root start P _ site caller f args body ls rt C(Ydtz root start P 8 C)At Here Pure Enter).
- exact(Other site caller f args body ls rt At Here ltac:(unfold Ydu0;now rewrite Mark,Pure)Enter).
Qed.
End QanX.

Module QanY.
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
Import Qagq Qago Qb5 QG QN QT QJ Qaf Qao Qa2 Qab QQ Qcn Qde Qai Qcz QkH QaS QaO Qad QcG QcY Qeq Qax Qeu Qac Qan Qc1 Qam Qau Qaj QbH Qiq QfM Qav Qae QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QanU QanT Qah Qm1 QaYG Qa9 QkH Qagr.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Import QcR QanW QanX QeA QanM QG6.


Definition Ydu2 f:=Ydu0 f&&negb(bool_decide(f=strlit "state_fresh_tx")).
End QanY.

Module QanZ.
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
Import Qagq Qago Qb5 QG QN QT QJ Qaf Qao Qa2 Qab QQ Qcn Qde Qai Qcz QkH QaS QaO Qad QcG QcY Qeq Qax Qeu Qac Qan Qc1 Qam Qau Qaj QbH Qiq QfM Qav Qae QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QanU QanT Qah Qm1 QaYG Qa9 QkH Qagr.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import QanV QanY Qagz QcR QanW QanX QeA QanM QG6.


Definition Ydu3 f:=Ydu2 f&&negb(bool_decide(f=strlit "decode_transaction")).
End QanZ.

Module Qana.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Definition Ydu4 {F}(s:state 64 F)(ws bs:word 64)storage:Prop:=
w2n ws+8<=w2n bs/\w2n bs+80<=w2n(Yx storage) /\
forall tab,Yan s bs 72 tab ->w2n bs+80<=w2n tab.
End Qana.

Module Qanb.
Import QiY QfM.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Ydu5 {F} primary secondary protect(s t:state 64 F):
Yl t=Yl s ->YzB primary secondary protect s ->YzB primary secondary protect t.
Proof.
intros Frame(hp&a&b&H&L&A&B&X&Y&R&Q&Apart&P).
exists hp,a,b;split;[unfold Yo;rewrite(f_equal(@globals 64 F)Frame:globals t=globals s);exact H|].
exact(conj L(conj A(conj B(conj X(conj Y(conj(Yh3 s t hp a Frame R)(conj(Yh3 s t hp b Frame Q)(conj Apart P)))))))).
Qed.
Lemma Ydu6 {F}(s t:state 64 F)primary secondary protect f args pc ls rt ret:
mapped s ->YdiT f=true ->YzB primary secondary protect s ->QJ.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YzB primary secondary protect t.
Proof.
intros M A(hp&a&b&H&L&X&Y&Sa&Sb&R&Q&Apart&P)(vs&_&Lookup&_)Run;rewrite(proj1 M)in Lookup.
destruct(YdiW s t f vs pc ls rt hp ret A M H L Lookup Run)as((top&Ptr&Grow&Limit) &Old).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
exists top,a,b;split;[exact Ptr|split;[exact Limit|split;[exact X|split;[exact Y|split;[exact Sa|split;[exact Sb|split;[exact(Ydig s t hp a top R Grow D Byte Old)|split;[exact(Ydig s t hp b top Q Grow D Byte Old)|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply YdtI;eassumption.
Qed.
Definition Ydu7(p:prog 64):=match p with Call _ f(Var Local m::_)=>
bool_decide(f=strlit "htab_set") &&bool_decide(m=strlit "new_roots")|_=>false end.
Local Example roots_heap_checked:forallb(YaG Ydu7 writer_family)(functions guestAst)=true/\
forallb(YaG Ydu7 Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ydu8 name k v:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local name;k;v].
Lemma Ydu9 {F}(start caller t:state 64 F)primary secondary protect name k v pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Ydu8 name k v)caller ->
(name=strlit "cache" \/name=strlit "new_roots") ->Ya caller name primary ->YzB primary secondary protect caller ->
(forall key,eval caller k=Some(ValWord key) ->w2n key+20+7<=w2n primary) ->
QJ.entry_call caller(strlit "htab_set")[Var Local name;k;v]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
YzB primary secondary protect t/\forall a,protect a ->memory t a=memory caller a.
Proof.
intros M B At Names Table Pair Fit Enter Run.
pose proof(path_mapped _ _ _ _ M At)as Mc.
assert(Al:forall hp,Yo caller hp ->aligned 3 hp).
{ intros hp H;destruct Names as[->| ->].
- destruct QanE.cache_heap_checked as(W&I).
destruct(YBN _ W I eq_refl eq_refl eq_refl start caller(Ydu8(strlit "cache")k v)M B eq_refl At)as(old&Ptr&_&_&A).
unfold Yo in H;rewrite H in Ptr;now injection Ptr as<-.
- destruct roots_heap_checked as(W&I).
destruct(YBN _ W I eq_refl eq_refl eq_refl start caller(Ydu8(strlit "new_roots")k v)M B eq_refl At)as(old&Ptr&_&_&A).
unfold Yo in H;rewrite H in Ptr;now injection Ptr as<-. }
set(args:=[Var Local name;k;v]:list(exp 64))in*.
destruct(Ydh caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Mc)Enter QanE.table_decl eq_refl eq_refl)
as(tab& -> &Eq&T);change(Ya caller name tab)in Eq;unfold Ya in Eq,Table;rewrite Table in Eq;injection Eq as<-.
destruct(Ydh caller _ args _ ls rt _ _ _ 1%nat _ _(proj1 Mc)Enter QanE.table_decl eq_refl eq_refl)as(key&_&Ev&K).
destruct(Ydh caller _ args _ ls rt _ _ _ 2%nat _ _(proj1 Mc)Enter QanE.table_decl eq_refl eq_refl)as(value&_&_&V).
set(en:=set_locals ls(dec_clock caller))in*.
exact(YdtJ en t primary secondary protect key value ret(Ydu5 _ _ _ caller en eq_refl Pair)Al(Fit key Ev)Mc T K V Run).
Qed.
End Qanb.

Module Qanc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaWQ QaD Qag Qaf QJ Qakz Qaa QN QaVG Qam.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Abbreviation Ydrw:=(Yh guestFn_cache_get_root).

Local Definition read_cached_root:prog 64:=
DecCall(strlit "r")One(strlit "ws_storage_root_of")[loc "addr"](panLang.Return(loc "r")).
Local Definition cache_root_tail:prog 64:=
Seq(If(Cmp Equal(loc "has")(Const(n2w 0)))(panLang.Return(Var Global(strlit "empty_trie_root")))Skip)read_cached_root.

Local Example storage_root_frame_shape:
YckL=DecCall(strlit "a")One(strlit "ws_get_account_optional")[loc "addr"]YckN.
Proof. reflexivity. Qed.

Local Example cache_root_frame_shape:
Ydrw=DecCall(strlit "has")One(strlit "htab_has")[loc "cache";loc "addr"]cache_root_tail.
Proof. reflexivity. Qed.

Local Example storage_frame_decls:
FLOOKUP Yi(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(YFr,One)) /\
FLOOKUP Yi(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(YckL,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma YduA {F}(s t:state 64 F)p r:
Ylx(fun _=>false)p=true ->code s=Yi ->
evaluate(p,s)=(r,t) ->Yy t=Yy s.
Proof.
intros Checked Code Run.
exact(Yf5(fun _=>false)ltac:(intros f No;discriminate No)p Checked s t r Code Run).
Qed.

Definition optional_account_frame {F}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop):Prop:=
forall en fin ret,reached root start YFr en ->
evaluate(YFr,en)=(Some(panSem.Return ret),fin) ->P en ->P fin.

Theorem YduB {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=Yi ->
(forall a b,Yy b=Yy a ->P a ->P b) ->
optional_account_frame YckL s P ->
P s ->evaluate(YckL,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite storage_root_frame_shape in Run.
destruct(YQ1 _ _ _ _ _ YckL s s t ret
ltac:(rewrite<-storage_root_frame_shape;apply reached_root)Run)
as(vs&body&ls&rt&value&mid&last&_&Lookup&Enter&Body&Later&Tail& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ Code(proj1 storage_frame_decls)Lookup)as ->.
pose proof(Optional _ mid value Enter Body(Frame s(set_locals ls(dec_clock s))eq_refl Own))as Keep.
pose proof(YP _ _ Code _ _ Later)as C.
lazymatch type of Tail with evaluate(_,?next)=_=>set(z:=next)in*end.
pose proof(YduA z last YckN _ eq_refl C Tail)as Pure.
exact(Frame mid(YcQ s last(strlit "a"))Pure Keep).
Qed.

Theorem YduC {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=Yi ->
(forall a b,Yy b=Yy a ->P a ->P b) ->
optional_account_frame Ydrw s P ->
P s ->evaluate(Ydrw,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite cache_root_frame_shape in Run.
destruct(YQ1 _ _ _ _ _ Ydrw s s t ret
ltac:(rewrite<-cache_root_frame_shape;apply reached_root)Run)
as(vs&body&ls&rt&value&mid&last&_&Lookup&Enter&Body&Later&Tail& ->).
set(z:=set_var(strlit "has")value(set_locals(locals s)mid))in*.
pose proof(Ydid s mid(strlit "htab_has")vs body ls rt(Some(panSem.Return value))
Code eq_refl Lookup Body)as Read.
assert(OwnZ:P z)by(exact(Frame s z Read Own)).
assert(CodeZ:code z=Yi)by exact(YP _ _ Code _ _ Later).
unfold cache_root_tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(If ?guard ?left ?right,z)] =>
set(q:=If guard left right)in*end.
destruct(evaluate(q,z))as[[out|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(Frame z(YcQ s u(strlit "has"))
(YduA z u q _ eq_refl CodeZ Guard)OwnZ).
- assert(Next:reached Ydrw s read_cached_root u).
{ change(reached Ydrw s(Seq q read_cached_root)z)in Later.
exact(reached_child _ _ _ _ _ _ Later(seq_right_run _ _ _ _ Guard)). }
pose proof(YduA z u q _ eq_refl CodeZ Guard)as G.
pose proof(YP _ _ Code _ _ Next)as CodeU.
unfold read_cached_root in Tail.
destruct(YQ1 _ _ _ _ _ Ydrw s u last ret Next Tail)
as(vs' &callee&ls' &rt' &result&post&fin&_&L&At&Body' &Later' &Tail' & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ CodeU(proj2 storage_frame_decls)L)as ->.
set(inner:=set_locals ls'(dec_clock u))in*.
assert(Inner:P inner)by exact(Frame z inner G OwnZ).
assert(Local:optional_account_frame YckL inner P).
{ intros a b v Visit E OwnA;exact(Optional a b v(Yn _ _ _ _ _ _ At Visit)E OwnA). }
pose proof(YduB inner post result P CodeU Frame Local Inner Body')as Post.
lazymatch type of Tail' with evaluate(?phrase,?state)=_=>set(next:=state)in*end.
pose proof(YP _ _ Code _ _ Later')as CodeNext.
exact(Frame post(YcQ s(YcQ u fin(strlit "r"))(strlit "has"))
(YduA next fin(panLang.Return(loc "r"))_ eq_refl CodeNext Tail')Post).
Qed.
End Qanc.

Module Qand.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QcR QaU Qe8 QdW Qaf Qao QJ QhT Qanc Qaku Qaa QN Qa2 QaVG Qam.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Definition YduD f:bool:=
bool_decide(f=strlit "ws_get_account_optional") ||
bool_decide(f=strlit "ws_storage_root_of") ||
bool_decide(f=strlit "cache_get_root").

Local Example replay_optional_decl:
FLOOKUP Yi(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(YFr,One)) /\
YeH(strlit "ws_get_account_optional")=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example replay_storage_root_decl:
FLOOKUP Yi(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(YckL,One)) /\
YeH(strlit "ws_storage_root_of")=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example replay_cache_root_decl:
FLOOKUP Yi(strlit "cache_get_root")=
Some([(strlit "cache",One);(strlit "addr",One)],(Yh guestFn_cache_get_root,One)) /\
YeH(strlit "cache_get_root")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YduE {F}(en:state 64 F)ws hi p f args:
code en=Yi ->YduD f=true ->YN p f args ->
optional_account_frame replay_body en(YpR en ws hi) ->
Yhx replay_body en(YpR en ws hi)p f args.
Proof.
intros Code Reader Here Optional s body ls rt r t At Own Enter Run Flow.
pose proof(Yc2 _ _ _ _ Code At)as C.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here Enter)as Visit.
destruct Enter as(vs&Args&Lookup&Time).
assert(Enter:QJ.entry_call s f args body ls rt)by(exists vs;auto).
set(ready:=set_locals ls(dec_clock s))in*.
set(P:=YpR en ws hi)in*.
assert(In:P ready)by exact Own.
assert(Frame:forall a b,Qag.Yy b=Qag.Yy a ->P a ->P b)
by(intros a b Change Preserve;exact(YdiK en a b ws hi Change Preserve)).
unfold YduD in Reader;repeat rewrite orb_true_iff in Reader.
destruct Reader as[[Op|Storage]|Cache];apply bool_decide_spec in Op||apply bool_decide_spec in Storage||apply bool_decide_spec in Cache.
- subst f.
destruct(YcF s t _ _ _ _ _ r C(proj2 replay_optional_decl)Enter Run Flow)as(ret& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C(proj1 replay_optional_decl)Lookup)as ->.
exact(Optional ready t ret Visit Run In).
- subst f.
destruct(YcF s t _ _ _ _ _ r C(proj2 replay_storage_root_decl)Enter Run Flow)as(ret& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C(proj1 replay_storage_root_decl)Lookup)as ->.
refine(YduB ready t ret P C Frame _ In Run).
intros a b v Reached;exact(Optional a b v(Yn _ _ _ _ _ _ Visit Reached)).
- subst f.
destruct(YcF s t _ _ _ _ _ r C(proj2 replay_cache_root_decl)Enter Run Flow)as(ret& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C(proj1 replay_cache_root_decl)Lookup)as ->.
refine(YduC ready t ret P C Frame _ In Run).
intros a b v Reached;exact(Optional a b v(Yn _ _ _ _ _ _ Visit Reached)).
Qed.
End Qand.

Module Qane.
Import Qa5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanb QanB Qams QuS QaVG Qva QbI QbH Qai Qan QdE Qdy.
Lemma YduF {F}(s:state 64 F)hp row b n a:
Ybe s hp row ->YZ row b n ->YB b n a ->
w2n(Yx row)<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_)Seg Cell.
unfold YB in Cell;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcZ in*;lia.
Qed.
Lemma YduG {F}(s t:state 64 F)cache roots protect:
w2n cache<=w2n roots ->YzB cache roots protect s ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp,Yo s hp ->w2n hp<=w2n Yz ->w2n cache<=w2n hp ->
YpR s hp(w2n cache)t) ->YzB cache roots protect t.
Proof.
intros Order(hp&a&b&H&L&A&B&X&Y&R&Q&Apart&P)D Byte Preserve.
assert(End:w2n cache<=w2n hp).
{ destruct(proj1 R)as(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);rewrite<-A;lia. }
destruct(Preserve hp H L End)as((top&Ptr&Grow&Limit) &Words).
assert(Keep:forall row,YaP s hp row ->w2n cache<=w2n(Yx row) ->YaP t top row).
{ intros row Row Lo;apply(Ydif s t hp row top Row Grow D Byte).
intros base bytes addr Seg Cell;destruct(YduF s hp row base bytes addr(proj1 Row)Seg Cell);apply Words;lia. }
exists top,a,b;split;[exact Ptr|split;[exact Limit|split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[apply Keep;[exact R|rewrite A;lia]|split;[apply Keep;[exact Q|now rewrite B]|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply YdtI;eassumption.
Qed.
Theorem YduH {F}(start s t:state 64 F)cache roots protect ret:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start YFr s ->w2n YG<=w2n cache ->
(forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->
w2n cache<=w2n roots ->YzB cache roots protect s ->
evaluate(YFr,s)=(Some(panSem.Return ret),t) ->YzB cache roots protect t.
Proof.
intros M B Constants P S At Floor Scratch Order Own Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YduG s t cache roots protect Order Own D Byte).
intros hp H Lim End.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|split;lia]).
exact(YdtB true start s t hp(w2n cache)0(Some(panSem.Return ret))
M B Constants P S At Run(N.le_0_l _)Floor Scratch End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl))).
Qed.
Import Qand QcR Qam.
Theorem YduI {F}(start s t:state 64 F)cache roots protect p f args pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
w2n YG<=w2n cache ->
(forall ptr,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
w2n cache<=w2n roots ->YduD f=true ->reached QG.entry_call start p s ->
YN p f args ->YzB cache roots protect s ->QJ.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YzB cache roots protect t.
Proof.
intros M B Constants P S Floor Nib Order Read At Here Own Enter Run.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Enter as(vs&_&Lookup&_).
pose proof(YP _ _(proj1 M)_ _ At)as Code.
set(ready:=set_locals ls(dec_clock s))in*.
pose proof(Ydu5 cache roots protect s ready eq_refl Own)as Initial.
assert(Optional:optional_account_frame pc ready(YzB cache roots protect)).
{ intros a b v V E OwnA;exact(YduH start a b cache roots protect v M B Constants P S
(Yn _ _ _ _ _ _ Visit V)Floor Nib Order OwnA E). }
unfold YduD in Read;repeat rewrite orb_true_iff in Read.
destruct Read as[[N|N]|N];apply bool_decide_spec in N;subst f.
- pose proof(Yai _ _ _ _ _ _ _ _ _ Code(proj1 Qand.replay_optional_decl)Lookup)as ->.
exact(Optional ready t ret(reached_root _ _)Run Initial).
- pose proof(Yai _ _ _ _ _ _ _ _ _ Code(proj1 Qand.replay_storage_root_decl)Lookup)as ->.
exact(Ydry ready t ret _ Code(Ydu5 _ _ _)Optional Initial Run).
- pose proof(Yai _ _ _ _ _ _ _ _ _ Code(proj1 Qand.replay_cache_root_decl)Lookup)as ->.
exact(Ydrz ready t ret _ Code(Ydu5 _ _ _)Optional Initial Run).
Qed.
End Qane.

Module QuB.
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
Import QT QN QZ QaG QaK Qa0 QaB Qq4 QU QaYE QkZ Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import QPl.
Definition YduJ(p:prog 64):=forall F(s t:state 64 F)bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset ->w2n bs+80<dimword 64 ->
(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(p,s)=(None,t) ->
globals t=globals s/\ locals t=locals s/\ memory t a=memory s a.
Lemma YduK off e:56<=off<=64 ->
(forall F(s:state 64 F)offset,Ya s(strlit "offset")offset ->exists w,eval s e=Some(ValWord w)) ->
YduJ(panLang.Store(Ycw5 off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Limit Room Run.
assert(A:eval s(Ycw5 off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[Ycw5 eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w&V).
destruct(Ybj _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite Yq in E by lia;lia.
Qed.
Lemma YduL g p q:YduJ p ->YduJ q ->YduJ(If g p q).
Proof.
intros P Q F s t bs off a B O Limit Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YduM p q:YduJ p ->YduJ q ->YduJ(Seq p q).
Proof.
intros P Q F s t bs off a B O Limit Room Run;destruct(Ya4 _ _ _ _ Run)as(u&X&Y).
destruct(P _ s u bs off a B O Limit Room X)as(G&L&M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Limit Room Y)as(H&J&K).
split;[congruence|split;congruence].
Qed.
Lemma YduN:YduJ YcwA.
Proof.
apply YduL;[apply YduM|apply YduL].
- apply(YduK 56);[lia|intros;eexists;reflexivity].
- apply(YduK 64);[lia|intros;eexists;eassumption].
- apply(YduK 64);[lia|intros;eexists;eassumption].
- intros F s t bs offset a B O Limit Room Run;rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Lemma YWW {F}(s t:state 64 F)bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off ->w2n bs+80<dimword 64 ->
(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s/\ memory t a=memory s a.
Proof.
intros B O Limit Room Run.
destruct(YaD YcwA(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u&Stores&Tail).
destruct(YduN _ s u bs off a B O Limit Room Stores)as(G&L&M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-;auto.
Qed.
End QuB.

Module Qanf.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Import QanR QlS Qcp Qad QY QU Qbj QjI QanT QeP Qa5 Qaq QZ Qane QuB QT Qana.
Theorem YduO {F}(start s t:state 64 F)hp ws lo hi bs storage off ret:
Yo s hp ->Y2q start s hp ws lo hi bs storage ->Ydu4 s ws bs storage ->
Ya s(strlit "offset")off ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return ret),t) ->
Yo t hp/\Y2q start t hp ws lo hi bs storage/\Ydu4 t ws bs storage.
Proof.
intros Hp(Lim&Floor&Room&Hi&Fit&Ws&Layout&Bs&BsFit&Index&Slot&Ready&Width&Low)(Earlier&Storage&Idx)Offset Run.
assert(Extent:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
set(away:=fun a:word 64=>w2n a<w2n bs+56 \/w2n bs+72<=w2n a).
assert(Word:forall a,away a ->memory t a=memory s a)by(intros a Good;exact(proj2(YWW s t bs off a ret Bs Offset Extent Good Run))).
assert(G:globals t=globals s)by(exact(proj1(YWW s t bs off bs ret Bs Offset Extent ltac:(left;lia)Run))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Slots:forall i,i=32 \/i=72 ->forall tab,Yan t bs i tab<->Yan s bs i tab).
{ intros i Is tab;unfold Yan,Yj;rewrite D,Word;[reflexivity|unfold away;rewrite Yq by(destruct Is as[->| ->];lia);destruct Is as[->| ->];lia]. }
assert(Rows:forall row,Ybe s hp row ->w2n bs+80<=w2n(Yx row) ->
forall b n a,YZ row b n ->YB b n a ->memory t a=memory s a).
{ intros row R Bg b n a Seg Cell;apply Word;right;destruct(YduF s hp row b n a R Seg Cell);lia. }
assert(Heap:Yo t hp)by(unfold Yo;now rewrite G).
split;[exact Heap|split].
- unfold Y2q;split;[exact Lim|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[now rewrite G|split;[apply(YLK start s t ws lo hi Layout D Byte);[apply Word;left;lia|intros a _ End;apply Word;left;lia]|]].
split;[now rewrite G|split;[exact BsFit|split]].
+destruct Index as(top&row&Old&Field&Rep&Size);unfold Yo in Hp,Old;rewrite Hp in Old;injection Old as<-.
exists hp,row;split;[exact Heap|split;[now apply(Slots 72(or_intror eq_refl)_)|split;[|exact Size]]].
exact(Yep s t hp row Rep D Byte(Rows row(proj1 Rep)(Idx _ Field))).
+split;[now apply(Slots 32(or_introl eq_refl)_)|split;[|exact(conj Width Low)]].
pose proof(Rows storage Ready Storage)as Equal;destruct Ready as(Base&W&Wide&Content).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yly s t hp hp _ _ _(table_lanes storage)_ Content(N.le_refl _)W eq_refl D Byte Equal).
- split;[exact Earlier|split;[exact Storage|intros tab Ts;apply Idx;now apply(Slots 72(or_intror eq_refl)tab)]].
Qed.
End Qanf.

Module QjS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Import QanR QlS Qcp Qad QY QU Qbj QjI QanT QeP Qa5 Qaq QZ Qana Qanf QT.
Definition YduP {F}(s:state 64 F):Prop:=forall ws bs storage,
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
Yan s bs 32(Yx storage) ->Ydu4 s ws bs storage.
Definition YiN {F}(start s:state 64 F):=Ydtq start s/\YduP s.
Lemma YduQ {F}(s:state 64 F)ws bs storage:
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
Yan s bs 32(Yx storage) ->Ydu4 s ws bs storage ->YduP s.
Proof.
intros W B(_&S)(Early&St&Index)ws' bs' r W' B' (_&S').
rewrite W in W';injection W' as<-;rewrite B in B';injection B' as<-.
rewrite S in S';injection S' as Eq;unfold Ydu4;now rewrite<-Eq.
Qed.
Lemma YduR {F}(start s:state 64 F)hp ws lo hi bs storage:
Yo s hp ->Y2q start s hp ws lo hi bs storage ->Ydu4 s ws bs storage ->YiN start s.
Proof.
intros H Layout O;split;[exists hp,ws,lo,hi,bs,storage;exact(conj H Layout)|].
destruct Layout as(_&_&_&_&_&Ws&_&Bs&_&_&Slot&_).
exact(YduQ s ws bs storage Ws Bs Slot O).
Qed.
Theorem YduS {F}(start s t:state 64 F)off ret:
YiN start s ->Ya s(strlit "offset")off ->
evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return ret),t) ->YiN start t.
Proof.
intros((hp&ws&lo&hi&bs&r&H&Layout) &O)Arg E.
pose proof Layout as(_&_&_&_&_&Ws&_&Bs&_&_&Slot&_).
destruct(YduO start s t hp ws lo hi bs r off ret H Layout(O _ _ _ Ws Bs Slot)Arg E)as(Ht&L&Order).
exact(YduR start t hp ws lo hi bs r Ht L Order).
Qed.
End QjS.

Module Qang.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Import QanR QlS Qcp Qad QY QU Qbj QjI QanT QeP Qa5 Qaq QZ Qana Qanf QT QjS QanU.
Lemma YduT {F}(s t:state 64 F):
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall bs off tab,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->(off=32 \/off=72) ->
Yan t bs off tab ->Yan s bs off tab) ->YduP s ->YduP t.
Proof.
intros W B Slots O ws bs storage Ws Bs S;rewrite W in Ws;rewrite B in Bs.
destruct(O ws bs storage Ws Bs(Slots _ _ _ Bs(or_introl eq_refl)S))as(Early&St&Idx).
split;[exact Early|split;[exact St|intros tab T;exact(Idx tab(Slots _ _ _ Bs(or_intror eq_refl)T))]].
Qed.
Lemma YduU {F}(start s t:state 64 F)hp:
Yo s hp ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YiN start s ->Ydtq start t ->YiN start t.
Proof.
intros H D W B Old((p&ws&lo&hi&bs&r&Ptr&L) &O)Final;split;[exact Final|].
destruct L as(_&_&_&_&_&_&_&Bs&Fit&_).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
apply(YduT s t W B);[|exact O].
intros base off tab K Off(Dom&V);rewrite Bs in K;injection K as<-.
split;[now rewrite<-D|unfold Yj in*;rewrite Old in V;[exact V|rewrite Yq by(destruct Off as[->| ->];pose proof(w2n_lt hp);lia);destruct Off as[->| ->];lia]].
Qed.
Lemma Yth {F}(start s t:state 64 F):
Yl t=Yl s ->YiN start s ->YiN start t.
Proof.
intros E(L&O);split;[exact(Ydtt start s t E L)|].
apply(YduT s t);[rewrite(f_equal(@globals 64 F)E:globals t=globals s);reflexivity|
rewrite(f_equal(@globals 64 F)E:globals t=globals s);reflexivity| |exact O].
intros bs off tab _ _ T;change(Yan(Yl s)bs off tab);rewrite<-E;exact T.
Qed.

Lemma YduV {F}(start s t:state 64 F)e r:
evaluate(Assign Global(strlit "bal_index")e,s)=(r,t) ->YiN start s ->YiN start t.
Proof.
intros E(L&O);split;[exact(Ydts start s t e r E L)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;try exact O.
Qed.
End Qang.

Module Qanh.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagq Qago Qb5 QG QN QT QJ Qaf Qao Qa2 Qab QQ Qcn Qde Qai Qcz QkH QaS QaO Qad QcG QcY Qeq Qax Qeu Qac Qan Qc1 Qam Qau Qaj QbH Qiq QfM Qav Qae QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QanU QanT Qah Qm1 QaYG Qa9 QkH Qagr.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Import Ql3 QiY Qdx QfO Qft Qgi Qlm Qcv QbN Qagz Qagy QmP Qcs.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import QjS Qang QanV QanW.
Theorem YduW {F}(start s t:state 64 F)ret:
mapped s ->Y8 s ->evaluate(decode,s)=(Some(panSem.Return ret),t) ->
YiN start s ->YiN start t.
Proof.
intros M A Run Own;pose proof(Ydtx start s t ret M A Run(proj1 Own))as Live.
destruct A as(hp&fp&sp&Ptr&Ord).
apply(YduU start s t hp(proj1 Ptr)(proj1(evaluate_invariants _ _ _ _ Run)));[| | |exact Own|exact Live].
- exact(Yap(strlit "ws")Ynj(proj1 decoder_keeps_ws)(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yap(strlit "bs")Ydj(proj2(proj2 fresh_call_visible))(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(fun a Low=>YdYA s t hp fp sp a ret M Ptr Ord Low Run).
Qed.
Theorem YduX {F}(start s t:state 64 F)ret:
mapped s ->Y8 s ->evaluate(fresh,s)=(Some(panSem.Return ret),t) ->
YiN start s ->YiN start t.
Proof.
intros M A Run Own;pose proof(Ydty start s t ret M A Run(proj1 Own))as Live.
destruct A as(hp&fp&sp&Ptr&Ord).
apply(YduU start s t hp(proj1 Ptr)(proj1(evaluate_invariants _ _ _ _ Run)));[| | |exact Own|exact Live].
- exact(Yap(strlit "ws")Ynj(proj1 decoder_keeps_ws)(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yap(strlit "bs")Ydj(proj2(proj2 fresh_call_visible))(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Low;destruct(YbDK s t ret a M Run hp fp sp Ptr Ord Low)as(q&_&_&_&Equal);exact Equal.
Qed.
End Qanh.

Module QsH.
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
Import Qagq Qago Qb5 QG QN QT QJ Qaf Qao Qa2 Qab QQ Qcn Qde Qai Qcz QkH QaS QaO Qad QcG QcY Qeq Qax Qeu Qac Qan Qc1 Qam Qau Qaj QbH Qiq QfM Qav Qae QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QanU QanT Qah Qm1 QaYG Qa9 QkH Qagr.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import QanV QanY Qagz QcR QanW QanX QeA QanM QG6 QanZ Qanh QjS Qang QbJ.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(Yh guestFn_track_ancestor_access).
Definition YduY f:=QanZ.Ydu3 f&&negb(bool_decide(f=strlit "track_ancestor_access")).
Lemma YduZ {F}(start b:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->reached QG.entry_call start YaV b ->
YlC YaV b(YiN start)YduY ->
YlC YaV b(YiN start)Ydtf.
Proof.
intros M Base Prior Saved Outer Other;pose proof(YP _ _(proj1 M)_ _ Outer)as C.
apply(Ydu1 _ _ _ C).
intros p caller f args body ls rt At Here Mark Enter t ret Run Own.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
pose proof(YbK _ _ _ _ _ _ _ _ _ Site Here Enter)as Act.
pose proof(YP _ _(proj1 M)_ _ Site)as Code.
assert(Pre:YiN start(set_locals ls(dec_clock caller)))by exact(Yth start(Yl caller)(set_locals ls(dec_clock caller))eq_refl Own).
destruct(bool_decide(f=strlit "state_fresh_tx"))eqn:freshTest.
{ apply bool_decide_spec in freshTest;subst f;destruct Enter as(vs&_&Found&_).
assert(Decl:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(fresh,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Code Decl Found)as ->.
apply(Yth start t(Yl t)eq_refl).
apply(YduX start _ t ret(path_mapped _ _ _ _ M Act));[|exact Run|exact Pre].
destruct ProofBatch0061.Qagr.fresh_tx_exclusions as(A&I&W).
refine(YkR ProofBatch0061.Qagr.YdXq start _ fresh 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl Act(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(bool_decide(f=strlit "decode_transaction"))eqn:decodeTest.
{ apply bool_decide_spec in decodeTest;subst f;destruct Enter as(vs&_&Found&_).
assert(Decl:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decode,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Code Decl Found)as ->.
apply(Yth start t(Yl t)eq_refl).
apply(YduW start _ t ret(path_mapped _ _ _ _ M Act));[|exact Run|exact Pre].
destruct ProofBatch0061.Qagz.tx_decode_exclusions as(A&I&W).
refine(YkR ProofBatch0061.Qagz.YdYB start _ decode 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl Act(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(bool_decide(f=strlit "track_ancestor_access"))eqn:Anc.
{ apply bool_decide_spec in Anc;subst f;destruct Enter as(vs&_&Found&_).
assert(Decl:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(ancestor,One)))by(vm_compute;reflexivity).
rewrite Code in Found.
destruct(Yd1 _ _ _ _ _ _ _ _ Decl Found)as(off&_&Arg& ->).
apply(Yth start t(Yl t)eq_refl).
exact(YduS start _ t off ret Pre Arg Run). }
exact(Other p caller f args body ls rt At Here ltac:(unfold YduY,Ydu3,Ydu2;now rewrite Mark,freshTest,decodeTest,Anc)Enter t ret Run Own).
Qed.
End QsH.

Module Qani.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcL Qey QaNI QDc Qm1 QaNM Qch Qbr QaN Qe6 QlA QaB QbK Qav Qae Qad Qcb QaS QaNe Qa50 Qfd QfV QaH QJ Qac QQ QN QT Qah QZ Qas Qa5 Qab Qbh Qag QaK Qaa QY QbA.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Abbreviation root:=(Yh guestFn_state_init).

Definition Ydua:=
match root with Seq _ tail=>tail|_=>Skip end.

Lemma Ydub:
root=Seq(Ylk(strlit "ws")40)Ydua/\
prefix_target YcQr[]Ydua=Some root_binding.
Proof. split;reflexivity. Qed.

Local Lemma Yduc {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(YN7,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord hp).
Proof.
intros M H Limit Run.
destruct(YaD(Ylk(strlit "bs")80)YAZ
s t ret eq_refl Run)as(mid&Alloc&Fields).
destruct(Ysj s mid(strlit "bs")80 hp(proj1 M)H Limit eq_refl Alloc)
as(_&_&_&Globals).
pose proof(YQ _ _ _ _ Alloc M)as Mm.
rewrite(Yap _ _ block_state_unchanged_by_tables(YAZ,mid)(proj1 Mm)
ltac:(vm_compute;reflexivity)_ _ Fields).
change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord hp)).
rewrite Globals,FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem Ydud {F}(s t:state 64 F)ret:
mapped s ->Y8 s ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
exists hp ws bs item,Yo t hp/\w2n hp<=w2n Yz/\
sourceBase<=w2n ws/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Yo s ws/\YbU t hp ws item.
Proof.
intros M A Run;pose proof A as(ws&fp&sp&Ptr&Geo).
pose proof Geo as(Low&Limit&_).
destruct(YaD(Ylk(strlit "ws")40)Ydua
s t ret eq_refl Run)as(mid&Alloc&Tail).
destruct(Ysj s mid(strlit "ws")40 ws(proj1 M)(proj1 Ptr)Limit eq_refl Alloc)
as(Room&Top&Al&Globals).
set(next:=Yab ws(n2w 40))in*.
assert(H:Yo mid next)by(unfold Yo;rewrite Globals,!FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws))by(rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(YQ _ _ _ _ Alloc M)as Mm.
pose proof(Qa50.Yamf s mid M A Alloc)as Am.
destruct(YgF _ _ _ _(proj2 Ydub)_ mid mid t ret
(reached_root _ _)Tail)as(pre&last&Path&At&_&Decode).
destruct(YfH _ _ _ _ _ Path)as(cut&Cut&Data).
set(prefix:=before_mark YcQr Ydua)in Cut.
pose proof(f_equal snd Data)as G;change(globals cut=globals pre)in G.
assert(Ar:Y8 pre).
{ destruct(YvZ _ YcQt prefix ltac:(vm_compute;reflexivity)
mid cut _ Mm Am Cut Logic.I)as(h&f&p&Ps&O).
exists h,f,p;split;[unfold YaL in*;now rewrite<-G|exact O]. }
assert(Funded:YaJ(w2n ws+40)(globals pre)).
{ rewrite<-G.
exact(Y14 mid cut prefix _ _ ltac:(vm_compute;reflexivity)Mm
(ex_intro _ next(conj H(conj Room Top)))Cut(or_introl eq_refl)). }
assert(Placed:FLOOKUP(globals pre)(strlit "ws")=Some(ValWord ws)).
{ rewrite<-G, (Yap _ _ world_state_unchanged_by_tables
(before_mark YcQr Ydua,mid)(proj1 Mm)ltac:(vm_compute;reflexivity)_ _ Cut).
exact Ws. }
pose proof(path_mapped _ _ _ _ Mm At)as Mp.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Decode)
as(vs&body&ls&rt&rv&fin&end_&Args&Lookup&Enter&Get&Post&Initialise&End&_).
rewrite(proj1 Mp)in Lookup.
pose proof(YcQt(strlit "decode_witness_to_mpt")eq_refl
vs body ls rt Lookup(dec_clock pre)fin rv Mp Ar Get)as Af.
assert(Decl:FLOOKUP Yi(strlit "decode_witness_to_mpt")=
Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct Ar as(h&f&p&Arenas&Order).
destruct Funded as(h' &P&Bound&Max).
rewrite(proj1 Arenas)in P;injection P as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YcQe entry fin h f p rv Mp Arenas Order Get)as(upper&U&Ug&Um).
destruct Af as(tab&f' &p' &AP&O).
unfold Yo in U;rewrite(proj1 AP)in U;injection U as<-.
destruct O as(TabLow&TabMax&_&_&_&TabAl&_).
lazymatch type of Initialise with evaluate(_,?st)=_=>set(fields:=st)in*end.
change(evaluate(YcQU,fields)=(Some(panSem.Return ret),end_))in Initialise.
rewrite witness_cache_initializer_shape in Initialise.
set(install_root:=Store(YQm(strlit "ws")(n2w 24))(Var Local(strlit "root")))in Initialise.
destruct(YaD install_root YcnH fields end_ ret eq_refl Initialise)
as(cache&Store&RunCache).
destruct(Ybj _ _ _ _ Store)as(_&StoreG).
assert(CacheWs:FLOOKUP(globals cache)(strlit "ws")=Some(ValWord ws)).
{ destruct decoder_keeps_ws as(C&Checked).
rewrite StoreG;change(FLOOKUP(globals fin)(strlit "ws")=Some(ValWord ws)).
rewrite(Yap _ _ C(Yh guestFn_decode_witness_to_mpt,entry)(proj1 Mp)Checked _ _ Get).
exact Placed. }
assert(Mcache:mapped cache).
{ exact(YQ _ _ _ _ Store(YQ _ _ _ _ Get Mp)). }
destruct(YcnI cache end_ ws tab ret Mcache
ltac:(unfold Yo;rewrite StoreG;exact(proj1 AP))TabAl TabLow TabMax CacheWs ltac:(lia)RunCache)
as(z&heap&item&Where& (final&Block&Efinal) &HZ&AZ&Span&Zws&Slot&Address&Size&Ready).
pose proof(path_mapped _ _ _ _ Mcache Where)as Mz.
assert(Witness:YbU z heap ws item).
{ unfold YbU;rewrite Address.
split;[exact Zws|split;[exact Slot|split;[exact Size|split;[|exact Ready]]]].
eapply N.le_trans;[exact Bound|exact Ug]. }
destruct(YcnJ z final heap ws item ret Mz HZ(proj2 Span)Witness Block)
as(hp&Hf&Hg&Cache).
destruct(Yrs _ _ _ _ _ Path _ _ Decode)as(done&Whole&Last).
rewrite Tail in Whole;injection Whole as<-.
assert(Transfer:Yy t=Yy final).
{ transitivity(Yy last);[exact Last|].
change(Yy(Yl last)=Yy(Yl final)).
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
pose proof(Yduc z final heap ret Mz HZ(proj2 Span)Block)as Bs.
destruct Cache as(Fws& (D&W) &Width&Older&Base&Key&Wide&Layout).
exists hp,ws,heap,item;split;[unfold Yo;now rewrite Gl|split;[exact(proj2 Hg)|]].
split;[exact Low|split;[now rewrite Gl|split;[|]]].
{ intros b len Seg;exact(proj2(Yda z heap item b len Ready Seg)). }
split;[exact(proj1 Ptr)|].
split;[now rewrite Gl|split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|]].
split;[exact Width|split;[exact Older|split;[exact Base|split;[exact Key|split;[exact Wide|]]]]].
apply(YfF final t hp hp _ _ _(table_lanes item)_ Layout(N.le_refl _)Key eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qani.

Module Qxa.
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
Import QdJ Qjp QdE QfO Ql3 Qcv Qax Qbl QG QJ Qaf QN QT Qa1 QcT Qj2 QQ QmN Qav Qae Qad QaS Qam QjX Qjb QiY Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Ydue(f:funname):=
YGt f||bool_decide(f=strlit "u256_ws_init").

Definition Yduf:=
[YfX;Yml;YmS;mpt_ssz_start;YCF;YbeY].

Fixpoint digit_startup_prefix_checked observer prefix:=
match prefix with
| []=>true
|p::tail=>negb(observer(List.fold_right Seq after_workspace prefix)) &&
excludes_site observer Ydue p&&digit_startup_prefix_checked observer tail
end.

Definition Ydug observer:=
negb(observer QG.entry_call) &&
List.forallb(YaG observer Ydue)(functions guestAst) &&
digit_startup_prefix_checked observer Yduf&&
List.forallb(YaG observer writer_family)(functions guestAst).

Local Lemma Yduh {F} mark a b(s u:state 64 F)p:
List.forallb(YaG mark Ydue)(functions guestAst)=true ->
code s=Yi ->mark(Seq a b)=false ->
excludes_site mark Ydue a=true ->mark p=true ->
reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\ reached b t p u.
Proof.
intros Closed C Off Excluded At Visit.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst.
- pose proof(YaT _ _ Closed _ _ _ _ C Excluded Rest);congruence.
- eauto.
Qed.

Theorem Ydui {F}(start u:state 64 F)observer p:
mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)Yhq=Some(ValWord(n2w 0)) ->
Ydug observer=true ->observer p=true ->
reached QG.entry_call start p u ->
exists digits,Yo(YcC start)digits/\
FLOOKUP(globals u)Yhq=Some(ValWord digits) /\
YaJ(w2n digits+640)(globals u).
Proof.
intros M Base Zero Checked Mark Visit.
unfold Ydug in Checked.
repeat rewrite andb_true_iff in Checked.
destruct Checked as(((Entry&Early) &Prefix) &Writers).
apply negb_true_iff in Entry.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(List.fold_right Seq after_workspace Yduf)entry p u)in Tail.
cbn[List.fold_right Yduf]in Tail.
cbn[digit_startup_prefix_checked Yduf List.fold_right]in Prefix.
repeat rewrite andb_true_iff in Prefix.
destruct Prefix as((O1&X1) & (O2&X2) & (O3&X3) & (O4&X4) & (O5&X5) & (O6&X6) &_).
apply negb_true_iff in O1,O2,O3,O4,O5,O6.
assert(Me:mapped entry)by exact M.
destruct(Yduh observer YfX _ entry u p Early(proj1 Me)O1 X1 Mark Tail)
as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem Me)as Ma.
destruct(Yduh observer Yml _ a u p Early(proj1 Ma)O2 X2 Mark T1)
as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(Yduh observer YmS _ b u p Early(proj1 Mb)O3 X3 Mark T2)
as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(Yduh observer mpt_ssz_start _ c u p Early(proj1 Mc)O4 X4 Mark T3)
as(d&Ssz&T4).
pose proof(YQ _ _ _ _ Ssz Mc)as Md.
destruct(Yduh observer YCF _ d u p Early(proj1 Md)O5 X5 Mark T4)
as(e&Mpt&T5).
pose proof(YQ _ _ _ _ Mpt Md)as Mm.
destruct(Yduh observer YbeY _ e u p Early(proj1 Mm)O6 X6 Mark T5)
as(f&Init&Rest).
assert(Before:evaluate(YYz,a)=(None,e)).
{ unfold YYz;eapply normal_sequence;[exact Sha|].
eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption. }
destruct(Ybec _ _ None Ma(YxV entry a Me Base Mem)Before Logic.I)
as(digits&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yhq=Some(ValWord(n2w 0))).
{ rewrite(Ybed YYz _ _(proj1 Ma)eq_refl Before),
(Ybed YfX entry a(proj1 Me)eq_refl Mem);exact Zero. }
destruct(Ybea e f digits(proj1 Mm)H Hi Ze Init)as(Room&Max&Ptr&Stable).
exists digits;split.
- unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];
rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u Rest)|].
pose proof(YQ _ _ _ _ Init Mm)as Mf.
refine(Ym9 after_workspace f(w2n digits+640)(proj1 Mf)_ observer Writers
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(exists(Yab digits(n2w 640));auto)p u Rest Mark).
intros q y args Path Call.
pose proof(YaT _ _(proj1 permanent_sponge_checks)after_workspace f _ _(proj1 Mf)
ltac:(vm_compute;reflexivity)Path)as Bad.
destruct q;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate Bad.
Qed.

Example state_init_digit_observer:Ydug Y0f=true.
Proof. vm_compute;reflexivity. Qed.
End Qxa.

Module Qcd.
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
Import Qani QcL QfC Qf9 QFN QQ Qav Qad Qae Qas QJ QN QT Qbo QaD QaNO Qa1 Qay Qa9 Qdb QcT QbH QbE QG Qaf Qab Qaj Qam QaYz Qg5 QaY Qea Qch Qfz QcD Qag Qac Qbh Qa5 QaH QY Q3Q QdE Qan Qau Qxa Qjp Qax QcB QaX2 QaWt QaWv QaWu QuS.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.





Definition Ya9 {F}(start:state 64 F)(ws:word 64):=
w2n YG<=w2n ws/\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n ws) /\
(exists digits,Yo(YcC start)digits/\w2n digits+640<=w2n ws) /\
(exists nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) /\w2n nib+64<=w2n ws).

Theorem Y5l input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yem st ->
exists hp ws bs item,Yo st hp/\w2n hp<=w2n Yz/\sourceBase<=w2n ws/\
FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\YbU st hp ws item/\
(forall nib digits,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->
Yo(YcC start)digits ->w2n nib+64<=w2n digits).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D). }
destruct(Yki _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:Yem<>discard "state_init" YGo)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(YbC _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
pose proof(YP _ _(proj1 M)_ _ P)as C.
assert(Fn:FLOOKUP Yi(strlit "state_init")=
Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkC _ _ _ _ Returned). }
destruct(Ydud(set_locals ls(dec_clock pre))last v
(path_mapped _ _ _ _ M At) (YbKz input ctxt s0 k D _ At)Run)
as(hp&ws&bs&item&Ptr&Bound&Low&Named&Older&Incoming&Own).
destruct(Yd8u start(set_locals ls(dec_clock pre))M
(Yae _ _ _ D)At)as(base&Frame&Sponge&Key& (nib&StartupNib&_&NibRoom&NibBeforeDigits)).
unfold Yo in Frame,Incoming;rewrite Incoming in Frame;injection Frame as<-.
destruct(Ydui start(set_locals ls(dec_clock pre))Y0f
(Yh guestFn_state_init)M(Yae _ _ _ D)
(YGx _ _ D)state_init_digit_observer state_init_signature At)
as(digits&Origin&_& (ptr&Here&Room&_)).
rewrite Incoming in Here;injection Here as<-.
assert(Workspace:Ya9 start ws).
{ split;[exact Sponge|split;[exact Key|split]].
- exists digits;exact(conj Origin Room).
- exists nib;exact(conj StartupNib NibRoom). }
exists hp,ws,bs,item;split;[exact Ptr|split;[exact Bound|split;[exact Low|split;[exact Named|split;[exact Older|]]]]].
split;[exact Workspace|split;[exact Own|]].
intros buf first Binding First;rewrite StartupNib in Binding;injection Binding as<-.
exact(NibBeforeDigits first First).
Qed.


Lemma Yduj {F}(s t:state 64 F)hp ws item:
memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->globals t=globals s ->
YbU s hp ws item ->YbU t hp ws item.
Proof.
intros Dom Byte Mem Globals(Ws& (Domain&Pointer) &Width&Older&Base&Key&Wide&Layout).
split;[now rewrite Globals|split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|]].
split;[exact Width|split;[exact Older|split;[exact Base|split;[exact Key|split;[exact Wide|]]]]].
apply(YfF s t hp hp _ _ _(table_lanes item)_ Layout(N.le_refl _)Key eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qcd.

Module Qanj.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcL QaYy Qcq QdR QcE QeU Qgz QdE QaYm Qan Qai QJ Qaf Qab Qac QN QT QU Qad Qae QaH QY Qas Qa5 Qaq QbA Qah Qm1 Qax QG Qaj QaWv QaS QZ Qc8.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example payload_header_keeps_witness_pointer:
keeps_key(strlit "ws")Ynj Yf0=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yduk input ctxt s0 k en fin hdr si pl arr n ret lower floor ws(bs:word 64)item lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf0 en ->
Yo en hdr ->w2n hdr<=w2n Yz ->Ycz en hdr ->
Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YG<=w2n arr/\YxG start hdr arr) ->w2n arr+16*n<=w2n hdr ->
YoA en arr hdr n ->YbU en hdr ws item ->
YsR en ws bs lo hi ->
w2n YG<=floor ->floor<=w2n ws ->
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=floor) ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs) ->w2n bs+8<=w2n hdr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yf0,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists hp,Yo fin hp/\w2n hdr<=w2n hp<=w2n Yz/\YbU fin hp ws item/\
YsR fin ws bs lo hi/\
(forall a,floor<=w2n a ->w2n a+8<=w2n hdr ->memory fin a=memory en a).
Proof.
intros D start Site Hp Limit Table Si Obj PlLo PlHi Arr Count Bound Order Room Indexed
(Ws& (Domain&Pointer) &Size&Older&Ready)Forest Floor WsFloor KeyFloor SegBelow Below Prior Saved Run Time.
assert(Code:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YP _ _ Code _ _ Site)as C.
assert(Header:YZ item(Yx item)88)by(left;auto).
pose proof(SegBelow _ _ Header)as End.
assert(Pair:forall a first second,floor<=w2n a ->w2n a+16<=w2n hdr ->
YJx en a first second ->YJx fin a first second).
{ intros a first second Lo Hi Values.
assert(Placement:YxG start hdr a)
by(right;intros key H;specialize(KeyFloor key H);lia).
exact(YcyI input ctxt s0 k en fin hdr si pl arr n ret lower a first second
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
assert(Values:YJx en prev first second).
{ split;[exact A|rewrite Next;exact B]. }
pose proof(proj2(Pair prev first second ltac:(lia)ltac:(lia)Values))as LastWord.
change(memory fin(prev+n2w 8)%w=Word second)in LastWord.
rewrite Next in LastWord;exact LastWord. }
destruct(YcqO en fin(w2n hdr)ret C
(ex_intro _ hdr(conj Hp(conj(N.le_refl _)Limit)))Run)as(hp&Ptr&Grow&Max).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (Yf0,en)C
payload_header_keeps_witness_pointer _ _ Run)as Key.
exists hp;split;[exact Ptr|split;[exact(conj Grow Max)|split;[|]]].
2:{ split;[|exact Keep].
pose proof(Yap _ _(proj1 block_pointer_after_init) (Yf0,en)C
eq_refl _ _ Run)as KeepBlock.
exact(Ycpf en fin ws bs hdr lo hi Forest Hp
(ex_intro _ hp(conj Ptr(conj Grow Max)))KeepBlock Key(fun a Lower Upper=>Keep a ltac:(lia)Upper)). }
split;[now rewrite Key|].
split.
- split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Pointer| |]].
+rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
+rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
- split;[exact Size|split;[exact Older|]].
pose proof Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(YfF en fin hdr hp _ _ _(table_lanes item)_
Contents Grow Width eq_refl Dom Byte _).
intros b len a Part Cell.
pose proof(proj1(Yda en hdr item b len Ready Part))as L.
pose proof(SegBelow b len Part)as R.
unfold YB in Cell;apply Keep;lia.
Qed.
End Qanj.

Module Qank.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QaL4 QaHX QaHA QaJ8 QaLM QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLN QaH0 QaGe Qis Qa01 QaGz QG6 Qtw QaLO QaH3 QaH2 QaH1 Qa39 QaFB Qk2 Qgq Qmg Qo9 QaUd QaHb QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHg QaHf Qah Qa3 Qa0 QaUe QaUf QaHx QFN QaLL QaIv QaII QaHv QbK QaS.
Local Opaque guestAst evaluate_decls.
Import QaUg QaHe QaHd QaHc QaUj Qcb Qan Qav QaUo Qjb Qah QaB QaVA QaV4 QaVB QaVC Qbk QdE QaHE QaVd QaVf Qjp.
Theorem Ydul input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygn d ->evaluate(Ygn,d)=(None,c) ->reached YnH c p u ->Yd3 p=true ->
exists si pl fin key b,reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\
Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\
FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\Y9d b pl fin/\Y8 b/\Yb4 b Yc8 Yc7 YG/\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824/\Yj b si 64=Word(n2w m) /\m<1073741824) /\
w2n si+96<=w2n fin/\
(forall digits,Yo(YcC start)digits ->w2n digits+640<=w2n si) /\
(exists lo arr count,w2n YG+16<=lo/\Ycm0 b si arr count lo/\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycjl input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(YciD input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Ycjs c u p si(w2n fin)Mc Si Floor Path Mark)
as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yak _ _ Post YnH c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YciG h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(YciE _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3H input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YciI h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yae _ _ _ D).
destruct(YciW start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc33 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yz)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yz)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAI si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yz-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxT _ _ _ _ Hash));exact Sih).
pose proof(YQ _ _ _ _ Hash Mh)as Mt.
destruct(Yck8 _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YciI h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(YcjT c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y8,YaL in*;rewrite Gb;exact AtArena|split;[unfold Yb4 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcEs start d Ygn M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(Ygn,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yak _ _(proj1 mpt_scratch_checks)YnH c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+split.
*destruct(Ycik input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ycik input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yj in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
*split;[lia|split].
{ intros digits Before.
destruct(YcmB start d Ygn M Base(YGx _ _ D)eq_refl At)
as(w&Startup&_&limit&DigitHeap&Fits&_).
unfold Yo in Before,Startup;rewrite Before in Startup;injection Startup as<-.
rewrite Hp in DigitHeap;injection DigitHeap as<-;lia. }
destruct(Ycm7 input ctxt s0 k d c D At Dec)
as(original&Origin&_&arr&count&Rows&top&Top&Fit).
unfold Yo in Origin;rewrite Hp in Origin;injection Origin as<-.
rewrite Hfin in Top;injection Top as<-;fold si in Rows.
exists(w2n base),arr,count;split.
{ lia. }
split;[|lia].
apply(Ycm2 c b si arr fin count(w2n base)ltac:(lia)ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.

Qed.
End Qank.

Module Qanl.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QaL4 QaHX QaHA QaJ8 QaLM QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLN QaH0 QaGe Qis Qa01 QaGz QG6 Qtw QaLO QaH3 QaH2 QaH1 Qa39 QaFB Qk2 Qgq Qmg Qo9 QaUd QaHb QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHg QaHf Qah Qa3 Qa0 QaUe QaUf QaHx QFN QaLL QaIv QaII QaHv QbK QaS.
Local Opaque guestAst evaluate_decls.
Import QaUg QaHe QaHd QaHc QaUj Qcb Qan Qav QaUo Qjb Qah QaB QaVA QaV4 QaVB QaVC Qbk QdE QaHE QaVg QaVk QaVj QaW2 QaW3 QaW4 QfC Qa9 QaNG QaVd QaX1 QaVb QaWz QaWM Qo4 QaWL QaWv Qank.
Theorem Ydum input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yem u ->
exists si pl fin key,Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\
w2n si+96<=w2n pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\YaJ(w2n fin)(globals u) /\Y9d u pl fin/\
(exists lo ws bs,w2n YG+16<=lo/\YsR u ws bs lo(w2n si) /\
exists tab arr count,memory u ws=panSem.Word tab/\Ywt u tab arr count lo(w2n si) /\
w2n arr+16*count<=w2n ws/\sourceBase<=w2n tab/\(0<count ->sourceBase<=w2n arr) /\
Ycpj u ws tab arr(w2n si)count lo(w2n si) /\
(forall digits,Yo(YcC start)digits ->w2n digits+640<=w2n si) /\
(forall hash,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si)).
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Mk:Yd3 Yem=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Ycjr HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(Ydul input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YcmE b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Ysp v(w2n fin)Yc8 Yc7 out)by(unfold Ysp;change(Ysp b(w2n fin)Yc8 Yc7 out);unfold Ysp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YcmG v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycms h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
pose proof(Ycm2 b db si arr fin count lo ltac:(lia)Extent Slots Rows)
as(Small&RowPtr&RowCount&RowData&RowOrder).
destruct(Ycpo db u si arr Yc8 Yc7 out
count m lo(w2n si) (w2n fin)Yem
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder
As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)
as(tab&z0&finish&en&last0&hash&decoded&_&Route&Code&_&_&_&_&_&_&
ws&bs&Forest&Pointer&Registry&RegistryRange&RegistryLow&RowsLow&Protect).
pose proof(Ycmv finish u Code Route)as Equal;subst finish.
destruct(Ycmt db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycmu z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycmv last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,key;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[exact Gap|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Fl|]]]]].
split.
- apply(YcjT b u pl fin fin Desc(N.le_refl _));intros;apply Keep;lia.
- exists lo,ws,bs;split;[exact Lo|split;[exact Forest|]].
exists tab,arr,count.
assert(HashFit:forall hash,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si).
{ intros YFh Binding.
change(FLOOKUP(globals(YcC(set_clock k s0)))(strlit "mpt_hash_scratch")=Some(ValWord YFh))in Binding.
rewrite OutStart in Binding;injection Binding as<-;exact OutRoom. }
exact(conj Pointer(conj Registry(conj RegistryRange(conj RegistryLow(conj RowsLow(conj Protect(conj DigitFit HashFit))))))).
Qed.
End Qanl.

Module Qanm.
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
Import Qani QcL QfC Qf9 QFN QQ Qav Qad Qae Qas QJ QN QT Qbo QaD QaNO Qa1 Qay Qa9 Qdb QcT QbH QbE QG Qaf Qab Qaj Qam QaYz Qg5 QaY Qea Qch Qfz QcD Qag Qac Qbh Qa5 QaH QY Q3Q QdE Qan Qau Qxa Qjp Qax QcB QaX2 QaWt QaWv QaWu QuS.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Import Qcd Qanl.
Theorem reached_header_witness_workspace input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxJ h ->
exists hp ws bs item,Yo h hp/\w2n hp<=w2n Yz/\sourceBase<=w2n ws/\
FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\YbU h hp ws item/\
(exists lo hi,w2n YG+16<=lo/\w2n YG+16<=hi/\YsR h ws bs lo hi/\You start h ws lo hi).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D). }
destruct header_scan_checked as(U&Check&Read).
destruct(YeF _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(Y5l input ctxt s0 k st D Origin)as(hp&ws&bs&item&Ptr&Bound&Low&Bs&Older&Workspaces&Own&NibOrder).
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t&Run&Mg).
pose proof(Yf5 _(@Yg5 _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite<-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
assert(Dom:memaddrs h=memaddrs st)by(rewrite(proj2(path_mapped _ _ _ _ M Site)),(proj2 Ms);reflexivity).
assert(Byte:be h=be st)by(rewrite(reached_byte_order _ _ _ _ Site),(reached_byte_order _ _ _ _ Origin);reflexivity).
exists hp,ws,bs,item;split;[unfold Yo;now rewrite Gl|split;[exact Bound|split;[exact Low|]]].
split;[now rewrite Gl|split;[exact Older|split;[exact Workspaces|]]].
split;[exact(Yduj st h hp ws item Dom Byte Mem Gl Own)|].
destruct(Ydum input ctxt s0 k st D Origin)
as(si&pl&fin&key&_&_&_&_&StartKey&Sponge&KeyEnd&_&_&lo&world&block&Lo&Forest&
tab&arr&count&Db&_&Extent&_&_&Registry&DigitFit&HashFit).
assert(Where:FLOOKUP(globals st)(strlit "ws")=Some(ValWord world)).
{ destruct(Ycpe st world block lo(w2n si)Forest)
as(bound&kinds&live&root&W&_);exact W. }
rewrite(proj1 Own)in Where;injection Where as<-.
assert(Block:FLOOKUP(globals st)(strlit "bs")=Some(ValWord block))by exact(proj1 Forest).
rewrite Bs in Block;injection Block as<-.
exists lo,(w2n si);split;[exact Lo|split;[lia|split]].
- unfold YsR,YFv in*;rewrite Mem,Gl;exact Forest.
- assert(Layout:You start st ws lo(w2n si)).
{ split;[lia|split].
- intros ptr Named.
change(FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key))in StartKey.
change(FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord ptr))in Named.
rewrite StartKey in Named;injection Named as<-;exact KeyEnd.
- split;[exact DigitFit|split].
+intros nib Binding;destruct(proj1(proj2(proj2 Workspaces)))as(digits&StartupDigits&_).
pose proof(NibOrder nib digits Binding StartupDigits);pose proof(DigitFit digits StartupDigits);lia.
+split;[exact HashFit|exists tab,arr,count;exact(conj Db(conj Extent Registry))]. }
exact(YLK start st h ws lo(w2n si)Layout Dom Byte
ltac:(now rewrite Mem) (fun a _ _=>ltac:(now rewrite Mem))).
Qed.
End Qanm.

Module Qann.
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
Import Qcd Qanj QcL Qhf QeD Qfz QdR Qf6 QcE Qc8 Qah Qhn Qai QaM Qax Qbl Qaf QJ QN QT QU Qad Qae Qas Qam QG QaWv.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Import QuS Qas Qanm Qan.

Definition Y7i(lo hi:N):Prop:=
w2n YG+16<=lo/\w2n YG+16<=hi.




Theorem Ydun input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists out hp ws bs item,reached QG.entry_call start constructor_tail out/\
reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo out hp/\w2n hp<=w2n Yz/\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\YbU out hp ws item/\Ycz out hp/\
(exists lo hi,Y7i lo hi/\YsR out ws bs lo hi/\You start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(Code:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(Ycq5 input ctxt s0 k sys D Sys)
as(h&hdr&si&pl&arr&n&Site&Route&H&Max&Table&Si&Obj&
PlLo&PlHi&Arr&Count&Bound&Order&Room&Values).
destruct(reached_header_witness_workspace input ctxt s0 k h D Site)
as(heap&ws&bs&item&Ptr&_&_&Bs&Older&Workspaces&Cache&lo&hi&Low&High&Forest&Registry).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Table as(bs' &read&Block&_&_&Below&Fit&_).
rewrite Bs in Block;injection Block as<-.
assert(C:code h=Yi)by exact(YP _ _ Code _ _ Site).
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)
h(Yh guestFn_process_unchecked_system_transaction)sys)in Route.
destruct(Ya2 _ _ _ _ Route)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=
Some([(strlit "si",One)],(Yf0,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
destruct E as(vs&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->end.
pose proof(YaT _ _(proj1 header_excludes_system)Yf0
(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)
sys C(proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;
destruct E as(vs&Args&Lookup&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_&&_)%bool in Lookup;
[injection Lookup as PC Binds Res;subst;try clear Res|discriminate Lookup].
lazymatch goal with Run:evaluate(Yf0,?entry)=(Some(panSem.Return ?rv),?fin) |- _=>
set(en:=entry)in*;set(ret:=rv)in*;set(last:=fin)in*;rename Run into Main
end.
assert(At:reached QG.entry_call start Yf0 en)
by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(Arg:Ya en(strlit "si")si)by reflexivity.
pose proof(YaE _ _ _ _ Tail)as Time;change(clock sys<=clock last)in Time.
pose proof(proj2(proj2(proj2 Forest)))as RegistryCeiling.
destruct(Yduk input ctxt s0 k en last hdr si pl arr n ret lower hi ws bs item lo hi
D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Cache Forest
(proj1 Registry)RegistryCeiling(proj1(proj2 Registry))Older ltac:(lia)Prior Saved Main ltac:(lia))
as(hp&Hp&Span&New&Graph&Keep).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)last)).
exists out,hp,ws,bs,item;split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[exact Hp|split;[exact(proj2 Span)|]].
split.
+change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _(proj1 block_pointer_after_init)(Yf0,en)C eq_refl _ _ Main);exact Bs.
+split;[exact Older|split;[exact Workspaces|split;[exact New|]]].
pose proof(YcqN input ctxt s0 k en last hdr si pl arr n ret lower
D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Prior Saved Main ltac:(lia))as BlockTable.
split.
*change(Ycz last hp).
exact(Yp6 last last hdr hp BlockTable(proj1 Span)
eq_refl eq_refl(fun _ _ _=>eq_refl)).
*exists lo,hi;split;[exact(conj Low High)|split;[exact Graph|]].
assert(WsFit:w2n ws+8<=w2n hdr).
{ pose proof Cache as(_&_&_&Record&_).
pose proof(Older(Yx item)88(or_introl(conj eq_refl eq_refl)))as Space;lia. }
destruct(evaluate_invariants _ _ _ _ Main)as(Domain&_&Endian&_).
change(You start last ws lo hi).
exact(YLK start en last ws lo hi Registry Domain Endian
(Keep ws RegistryCeiling WsFit) (fun a Low High=>Keep a Low ltac:(lia))).
Qed.
End Qann.

Module QNQ.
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
Import Qann Qcd QcL Qhx Qhy QaB QaXV Qg3 Qf6 QcE Qai QaS QQ QG QJ Qaf Qbl Qab Qaa Qad Qae Qas Qa5 Qaq QbA QZ QaH QY Qbh Qaj Qau Qah Qc8 Qax Qm1 Qan QN QT Qav Qge Q7I Qa9 QaWv.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Lemma YBS {F}(s t:state 64 F)hp stop ws item:
YbU s hp ws item ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YbU t stop ws item.
Proof.
intros(Ws& (D&W) &Size&Older&Ready)Grow Dom Byte Same Keep.
assert(Header:YZ item(Yx item)88)by(left;auto).
pose proof(proj2(Yda s hp item _ _ Ready Header))as End.
split;[now rewrite Same|split].
- split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact W| |]].
+rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
pose proof Ready as(B&K&S&R).
split;[exact B|split;[exact K|split;[exact S|]]].
refine(YfF s t hp stop _ _ _(table_lanes item)_ R Grow K eq_refl Dom Byte _).
intros b len a Part Cell;pose proof(Yda s hp item b len Ready Part)as Span.
unfold YB in Cell;apply Keep;lia.
Qed.

Local Example constructor_hash_shape:
Qf6.constructor_tail=Seq Skip YpT.
Proof. vm_compute;reflexivity. Qed.

Local Lemma constructor_route_after_skip {F}(s sys:state 64 F):
reached Qf6.constructor_tail s(Yh guestFn_process_unchecked_system_transaction)sys ->
reached YpT s(Yh guestFn_process_unchecked_system_transaction)sys.
Proof.
rewrite constructor_hash_shape.
intros Visit;destruct(Ya2 _ _ _ _ Visit)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(p&u&SkipStep&_)];[discriminate Bad|inversion SkipStep].
- match goal with Run:evaluate(Skip,_)=(None,_)|-_=>
rewrite evaluate_eqn in Run;injection Run as<-;exact Tail
end.
Qed.

Local Example hash_prefix_retains_witness_pointer:
keeps_key(strlit "ws")Ynj YpT=true.
Proof. vm_compute;reflexivity. Qed.
Local Example hash_prefix_retains_block_pointer:
keeps_key(strlit "bs")Ydj YpT=true.
Proof. vm_compute;reflexivity. Qed.

Import QuS.

Theorem Yduo input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists t hp ws bs item,reached QG.entry_call start Ys7 t/\
reached Ys7 t(Yh guestFn_process_unchecked_system_transaction)sys/\
Y8 t/\Yo t hp/\w2n hp<=w2n Yz/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\YbU t hp ws item/\Ycz t hp/\
(exists lo hi,Y7i lo hi/\YsR t ws bs lo hi/\You start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
destruct(Ydun input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(out&hp&ws&bs&item&Ctor&Desc&H&Max&Bs&Older&Workspace&Cache&Read&lo&hi&SourceLow&Forest&Registry).
assert(At:reached QG.entry_call start YpT out).
{ rewrite constructor_hash_shape in Ctor.
eapply reached_child;[exact Ctor|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(constructor_route_after_skip out sys Desc)as Route.
destruct(YcsS start out sys hp lower M(Yae _ _ _ D)
At Route(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read Prior Saved Cut)
as(t&Vvh&Prefix&End&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YP _ _(proj1 M)_ _ At)as C.
assert(Dom:memaddrs t=memaddrs out).
{ rewrite(proj2(path_mapped _ _ _ _ M Vvh)),(proj2(path_mapped _ _ _ _ M At));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _ C
hash_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C
hash_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact Vvh|split;[exact End|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YBS out t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(Yp6 t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+exists lo,hi;split;[exact SourceLow|split].
*refine(Ycpf out t ws bs hp lo hi Forest H
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(Y2a _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YLK start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.


Local Example versioned_prefix_retains_witness_pointer:
keeps_key(strlit "ws")Ynj Ys7=true.
Proof. vm_compute;reflexivity. Qed.
Local Example versioned_prefix_retains_block_pointer:
keeps_key(strlit "bs")Ydj Ys7=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ydup input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists t hp ws bs item,reached QG.entry_call start Ym4 t/\
reached Ym4 t(Yh guestFn_process_unchecked_system_transaction)sys/\
Y8 t/\Yo t hp/\w2n hp<=w2n Yz/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\YbU t hp ws item/\Ycz t hp/\
(exists lo hi,Y7i lo hi/\YsR t ws bs lo hi/\You start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
destruct(Yduo input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(b&hp&ws&bs&item&Vvh&End&Ab&H&Max&Bs&Older&Workspace&Cache&Read&lo&hi&SourceLow&Forest&Registry).
destruct(YcsV start b sys hp M Vvh End Ab
(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read)
as(t&At&Prefix&Rest&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YP _ _(proj1 M)_ _ Vvh)as C.
assert(Dom:memaddrs t=memaddrs b).
{ rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2(path_mapped _ _ _ _ M Vvh));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _ C
versioned_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C
versioned_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact At|split;[exact Rest|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YBS b t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(Yp6 t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+exists lo,hi;split;[exact SourceLow|split].
*refine(Ycpf b t ws bs hp lo hi Forest H
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(Y2a _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YLK start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
End QNQ.

Module Qano.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QNQ Qht QcL Qm1 QaB QaXd QcE Qc8 Qah Qax Qey QQ Qav Qad Qae QaS Qcb Qan QN QT QU Qas Qaq QaWv.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Example validation_keeps_witness_pointer:
keeps_key(strlit "ws")Ynj Yxh=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yduq {F}(en out:state 64 F)hp fp sp digits ws bs item lo hi rv:
mapped en ->YaL en hp fp sp ->YbI hp fp sp ->
Yb4 en Yc8 Yc7 YG ->
w2n YG<=w2n ws ->w2n digits+640<=w2n ws ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs) ->
YbU en hp ws item ->Ycz en hp ->YsR en ws bs lo hi ->
Ycse en digits ->evaluate(Yxh,en)=(Some(panSem.Return rv),out) ->
exists stop,Yo out stop/\ w2n hp<=w2n stop/\ w2n stop<=w2n Yz/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
YbU out stop ws item/\ Ycz out stop/\YsR out ws bs lo hi/\
(forall a,w2n digits+640<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory out a=memory en a).
Proof.
intros M Ptr Ord Scratch Sponge Digit Bs Older Cache Tab Forest Writes Run.
destruct(Ycsf en out hp digits hp fp sp rv M Ptr Ord
(N.le_refl _)Scratch Writes Run)as((stop&Stop&Grow&Max) &Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(W:w2n ws<=w2n bs).
{ pose proof Cache as(_&_&_&Low&_).
pose proof(Older(Yx item)88(or_introl(conj eq_refl eq_refl)))as End.
lia. }
pose proof(Yap _ _(proj1 decoder_keeps_ws) (Yxh,en)
(proj1 M)validation_keeps_witness_pointer _ _ Run)as RetWs.
pose proof(Yap _ _(proj1 block_pointer_after_init) (Yxh,en)
(proj1 M)eq_refl _ _ Run)as RetBs.
exists stop;split;[exact Stop|split;[exact Grow|split;[exact Max|split;[now rewrite RetBs|]]]].
split.
- refine(YBS en out hp stop ws item Cache Grow Dom Byte RetWs _).
intros a A B;apply Keep;lia.
- split.
+refine(Ycsd en out bs hp stop Tab Bs Grow RetBs Dom _).
intros a A B;apply Keep;lia.
+split;[|exact Keep].
refine(Ycpf en out ws bs hp lo hi Forest(proj1 Ptr)
(ex_intro _ stop(conj Stop(conj Grow Max)))RetBs RetWs _).
intros a Low High;apply Keep;lia.
Qed.
End Qano.

Module Qanp.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qano QNQ Qcd Qxa QdJ Qjp Qht QaXw Qg4 QcL QaB Qfz QcE Qf6 Qa9 Qax QaXV QQ QG QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae QaS Qai QaM Qhn Qas Qay Qam QeD Qdb QaWv Qann.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example validation_digit_observer:
Ydug(Ykz "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example validation_digit_mark:Ykz "validate_header" Ym4=true.
Proof. vm_compute;reflexivity. Qed.

Import QuS.

Theorem Ydur input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists out hp ws bs item,reached QG.entry_call start Yoo out/\
reached Yoo out(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo out hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\ YbU out hp ws item/\ Ycz out hp/\
(exists lo hi,Y7i lo hi/\YsR out ws bs lo hi/\You start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yae _ _ _ D)as Base.
destruct(Ydup input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s&hp&ws&bs&item&Visit&Next& (h&fp&sp&P&O) &H&Max&Bs&Older&Workspace&Cache&Tab&lo&hi&SourceLow&Forest&Registry).
unfold Yo in H;rewrite(proj1 P)in H;injection H as<-.
destruct(Ydui start s(Ykz "validate_header")Ym4 M Base
(YGx _ _ D)validation_digit_observer validation_digit_mark Visit)
as(digits&DigitOrigin&W&_).
pose proof Workspace as(Sponge&_& (d&Orig&Below) &_).
unfold Yo in Orig,DigitOrigin.
pose proof(eq_trans(eq_sym DigitOrigin)Orig)as SameDigits;injection SameDigits as<-.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycsj start s M Base Visit)as Scratch.
change(reached(Seq YJK Yoo)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)YJK _ _ sys
(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YJK,s)=(None,_) |- _=>pose proof E as Normal;
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Run&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=
Some([(strlit "parent",One);(strlit "h",One)],(Yxh,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start Yxh en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkC _ _ _ _ Normal). }
pose proof(Ycug start en digits M At W)as Writes.
destruct(Yduq en mid _ fp sp digits ws bs item lo hi rv
Ms P O Scratch Sponge Below Bs Older Cache Tab Forest Writes Run)
as(stop&Ptr&Grow&Limit&Record&Own&Read&Graph&Keep).
exists(set_locals(locals s)mid),stop,ws,bs,item.
split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[exact Record|split;[exact Older|split;[exact Workspace|]]]]].
split;[exact Own|split;[exact Read|]].
exists lo,hi;split;[exact SourceLow|split;[exact Graph|]].
pose proof(Y2a _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
pose proof(proj1 Registry)as SpongeHi.
pose proof(proj1(proj2(proj2 Registry))digits DigitOrigin)as DigitsHi.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
change(You start mid ws lo hi).
refine(YLK start en mid ws lo hi Registry Domain Byte _ _).
{ apply Keep;lia. }
intros a Low High;apply Keep;lia.
Qed.
End Qanp.

Module Qanq.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qanp QNQ Qcd QcL Qm1 QaB QgR Qho QgU Qbr Qea Qch QaY Qbx QbC Qb0 QeD Qc8 Qah Qax Qfz QQ QG QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae QaS Qai QaM Qhn Qas Qay Qam Qbh QcE Qdo Qgh QnF QaWv Qann.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example environment_keeps_witness_pointer:
keeps_key(strlit "ws")Ynj(before_mark(Ykz "execute_block")Yoo)=true.
Proof. vm_compute;reflexivity. Qed.

Import QuS.

Theorem Ydus input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists t hp ws bs item,reached QG.entry_call start Yy6 t/\
reached Yy6 t(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo t hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\ YbU t hp ws item/\ Ycz t hp/\
(exists lo hi,Y7i lo hi/\YsR t ws bs lo hi/\You start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yae _ _ _ D)as Base.
destruct(Ydur input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&lo&hi&SourceLow&Forest&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(Ycuk start s lower M Base Prior Saved Visit
ltac:(pose proof(YaE _ _ _ _ Next);lia))as(h&fp&sp&P&O).
unfold Yo in H;rewrite(proj1 P)in H;injection H as<-.
destruct(Ycui _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdO _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Check&_).
destruct(YfH _ _ _ _ _
(Ytx _ _ _ _ _ _ _ U Check(proj1 Ms)Path))as(last&Run&Mg).
pose proof(f_equal snd Mg:globals last=globals t)as G.
pose proof(f_equal fst Mg:memory last=memory t)as Data.
assert(Credit:YaJ(w2n h)(globals t)).
{ rewrite<-G;refine(YpB _(YsE _)_(YbJD _)
(before_mark(Ykz "execute_block")Yoo)_ s last None Ms _ Run Logic.I).
- vm_compute;reflexivity.
- exists h;exact(conj(proj1 P)(conj(N.le_refl _)Max)). }
destruct Credit as(stop&Ptr&Grow&Limit).
assert(WsKeep:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ rewrite<-G;exact(Yap _ _(proj1 decoder_keeps_ws) (_,s)(proj1 Ms)
environment_keeps_witness_pointer _ _ Run). }
assert(BsKeep:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-G;exact(Yap _ _(proj1 block_pointer_after_init) (before_mark(Ykz "execute_block")Yoo,s)(proj1 Ms)
eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;rewrite<-Data;exact(Ycr0 s last h fp sp Ms P O Run a Low). }
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ At)as Byte.
exists t,stop,ws,bs,item;split;[eapply Yn;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- exact(YBS s t h stop ws item Cache Grow Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split.
+exact(Yp6 s t h stop Tab Grow BsKeep Dom(fun a _ Low=>Keep a Low)).
+exists lo,hi;split;[exact SourceLow|split].
*exact(Ycpf s t ws bs h lo hi Forest(proj1 P)
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep(fun a _ Low=>Keep a Low)).
*pose proof(Y2a _ _ _ _ Cache)as Fit.
exact(YLK start s t ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.

Theorem Ydut input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists en hp ws bs item,reached QG.entry_call start YiK en/\
reached YiK en(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo en hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\ YbU en hp ws item/\ Ycz en hp/\
(exists lo hi,Y7i lo hi/\YsR en ws bs lo hi/\You start en ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
destruct(Ydus input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s&hp&ws&bs&item&Visit&Next&Facts).
assert(Cs:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YP _ _ Cs _ _ Visit)as C.
change(reached(Seq Yn5 Yauo)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(p&en&Call&Rest)];[discriminate Bad|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiK,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(YaT _ _(proj1 header_excludes_system)Yauo _ _ sys
(Yfb _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qanq.

Module Qanr.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qanq QNQ Qcd QcL Qm1 Qb0 QbV QaXz Qgt QaZ6 Qhk QhM Qho Qcz Qai QaM QaS QeD Qah Qax Qfz Qbx QQ QG QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae Qas Qam Qbh QcE QaWv Qann.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example execute_block_keeps_witness_pointer:
keeps_key(strlit "ws")Ynj YiK=true.
Proof. vm_compute;reflexivity. Qed.

Import QuS.

Theorem Yduu input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists b hp ws bs bo item,reached QG.entry_call start Ywl b/\
reached Ywl b(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo b hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,YZ item p len ->w2n p+len<=w2n bs) /\
Ya9 start ws/\ YbU b hp ws item/\ YKr b bo bo/\
(exists lo hi,Y7i lo hi/\YsR b ws bs lo hi/\You start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yae _ _ _ D)as Base.
destruct(Ydut input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(en&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&lo&hi&SourceLow&Forest&Registry).
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(q&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
change(Yo s hp)in H.
change(YbU s hp ws item)in Cache.
change(Ycz s hp)in Tab.
change(You start s ws lo hi)in Registry.
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs))in Bs.
assert(Begin:reached YiK en Yas s)
by(eapply reached_child;[eapply reached_child;[constructor|exact E1]|exact E2]).
pose proof(Yn _ _ _ _ _ _ Visit Begin)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ M Visit)as Men.
assert(A:Y8 s).
{ eapply(YkR YhT start s Yas lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O).
unfold Yo in H;rewrite(proj1 P)in H;injection H as<-.
change(reached(Seq Ytp(Seq YpW Yr4))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(q&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)Ytp _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(q&out&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpW _ _ sys(Yfb _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with Alloc:evaluate(Ytp,s)=(None,?mid),
Clear:evaluate(YpW,?mid)=(None,?out) |- _=>
set(output:=out)in*;
destruct(Ycuz s mid output bo bo fp sp Ms P O(N.le_refl _)Tab Alloc Clear)
as(Out&Room&Pa&Oa&KeepTable);
destruct(Ycyd s mid output bo bo fp sp Ms P O(N.le_refl _)Alloc Clear)
as(_&BsClear&KeepClear)
end.
assert(Ready:YKr output bo bo).
{ split;[exact Out|split;[apply N.le_refl|split;[|exact KeepTable]]].
exists(Yab bo(n2w 88));exact(conj(proj1 Pa)(conj Room(proj1(proj2 Oa)))). }
assert(After:reached YiK en Yr4 output)
by(eapply reached_child;[eapply reached_child;[exact Begin|exact E3]|exact E4]).
pose proof(path_mapped _ _ _ _ Men After)as Mo.
destruct(Ycyc _ output sys bo bo Mo Ready R4)
as(b&Path&Tail&Layout& (_&BsFactory&KeepFactory)).
pose proof(Yn _ _ _ _ _ _ After Path)as Reached.
pose proof(Layout)as(_&_& (stop&Ptr&Grow&Limit) &_).
assert(Dom:memaddrs b=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Men Reached));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Reached)as Byte.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(proj1 Men)execute_block_keeps_witness_pointer Reached))as WsKeep.
exists b,stop,ws,bs,bo,item;split;[eapply Yn;[exact Visit|exact Reached]|split;[exact Tail|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsFactory,BsClear|split;[exact Older|split;[exact Workspace|]]]]].
assert(Keep:forall addr,w2n addr+8<=w2n bo ->memory b addr=memory s addr)
by(intros addr Space;rewrite KeepFactory,KeepClear by exact Space;reflexivity).
split.
- exact(YBS s b bo stop ws item Cache ltac:(lia)Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split;[exact Layout|].
exists lo,hi;split;[exact SourceLow|split].
+assert(Frontier:YaJ(w2n bo)(globals b))by(exists stop;split;[exact Ptr|lia]).
assert(Key:FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(now rewrite BsFactory,BsClear).
exact(Ycpf s b ws bs bo lo hi Forest(proj1 P)
Frontier Key WsKeep(fun a _ Low=>Keep a Low)).
+pose proof(Y2a _ _ _ _ Cache)as Fit.
exact(YLK start s b ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End Qanr.

Module Qans.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qanr QNQ Qcd QcL Qm1 Qdw Qdq Qb5 Qhk Qgt Qfr QeR QhM Qai QaM QaS QeD Qah Qax Qfz Qbx QQ QG QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae Qas Qam Qbh QaWv QaWu Qann.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Lemma builder_rows_before_buffer {F}(s:state 64 F) (rows:list builder_table)lo buf:
initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof.
revert lo;induction rows as[|r rows IH];intros lo Init;[exact Init|].
destruct Init as(stop&_&Room&_&Rest);specialize(IH stop Rest);lia.
Qed.

Local Example builder_prefix_keeps_witness_pointer:
keeps_key(strlit "ws")Ynj Ywl=true.
Proof. vm_compute;reflexivity. Qed.

Import QuS.

Theorem Yduv input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists b hp ws bs bo item,reached QG.entry_call start YaV b/\
reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo b hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,YZ item p len ->w2n p+len<=w2n bs) /\
Ya9 start ws/\ YbU b hp ws item/\ YKr b bo bo/\
YTc b(w2n bo+88) /\
(exists lo hi,Y7i lo hi/\YsR b ws bs lo hi/\You start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
destruct(Yduu input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s&hp&ws&bs&bo&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Layout&fLo&fHi&WitnessLow&Forest&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycv7 start s lower M(Yae _ _ _ D)Prior Saved Visit
ltac:(pose proof(YaE _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&ret&E&Tail)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YO0 _ _ _(proj1 Ms)eq_refl Tail)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&out&Sk&Rest)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _
(Yfb _ _ _ _(proj1 Ms)E)eq_refl Rest)as Bad;discriminate Bad. }
match goal with Run:evaluate(panLang.Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
match goal with Run:evaluate(YO0,s)=(None,?st)|-_=>
set(b:=st)in*;pose proof(Ycv8 s b bo bo Ms A Layout Run)as Out;
destruct(Ycyg s b(w2n hp)Ms A(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)
as(Regions&lo&Low&_&BsKeep&Keep);
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte
end.
pose proof Regions as(origin&buf&stop&Front&Ptr&Align& (Room&Limit) &Key&Tables).
pose proof(builder_rows_before_buffer b YvL origin buf Tables)as Grow.
assert(At:reached Ywl s YaV b).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact Sk]. }
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)
builder_prefix_keeps_witness_pointer At))as WsKeep.
pose proof Layout as(_&_& (cursor&Current&End&_) &_).
unfold Yo in H;rewrite H in Current;injection Current as<-.
exists b,stop,ws,bs,bo,item;split;[eapply Yn;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- refine(YBS s b hp stop ws item Cache ltac:(lia)Dom Byte WsKeep _).
intros addr _ Bound;apply Keep;lia.
- split;[exact Out|].
split.
+exists origin,buf,stop;split;[lia|exact(conj Ptr(conj Align(conj(conj Room Limit)(conj Key Tables))))].
+exists fLo,fHi;split;[exact WitnessLow|split].
*assert(Frontier:YaJ(w2n hp)(globals b))by(exists stop;split;[exact Ptr|lia]).
refine(Ycpf s b ws bs hp fLo fHi Forest H Frontier BsKeep WsKeep _).
intros addr A0 B0;apply Keep;lia.
*pose proof(Y2a _ _ _ _ Cache)as Fit.
exact(YLK start s b ws fLo fHi Registry Dom Byte
(Keep ws ltac:(lia)) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End Qans.

Module Qant.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 Qb9 Qoh Qnw QSK QzW QeP QVB QjI Qbd Qcl Qbb QdS Qd2 QM8 Qg6 Qfx Qfi.
Lemma Yduw {F}(s:state 64 F)owner lo hi hp rows row:
sourceBase<=w2n lo ->w2n hi<=w2n hp ->YNT row ->List.In row rows ->
records_in_order s owner lo hi rows ->exists item,Yan s owner(record_offset row)(Yx item) /\
YaP s hp item/\Yau item=record_key_size row/\w2n lo<=w2n(Yx item).
Proof.
intros Base Top Compat In Rs.
destruct(YcQw s owner lo hi rows row In Rs)as(tab&stop&Low& (Slot&Span&Empty) &Bound).
destruct(YcnA s tab stop row ltac:(lia)Compat Empty)as(item&Addr&Size&Str&B&W&Wide&Contents).
exists item;rewrite Addr;split;[exact Slot|split;[|auto]].
apply(Yqr s stop hp item ltac:(lia)).
split;[split;[exact B|split;[exact W|split;[exact Wide|now apply YJg]]]|].
left;rewrite Addr;destruct Empty as(ks&ns&ord&half&_&_&Root&_);exact Root.
Qed.


Theorem Ydux {F}(s:state 64 F)bs hp:
sourceBase<=w2n(Yab bs(n2w 80)) ->w2n(YE bs)<=w2n hp ->Yo s hp ->
Yr1 s bs ->YcG s bs.
Proof.
intros Base Top Ptr(_&_&Rs).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Yduw s bs _ _ hp _ _ Base Top(Ycn9 _ In)In Rs)as(a&Slot&R&Width&Low).
exists hp,a;exact(conj Ptr(conj Slot(conj R Width))).
Qed.
End Qant.

Module Qanu.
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
Import Qad QN Qaf QJ QG QT Qae Qaw Qan QuS Qg6 QbH Qai Qbd Qbb QaH Qb5 QaB Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QanR Qans QhK Qann QaWv Qlr Qant Qaz Qfx QaQ QbQ Qva Qgt QcL Qav Qg5 Qam Qau QeQ Qana QY.
Theorem Yduy input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists b hp ws lo hi bs storage,reached QG.entry_call start YaV b/\
reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo b hp/\Y2q start b hp ws lo hi bs storage/\Ydu4 b ws bs storage.
Proof.
intros D start Sys Cut U P.
destruct(Yduv input ctxt s0 k sys lower D Sys Cut U P)
as(b&hp&ws&bs&bo&item&At&Path&H&Limit&Bs&Older&Work&Cache&Layout&Builder&lo&hi& (Floor&High) &Forest&Reg).
destruct(Ycz9 input ctxt s0 k sys lower D Sys Cut U P)
as(b' &hdr&bo' &arr&pl&rows&n&bs' &At' &_& (_&Head& (top&Ptr&Amt) &_) &_&_& (_&Bs' &_&_&Low&End&_) &Key&Initial&_).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YfG start b b' C At At')as ->.
rewrite Bs in Bs';injection Bs' as<-. unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
pose proof Initial as(Base&KeyLow&Rs).
assert(Member:List.In(Build_record_table 32 20 24 32)(block_rows++[YaF]))by(cbn[block_rows List.app List.In];tauto).
destruct(Yduw b' bs(Yab bs(n2w 80))(YE bs)hp(block_rows++[YaF])(Build_record_table 32 20 24 32)ltac:(pose proof Base;lia)ltac:(lia) (Ycn9 _ Member)Member Rs)
as(storage&Slot&Row&Width&Bound).
pose proof(proj2(proj2(proj2 Forest)))as Hi.
pose proof Cache as(Ws&_&_&Gap&_).
assert(WsBs:w2n ws+40<=w2n bs)by(specialize(Older _ _(or_introl(conj eq_refl eq_refl)));lia).
assert(StorageLow:hi<=w2n(Yx storage))by lia.
exists b',hp,ws,lo,hi,bs,storage;split;[exact At'|split;[exact Path|split;[exact H|]]].
split.
2:{ split;[lia|split;[lia|]].
assert(Ix:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Yduw b' bs(Yab bs(n2w 80))(YE bs)hp _ _ ltac:(lia)ltac:(lia)(Ycn9 _ Ix)Ix Rs)as(index&Index&_&_&Order).
intros tab(_&Word);destruct Index as(_&Val);change(Yj b' bs 72=panSem.Word(Yx index))in Val;rewrite Word in Val;injection Val as ->;lia. }
unfold Y2q;split;[exact Limit|split;[lia|split;[exact High|split;[exact Hi|split;[lia|split;[exact Ws|split;[exact Reg|split;[exact Bs|split;[lia|split;[|exact(conj Slot(conj(proj1 Row)(conj Width StorageLow)))]]]]]]]]]].
exact(Ydux b' bs hp ltac:(lia)ltac:(lia)H Initial).
Qed.
End Qanu.

Module Qanv.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Qel QT QJ Qa2 Qaks QanH.
Local Opaque evaluate.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).

Lemma Yduz {F} k sh f args tail(en u caller:state 64 F)target:
lchild(DecCall k sh f args tail)en tail u ->
target<>DecCall k sh f args tail ->lreach(DecCall k sh f args tail)en target caller ->
lreach tail u target caller.
Proof.
intros Edge Ne At;destruct(lreach_first _ _ _ _ At)as[(Eq&_)|(q&v&Step&Rest)];[contradiction|].
inversion Edge;subst;inversion Step;subst.
repeat match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(? & ? & ? & ?)end.
match goal with R:lreach ?p ?x ?t ?c|- lreach ?p ?y ?t ?c=>replace y with x by congruence;exact R end.
Qed.
Theorem Ydv0 {F}(en copied gate site:state 64 F)p:
lchild replay en YDs copied ->lchild YDs copied Ypp gate ->
p<>replay ->p<>YDs ->lreach replay en p site ->lreach Ypp gate p site.
Proof.
intros Copy New D1 D2 At.
apply(Yduz _ _ _ _ _ copied gate site p New D2).
exact(Yduz _ _ _ _ _ en copied site p Copy D1 At).
Qed.
Import Qci.
Local Lemma child_length {F} p(s:state 64 F)q u:lchild p s q u ->
(List.length(subs q)<=List.length(subs p))%nat.
Proof.
destruct 1;cbn[subs List.length];try rewrite List.length_app;try lia.
destruct(negb _);lia.
Qed.
Local Lemma Ydv1 {F} p(s:state 64 F)q u:lreach p s q u ->
(List.length(subs q)<=List.length(subs p))%nat.
Proof. induction 1;[lia|eapply Nat.le_trans;[eapply child_length;eassumption|assumption]]. Qed.
Local Lemma Ydv2 {F} p(s t:state 64 F):
(p=YDs \/p=Ypp) ->lreach p s p t ->s=t.
Proof.
intros Is At;destruct(lreach_first _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Tail)];[congruence|].
pose proof(Ydv1 _ _ _ _ Tail)as Le.
assert(Lt:(List.length(subs q)<List.length(subs p))%nat)by(destruct Is as[->| ->];inversion Edge;subst;apply Nat.lt_succ_diag_r);lia.
Qed.
Theorem Ydv3 {F}(en copied gate:state 64 F):
lreach replay en YDs copied ->lreach YDs copied Ypp gate ->
lchild replay en YDs copied/\lchild YDs copied Ypp gate.
Proof.
intros First Second;split.
- destruct(lreach_first _ _ _ _ First)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(E:q=YDs)by(inversion Edge;reflexivity);subst q.
rewrite<-(Ydv2 _ u copied(or_introl eq_refl)Tail);exact Edge.
- destruct(lreach_first _ _ _ _ Second)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(E:q=Ypp)by(inversion Edge;reflexivity);subst q.
rewrite<-(Ydv2 _ u gate(or_intror eq_refl)Tail);exact Edge.
Qed.
End Qanv.

Module Qanw.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import extra.
Import Qoo QZ Qane Qam Qakr QlS Qa5 QoX QbJ Qak Qel QY Qaky QanH Qa3 ProtectedGlobal Qah QcH QdZ QAH QcX QfV QoL QQb.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition sw_tail:=match Ypp with Dec _ _ _ p=>p|_=>Skip end.
Local Example read_checks:call_global_check(strlit "bs")(preserves_key(strlit "bs")6)(Yh guestFn_htab_copy)=true/\
call_global_check(strlit "bs")(preserves_key(strlit "bs")6)(Yh guestFn_htab_new)=true/\
keeps_local(strlit "sw")sw_tail&&nobind(strlit "sw")sw_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydv4 {F}(en caller:state 64 F)cache row bs tab p:
mapped en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->Ybe en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yx row) ->
w2n bs+40<=w2n cache ->Yan en bs 32 tab ->
(p=YdsF \/p=Yds7) ->lreach replay en p caller ->Ya caller(strlit "sw")tab.
Proof.
intros M H Al L Row Bs[Dom Slot]Fit[D32 V32]Item Visit.
assert(Diff:p<>replay/\p<>YDs/\p<>Ypp)by(destruct Item as[->| ->];repeat split;discriminate).
destruct Diff as(D1&D2&D3).
assert(Arg:eval en(Yba(strlit "bs")72)=Some(ValWord(Yx row))).
{ unfold Yba;cbn[eval];rewrite(Ydx _ _ _ _ Bs);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[unfold Yj in Slot;rewrite Slot;reflexivity|contradiction]. }
destruct(ProofBatch0063.Qaks.Ydi3 _ _ _ _ YDs en caller p D1 Visit)as(body&ls&rt&val&z& (vs&Args&Lookup&_) &Run&Step&Tail).
change(OPT_MMAP(eval en)[Yba(strlit "bs")72]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as<-.
rewrite(proj1 M)in Lookup;destruct(Yd1 _ _ _ _ _ _ _ _ ProofBatch0063.Qaks.copy_decl Lookup)as(q& [= <-] &T& ->).
set(entry:=set_locals ls(dec_clock en))in*.
destruct(Ydi1 false entry z cache row val M(Ydi2 en entry cache row Row eq_refl eq_refl eq_refl)H Al L T Run Logic.I)
as(keys&nodes&ord&stop& -> &Hz&Az&Limit&Rc&J&Old).
set(copied:=set_var(strlit "cache")(ValWord cache)(set_locals(locals en)z))in*.
assert(Mc:mapped copied)by exact(YQ _ _ _ _ Run M).
pose proof(YbG(strlit "bs")_(Ybx _ 6)_(proj1 read_checks)entry z _(proj1 M)Run)as Bs1.
destruct(ProofBatch0063.Qaks.Ydi3 _ _ _ _ Ypp copied caller p D2 Tail)as(body&ls2&rt2&v&last&Enter&Body&Step2&Rest).
pose proof Enter as(vs&_&Lookup2&_);rewrite(proj1 Mc)in Lookup2.
destruct(YdiW copied last(strlit "htab_new")vs body ls2 rt2 _ v eq_refl Mc Hz Limit Lookup2 Body)as(_&Older).
pose proof(Yai copied _ vs _ _ _ body ls2 rt2(proj1 Mc)QanH.new_decl ltac:(rewrite(proj1 Mc);exact Lookup2))as ->.
set(gate:=set_var(strlit "new_roots")v(set_locals(locals copied)last))in*.
pose proof(YbG(strlit "bs")_(Ybx _ 6)_(proj1(proj2 read_checks)) (set_locals ls2(dec_clock copied))last _(proj1 Mc)Body)as Bs2.
assert(Global:FLOOKUP(globals gate)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs));rewrite Bs2;change(FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs));rewrite Bs1;exact Bs).
assert(Top:w2n cache<=w2n stop).
{ pose proof(YduF z stop(Ydhx row cache keys nodes ord)cache 88 cache Rc
(or_introl(conj eq_refl eq_refl))ltac:(unfold YB;lia))as(_&Bound);lia. }
assert(Adr:w2n(bs+n2w 32)%w=w2n bs+32)by(rewrite Yq by(pose proof(w2n_lt cache);lia);reflexivity).
assert(Cell:memory gate(bs+n2w 32)%w=panSem.Word tab).
{ change(memory last(bs+n2w 32)%w=panSem.Word tab);rewrite Older by lia;change(memory z(bs+n2w 32)%w=panSem.Word tab);rewrite Old by lia;exact V32. }
change(lreach(Dec(strlit "sw")One(Yba(strlit "bs")32)sw_tail)gate p caller)in Rest.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Eq&_)|(value&Read&Path)];[contradiction D3|].
destruct(YXB _ _ _ _(Ydx _ _ _ _ Global)Read)as(w& -> &Word).
rewrite Cell in Word;injection Word as<-.
unfold Ya;rewrite(YiH _ _ _ _ _(proj2(proj2 read_checks))Path);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qanw.

Module Qanx.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qanw QQb QlS Qa5 Qbi Qane.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Ydv5 {F}(en site:state 64 F)cache upper bs row storage hi p:
mapped en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->
Ybe en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
Yan en bs 72(Yx row) ->w2n bs+40<=w2n cache ->
Yan en bs 32(Yx storage) ->w2n upper<=w2n cache ->Ybe en upper storage ->hi<=w2n(Yx storage) ->
(p=YdsF \/p=Yds7) ->lreach replay en p site ->YpR en upper hi site ->
Ya site(strlit "sw")(Yx storage) /\Ybe site cache storage.
Proof.
intros M H Al L Row Bs Slot Fit Sw Upper Ready Floor It At(_&Frame).
split;[exact(Ydv4 en site cache row bs _ p M H Al L Row Bs Slot Fit Sw It At)|].
pose proof Ready as(Base&Key&Wide&Content);split;[exact Base|split;[exact Key|split;[exact Wide|]]].
pose proof(Yac _ _ _ _ At)as Reach.
apply(Yly en site upper cache _ _ _(table_lanes storage)_ Content Upper Key eq_refl
(YbD _ _ _ _ Reach)(QQb.reached_byte_order _ _ _ _ Reach)).
intros b n w Seg C;destruct(YduF en upper storage b n w Ready Seg C)as(Lo&Top).
exact(Frame w ltac:(lia)Top).
Qed.
End Qanx.

Module Qany.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qa2 QJ Qds QfU Qac QaD Qa0.
Open Scope N_scope.
Local Opaque evaluate.

Import Q4L.
Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis monotone:forall s t,Yl t=Yl s ->clock t<=clock s ->P s ->P t.
Local Abbreviation YQH:= (Q4L.YQH root en P).

Hypothesis atomic:forall p,leaf p=true ->YQH p.
Hypothesis binding:forall key sh f args tail(s u:state 64 F),
bound f=true ->lreach root en(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail u ->P s ->P u.

Local Lemma Ydv6 g b:ordinary_with_bytes b=true ->YQH b ->YQH(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(YfQ b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(monotone s(dec_clock s)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcQ];lia)Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in*;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.

Theorem Ydv7 p:normal_region_check leaf bound p=true ->YQH p.
Proof.
induction p;cbn[normal_region_check];match goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;
try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(YdU _ _ _ _ _ _ Run)as(v&u&Ev&Body& ->).
lazymatch type of At with lreach _ _(Dec _ ?sh _ _)_=>assert(Shape:sh=shape_of v)end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(monotone u(YcQ st u _)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcQ];lia)(IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(monotone st(set_var _ v st)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcQ];lia)Own)Body)).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;destruct(Ya4 _ _ _ _ Run)as(u&Left&Right).
exact(IHp2 B _ _(lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _(lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O&B);apply Ydv6;auto.
- rewrite andb_true_iff;intros(C&B)st t At Own Run.
destruct(Ydog _ _ _ _ _ _ _ Run)as(u&v&Edge&Body& ->).
exact(monotone v(YcQ st v _)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcQ];lia)(IHp B _ _(lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem Ydv8 q t:
normal_region_check leaf bound root=true ->P en ->lreach root en q t ->
(normal_region_check leaf bound q=true/\P t) \/
exists mark s,leaf mark=true/\lreach root en mark s/\P s/\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe&Own)|(m&u&Hit&Start&Entry&Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(monotone s(set_var x val s)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcQ];lia)Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(Ydv7 p(proj1 Safe)s u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(monotone s(dec_clock s)eq_refl ltac:(cbn[clock dec_clock set_clock];lia)Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+exact(Ydv7 p Body(dec_clock s)u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(monotone s(dec_clock s)eq_refl ltac:(cbn[clock dec_clock set_clock];lia)Own)H2).
+pose proof(YfQ p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End Qany.

Module Qanz.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad QaB Qac Qaw Q4L Qao QJ Qaf Qa2 Qfu Qhw QPA QbL Qel.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QanF Qany QaM.
Lemma Ydv9 {F} root(en:state 64 F)(P:state 64 F->Prop)family:
normal_region_check(YdtE family)family root=true ->
(forall s t,Yl t=Yl s ->clock t<=clock s ->P s ->P t) ->
(forall p f args,family f=true ->YN p f args ->YdtF root en P p f args) ->
P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Same Calls Initial q s Site.
assert(Atom:forall p,YdtE family p=true ->YQH root en P p).
{ intros p Mark u t At Own Run;destruct p;cbn[YdtE]in Mark;try discriminate.
- rewrite evaluate_eqn in Run;injection Run as<-;exact Own.
- destruct v;try discriminate;destruct(YcX _ _ _ _ Run)as(x&_& ->);eapply(Same u);[reflexivity|apply N.le_refl|exact Own].
- destruct o as[[dst handler]|];try discriminate;destruct dst as[[scope key]|];[destruct scope|];destruct handler;try discriminate.
+destruct(Yq6 _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&Args&Lookup&Body& ->).
eapply(Same z);[reflexivity|apply N.le_refl|];eapply(Calls(Call(Some(Some(Local,key),None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own);[exists vs;exact(conj Args(conj Lookup(YEB _ _ _ _ _ Run)))|exact Body].
+destruct(call_none _ _ _ _ Run)as(body&ls&rt&val&z&Enter&Body& ->).
eapply(Same z);[reflexivity|apply N.le_refl|];exact(Calls(Call(Some(None,None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own Enter Body).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
assert(Bind:forall key sh f args tail(st u:state 64 F),family f=true ->lreach root en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Name At Edge Own;inversion Edge;subst.
match goal with Body:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>eapply(Same z);[reflexivity|apply N.le_refl|]end;eapply(Calls(DecCall key(shape_of val)f args tail)f args Name(conj eq_refl eq_refl));eassumption. }
destruct(Ydv8 root en P(YdtE family)family Same Atom Bind q s Check Initial Site)as[(_&Done)|(p&u&Leaf&At&Own&Last)];[exact Done|].
destruct(lreach_first _ _ _ _ Last)as[(_& ->)|(? & ? &Edge&_)];[exact Own|].
inversion Edge;subst;cbn[YdtE]in Leaf;try discriminate.
match type of Leaf with context[match ?dst with _=>_ end]=>destruct dst as[[sc k]|];[destruct sc|];discriminate end.
Qed.

 
Theorem YdvA {F} root(en:state 64 F)(P:state 64 F->Prop)family:
normal_region_check(YdtE family)family root=true ->
(forall s t,Yl t=Yl s ->P s ->P t) ->
(forall p f args,family f=true ->YN p f args ->forall s pc ls rt ret t,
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
eapply(Ydv9 root en Cut family Check).
- intros x y Same Decl Own Limit;apply(Frame x y Same);apply Own;lia.
- intros p f args Family Here x pc ls rt ret t At Own Enter Run Limit.
pose proof(evaluate_clock _ _ _ _ Run)as Le;cbn[set_locals dec_clock clock set_clock]in Le.
apply(Calls p f args Family Here x pc ls rt ret t At ltac:(apply Own;lia)Enter Run).
intros target prior Visit Strict;pose proof(YaE _ _ _ _(Yac _ _ _ _ Visit))as Top.
eapply(IH(clock en-clock prior));[lia|exact Visit|lia].
- exact(fun _=>Init).
- exact Route. }
intros q s At;exact(Sweep _ q s At(N.le_refl _)).
Qed.
End Qanz.

Module Qao0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanb.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition replay_setter_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")|_=>false end.
Local Example pair_sites_checked:
normal_region_check(YdtE YdiJ)YdiJ Ypp=true/\
List.filter replay_setter_site(subs Ypp)=[Yds3;YdsB;YWT].
Proof. vm_compute;split;reflexivity. Qed.
Definition YdvB f:=YdiJ f&&negb(YdiZ f||YdiT f||bool_decide(f=strlit "htab_set")).
Import Qanz.
Definition YdvC {F} root(en:state 64 F)(P:state 64 F->Prop)p f args:=
forall s pc ls rt ret t,lreach root en p s ->P s ->QJ.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach root en q prior ->clock t<clock prior ->P prior) ->P t.
Theorem YdvD {F}(start en copied u:state 64 F)cache roots protect:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en YDs copied ->lreach YDs copied Ypp u ->
Ya copied(strlit "cache")cache ->Ya u(strlit "new_roots")roots ->w2n cache<=w2n roots ->
YzB cache roots protect u ->YdtN en cache ->
(forall p f args,YdvB f=true ->YN p f args ->
YdvC Ypp u(YzB cache roots protect)p f args) ->
forall q caller,lreach Ypp u q caller ->YzB cache roots protect caller.
Proof.
intros M B Outer Copy Root Cache Roots Order Init Items Writers.
apply(YdvA Ypp u _ YdiJ(proj1 pair_sites_checked));[exact(Ydu5 _ _ _)| |exact Init].
intros p f args Family Here s pc ls rt ret t At Own Enter Body History.
pose proof(QanJ.YLx _ _ _ _ _ _ Root At)as Tail.
pose proof(QanJ.YLx _ _ _ _ _ _ Copy Tail)as Route.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Route))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
pose proof(path_mapped _ _ _ _ M Outer)as Me.
destruct(YdiZ f)eqn:Read.
{ destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup.
apply(Ydu5 _ _ _ s t);[exact(ProofBatch0063.Qakz.Ydic f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Body)|exact Own]. }
destruct(YdiT f)eqn:Alloc;[exact(Ydu6 s t cache roots protect f args pc ls rt ret Ms Alloc Own Enter Body)|].
destruct(bool_decide(f=strlit "htab_set"))eqn:Test.
2:{ assert(W:YdvB f=true)by(unfold YdvB;rewrite Family,Read,Alloc,Test;reflexivity).
exact(Writers p f args W Here s pc ls rt ret t At Own Enter Body History). }
apply bool_decide_spec in Test;subst f.
assert(In:List.In p(List.filter replay_setter_site(subs Ypp))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[E _];subst;reflexivity. }
rewrite(proj2 pair_sites_checked)in In;destruct In as[<-|[<-|[<-|[]]]];destruct Here as[_<-].
- eapply proj1;eapply(Ydu9 start s t cache roots protect(strlit "cache")(Var Local(strlit "addr"))(Const(n2w 1))pc ls rt ret M B Actual
(or_introl eq_refl)(Ydi5 copied s cache _ Cache Tail)Own);[|exact Enter|exact Body].
intros key V;exact(YdsD false en s cache key Me Route V(fun x Site=>Items _ x(or_intror eq_refl)Site)).
- apply YdtH;eapply proj1;eapply(Ydu9 start s t roots cache protect(strlit "new_roots")(Var Local(strlit "addr"))(Var Local(strlit "root"))pc ls rt ret M B Actual
(or_intror eq_refl)(YdtL u s roots _ Roots At)(YdtH _ _ _ _ Own));[|exact Enter|exact Body].
intros key V;pose proof(YdsD true en s cache key Me Route V(fun x Site=>Items _ x(or_intror eq_refl)Site));lia.
- eapply proj1;eapply(Ydu9 start s t cache roots protect(strlit "cache")(RField 1(Var Local(strlit "s2")))(Const(n2w 1))pc ls rt ret M B Actual
(or_introl eq_refl)(Ydi5 copied s cache _ Cache Tail)Own);[|exact Enter|exact Body].
intros key V;exact(YdsI en s cache key Me Route V(fun x Site=>Items _ x(or_introl eq_refl)Site)).
Qed.
End Qao0.

Module Qao1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao0 Qanb Qane QhT Qe8 QdW.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Example YdvE:List.filter replay_setter_site(subs replay)=[Yds3;YdsB;YWT].
Proof. vm_compute;reflexivity. Qed.
Definition YdvF {F}(en:state 64 F)cache:Prop:=
forall p caller args,lreach replay en p caller ->YN p(strlit "htab_set")args ->
exists roots,Ya caller(strlit "cache")cache/\Ya caller(strlit "new_roots")roots/\
w2n cache+88<=w2n roots/\YzB cache roots(YFq cache)caller.
Local Lemma YdvG {F}(en caller last:state 64 F)ws hi cache roots:
88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->YpR en ws hi caller ->
YzB cache roots(YFq cache)last ->
(forall a,YFq cache a ->memory last a=memory caller a) ->
YpR en ws hi last.
Proof.
intros Low Enough Old(_&Saved)(hp&r&b&Ptr&Lim&A&_&_&_&R&_)Writes.
assert(End:w2n cache<=w2n hp).
{ destruct(proj1 R)as(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);rewrite<-A;lia. }
split;[exists hp;split;[exact Ptr|split;lia]|].
intros a L U;rewrite Writes;[exact(Saved a L U)|].
exists(n2w 88),(w2n cache-88);change(w2n(n2w 88:word 64))with 88;unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Import QaU.
Theorem YdvH {F}(start en caller t:state 64 F)cache ws hi roots p args pc ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->
(forall q x,(q=YdsF \/q=Yds7) ->lreach replay en q x ->clock caller<=clock x ->
exists row,Ya x(strlit "sw")(Yx row) /\Ybe x cache row/\Yau row=20) ->
Ya caller(strlit "cache")cache ->Ya caller(strlit "new_roots")roots ->
w2n cache+88<=w2n roots ->YzB cache roots(YFq cache)caller ->
YN p(strlit "htab_set")args ->lreach replay en p caller ->YpR en ws hi caller ->
QJ.entry_call caller(strlit "htab_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(r,t) ->Yaf r ->YzB cache roots(YFq cache)t/\YpR en ws hi t.
Proof.
intros M B Scope Low Enough Older Items Cache Roots Order Pair Here At Prior Enter Run Flow.
pose proof(path_mapped _ _ _ _ M Scope)as Me.
pose proof(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _ At))as Actual.
destruct(YcF caller t(strlit "htab_set")args pc ls rt r(YP _ _(proj1 M)_ _ Actual)
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(In:List.In p(List.filter replay_setter_site(subs replay))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
rewrite YdvE in In;destruct In as[<-|[<-|[<-|[]]]];destruct Here as[_<-].
- destruct(Ydu9 start caller t cache roots(YFq cache)(strlit "cache")(Var Local(strlit "addr"))(Const(n2w 1))pc ls rt ret
M B Actual(or_introl eq_refl)Cache Pair
(fun key V=>YdsC false en caller cache key Me At V(fun x Site=>Items _ x(or_intror eq_refl)Site))Enter Run)as(New&Words).
exact(conj New(YdvG en caller t ws hi cache roots Low Enough Older Prior New Words)).
- destruct(Ydu9 start caller t roots cache(YFq cache)(strlit "new_roots")(Var Local(strlit "addr"))(Var Local(strlit "root"))pc ls rt ret
M B Actual(or_intror eq_refl)Roots(YdtH _ _ _ _ Pair)
ltac:(intros key V;pose proof(YdsC true en caller cache key Me At V(fun x Site=>Items _ x(or_intror eq_refl)Site));lia)Enter Run)as(New&Words).
pose proof(YdtH _ _ _ _ New)as PairT;exact(conj PairT(YdvG en caller t ws hi cache roots Low Enough Older Prior PairT Words)).
- destruct(Ydu9 start caller t cache roots(YFq cache)(strlit "cache")(RField 1(Var Local(strlit "s2")))(Const(n2w 1))pc ls rt ret
M B Actual(or_introl eq_refl)Cache Pair
(fun key V=>YdsH en caller cache key Me At V(fun x Site=>Items _ x(or_introl eq_refl)Site))Enter Run)as(New&Words).
exact(conj New(YdvG en caller t ws hi cache roots Low Enough Older Prior New Words)).
Qed.

Theorem YdvI {F}(start en:state 64 F)cache ws hi:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->
YdtN en cache ->YdvF en cache ->
forall p args,YN p(strlit "htab_set")args ->
Yhx replay en(YpR en ws hi)p(strlit "htab_set")args.
Proof.
intros M B Scope Low Enough Older Items Tables p args Here caller pc ls rt r t At Prior Enter Run Flow.
destruct(Tables p caller args At Here)as(roots&Cache&Roots&Order&Pair).
exact(proj2(YdvH start en caller t cache ws hi roots p args pc ls rt r M B Scope Low Enough Older
(fun q x It Reach _=>Items q x It Reach)Cache Roots Order Pair Here At Prior Enter Run Flow)).
Qed.
End Qao1.

Module Qao2.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qanv Qanx Qao1 Qao0 Qanz Qel.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YdvJ {F}(en:state 64 F)cache roots upper hi(s:state 64 F):=
YzB cache roots(YFq cache)s/\YpR en upper hi s.
Theorem YdvK {F}(start en copied gate:state 64 F)cache roots upper bs row storage hi p args:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->Ybe en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yx row) ->w2n bs+40<=w2n cache ->
Yan en bs 32(Yx storage) ->w2n upper<=w2n cache ->Ybe en upper storage ->Yau storage=20 ->
88<=hi ->112<=w2n cache ->hi<=w2n(Yx storage) ->
lchild replay en YDs copied ->lchild YDs copied Ypp gate ->
Ya copied(strlit "cache")cache ->Ya gate(strlit "new_roots")roots ->w2n cache+88<=w2n roots ->
YN p(strlit "htab_set")args ->
YdvC Ypp gate(YdvJ en cache roots upper hi)p(strlit "htab_set")args.
Proof.
intros M B Scope H Al Lim Row Bs Slot Fit Sw Upper Ready Width Hi Enough Floor Copy New Cache Roots Order Here
s pc ls rt ret t At(Pair&Interval)Enter Run History.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(QanJ.YLx _ _ _ _ _ _ Second At)as Tail.
pose proof(QanJ.YLx _ _ _ _ _ _ First Tail)as All.
assert(Decl:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Lt;destruct Enter as(vs&_&_&Tick);cbn[set_locals dec_clock clock set_clock]in Lt;lia. }
refine(YdvH start en s t cache upper hi roots p args pc ls rt(Some(panSem.Return ret))M B Scope Hi Enough Upper
_(Ydi5 copied s cache p Cache Tail)(YdtL gate s roots p Roots At)Order Pair Here All Interval Enter Run Logic.I).
intros q x Item Reach Old.
assert(Suffix:lreach Ypp gate q x).
{ apply(Ydv0 en copied gate x q Copy New);[destruct Item as[->| ->];discriminate|destruct Item as[->| ->];discriminate|exact Reach]. }
pose proof(proj2(History q x Suffix ltac:(lia)))as Words.
destruct(Ydv5 en x cache upper bs row storage hi q(path_mapped _ _ _ _ M Scope)H Al Lim Row Bs Slot Fit Sw Upper Ready Floor Item Reach Words)as(Local&Data).
exists storage;exact(conj Local(conj Data Width)).
Qed.
End Qao2.

Module Qao3.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QalE Qm6 QT QU Qci QdE QaU Qan1 QQ Qdn Qe8 Qab QdW Qaf Qao QJ QaS QuS Qan6 QanK Qaku Qaa QN Qa2 QG Qae.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Local Definition YdvL p:=
if invokes_name(strlit "encode_account")p
then YdtQ(strlit "enc")p||YdtQ(strlit "enc2")p
else true.

Local Example replay_account_calls_checked:
forallb YdvL(Qci.subs replay_body)=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma YdvM p key args:
YdtQ key p=true ->YN p(strlit "encode_account")args ->
List.nth_error args 4=Some(Var Local key).
Proof.
destruct p;cbn[YdtQ];try discriminate.
lazymatch goal with|-context[match ?ops with _=>_ end] =>
destruct ops as[|a[|b[|c[|d[|out[|extra more]]]]]]end;try discriminate.
destruct out;try discriminate;destruct v;try discriminate.
intros Check Here;cbn[YN]in Here;destruct Here as(_& <-).
apply andb_true_iff in Check as(_&Name);apply bool_decide_spec in Name;subst;reflexivity.
all:destruct out;intro Impossible;cbn in Impossible;try discriminate Impossible.
all:match goal with kind:varkind|- _=>destruct kind;discriminate Impossible end.
Qed.

Local Example account_encoder_decl:
FLOOKUP Yi(strlit "encode_account")=Some(
[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);
(strlit "code_hash",One);(strlit "out",One)],
(Yh guestFn_encode_account,One)) /\YeH(strlit "encode_account")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YdvN {F}(start en s t:state 64 F)ws lo hi upper p args body ls rt r:
mapped start ->reached QG.entry_call start replay_body en ->
You start en ws lo hi ->hi<=w2n upper ->
YaJ(w2n upper)(globals en) ->
lreach replay_body en p s ->YN p(strlit "encode_account")args ->
QJ.entry_call s(strlit "encode_account")args body ls rt ->
YpR en upper hi s ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
YpR en upper hi t.
Proof.
intros Map Scope Layout Hi Alloc At Here Enter(Heap&Keep)Run Flow.
pose proof(YP _ _(proj1 Map)_ _ Scope)as EntryCode.
pose proof(Yac _ _ _ _ At)as Reach.
pose proof(Yn _ _ _ _ _ _ Scope Reach)as Actual.
pose proof(YP _ _(proj1 Map)_ _ Actual)as Code.
pose proof(Ydsp start s p args Map Actual Here)as HashBinding.
destruct(YcF s t(strlit "encode_account")args body ls rt r
Code(proj2 account_encoder_decl)Enter Run Flow)as(ret& ->).
assert(Mark:invokes_name(strlit "encode_account")p=true).
{ unfold invokes_name;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(proj1(forallb_forall _ _)replay_account_calls_checked p(Qci.lreach_sub _ _ _ _ At))as SiteCheck.
unfold YdvL in SiteCheck;rewrite Mark in SiteCheck.
assert(Site:exists key,(key=strlit "enc" \/key=strlit "enc2") /\YdtQ key p=true).
{ apply orb_true_iff in SiteCheck as[First|Second];[exists(strlit "enc")|exists(strlit "enc2")];auto. }
destruct Site as(key&Key&Match).
destruct(YdtV en s(w2n upper)p key EntryCode Alloc At Key Match)as(out&Out&Low&Extent).
destruct(Ydh s(strlit "encode_account")args body ls rt _ _ _
4%nat(strlit "out")(Var Local key)Code Enter(proj1 account_encoder_decl)eq_refl
(YdvM p key args Match Here))as(destination& -> &Eval&Bound).
change(eval s(Var Local key)=Some(ValWord out))in Out.
rewrite Out in Eval;injection Eval as<-.
destruct Layout as(_&_&_&_&HashRoom&_).
assert(Scratch:forall scratch,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch) ->
w2n scratch+32<=hi).
{ intros scratch Pointer;rewrite HashBinding in Pointer;pose proof(HashRoom scratch Pointer);lia. }
assert(Width:w2n Yz+134<dimword 64)by(vm_compute;reflexivity).
destruct(Ydl0(set_locals ls(dec_clock s))t out ret Code Bound ltac:(lia)
(fun scratch Pointer=>ltac:(pose proof(Scratch scratch Pointer);lia))Run)
as(scratch&Pointer&Globals&Words).
pose proof(Scratch scratch Pointer)as Below.
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Words by(first[left;lia|right;lia]);exact(Keep a L U).
Qed.
End Qao3.

Module Qao4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qane Qalb Qala Qao3 QalE QuS QdE Qan Qjb Qan6.
Local Example parents:forallb YdmT(subs Ypp)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YdvO {F}(en caller:state 64 F)site xs:
lreach Ypp en site caller ->YN site(strlit "encode_account")xs ->
exists s key a ls rt val t,
lreach Ypp en(DecCall key One(strlit "alloc")[Const(n2w 128)]site)s/\
QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a ls rt/\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
caller=set_var key val(set_locals(locals s)t) /\List.nth_error xs 4=Some(Var Local key).
Proof.
intros Path Here.
assert(E:YdmO site=Some xs)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(Root:YdmO Ypp=None)by reflexivity.
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
pose proof(proj1(forallb_forall _ _)parents p(lreach_sub _ _ _ _ Prior))as Check.
destruct Edge;cbn[YdmT]in Check;unfold YdmP in Check.
- rewrite E in Check;discriminate.
- rewrite E in Check;discriminate.
- apply andb_true_iff in Check as[_ R];rewrite E in R;discriminate.
- destruct(negb _)in E;apply andb_true_iff in Check as[L R];[rewrite E in L|rewrite E in R];discriminate.
- rewrite E in Check;discriminate.
- discriminate E.
- rewrite E in Check;discriminate.
- rewrite E in Check;apply andb_true_iff in Check as[Binding Arg].
apply YdmR in Binding as(-> & -> & ->).
exists s,key,body,ls,rt,val,u;repeat split;try assumption;now apply YdmS.
Qed.

Theorem YdvP {F}(start en u caller t:state 64 F)cache roots protect ws lo hi p args pc ls rt ret:
mapped start ->reached QG.entry_call start(Yh guestFn_compute_state_root)en ->
You start en ws lo hi ->hi<=w2n cache ->w2n cache<=w2n roots ->
lreach(Yh guestFn_compute_state_root)en Ypp u ->
lreach Ypp u p caller ->YN p(strlit "encode_account")args ->
QJ.entry_call caller(strlit "encode_account")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach Ypp u q prior ->clock t<clock prior ->YzB cache roots protect prior) ->
YzB cache roots protect t.
Proof.
intros M Scope Layout Early Order Begin At Here Enter Run History.
pose proof(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _(QanJ.YLx _ _ _ _ _ _ Begin At)))as Actual.
pose proof(Ydsp start caller p args M Actual Here)as Hash.
pose proof(YP _ _(proj1 M)_ _ Actual)as C.
destruct(YdvO u caller p args At Here)
as(s&key&a&als&art&val&mid&Parent&Alloc&Returns& -> &Operand).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _(QanJ.YLx _ _ _ _ _ _ Begin Parent))))as Cs.
pose proof Alloc as(_&_&_&Time).
assert(Lt:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);
cbn[clock set_clock dec_clock set_var set_locals]in*;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(Ydh s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.Qala.alloc_decl eq_refl eq_refl)
as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(YdT(set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp&Ptr&Grow&Limit& -> &Mem&Glob).
set(bound:=set_var key(ValWord hp)(set_locals(locals s)mid))in*.
destruct(Ydh bound _ args pc ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.Qala.account_decl eq_refl Operand)
as(dst& -> &Ev&Dst).
change(FLOOKUP(locals s|+ (key,ValWord hp))key=Some(ValWord dst))in Ev.
rewrite FLOOKUP_UPDATE in Ev;destruct(decide(key=key));[injection Ev as<-|contradiction].
destruct(evaluate_invariants _ _ _ _ Returns)as(D&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D2&_&Byte2&_).
apply(YduG s t cache roots protect Order Own ltac:(etransitivity;[exact D2|exact D])ltac:(etransitivity;[exact Byte2|exact Byte])).
intros top H Lim Bound;unfold Yo in H;change(Yo s hp)in Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct Layout as(_&_&_&_&HashRoom&_).
assert(Small:forall ptr,FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord ptr) ->w2n ptr+32<=w2n cache).
{ intros ptr V;rewrite Hash in V;pose proof(HashRoom ptr V);lia. }
assert(Width:w2n Yz+134<dimword 64)by(vm_compute;reflexivity).
destruct(Ydl0(set_locals ls(dec_clock bound))t top ret C Dst ltac:(lia)
ltac:(intros ptr V;pose proof(Small ptr V);pose proof(w2n_lt cache);lia)Run)as(buf&Buf&Globals&Words).
split.
- exists(Yab top(n2w 128));split.
+unfold Yo;rewrite Globals;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yab top(n2w 128))));rewrite Glob,FLOOKUP_UPDATE;reflexivity.
+split;[pose proof(Grow Lim);lia|exact Limit].
- intros w Above Below;rewrite Words by(first[left;lia|right;pose proof(Small buf Buf);lia]).
exact(f_equal(fun m=>m w)Mem).
Qed.
End Qao4.

Module Qao5.
Import Base Classical.
Import words.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QdZ QT QU Qdn QaU Qm6 Qa86 Qo0 Qci QdI Qan1 QQ Qe8 Qbc Qab QdW Qao QJ QaS QanK Qaku QN Qa2 QqL Qae.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Local Lemma YdvQ args:
In args(allcalls(strlit "memcpy")replay_body) ->
exists src len,args=[Var Local(strlit "enc");src;len].
Proof.
assert(Calls:allcalls(strlit "memcpy")replay_body=
[[Var Local(strlit "enc");Op asm.Add[Var Local(strlit "vbuf");Const(n2w 40)];Var Local(strlit "w")]])
by(vm_compute;reflexivity).
rewrite Calls;intros[<-|[]];do 2 eexists;reflexivity.
Qed.

Theorem YdvR {F}(en s t:state 64 F)ws hi p args body ls rt r:
mapped en ->YaJ(w2n ws)(globals en) ->
lreach replay_body en p s ->YN p(strlit "memcpy")args ->
entry_call s(strlit "memcpy")args body ls rt ->
YpR en ws hi s ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
YpR en ws hi t.
Proof.
intros Map Alloc At Here Enter(Heap&Keep)Run Flow.
pose proof(path_mapped _ _ _ _ Map(Yac _ _ _ _ At))as SiteMap.
destruct(YcF s t(strlit "memcpy")args body ls rt r
(proj1 SiteMap)ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
destruct(YdvQ args(YfB _ _ _ _ _ _ At Here))as(src&len& ->).
assert(Mark:YdtP p=true).
{ unfold YdtP,invokes_name;destruct p;cbn[YN]in Here;try contradiction;
destruct Here as[->_];reflexivity. }
destruct(YdtU en s(w2n ws)p(proj1 Map)Alloc At Mark)as(base&Buffer&Low&Extent).
destruct(Ydh s(strlit "memcpy")[Var Local(strlit "enc");src;len]
body ls rt _ _ _ 0%nat(strlit "dst")(Var Local(strlit "enc"))(proj1 SiteMap)Enter YdOE eq_refl eq_refl)
as(dst& -> &Addr&Destination).
change(eval s(Var Local(strlit "enc"))=Some(ValWord base))in Buffer.
rewrite Buffer in Addr;injection Addr as<-.
destruct(Ydh s(strlit "memcpy")[Var Local(strlit "enc");src;len]
_ ls rt _ _ _ 2%nat(strlit "n")len(proj1 SiteMap)Enter YdOE eq_refl eq_refl)
as(count&_&_&Length).
set(z:=set_locals ls(dec_clock s))in*.
change(mapped z)in SiteMap.
assert(Frontier:YVM base+32<dimword 64).
{ unfold YVM;pose proof(w2n_lt Yz).
assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Limit:w2n Yz+32<dimword 64)by(vm_compute;reflexivity).
lia. }
pose proof(YbGv z t base count ret SiteMap Destination Length ltac:(lia)Run)as Fits.
assert(Length':Ya z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Length).
pose proof(YW9 z t base(w2n count)ret Destination Length' ltac:(lia)ltac:(lia)Run)as Outside.
pose proof(YNx z t _(proj1 SiteMap)Run)as Globals.
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
End Qao5.

Module Qao6.
Import QqL QdI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qane QamH Qao4 Qalc Qel Qala Qa86 Qo0 Qao5 Qdn Qbc QaU.
Local Definition invoke(f:funname)(p:prog 64):=match p with Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Local Definition allocate(p:prog 64):=match p with DecCall _ _ _[Const n]_=>bool_decide(n=n2w 40)|_=>false end.
Local Example copy_shape:
inside_mark allocate(invoke(strlit "memcpy"))Ypp=true/\
List.filter allocate(subs Ypp)=[ProofBatch0064.QamH.alloc_site].
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YdvS {F}(en caller:state 64 F)site xs:
lreach Ypp en site caller ->YN site(strlit "memcpy")xs ->
exists s a als art val mid,lreach Ypp en ProofBatch0064.QamH.alloc_site s/\
QJ.entry_call s(strlit "alloc")[Const(n2w 40)]a als art/\
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),mid) /\
caller=set_var(strlit "enc")val(set_locals(locals s)mid) /\xs=ProofBatch0064.QamH.copy_args.
Proof.
intros Path Here.
assert(Mark:invoke(strlit "memcpy")site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(Y1f _ _ _ en caller site(proj1 copy_shape)Path Mark)as(q&s&M&Parent&Tail).
assert(In:List.In q(List.filter allocate(subs Ypp)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Parent)|exact M]).
rewrite(proj2 copy_shape)in In;destruct In as[<-|[]].
destruct(lreach_first _ _ _ _ Tail)as[(-> &_)|(k&v&Edge&Route)];[discriminate(proj1 Here)|].
inversion Edge;subst;destruct(lreach_seq _ _ _ _ _ Route)as[(-> &_)|[At|(w&_&At)]];[contradiction| |].
- destruct(YGK _ _ _ _ _ _ At)as(-> & ->);destruct Here as[_ ->];do 6 eexists;repeat split;eassumption.
- pose proof(lreach_plain _ _ _ _ _ _ At)as ->;discriminate(proj1 Here).
Qed.
Theorem YdvT {F}(u caller t:state 64 F)cache roots protect p args pc ls rt ret:
mapped u ->w2n cache<=w2n roots ->lreach Ypp u p caller ->YN p(strlit "memcpy")args ->
QJ.entry_call caller(strlit "memcpy")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach Ypp u q prior ->clock t<clock prior ->YzB cache roots protect prior) ->
YzB cache roots protect t.
Proof.
intros M Order At Here Enter Run History.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mc.
destruct(YdvS u caller p args At Here)as(s&a&als&art&val&mid&Parent&Alloc&Returns& -> & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Parent))as Ms.
pose proof Alloc as(_&_&_&Time).
assert(Lt:clock t<clock s)by(pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);
cbn[clock set_clock dec_clock set_var set_locals]in*;lia).
pose proof(History _ s Parent Lt)as Own.
destruct(Ydh s _ _ a als art _ _ _ 0%nat _ _(proj1 Ms)Alloc ProofBatch0064.Qala.alloc_decl eq_refl eq_refl)
as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 40))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(YdT(set_locals als(dec_clock s))mid _ val(proj1 Ms)Narg Returns)as(hp&Ptr&Grow&Limit& -> &Mem&Glob).
set(bound:=set_var(strlit "enc")(ValWord hp)(set_locals(locals s)mid))in*.
destruct(Ydh bound _ _ pc ls rt _ _ _ 0%nat _ _(proj1 Mc)Enter YdOE eq_refl eq_refl)
as(dst& -> &Ev&Dst).
change(FLOOKUP(locals s|+ (strlit "enc",ValWord hp))(strlit "enc")=Some(ValWord dst))in Ev;rewrite FLOOKUP_UPDATE in Ev;cbn in Ev;injection Ev as<-.
destruct(Ydh bound _ _ _ ls rt _ _ _ 2%nat _ _(proj1 Mc)Enter YdOE eq_refl eq_refl)
as(count&_&_&Len).
destruct(evaluate_invariants _ _ _ _ Returns)as(D&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D2&_&Byte2&_).
apply(YduG s t cache roots protect Order Own ltac:(etransitivity;[exact D2|exact D])ltac:(etransitivity;[exact Byte2|exact Byte])).
intros top H Lim Bound;unfold Yo in H;change(Yo s hp)in Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
set(z:=set_locals ls(dec_clock bound))in*.
assert(Frontier:YVM top+32<dimword 64).
{ unfold YVM;assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Max:w2n Yz+32<dimword 64)by(vm_compute;reflexivity);lia. }
pose proof(YbGv z t top count ret Mc Dst Len ltac:(lia)Run)as Fits.
assert(Length:Ya z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Len).
pose proof(YW9 z t top(w2n count)ret Dst Length ltac:(lia)ltac:(lia)Run)as Words.
pose proof(YNx z t _(proj1 Mc)Run)as Globals.
split.
- exists(Yab top(n2w 40));split.
+unfold Yo;rewrite Globals;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yab top(n2w 40))));rewrite Glob,FLOOKUP_UPDATE;reflexivity.
+split;[pose proof(Grow Lim);lia|exact Limit].
- intros w Above Below;rewrite Words by(left;lia);exact(f_equal(fun m=>m w)Mem).
Qed.
End Qao6.

Module Qao7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qane Qao0 Qand QuS QdE Qva QbI QbH Qai Qan Qao4 Qao6 QamT QamP Qam.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YdvU f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["u256_to_be_min";"rlp_encode_bytes";"mpt_set";"mpt_root"]).
Local Lemma YdvV f:YdvB f=true ->YduD f=true \/f=strlit "mpt_from_witness" \/f=strlit "encode_account" \/f=strlit "memcpy" \/YdvU f=true.
Proof.
intros Check;pose proof Check as Family;unfold YdvB in Family;apply Bool.andb_true_iff in Family as[Family _].
unfold YdiJ in Family;apply existsb_exists in Family as(n&In&E);apply bool_decide_spec in E;subst f.
cbn[List.map]in In;repeat(destruct In as[<-|In];[vm_compute in Check|- *;intuition discriminate|]);contradiction.
Qed.
Theorem YdvW {F}(start en u:state 64 F)cache roots ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start replay en ->You start en ws lo hi ->hi<=w2n cache ->
lreach replay en Ypp u ->w2n cache+88<=w2n roots ->
forall p f args,YdvU f=false ->YdvB f=true ->YN p f args ->
YdvC Ypp u(YzB cache roots(YFq cache))p f args.
Proof.
intros M B Constants P S En Layout Early Begin Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ En(Yac _ _ _ _ Begin)))as Mu.
intros p f args Other Family Here;destruct(YdvV f Family)as[Reader|[Constructor|[Encode|[MemCopy|Writer]]]].
5:congruence.
4:{ subst f;intros s pc ls rt ret t Site Own Enter Run History.
exact(YdvT u s t cache roots(YFq cache)p args pc ls rt ret Mu ltac:(lia)Site Here Enter Run History). }
3:{ subst f;intros s pc ls rt ret t Site Own Enter Run History.
exact(YdvP start en u s t cache roots(YFq cache)ws lo hi p args pc ls rt ret M En Layout Early ltac:(lia)Begin Site Here Enter Run History). }
2:{ subst f;intros s pc ls rt ret t Site Own Enter Run _.
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _(QanJ.YLx _ _ _ _ _ _ Begin Site)))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.QamT.Ydpi start s p args 0 M B P S Actual(N.le_0_l _)Here)as(hp&fp&sp&Ptr&Ord).
destruct Enter as(vs&_&Lookup&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.QamT.witness_constructor_decl)Lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YduG s t cache roots(YFq cache)ltac:(lia)Own D Byte).
intros top Hp Cap Bound;unfold Yo in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
destruct(YdpU(set_locals ls(dec_clock s))t hp fp sp ret Ms Ptr Ord Run)as(Ht&Words).
split;[exact Ht|intros a Lo Hi;apply Words;[|exact Hi]].
destruct Layout as(Floor&_);change(w2n YG)with 2701132496 in Floor;lia. }
intros s pc ls rt ret t Site Own Enter Run _.
destruct Layout as(Floor&_&_&Nib&_).
apply(YduI start s t cache roots(YFq cache)p f args pc ls rt ret M B Constants P S ltac:(lia)
ltac:(intros ptr Found;pose proof(Nib ptr Found);lia)ltac:(lia)Reader
(Yn _ _ _ _ _ _ En(Yac _ _ _ _(QanJ.YLx _ _ _ _ _ _ Begin Site)))Here Own Enter Run).
Qed.

Theorem YdvX {F}(start en u:state 64 F)cache roots ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start replay en ->You start en ws lo hi ->hi<=w2n cache ->
lreach replay en Ypp u ->w2n cache+88<=w2n roots ->
(forall p f args,YdvU f=true ->YN p f args ->
YdvC Ypp u(YzB cache roots(YFq cache))p f args) ->
forall p f args,YdvB f=true ->YN p f args ->
YdvC Ypp u(YzB cache roots(YFq cache))p f args.
Proof.
intros M B Constants P S En Layout Early Begin Order Writers p f args Family Here.
destruct(YdvU f)eqn:Kind;[exact(Writers p f args Kind Here)|exact(YdvW start en u cache roots ws lo hi M B Constants P S En Layout Early Begin Order p f args Kind Family Here)].
Qed.

Theorem YdvY {F}(start en caller:state 64 F)cache row bs ws lo hi q:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->
YaP en cache row ->Yau row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
Yan en bs 72(Yx row) ->You start en ws lo hi ->hi<=w2n cache ->
YdtN en cache ->
(forall u roots p f args,lreach replay en Ypp u ->Ya u(strlit "new_roots")roots ->
YdvU f=true ->YN p f args ->
YdvC Ypp u(YzB cache roots(YFq cache))p f args) ->
q<>replay ->q<>YDs ->lreach replay en q caller ->
exists roots,Ya caller(strlit "cache")cache/\Ya caller(strlit "new_roots")roots/\
w2n cache+88<=w2n roots/\YzB cache roots(YFq cache)caller.
Proof.
intros M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items Writers D1 D2 At.
destruct(YdtM en caller cache row bs q(path_mapped _ _ _ _ M En)H Al Lim Row Size Bs Slot D1 D2 At)
as(copied&u&roots&Copy&Root&C&R&Order&Mu&Init&Tail).
pose proof(QanJ.YLx _ _ _ _ _ _ Copy Root)as Begin.
exists roots;split;[exact(Ydi5 copied caller cache _ C(QanJ.YLx _ _ _ _ _ _ Root Tail))|split;[exact(YdtL u caller roots _ R Tail)|split;[exact Order|]]].
eapply(YdvD start en copied u cache roots(YFq cache)M B En Copy Root C R ltac:(lia)Init Items);[|exact Tail].
exact(YdvX start en u cache roots ws lo hi M B Constants P S En Layout Early Begin Order
(fun p f args Mark Here=>Writers u roots p f args Begin R Mark Here)).
Qed.
End Qao7.

Module Qao8.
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
Import QanK Qan1 Qaku Qa2 QdZ Qul Q6M QPr Qbc Qdn Qao QJ Qaf Qab Qad Qae QaS QQ QT QN QU QbD QZ QID.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Local Definition YdvZ off:exp 64:=
Op asm.Add[Var Local(strlit "vbuf");Const(n2w off)].

Local Lemma Ydva {F}(s:state 64 F)base off:
Ya s(strlit "vbuf")base ->
eval s(YdvZ off)=Some(ValWord(base+n2w off)%w).
Proof.
intro Buffer;cbn[YdvZ eval OPT_MMAP];rewrite Buffer.
change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Local Definition Ydvb:exp 64:=
Op asm.Add[Var Local(strlit "vbuf");Const(n2w 8);Const(n2w 32)].

Local Lemma Ydvc {F}(s:state 64 F)base:
Ya s(strlit "vbuf")base ->
eval s Ydvb=Some(ValWord(base+n2w 40)%w).
Proof.
intro Buffer;cbn[Ydvb eval OPT_MMAP];rewrite Buffer.
change(Some(ValWord(base+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord(base+n2w 40)%w)).
rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.

Local Example replay_value_destinations:
(forall args,In args(allcalls(strlit "u256_to_be_min")replay_body) ->
exists v,args=[v;YdvZ 8]) /\
(forall args,In args(allcalls(strlit "rlp_encode_bytes")replay_body) ->
exists n,args=[Ydvb;YdvZ 8;n]).
Proof.
assert(Scalar:allcalls(strlit "u256_to_be_min")replay_body=[[Var Local(strlit "v");YdvZ 8]])by(vm_compute;reflexivity).
assert(String:allcalls(strlit "rlp_encode_bytes")replay_body=[[Ydvb;YdvZ 8;Var Local(strlit "n")]])by(vm_compute;reflexivity).
split;intros args Present.
- rewrite Scalar in Present;destruct Present as[<-|[]];eexists;reflexivity.
- rewrite String in Present;destruct Present as[<-|[]];eexists;reflexivity.
Qed.

Theorem Ydvd {F}(en s t:state 64 F)ws hi p args body ls sh ret:
mapped en ->YaJ(w2n ws)(globals en) ->
lreach replay_body en p s ->YN p(strlit "u256_to_be_min")args ->
entry_call s(strlit "u256_to_be_min")args body ls sh ->
YpR en ws hi s ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
YpR en ws hi t.
Proof.
intros Map Alloc At Here(values&Values&Lookup&_) (Heap&Keep)Run.
pose proof(YP _ _(proj1 Map)_ _(Yac _ _ _ _ At))as Code.
destruct(proj1 replay_value_destinations args(YfB _ _ _ _ _ _ At Here))as(value& ->).
assert(Mark:YdtO p=true).
{ unfold YdtO;destruct p;cbn[YN]in Here;try contradiction;
destruct Here as[->_];reflexivity. }
destruct(YdtT en s(w2n ws)p(proj1 Map)Alloc At Mark)as(base&Buffer&Low&Extent).
cbn[OPT_MMAP]in Values;rewrite(Ydva s base 8 Buffer)in Values.
destruct(eval s value)as[val|]in Values;[injection Values as<-|discriminate Values].
assert(Decl:FLOOKUP Yi(strlit "u256_to_be_min")=
Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],
(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
set(dst:=(base+n2w 8)%w)in*.
assert(Destination:Ya(set_locals
(FEMPTY|+ (strlit "a",val) |+ (strlit "out",ValWord dst))(dec_clock s))(strlit "out")dst).
{ unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fit:w2n dst=w2n base+8).
{ unfold dst;apply Yq;pose proof(w2n_lt Yz);lia. }
lazymatch type of Run with evaluate(_,?z)=_=>set(entry:=z)in*end.
destruct(YbE9 entry t dst ret Code Destination
ltac:(pose proof(w2n_lt Yz);lia)Run)as(length&Word&Bnd&Globals&Outside).
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.

Theorem Ydve {F}(en s t:state 64 F)ws hi p args body ls sh ret:
mapped en ->YaJ(w2n ws)(globals en) ->
lreach replay_body en p s ->YN p(strlit "rlp_encode_bytes")args ->
entry_call s(strlit "rlp_encode_bytes")args body ls sh ->
YpR en ws hi s ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
YpR en ws hi t.
Proof.
intros Map Alloc At Here(values&Values&Lookup&_) (Heap&Keep)Run.
pose proof(path_mapped _ _ _ _ Map(Yac _ _ _ _ At))as M.
destruct(proj2 replay_value_destinations args(YfB _ _ _ _ _ _ At Here))as(n& ->).
assert(Mark:YdtO p=true).
{ unfold YdtO;destruct p;cbn[YN]in Here;try contradiction;
destruct Here as[->_];reflexivity. }
destruct(YdtT en s(w2n ws)p(proj1 Map)Alloc At Mark)as(base&Buffer&Low&Extent).
cbn[OPT_MMAP]in Values;rewrite(Ydvc s base Buffer),(Ydva s base 8 Buffer)in Values.
destruct(eval s n)as[val|]in Values;[injection Values as<-|discriminate Values].
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_bytes")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],
(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Decl in Lookup.
destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
apply andb_true_iff in Shape as(_&Tests);apply bool_decide_spec in Tests;cbn[List.map]in Tests.
destruct(YdLm _ _ _ _ Tests)as(a&as0&Eq&_&Tail);injection Eq as<- <-.
destruct(YdLm _ _ _ _ Tail)as(b&bs0&Eq' &_&Rest);injection Eq' as<- <-.
destruct(YdLm _ _ _ _ Rest)as(c&cs0&Eq'' &LengthShape&_);injection Eq'' as<- <-.
cbn[snd]in LengthShape;destruct(Ye9 val(eq_sym LengthShape))as(length& ->).
lazymatch type of Run with evaluate(_,?z)=_=>set(entry:=z)in*end.
set(dst:=(base+n2w 40)%w)in*.
assert(Destination:Ya entry(strlit "dst")dst).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Length:Ya entry(strlit "n")length).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Fit:w2n dst=w2n base+40).
{ unfold dst;apply Yq;pose proof(w2n_lt Yz);lia. }
assert(Room:w2n Yz+128<dimword 64)by(vm_compute;reflexivity).
destruct(YbHG entry t dst length ret M Destination Length ltac:(lia)Run)
as(bytes&Positive&Width&Value&Globals&Outside).
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
End Qao8.

Module Qao9.
Import QdZ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao8 QanK QamG Qul Q6M QZ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydvf f:=bool_decide(f=strlit "u256_to_be_min") ||bool_decide(f=strlit "rlp_encode_bytes").
Local Example Ydvg:FLOOKUP Yi(strlit "u256_to_be_min")=Some(
[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example YdkV:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some(
[(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ydvh {F}(en s t:state 64 F)base p f args pc ls rt ret:
mapped en ->lreach replay en p s ->Ydvf f=true ->YN p f args ->
Ya s(strlit "vbuf")base ->w2n base+96<=w2n Yz ->
QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M At Writer Here Buf Room Enter Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Ms.
assert(Width:w2n Yz+168<dimword 64)by(vm_compute;reflexivity).
unfold Ydvf in Writer;apply orb_true_iff in Writer as[N|N];apply bool_decide_spec in N;subst f.
- destruct(proj1 Qao8.replay_value_destinations args(YfB _ _ _ _ _ _ At Here))as(value& ->).
destruct(Ydh s _ _ pc ls rt _ _ _ 1%nat _ _(proj1 Ms)Enter Ydvg eq_refl eq_refl)as(dst& -> &E&D).
rewrite(Qao8.Ydva s base 8 Buf)in E;injection E as<-.
pose proof(Yq base 8 ltac:(lia))as Fit.
destruct(YbE9(set_locals ls(dec_clock s))t _ ret(proj1 Ms)D ltac:(lia)Run)
as(n&Val&Range&Globals&Words).
split;[exact Globals|intros a Bound;apply Words;left;lia].
- destruct(proj2 Qao8.replay_value_destinations args(YfB _ _ _ _ _ _ At Here))as(n& ->).
destruct(Ydh s _ _ pc ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter YdkV eq_refl eq_refl)as(dst& -> &E&D).
rewrite(Qao8.Ydvc s base Buf)in E;injection E as<-.
destruct(Ydh s _ _ _ ls rt _ _ _ 2%nat _ _(proj1 Ms)Enter YdkV eq_refl eq_refl)as(count&_&_&Len).
pose proof(Yq base 40 ltac:(lia))as Fit.
destruct(YbHG(set_locals ls(dec_clock s))t _ count ret Ms D Len ltac:(lia)Run)
as(bytes&Pos&End&Val&Globals&Words).
split;[exact Globals|intros a Bound;apply Words;left;lia].
Qed.
End Qao9.

Module QaoA.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qane Qaki.
 
Definition Ydvi {F} primary secondary(protect:word 64->Prop)fence(s:state 64 F):Prop:=
exists r peer,Yx r=primary/\Yx peer=secondary/\Yau r=20/\Yau peer=20/\
YaP s fence r/\YaP s fence peer/\Yav(YZ peer)r/\
forall a,protect a ->YdhR fence r a/\YdhR fence peer a.
Definition YFO {F} primary secondary protect fence(s:state 64 F):=
YaJ(w2n fence)(globals s) /\Ydvi primary secondary protect fence s.
Lemma Ydvj {F} primary secondary protect fence(s:state 64 F):
Yo s fence ->YzB primary secondary protect s ->YFO primary secondary protect fence s.
Proof.
intros Hp(hp&a&b&H&L&Rest);unfold Yo in Hp,H;rewrite Hp in H;injection H as<-.
split;[exists fence;exact(conj Hp(conj(N.le_refl _)L))|exists a,b;exact Rest].
Qed.
Lemma Ydvk {F} primary secondary protect fence(s:state 64 F):
YFO primary secondary protect fence s ->YzB primary secondary protect s.
Proof.
intros((top&H&Grow&Limit) &a&b&A&B&X&Y&R&Q&Apart&P).
exists top,a,b;split;[exact H|split;[exact Limit|split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[exact(YdhT _ fence top _ R Grow)|split;[exact(YdhT _ fence top _ Q Grow)|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply YdtI;eassumption.
Qed.
Lemma Ydvl {F} primary secondary protect fence(s t:state 64 F):
Ydvi primary secondary protect fence s ->memaddrs t=memaddrs s ->be t=be s ->
(forall r,YaP s fence r ->(Yx r=primary \/Yx r=secondary) ->
forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a) ->
Ydvi primary secondary protect fence t.
Proof.
intros(a&b&A&B&X&Y&R&Q&Apart&P)D Byte Frame.
exists a,b;split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[|split;[|exact(conj Apart P)]]]]]].
- exact(Yep s t fence a R D Byte(Frame a R(or_introl A))).
- exact(Yep s t fence b Q D Byte(Frame b Q(or_intror B))).
Qed.
Lemma Ydvm {F} primary secondary protect fence(s t:state 64 F):
YFO primary secondary protect fence s ->YaJ(w2n fence)(globals t) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
YFO primary secondary protect fence t.
Proof.
intros(_&R)H D B Keep;split;[exact H|apply(Ydvl _ _ _ _ s t R D B)].
intros row Rdy Eq base size addr Seg Cell;apply Keep;exact(proj2(YduF s fence row base size addr(proj1 Rdy)Seg Cell)).
Qed.
Lemma Ydvn {F} primary secondary protect fence(s t:state 64 F):
Yl t=Yl s ->YFO primary secondary protect fence s ->YFO primary secondary protect fence t.
Proof.
intros E Own;apply(Ydvm _ _ _ _ s t Own).
- rewrite(f_equal(@globals 64 F)E:globals t=globals s);exact(proj1 Own).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros a _;exact(f_equal(fun z=>memory z a)E).
Qed.
End QaoA.

Module QaoB.
Import Qa2 Qae QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QcG Qcs Ql3 QbN Qft QfO Qao QaS QJ Qaf QN QT Qdn.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Parameters.
Import QamL Qan2 Qao5 Qan1 QanK QdZ Qci QqL Qa86 QdI Qm6 Qab Qo0 QQ.
Local Abbreviation replay_body:=Ytl.

Local Example pass_heap_checks:
YjS[]replay_body=true/\YhI replay_body=true/\
excludes_site YlQ Yl2 replay_body=true/\
List.forallb(YaG Ydsa writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ydvo {F}(en s:state 64 F)floor p:
code en=Yi ->YaJ floor(globals en) ->
reached replay_body en p s ->Ydsa p=true ->
YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct pass_heap_checks as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached replay_body en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Ym9 replay_body en floor Code NoReset Ydsa
Table Marks Pure Alloc p s Site Observer).
Qed.

Theorem Ydvp {F}(en caller t:state 64 F)(fence:word 64)p args pc ls rt ret:
mapped en ->YaJ(w2n fence)(globals en) ->lreach Ytl en p caller ->
YN p(strlit "memcpy")args ->QJ.entry_call caller(strlit "memcpy")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
globals t=globals caller/\forall a,w2n a+8<=w2n fence ->memory t a=memory caller a.
Proof.
intros M H At Here Enter Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mc.
assert(Mark:YdtP p=true)by(unfold YdtP,invokes_name;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(Placed:YNJ caller(strlit "enc")40(w2n fence)).
{ apply(YdsZ Ytl en(strlit "enc")40(w2n fence)YdtP p caller(proj1 M)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity));[|exact At|exact Mark].
intros q s Site;destruct q;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(Ydvo en s(w2n fence)_(proj1 M)H(Yac _ _ _ _ Site)_);vm_compute;reflexivity. }
destruct Placed as(base&Buf&Low&Extent).
assert(Args:List.nth_error args 0=Some(Var Local(strlit "enc"))).
{ pose proof(YfB _ _ _ _ _ _ At Here)as Seen.
let xs:=eval vm_compute in(allcalls(strlit "memcpy")Ytl)in change(List.In args xs)in Seen.
destruct Seen as[<-|[]];reflexivity. }
destruct(Ydh caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Mc)Enter YdOE eq_refl Args)as(dst& -> &E&D).
change(Ya caller(strlit "enc")dst)in E;unfold Ya in E,Buf;rewrite Buf in E;injection E as<-.
pose proof(YfB _ _ _ _ _ _ At Here)as Seen.
let xs:=eval vm_compute in(allcalls(strlit "memcpy")Ytl)in change(List.In args xs)in Seen.
destruct Seen as[<-|[]].
destruct(Ydh caller _ _ _ ls rt _ _ _ 2%nat _ _(proj1 Mc)Enter YdOE eq_refl eq_refl)as(count&_&_&Len).
set(z:=set_locals ls(dec_clock caller))in*.
assert(Frontier:YVM base+32<dimword 64).
{ unfold YVM;assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Max:w2n Yz+32<dimword 64)by(vm_compute;reflexivity);lia. }
pose proof(YbGv z t base count ret Mc D Len ltac:(lia)Run)as Fits.
assert(Length:Ya z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Len).
pose proof(YW9 z t base(w2n count)ret D Length ltac:(lia)ltac:(lia)Run)as Words.
split;[exact(YNx z t _(proj1 Mc)Run)|intros a Bound;apply Words;left;lia].
Qed.
End QaoB.

Module QaoC.
Import QdZ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao9 QamL QaoA QaoB.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydvq f:=YdiZ f||Ydvf f||bool_decide(f=strlit "alloc")||
bool_decide(f=strlit "memcpy")||bool_decide(f=strlit "mpt_set").
Local Example checked_storage_calls:normal_region_check(YdtE Ydvq)Ydvq Ytl=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydvr {F}(en u:state 64 F)cache roots protect buf:
mapped en ->lreach replay en Ytl u ->Ya u(strlit "vbuf")buf ->w2n buf+96<=w2n Yz ->
YFO cache roots protect buf u ->
(forall p args,YN p(strlit "mpt_set")args ->YdtF Ytl u
(YFO cache roots protect buf)p(strlit "mpt_set")args) ->
forall q caller,lreach Ytl u q caller ->YFO cache roots protect buf caller.
Proof.
intros M Loop Buf Room Init Trie.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Loop))as Mu.
apply(YdtG Ytl u _ Ydvq checked_storage_calls);[exact(Ydvn _ _ _ _)| |exact Init].
intros p f args Family Here s pc ls rt ret t At Own Enter Run.
pose proof(QanJ.YLx _ _ _ _ _ _ Loop At)as Route.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Ms.
destruct(YdiZ f)eqn:Read.
{ destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup;apply(Ydvn _ _ _ _ s t);
[exact(ProofBatch0063.Qakz.Ydic f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Run)|exact Own]. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(Ydvf f)eqn:Encoder.
{ assert(HereBuf:Ya s(strlit "vbuf")buf).
{ unfold Ya;rewrite(YiH(strlit "vbuf")Ytl u p s(proj1(proj2(proj2 ProofBatch0064.QamL.pass_checked)))At);exact Buf. }
destruct(Ydvh en s t buf p f args pc ls rt ret M Route Encoder Here HereBuf Room Enter Run)as(G&Old).
apply(Ydvm _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old]. }
unfold Ydvq in Family;rewrite Read,Encoder in Family;cbn in Family.
repeat rewrite orb_true_iff in Family.
destruct Family as[[A|C]|T];apply bool_decide_spec in A||apply bool_decide_spec in C||apply bool_decide_spec in T;subst f.
- destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup.
destruct(proj1 Own)as(hp&H&Bound&Lim).
destruct(YdiW s t(strlit "alloc")vs pc ls rt hp ret ltac:(vm_compute;reflexivity)Ms H Lim Lookup Run)
as((top&Ptr&Grow&Limit) &Words).
apply(Ydvm _ _ _ _ s t Own);[exists top;split;[exact Ptr|split;lia]|exact D|exact Byte|intros a Fit;apply Words;lia].
- destruct(Ydvp u s t buf p args pc ls rt ret Mu(proj1 Init)At Here Enter Run)as(G&Old).
apply(Ydvm _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old].
- exact(Trie p args Here s pc ls rt ret t At Own Enter Run).
Qed.
End QaoC.

Module QaoD.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao9 QamL QamN Qalc Qel QanK.
Local Definition Ydvs(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "vbuf") &&bool_decide(f=strlit "alloc")|_=>false end.
Local Example Ydvt:inside_mark Ydvs YdtO Ypp=true/\
List.filter Ydvs(subs Ypp)=[YdpQ] /\
List.filter YdtO(subs ProofBatch0064.QamN.YdpN)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydvu {F}(en caller:state 64 F)p:
lreach Ypp en p caller ->YdtO p=true ->
exists s a als art val t,lreach Ypp en YdpQ s/\QJ.entry_call s(strlit "alloc")[Const(n2w 96)]a als art/\
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) /\
let loop_start:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals s)t))in
lreach Ypp en Ytl loop_start/\lreach Ytl loop_start p caller.
Proof.
intros Site Target.
destruct(Y1f Ydvs YdtO Ypp en caller p(proj1 Ydvt)Site Target)
as(q&s&Mark&At&Path).
assert(Seen:List.In q(List.filter Ydvs(subs Ypp)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 Ydvt))in Seen;destruct Seen as[<-|[]].
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q&v&Edge&From)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Pass;inversion Edge;subst.
do 6 eexists;split;[exact At|split;[eassumption|split;[eassumption|]]].
destruct(lreach_first _ _ _ _ From)as[(-> &_)|(q&st&E&Rest)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ Pass E)as Pair;inversion E;subst.
match goal with Eq:eval _(Const _) =Some _|- _=>cbn[eval]in Eq;injection Eq as<- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Inside|(v&Done&Wrong)]];[discriminate Target| |].
- split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|exact Inside].
- assert(Absent:List.In p(List.filter YdtO(subs ProofBatch0064.QamN.YdpN)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Wrong)|exact Target]).
rewrite(proj2(proj2 Ydvt))in Absent;contradiction.
Qed.
End QaoD.

Module QaoE.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao9 QaoA QaoC QamL QamN QaoD Qala QaM QanK Qdn QdZ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Ydvv {F}(en u caller t:state 64 F)cache roots protect p f args pc ls rt ret:
mapped en ->lreach replay en Ypp u ->lreach Ypp u p caller ->
Ydvf f=true ->YN p f args ->QJ.entry_call caller f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach Ypp u q prior ->clock t<clock prior ->YzB cache roots protect prior) ->
(forall fence q args,YN q(strlit "mpt_set")args ->
YdtF Ypp u(YFO cache roots protect fence)q(strlit "mpt_set")args) ->
YzB cache roots protect t.
Proof.
intros M Begin At Encoder Here Enter Run History Trie.
pose proof(QanJ.YLx _ _ _ _ _ _ Begin At)as Route.
assert(Mark:YdtO p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Encoder. }
destruct(Ydvu u caller p At Mark)as(s&a&als&art&val&mid&Parent&Alloc&Returns&Visit&Tail).
pose proof(YP _ _(proj1 M)_ _(Yac _ _ _ _(QanJ.YLx _ _ _ _ _ _ Begin Parent)))as Cs.
pose proof Alloc as(_&_&_&Nz).
assert(Lt:clock t<clock s).
{ pose proof(YaE _ _ _ _(Yac _ _ _ _ Tail));pose proof(evaluate_clock _ _ _ _ Returns);
pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in*;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(Ydh s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.Qala.alloc_decl eq_refl eq_refl)
as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(YdT(set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp&Ptr&Grow&Limit& -> &Mem&Glob).
change(Yo s hp)in Ptr.
set(beg:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")(ValWord hp)(set_locals(locals s)mid)))in*.
pose proof(Ydvj cache roots protect hp s Ptr Own)as Before.
destruct(proj1 Before)as(old&H&_&Lim);unfold Yo in Ptr;rewrite Ptr in H;injection H as<-.
pose proof(Grow Lim)as Room;change(w2n(n2w 96:word 64))with 96 in Room.
assert(Hp:YaJ(w2n hp)(globals beg)).
{ exists(Yab hp(n2w 96));split;[change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 96))));rewrite Glob,FLOOKUP_UPDATE;reflexivity|split;lia]. }
destruct(evaluate_invariants _ _ _ _ Returns)as(D&_&Byte&_).
assert(Init:YFO cache roots protect hp beg)
by(exact(Ydvm _ _ _ _ s beg Before Hp D Byte(fun w _=>f_equal(fun m=>m w)Mem))).
assert(Buf:Ya beg(strlit "vbuf")hp)by(unfold beg,Ya;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Tables:YFO cache roots protect hp caller).
{ eapply(Ydvr en beg cache roots protect hp M(QanJ.YLx _ _ _ _ _ _ Begin Visit)Buf ltac:(lia)Init);[|exact Tail].
intros q as0 Call st b ls0 rt0 r z Path Current In Exec;exact(Trie hp q as0 Call st b ls0 rt0 r z(QanJ.YLx _ _ _ _ _ _ Visit Path)Current In Exec). }
assert(Local:Ya caller(strlit "vbuf")hp)by(unfold Ya;rewrite(YiH(strlit "vbuf")Ytl beg p caller(proj1(proj2(proj2 ProofBatch0064.QamL.pass_checked)))Tail);exact Buf).
destruct(Ydvh en caller t hp p f args pc ls rt ret M Route Encoder Here Local ltac:(lia)Enter Run)as(G&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D2&_&B2&_).
apply(Ydvk _ _ _ hp).
apply(Ydvm _ _ _ _ caller t Tables);[rewrite G;exact(proj1 Tables)|exact D2|exact B2|exact W].
Qed.
End QaoE.

Module QaoF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qane Qao0 Qand QuS QdE Qva QbI QbH Qai Qan Qao4 Qao6 QamT QamP Qam.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qao7 QaoE QaoA Qao9.
Theorem Ydvw {F}(en:state 64 F)cache:
mapped en ->
(forall u roots p f args,lreach replay en Ypp u ->Ya u(strlit "new_roots")roots ->
(f=strlit "mpt_set" \/f=strlit "mpt_root") ->YN p f args ->forall fence,
YdtF Ypp u(YFO cache roots(YFq cache)fence)p f args) ->
forall u roots p f args,lreach replay en Ypp u ->Ya u(strlit "new_roots")roots ->
YdvU f=true ->YN p f args ->
YdvC Ypp u(YzB cache roots(YFq cache))p f args.
Proof.
intros M Trie.
intros u roots p f args Begin R Family Here s pc ls rt ret t At Own Enter Run History.
assert(Cases:Ydvf f=true \/f=strlit "mpt_set" \/f=strlit "mpt_root").
{ unfold YdvU in Family;apply existsb_exists in Family as(n&In&E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
repeat(destruct In as[<-|In];[vm_compute;tauto|]);contradiction. }
destruct Cases as[Encoder|Writer].
- apply(Ydvv en u s t cache roots(YFq cache)p f args pc ls rt ret M
Begin At Encoder Here Enter Run History).
intros fence site operands Call;exact(Trie u roots site _ operands Begin R(or_introl eq_refl)Call fence).
- pose proof Own as(hp&a&b&Ptr&Rest).
apply(Ydvk _ _ _ hp).
exact(Trie u roots p f args Begin R Writer Here hp s pc ls rt ret t At(Ydvj _ _ _ hp s Ptr Own)Enter Run).
Qed.

Theorem Ydvx {F}(start en caller:state 64 F)cache row bs ws lo hi q:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->
YaP en cache row ->Yau row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
Yan en bs 72(Yx row) ->You start en ws lo hi ->hi<=w2n cache ->
YdtN en cache ->
(forall u roots p f args,lreach replay en Ypp u ->Ya u(strlit "new_roots")roots ->
(f=strlit "mpt_set" \/f=strlit "mpt_root") ->YN p f args ->forall fence,
YdtF Ypp u(YFO cache roots(YFq cache)fence)p f args) ->
q<>replay ->q<>YDs ->lreach replay en q caller ->
exists roots,Ya caller(strlit "cache")cache/\Ya caller(strlit "new_roots")roots/\
w2n cache+88<=w2n roots/\YzB cache roots(YFq cache)caller.
Proof.
intros M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items Trie.
apply(YdvY start en caller cache row bs ws lo hi q M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items).
exact(Ydvw en cache(path_mapped _ _ _ _ M En)Trie).
Qed.
End QaoF.

Module QaoG.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QQ Qab Qe8 Qai QdW Qao QJ QaS QhT QuS Qao3 Qaky QamT Qao5 Qakz Qaku Qanc Qao8 Qand QbH QN Qa2 QG.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Definition Ydvy(f:funname):bool:=
List.existsb(fun name=>bool_decide(f=name))(List.map strlit
["htab_set";"mpt_set";"mpt_root"]).

Definition Ydvz {F}(en:state 64 F)ws hi:Prop:=
forall p f args,Ydvy f=true ->YN p f args ->
Yhx replay_body en(YpR en ws hi)p f args.

Local Lemma Ydw0 f:
YdiJ f=true ->
YdiZ f=true \/YdiT f=true \/
f=strlit "mpt_from_witness" \/f=strlit "u256_to_be_min" \/
f=strlit "rlp_encode_bytes" \/f=strlit "memcpy" \/f=strlit "encode_account" \/YduD f=true \/Ydvy f=true.
Proof.
unfold YdiJ;intro Family.
apply existsb_exists in Family as(name&Seen&Equal);apply bool_decide_spec in Equal;subst f.
cbn[List.map]in Seen.
repeat(destruct Seen as[<-|Seen];[vm_compute;tauto|]);contradiction.
Qed.

Local Example replay_registry_encoders_quiet:
YeH(strlit "u256_to_be_min")=true/\YeH(strlit "rlp_encode_bytes")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Ydw1 {F}(start en fin:state 64 F)ws lo hi upper lower outcome p f args:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
You start en ws lo hi ->hi<=w2n upper ->
YaJ(w2n upper)(globals en) ->
optional_account_frame replay_body en(YpR en upper hi) ->
YdiJ f=true ->YN p f args ->
(Ydvy f=true ->Yhx replay_body en(YpR en upper hi)p f args) ->
Yhx replay_body en(YpR en upper hi)p f args.
Proof.
intros Map Base Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc Optional Family Here Writers.
pose proof(path_mapped _ _ _ _ Map Scope)as EntryMap.
destruct(Ydw0 f Family)as[Reader|[Allocator|[Constructor|[Scalar|[Rlp|[Copy|[Account|[WitnessReader|Writer]]]]]]]].
- apply Ytg;exact(Ydie en upper hi p f args(proj1 EntryMap)Reader).
- apply Ytg;exact(YdiY en upper hi p f args EntryMap Allocator).
- subst f;apply Ytg.
exact(Ydpj start en fin upper hi lower outcome p args
Map Base Standalone Saved Scope Whole Low Hi Here).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
destruct(YcF s t(strlit "u256_to_be_min")args body ls rt r
(Yc2 _ _ _ _(proj1 EntryMap)At)(proj1 replay_registry_encoders_quiet)Enter Run Flow)as(ret& ->).
exact(Ydvd en s t upper hi p args body ls rt ret
EntryMap Alloc At Here Enter Own Run).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
destruct(YcF s t(strlit "rlp_encode_bytes")args body ls rt r
(Yc2 _ _ _ _(proj1 EntryMap)At)(proj2 replay_registry_encoders_quiet)Enter Run Flow)as(ret& ->).
exact(Ydve en s t upper hi p args body ls rt ret
EntryMap Alloc At Here Enter Own Run).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
exact(YdvR en s t upper hi p args body ls rt r
EntryMap Alloc At Here Enter Own Run Flow).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
exact(YdvN start en s t ws lo hi upper p args body ls rt r
Map Scope Layout Ceiling Alloc At Here Enter Own Run Flow).
- exact(YduE en upper hi p f args(proj1 EntryMap)WitnessReader Here Optional).
- exact(Writers Writer).
Qed.
Theorem Ydw2 {F}(start en fin:state 64 F)ws lo hi upper lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
You start en ws lo hi ->hi<=w2n upper ->
YaJ(w2n upper)(globals en) ->
optional_account_frame replay_body en(YpR en upper hi) ->
Ydvz en upper hi ->
YdiL en upper hi.
Proof.
intros M B P S At Run Low Hi Layout Ceiling Alloc Opt Writers p f args Family Here.
exact(Ydw1 start en fin ws lo hi upper lower outcome p f args M B P S At Run Low Hi Layout Ceiling Alloc Opt Family Here
(fun Writer=>Writers p f args Writer Here)).
Qed.

Theorem Ydw3 {F}(start en fin:state 64 F)ws lo hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
You start en ws lo hi ->hi<=w2n ws ->
YaJ(w2n ws)(globals en) ->
optional_account_frame replay_body en(YpR en ws hi) ->
Ydvz en ws hi ->
YdiL en ws hi.
Proof. exact(Ydw2 start en fin ws lo hi ws lower outcome). Qed.
End QaoG.

Module QaoH.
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
Import QxK QDP QaB QT QU QcR Qhw Qan Qva QbI QdE QQ QcB Qab Qai QaD Qaf Qao QJ Qag QaS QuS Qan8 Qaky Qanc QanA QaoG Qaku QbH Qaa QN Qa2 QG QaVG Qam.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Abbreviation leaf_body:=(Yh guestFn_ws_account_leaf).
Import QanB.
Theorem Ydw4 {F}(start en final:state 64 F)ws lo hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,final) ->lower<=clock final ->
You start en ws lo hi ->hi<=w2n ws ->
YaJ(w2n ws)(globals en) ->
optional_account_frame replay_body en(YpR en ws hi).
Proof.
intros M B Constants P S At Run Low(Sponge&_&_&Nibble&_)Hi Alloc.
exact(YdtB false start en final ws hi lower outcome M B Constants P S At Run Low Sponge Nibble Hi Alloc).
Qed.

Theorem Ydw5 {F}(start en final:state 64 F)ws lo hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,final) ->lower<=clock final ->88<=hi ->
You start en ws lo hi ->hi<=w2n ws ->
YaJ(w2n ws)(globals en) ->
Ydvz en ws hi ->YdiL en ws hi.
Proof.
intros Map Base Constants Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc Writers.
exact(Ydw3 start en final ws lo hi lower outcome
Map Base Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc
(Ydw4 start en final ws lo hi lower outcome
Map Base Constants Standalone Saved Scope Whole Low Layout Ceiling Alloc)Writers).
Qed.
End QaoH.

Module QaoI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QMn QQ Qab Qai Qag Qaf Qao QJ QdP QhT QuS QamT Qama Qaku QbH QN QYa Qa2 QG Qad Qae Qamd.

Open Scope N_scope.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Opaque evaluate Yi.

Import QamX Qame Qamf Qal5 Qan.

Import panProps.
Import SourceSemantics.
Import Qamg QaoH QaoG Qva QbI Qaj Qau Qde Qcn QaS.

Definition Ydw6 {F}(start:state 64 F):Prop:=
forall en,reached QG.entry_call start replay_body en ->
exists ws hp lo hi,
w2n YG<=lo/\w2n YG+16<=hi/\
Yo en hp/\w2n hp<=w2n Yz/\w2n ws+8<=w2n hp/\hi<=w2n ws/\
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\
You start en ws lo hi/\Ydvz en ws hi.

Theorem Ydw7 {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
Ydw6 start ->Ydq7 start.
Proof.
intros M B Constants Pr Sv Registry.
intros en At;destruct(Registry en At)as(ws&hp&lo&hi&Floor&Room&Heap&Limit&Fit&Hi&Ws&Layout&Frames).
exists ws,hp,lo,hi;split;[exact Floor|split;[lia|split;[exact Heap|split;[exact Limit|split;[exact Fit|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]].
destruct(evaluate(replay_body,en))as[res fin]eqn:Run.
assert(Small:88<=hi)by(change(w2n YG)with 2701132496 in Room;lia).
assert(Alloc:YaJ(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
exact(Ydw5 start en fin ws lo hi 0 res M B
Constants Pr Sv At Run(N.le_0_l _)Small Layout Hi
Alloc Frames).
Qed.
End QaoI.

Module QaoJ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoF Qao1 QaoA QaoI QaoG QuS QbI Qva QbH Qai Qan QhT Qao0.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydw8 f:=f=strlit "mpt_set" \/f=strlit "mpt_root".
Definition Ydw9 {F}(en:state 64 F)cache:Prop:=
forall u roots p f args,lreach replay en Ypp u ->Ya u(strlit "new_roots")roots ->
Ydw8 f ->YN p f args ->forall fence,
YdtF Ypp u(YFO cache roots(YFq cache)fence)p f args.
Definition YdwA {F}(en:state 64 F)cache:Prop:=
exists bs row,YaP en cache row/\Yau row=20/\FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
Yan en bs 72(Yx row) /\YdtN en cache.
Theorem YdwB {F}(start en:state 64 F)ws cache lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->
hi<=w2n ws ->w2n ws<=w2n cache ->You start en ws lo hi ->YdwA en cache ->
Ydw9 en cache ->
(forall p f args,Ydw8 f ->YN p f args ->Yhx replay en(YpR en ws hi)p f args) ->
Ydvz en ws hi.
Proof.
intros M B Constants P S En H Al Lim Hi Older Layout(bs&row&Row&Size&Bs&Slot&Items)Tables Trie.
assert(Setters:YdvF en cache).
{ intros p caller args At Here;eapply(Ydvx start en caller cache row bs ws lo hi p M B Constants P S En H Al Lim
Row Size Bs Slot Layout ltac:(lia)Items Tables);[| |exact At];intros ->;discriminate(proj1 Here). }
intros p f args Family Here.
unfold Ydvy in Family;apply existsb_exists in Family as(n&In&E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
destruct In as[<-|[<-|[<-|[]]]];[|apply Trie;[left;reflexivity|exact Here]|apply Trie;[right;reflexivity|exact Here]].
pose proof(proj1 Layout)as Floor;change(w2n YG)with 2701132496 in Floor.
exact(YdvI start en cache ws hi M B En ltac:(lia)ltac:(lia)Older Items Setters p args Here).
Qed.
End QaoJ.

Module QaoK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QanL Qalc Qan1 Qel QdZ QoL QcH QamM QbN QQ QoX QbJ Qdn.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation mark:=QanL.YdtW.
Local Definition YdwC(p:prog 64):=match p with
|Call _ f[Var Local k;Var Local arg] |DecCall _ _ f[Var Local k;Var Local arg]_=>
bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "mpt") &&bool_decide(arg=strlit "root")|_=>false end.
Definition YdwD:=Eval vm_compute in List.hd Skip(List.filter mark(subs replay)).
Local Definition following:=match YdwD with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Definition call_root:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")].
Local Example allocation_scan:inside_mark mark YdwC replay=true/\List.filter mark(subs replay)=[YdwD] /\allcalls(strlit "mpt_root")following=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdwE {F}(origin:prog 64)(en caller:state 64 F)p:
inside_mark mark YdwC origin=true ->List.filter mark(subs origin)=[YdwD] ->
mapped en ->lreach origin en p caller ->YN p(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")] ->
exists before upper,lreach origin en YdwD before/\clock caller<clock before/\Yo before upper/\
Ya caller(strlit "root")upper/\Yo caller(Yab upper(n2w 32)) /\
memory caller=memory before/\memaddrs caller=memaddrs before/\be caller=be before/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals caller)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n Yz ->w2n upper+32<=w2n(Yab upper(n2w 32))) /\w2n(Yab upper(n2w 32))<=w2n Yz.
Proof.
intros Check Marks M At Here.
assert(Mark:YdwC p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(Y1f mark YdwC origin en caller p Check At Mark)as(q&before&Is&Visit&Path).
assert(In:List.In q(List.filter mark(subs origin)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq call_root following))before p caller)in Path.
destruct(YmY _ _ _ _ _ _ _ _ Path)as[(-> &_)|(pc&al&ar&value&last&Allocation&Run&_&Tail)];[discriminate(proj1 Here)|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> &_)|[Direct|(mid&_&After)]];[contradiction Here| |].
2:{ pose proof(YfB _ _ _ _ _ _ After Here)as Bad;rewrite(proj2(proj2 allocation_scan))in Bad;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(-> & ->)|(q&u&E&_)];[|inversion E].
pose proof(Yc2 _ _ _ _(proj1 M)Visit)as Code.
destruct(Ydh before _ _ pc al ar _ _ _ 0%nat _ _ Code Allocation ProofBatch0064.QamM.alloc_decl eq_refl eq_refl)
as(bytes& -> &Eq&Narg).
change(Some(ValWord(n2w 32))=Some(ValWord bytes))in Eq;injection Eq as<-.
destruct(YdT(set_locals al(dec_clock before))last _ value Code Narg Run)
as(upper&Hp&Grow&Lim& -> &Mem&G).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Earlier:clock last<clock before).
{ destruct Allocation as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_locals dec_clock set_clock]in*;lia. }
exists before,upper;split;[exact Visit|split;[exact Earlier|split;[exact Hp|split;[reflexivity|split;[|split;[exact Mem|split;[exact D|split;[exact Byte|split;[|exact(conj Grow Lim)]]]]]]]]].
- unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(Yab upper(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intros k Diff;change(FLOOKUP(globals last)k=FLOOKUP(globals before)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.


Theorem YdwF {F}(en caller:state 64 F)p:
mapped en ->lreach Ypp en p caller ->YN p(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")] ->
exists before upper,lreach Ypp en YdwD before/\clock caller<clock before/\Yo before upper/\
Ya caller(strlit "root")upper/\Yo caller(Yab upper(n2w 32)) /\
memory caller=memory before/\memaddrs caller=memaddrs before/\be caller=be before/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals caller)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n Yz ->w2n upper+32<=w2n(Yab upper(n2w 32))) /\w2n(Yab upper(n2w 32))<=w2n Yz.
Proof. exact(YdwE Ypp en caller p eq_refl eq_refl). Qed.
End QaoK.

Module QaoL.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qaw Qae Qad Qfi Qa5 QaI Qdj QdM QY Qas Qane Qaq.
Open Scope N_scope.
Lemma YdwG {F}(s t:state 64 F)hp top r old:
Ybe s hp r ->Ybe t top old ->
(forall off,off=48 \/off=80 ->memory s(Yx r+n2w off)%w=memory t(Yx old+n2w off)%w) ->Yx r=Yx old ->
w2n(array_order(table_arrays_at r))+(YcZ(table_arrays_at r)+1)*8<=w2n top.
Proof.
intros(_&_&_&_&_&_&_&Bound&p&next&live&slots&Lay&Header&_)
(_&_&_&_&_&_&_&OldBound&p' &next' &live' &slots' &OldLay&OldHeader&_)Mem Same.
pose proof(proj2(Header 80 _ ltac:(right;right;left;reflexivity)))as Cap.
pose proof(proj2(OldHeader 80 _ ltac:(right;right;left;reflexivity)))as OldCap.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Lay))))))))))as End.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 OldLay))))))))))as OldEnd.
destruct End as(_&Cur);destruct OldEnd as(_&Prior).
unfold Yj in Cap,OldCap,Cur,Prior;rewrite(Mem 48(or_introl eq_refl)),Prior in Cur;injection Cur as Ord.
rewrite(Mem 80(or_intror eq_refl)),OldCap in Cap;injection Cap as Eq.
rewrite !N.mod_small in Eq by(pose proof(w2n_lt hp);pose proof(w2n_lt top);lia).
rewrite<-Eq;rewrite<-Ord;exact OldBound.
Qed.
Lemma YdwH {F}(s t:state 64 F)hp top r old:
Ybe s hp r ->Ybe t top old ->
memory s=memory t ->Yx r=Yx old ->
w2n(array_order(table_arrays_at r))+(YcZ(table_arrays_at r)+1)*8<=w2n top.
Proof.
intros R Old Mem Addr;apply(YdwG s t hp top r old R Old);[intros;now rewrite Mem,Addr|exact Addr].
Qed.
Theorem YdwI {F}(s t:state 64 F)hp top r old:
Ybe s hp r ->Ybe t top old ->
(forall off,off=48 \/off=80 ->memory s(Yx r+n2w off)%w=memory t(Yx old+n2w off)%w) ->
Yx r=Yx old ->Ybe s top r.
Proof.
intros R Old Words Same;pose proof(YdwG s t hp top r old R Old Words Same)as Bound.
destruct R as(Base&Width&Stride&Half&Ak&An&Ao&End&Rows);repeat first[assumption|split].
Qed.
Theorem YdwJ {F}(s t:state 64 F)hp top r old b n a:
Ybe s hp r ->Ybe t top old ->memory s=memory t ->
Yx r=Yx old ->YZ r b n ->YB b n a ->w2n a+8<=w2n top.
Proof.
intros Row Old Mem Same Seg Cell. pose proof(YdwH s t hp top r old Row Old Mem Same)as Bound.
destruct Row as(Base&Width&Stride&Half&Ak&An&Ao&End&Rows).
assert(Ready:Ybe s top r)by(repeat first[assumption|split]).
exact(proj2(YduF s top r b n a Ready Seg Cell)).
Qed.
End QaoL.

Module QaoM.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qaw Qae Qad Qfi Qa5 QaI Qdj QdM QY Qas Qane Qaq.
Open Scope N_scope.
Import QaoL QanG Qcp.
Lemma YdwK {F}(s t:state 64 F)cache roots protect dst hp row b n a:
YzB cache roots protect s ->Yo s dst ->memory t=memory s ->
Ybe t hp row ->(Yx row=cache \/Yx row=roots) ->
YZ row b n ->YB b n a ->w2n a+8<=w2n dst.
Proof.
intros(top&primary&secondary&H&_&Prim&Sec&_&_&P&S&_)Hp Mem Row[Addr|Addr]Seg Cell;
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
- exact(YdwJ t s hp dst row primary b n a Row(proj1 P)Mem(eq_trans Addr(eq_sym Prim))Seg Cell).
- exact(YdwJ t s hp dst row secondary b n a Row(proj1 S)Mem(eq_trans Addr(eq_sym Sec))Seg Cell).
Qed.

Lemma YdwL {F}(s:state 64 F)cache roots(dst:word 64)hp row b n a:
w2n dst+32<=w2n cache ->w2n cache<=w2n roots ->Ybe s hp row ->
(Yx row=cache \/Yx row=roots) ->
YZ row b n ->YB b n a ->w2n dst+32<=w2n a.
Proof.
intros Out Ord Row Addr Seg Cell;destruct(YduF s hp row b n a Row Seg Cell)as(Low&_).
destruct Addr as[E|E];rewrite E in Low;lia.
Qed.
End QaoM.

Module QaoN.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QanL Qalc Qan1 Qel QdZ QoL QcH QamM QbN QQ QoX QbJ Qdn QaoK QaoM QanG QanH Qa5.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Example replay_digest_decl:FLOOKUP Yi(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdwM {F}(en gate caller:state 64 F)cache roots external protect cut p args body ls rt:
mapped en ->Ya en(strlit "out")external ->w2n external+32<=w2n cache ->w2n cache<=w2n roots ->
lreach replay en Ypp gate ->lreach Ypp gate p caller ->YN p(strlit "mpt_root")args ->
QJ.entry_call caller(strlit "mpt_root")args body ls rt ->cut<=clock caller ->
(forall q prior,lreach Ypp gate q prior ->cut<clock prior ->YzB cache roots protect prior) ->
exists dst,body=Yh guestFn_mpt_root/\Ya(set_locals ls(dec_clock caller))(strlit "out")dst/\
w2n dst+32<=dimword 64/\
forall fence row b n a,Ybe caller fence row ->(Yx row=cache \/Yx row=roots) ->
YZ row b n ->YB b n a ->
w2n a+8<=w2n dst \/w2n dst+32<=w2n a.
Proof.
intros M External ExtGap Order Begin At Here Enter Cut History.
pose proof(QanJ.YLx _ _ _ _ _ _ Begin At)as Full.
pose proof(Yc2 _ _ _ _(proj1 M)Full)as Code.
pose proof(YfB _ _ _ _ _ _ Full Here)as Shape.
change(In args[[Var Local(strlit "mpt");Var Local(strlit "root")];[Var Local(strlit "state_mpt");Var Local(strlit "out")]])in Shape.
destruct Shape as[<-|[<-|[]]].
- destruct(YdwF gate caller p(path_mapped _ _ _ _ M(Yac _ _ _ _ Begin))At Here)
as(before&upper&Path&Time&H&Out&Hp&Mem&D&Byte&Globals&Grow&Limit).
pose proof(History _ _ Path ltac:(lia))as Tables.
pose proof Tables as(top&r&peer&Old&Cap&_);unfold Yo in H,Old;rewrite H in Old;injection Old as<-.
destruct(Ydh caller _ _ body ls rt _ _ _ 1%nat _ _ Code Enter replay_digest_decl eq_refl eq_refl)
as(w& -> &Eval&Word);change(Ya caller(strlit "root")w)in Eval;unfold Ya in Eval,Out;rewrite Out in Eval;injection Eval as<-.
exists upper;split;[reflexivity|split;[exact Word|split;[specialize(Grow Cap);pose proof(w2n_lt(Yab upper(n2w 32)));lia|]]].
intros fence row b n a Row Addr Seg Cell;left;exact(YdwK before caller cache roots protect upper fence row b n a Tables H Mem Row Addr Seg Cell).
- assert(Out:Ya caller(strlit "out")external).
{ unfold Ya;rewrite(YiH(strlit "out")replay en p caller ltac:(vm_compute;reflexivity)Full);exact External. }
destruct(Ydh caller _ _ body ls rt _ _ _ 1%nat _ _ Code Enter replay_digest_decl eq_refl eq_refl)
as(w& -> &Eval&Word);change(Ya caller(strlit "out")w)in Eval;unfold Ya in Eval,Out;rewrite Out in Eval;injection Eval as<-.
exists external;split;[reflexivity|split;[exact Word|split;[pose proof(w2n_lt cache);lia|]]].
intros fence row b n a Row Addr Seg Cell;right;exact(YdwL caller cache roots external fence row b n a ExtGap Order Row Addr Seg Cell).
Qed.
End QaoN.

Module QaoO.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QanG Qcp Qaki Qad Qae Qas QaS.
Open Scope N_scope.
Import QaoN QT Qa2 Qao Qao0 QanH QanI Qaf QJ QQ QU Qa5 Qaq QaI.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QanI QanJ Qaks QdZ Qaa QanH QaH.
Local Example no_table_constructor:
allcalls(strlit "htab_copy")Ypp=[] /\allcalls(strlit "htab_new")Ypp=[].
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdwN {F}(gate prior:state 64 F)q:
lreach Ypp gate q prior ->q<>replay/\q<>YDs.
Proof.
intros P;split;intros ->.
- pose proof(YfB _ _ _ _ _ _ P(conj eq_refl eq_refl:YN replay(strlit "htab_copy")_))as Bad.
rewrite(proj1 no_table_constructor)in Bad;exact Bad.
- pose proof(YfB _ _ _ _ _ _ P(conj eq_refl eq_refl:YN YDs(strlit "htab_new")_))as Bad.
rewrite(proj2 no_table_constructor)in Bad;exact Bad.
Qed.
Import QanI.
End QaoO.

Module QaoP.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qanv.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Lemma YdwO {F}(en caller last:state 64 F)upper hi k sh f args tail:
mapped en ->reached replay en(DecCall k sh f args tail)caller ->YdiT f=true ->
lchild(DecCall k sh f args tail)caller tail last ->
YpR en upper hi caller ->YpR en upper hi last.
Proof.
intros M At Name Edge Prior;inversion Edge;subst.
match goal with Run:evaluate(_,_)=(Some(panSem.Return _),?z),Enter:QJ.entry_call _ _ _ _ _ _|- _=>
exact(YdiY en upper hi _ f args M Name caller _ _ _ _ z At Prior Enter Run Logic.I)end.
Qed.
Theorem YdwP {F}(en copied gate:state 64 F)cache hi:
mapped en ->Yo en cache ->w2n cache<=w2n Yz ->
lchild replay en YDs copied ->lchild YDs copied Ypp gate ->
YpR en cache hi gate.
Proof.
intros M H Lim Copy New.
assert(Init:YpR en cache hi en)by(split;[exists cache;exact(conj H(conj(N.le_refl _)Lim))|intros;reflexivity]).
assert(First:YpR en cache hi copied).
{ exact(YdwO en en copied cache hi _ _ _ _ _ M(reached_root _ _)eq_refl Copy Init). }
exact(YdwO en copied gate cache hi _ _ _ _ _ M
(Yac _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Copy))eq_refl New First).
Qed.
End QaoP.

Module QaoQ.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv QaE5 QBI Qaq.
Definition YdwQ(base:word 64)bytes(a:word 64):=exists out:word 64,w2n base<=w2n out+80/\w2n out+96<=w2n base+bytes/\cells(YYe out(n2w 0)(n2w 0))a.
Lemma YdwR {F}(s t:state 64 F)tab keys nodes ord pos size stride cap next heap key value ret base bytes:
mapped s ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
((Yd6 s tab/\Ydf s tab(n2w 0)next cap stride/\w2n next<=cap/\w2n pos<cap/\
YdE s tab keys nodes ord pos size stride cap) \/
(Yky size/\YvD s tab keys nodes ord size stride cap pos next/\
0<w2n next/\w2n next<=cap+1/\(w2n next<=cap ->w2n pos<cap))) ->
88<=w2n base ->w2n base+bytes<=w2n heap ->YnB base bytes tab keys nodes ord cap stride ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,YdwQ base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Fits(HT&KS&NS&OS)Run a Own.
destruct Own as(out&Low&End&Cell).
refine(Ybjw s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia)Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+intros c Includes;destruct Includes as[->| ->];unfold YvA;
rewrite Yq by(pose proof(w2n_lt heap);lia);unfold YU in KS,NS,OS;repeat split;lia.
+destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.

Lemma YdwS(base hp:word 64)a:
88<=w2n base ->w2n base+16<=w2n hp ->(a=base \/a=(base+n2w 8)%w) ->YdwQ base 16 a.
Proof.
intros Low Bound Cell;pose proof(w2n_lt hp)as Top.
exists(n2w(w2n base-80));assert(E:w2n(n2w(w2n base-80):word 64)=w2n base-80)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite E;lia|split;[rewrite E;lia|]].
destruct Cell as[->| ->];[left|right];apply w2n_11;rewrite !Yq,E;lia.
Qed.
End QaoQ.

Module QaoR.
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
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Q3h Qbj QUT QabZ Qabd Qaba QaoQ.
Theorem YdwT {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let cap:=YcZ a in
Ybe s hp r ->Yo s hp ->w2n hp<=w2n Yz ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->YdwQ base bytes cell ->w2n base+bytes<=w2n hp ->YnB base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&pos&frontier&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Routed)].
- exact(Yd6v s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+assert(Room:w2n pos<cap)by(unfold Ytz in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,YcZ;lia).
assert(Rdy:YvD s tab(array_keys a)(array_nodes a)(array_order a)size(Qas.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier/\w2n frontier<=cap+1/\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(YdwR s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V(or_intror(conj Width(conj Rdy Bounds)))LowBase Top Apart Run cell Len).
+refine(Yd75 s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.

Definition YDn hp row w:Prop:=
exists base bytes,88<=w2n base/\w2n base+bytes<=w2n(hp:word 64) /\
YnB base bytes(Yx row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))
(array_order(table_arrays_at row))(YcZ(table_arrays_at row))(Qas.table_stride row) /\
YB base bytes w/\YdwQ base bytes w.
Theorem YdwU {F}(s t:state 64 F)hp row key value ret w:
Ybe s hp row ->Yo s hp ->w2n hp<=w2n Yz ->mapped s ->
Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YDn hp row w ->memory t w=memory s w.
Proof.
intros R H L M T K V Run(b&n&Low&End&Apart&Cell&Packet).
exact(YdwT s t hp row key value ret R H L M T K V Run b n w Low Packet End Apart Cell).
Qed.
Import Qyw.
End QaoR.

Module QaoS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw Qabf QpK Qcp QlS Qyw Qaq Qa5 QaI Qas QaS Qib.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaki QaoQ QaoR.
Lemma YdwV {F}(t:state 64 F)hp stop row nodes ord w:
Ybe t stop(relocated_row row hp nodes ord) ->w2n hp<=w2n stop ->
YDn hp row w ->YDn stop(relocated_row row hp nodes ord)w.
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots& ((_&NR&_) &_&KN&_) &_)
Grow(base&bytes&Low&Top& (Header&_) &Own).
exists base,bytes;split;[exact Low|split;[lia|split;[|exact Own]]].
unfold YnB;split;[exact Header|].
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;unfold YU;repeat split;left;lia.
Qed.
Theorem YdwW {F}(s t:state 64 F)hp row key value ret:
YaP s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
w2n key+Yau row+7<=w2n(Yx row) ->mapped s ->
Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r,Yx r=Yx row/\Yau r=Yau row/\
Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\YaP t stop r/\
forall w,YDn hp row w ->memory t w=memory s w/\YDn stop r w.
Proof.
intros Row H Al Lim Older M T K V Run.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YGk(w2n hp)s t _ M Alloc Run Logic.I)as(top&Ptr&Grow).
destruct(Yd77 s t hp row key(Word value)ret Row H Al Lim Older M T K V Run)as[Same|(ns&ord&stop&P&A&New)].
- exists top,row;split;[reflexivity|split;[reflexivity|split;[exact Ptr|split;[exact Grow|split;[exact(YdhT t hp top row Same(proj1 Grow))|]]]]].
intros w Sep;split;[exact(YdwU s t hp row key value ret w(proj1 Row)H Lim M T K V Run Sep)|].
destruct Sep as(b&n&Low&End&Apart&Own);exists b,n;split;[exact Low|split;[lia|exact(conj Apart Own)]].
- unfold Yo in P;rewrite Ptr in P;injection P as<-.
exists top,(relocated_row row hp ns ord);split;[reflexivity|split;[reflexivity|split;[exact Ptr|split;[exact Grow|split;[exact New|]]]]].
intros w Sep;split;[exact(YdwU s t hp row key value ret w(proj1 Row)H Lim M T K V Run Sep)|].
exact(YdwV t hp top row ns ord w(proj1 New)(proj1 Grow)Sep).
Qed.
End QaoS.

Module QaoT.
Import Base Classical.
Import words.
Import panSem.
Import Qal6 Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QamA Qalv QalX QN QT Qaf.
Import Ast.
Import Qyw Qas QaI Qib Qjb QU QaS QQ QJ ProtectedGlobal Qah Qa3 Qae.
Import QanD QaoS QaoR Qcp QalY.
Theorem YdwX {F}(s t:state 64 F)h hp out root sec live kinds row key value ret region:
Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
YaP s hp row ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+Yau row+7<=w2n(Yx row) ->
mapped s ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(forall a,YBK s h hp root sec live kinds a ->YDn hp row a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists next newrow,Yo t next/\w2n hp<=w2n next<=w2n Yz/\Yx newrow=Yx row/\
Yau newrow=Yau row/\YaP t next newrow/\Ymf t h next out root sec live kinds/\
YgE t(w2n next)region live kinds/\
forall a,YBK t h next root sec live kinds a ->YDn next newrow a.
Proof.
intros Graph Paths Row Al Lim Fit M T K V Apart Run.
pose proof Graph as(H&_&_&_&_&_&Blocks&_).
destruct(YdwW s t hp row key value ret Row H Al Lim Fit M T K V Run)as(next&r&A&Z&Ptr&Grow&New&Kept).
set(writes:=fun a=>~YBK s h hp root sec live kinds a).
assert(Change:YvJ writes(memory s)(memory t)).
{ intros a Not;destruct(classic(YBK s h hp root sec live kinds a))as[In|Off];[exact(proj1(Kept a(Apart a In)))|contradiction]. }
assert(Nodes:Yij(cells(YMZ h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:Yij(cells(Y8z h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:Yij(Ydk5 s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
assert(Hash:FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch"))
by(exact(Yap _ _(proj1 mpt_scratch_checks)(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
pose proof(Ydk6 s t h hp next out root sec live kinds _ _ writes Graph Ptr(proj1 Grow)Hash Run Change Nodes Head Slices)as End.
exists next,r;split;[exact Ptr|split;[exact Grow|split;[exact A|split;[exact Z|split;[exact New|split;[exact End|split]]]]]].
- exact(YdmL s t h hp next out root sec live kinds region writes Blocks Paths Change Nodes End).
- intros a In;enough(Old:YBK s h hp root sec live kinds a)by(exact(proj2(Kept a(Apart a Old)))).
destruct In as[Node|[Handle|(n&keyp&len&Member&Kind&P&L&Cell)]];[left;exact Node|right;left;exact Handle|right;right].
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;eapply(Nodes _);[|exact Hit];exists n;split;[exact Member|].
pose proof(proj1 Blocks n Member)as Room;destruct Kind as[Kind|Kind];rewrite Kind in Room|-*;cbn[Ydl]in Room|-*;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists n,keyp,len;rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L;auto.
Qed.
End QaoT.

Module QaoU.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qas QaoR QaH Qaq Qad QaoQ QanD Qane Qal6 Qal5 Qal3 QaO Qq3 QRm QSB QalX QaSf QZ Qa5 Qaw Qalv QfD Q3g.
Open Scope N_scope.
Lemma YdwY {F}(s:state 64 F)fence row b size:
Ybe s fence row ->w2n fence<=w2n b ->
YnB b size(Yx row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))
(array_order(table_arrays_at row))(YcZ(table_arrays_at row))(Qas.table_stride row).
Proof.
intros(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_)Bound.
unfold YnB,YU;repeat split;right;lia.
Qed.
Theorem YdwZ {F}(s t:state 64 F)fence row h hp out root sec live kinds:
Ybe s fence row ->88<=w2n fence ->w2n fence<=w2n h ->aligned 3 hp ->
Ymf t h hp out root sec live kinds ->
(forall n,live n ->w2n fence<=w2n n) ->Ywa t(w2n fence)live kinds ->
forall a,YBK t h hp root sec live kinds a ->YDn hp row a.
Proof.
intros R Low Handle Al Graph Nodes Paths a Cell.
pose proof Graph as(_&_&End&_&_&_&Blocks&_&_&_&_&Stored&_).
assert(Head:cells(Y8z h root sec)a ->YDn hp row a).
{ intros At;exists h,16;split;[lia|split;[exact End|split;[exact(YdwY s fence row h 16 R Handle)|split]]].
- destruct At as[->| ->];unfold YB;[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- apply(YdwS h hp a ltac:(lia)End);exact At. }
assert(Interior:forall n,live n ->w2n fence<=w2n a ->w2n a+8<=w2n hp ->YDn hp row a).
{ intros n In B E;pose proof(Nodes n In);pose proof(proj1 Blocks n In);pose proof(YoT(kinds n)).
exists fence,(w2n hp-w2n fence);assert(C:YB fence(w2n hp-w2n fence)a)by(unfold YB;lia).
split;[exact Low|split;[lia|split;[apply(YdwY s fence row);[exact R|lia]|split;[exact C|]]]].
eapply(Ybld _ _ _ hp Low);[lia|lia|exact C]. }
destruct Cell as[(n&In&Start&Finish)|[H|Path]];[apply(Interior n In);pose proof(Nodes n In);pose proof(proj1 Blocks n In);lia|exact(Head H)|].
destruct Path as(n&k&l&In&K&Key&Len&C).
apply(Interior n In(Paths n In K k l Key Len a C)).
destruct(Stored n In K)as(key&len&E&Fld&Slice&_).
rewrite Key in E;injection E as<-;rewrite Len in Fld;injection Fld as<-.
destruct Slice as[->|[Fit _]];[destruct C as(i&Bound&_);change(i<0)in Bound;lia|].
pose proof(YcF0 k l _ a Fit(w2n_lt hp)C)as Bound.
destruct C as(i&_& ->);unfold byte_align in*;rewrite w2n_align in*.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(k+n2w i)%w/8*8+8<=w2n hp);change(w2n(k+n2w i)%w/8*8<w2n hp)in Bound;lia.
Qed.
End QaoU.

Module QaoV.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QuS QaWz QaVb QG QJ Qaf QT QN QU QQ QdE Qan Qav Qae Qad QaS Qab.

Open Scope N_scope.

Import Qalu QalQ Qalq Qal5 QBC QaWM Qo4 QRm QSB Qal2 QaWL QyM QaNM Qalt QBy.
Theorem Ydwa {F}(start owner en t:state 64 F)ws lo hi hash ret(fence:word 64):
Yo en fence ->mapped en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->You start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->Ya en(strlit "db")db) ->
Ya en(strlit "root_hash")hash ->Y8 en ->YaJ(w2n ws)(globals en) ->
memaddrs en=memaddrs owner ->be en=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory en a=memory owner a) ->
evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return ret),t) ->
exists top kinds live root,ret=ValWord root/\YJW t top live kinds/\YgC live root/\
Yvk t(w2n top)live kinds/\
w2n fence<=w2n top/\(forall n,live n ->w2n fence<=w2n n) /\Ywa t(w2n fence)live kinds.
Proof.
intros Fence M Low Room(Sponge&_&_&_&HashRoom&db&rows&count&Cell&Extent&Registry)Range Db Hash
(hp&fp&sp&Arena&Order)Alloc Dom Byte Keep Run.
pose proof(proj1 Arena)as H;destruct Alloc as(top&Top&Fit&Cap);rewrite H in Top;injection Top as<-.
unfold Yo in Fence;rewrite H in Fence;injection Fence as<-.
assert(Credit:YaJ(w2n ws)(globals en))by(exists hp;auto).
destruct(YdnE en t hp fp sp db hash rows count lo hi ret M Arena Order(Registry en Credit Dom Byte Keep)
ltac:(lia)ltac:(lia) (Db db Cell)Hash Run)as(bound&kinds&live&root&Result&Final&Forest&Sep&In&Extras&Paths&CA).
destruct Final as(last&Hlast&Bd&Limit).
destruct(YcQe en t hp fp sp ret M Arena Order Run)as(other&Ho&Up&_).
unfold Yo in Ho;rewrite Hlast in Ho;injection Ho as<-.
exists last,kinds,live,root;split;[exact Result|split;[|split;[exact In|split;[exact(Ydn8 t _ _ live kinds Bd Paths)|]]]].
- apply(Ydn6 t hp bound last lo hi kinds live Forest Sep Extras Hlast Bd Up Limit Low ltac:(lia)ltac:(lia)).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
- split;[exact Up|split;[|exact CA]].
intros node Member;destruct(Sep node Member)as[Bad|Above];[destruct(kinds node);cbn[Ydl]in Bad;lia|lia].
Qed.
End QaoV.

Module QaoW.
Import Base.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QuS QaWz QaVb QG QJ Qaf QT QN QU QQ QdE Qan Qav Qae Qad QaS Qab.

Open Scope N_scope.

Import Qalu QalQ Qalq Qal5 QBC QaWM Qo4 QRm QSB Qal2 QaWL QyM QaNM Qalt QBy.
Import extra.
Import QamU QamV QNT Qaw QaN Qaa Qac Qam.
Local Opaque evaluate Yi.
Import QaoV QamW Qq3.
Theorem Ydwb {F}(start owner s t:state 64 F)ws lo hi hash sec ret(fence:word 64):
Yo s fence ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_mpt_from_witness)s ->
Ya s(strlit "secured")sec ->w2n YG<=lo ->w2n YG+16<=w2n ws ->
You start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->Ya s(strlit "db")db) ->Ya s(strlit "root_hash")hash ->
Y8 s ->YaJ(w2n ws)(globals s) ->memaddrs s=memaddrs owner ->be s=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory owner a) ->
evaluate(Yh guestFn_mpt_from_witness,s)=(Some(panSem.Return ret),t) ->
exists h out root live kinds,ret=ValWord h/\
FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
Ymf t h(Yab h(n2w 16))out root sec live kinds/\Yvk t(w2n h)live kinds/\w2n fence<=w2n h/\(forall n,live n ->w2n fence<=w2n n) /\Ywa t(w2n fence)live kinds.
Proof.
intros Fence M B At Sec Low Room Registry Range Db Hash Arenas Alloc Dom Byte Keep E.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Run&Tail& ->).
destruct(Yyr _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(vs2&pc2&ls2&rt2&val2&z2&last2&A2&L2&First&R2&Second&_).
rewrite Args in A2;injection A2 as<-;rewrite Look in L2;injection L2 as<- <- <-;rewrite Run in R2;injection R2 as<- <-.
assert(Fn:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Operands:forall db hash,Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->
Ya(set_locals ls(dec_clock s))(strlit "db")db/\
Ya(set_locals ls(dec_clock s))(strlit "root_hash")hash).
{ intros key row KeyArg HashArg.
cbn[OPT_MMAP eval]in Args;rewrite KeyArg,HashArg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as LocalShape _.
unfold Ya;cbn[set_locals locals];rewrite<-LocalShape,!FLOOKUP_FUPDATE_LIST;auto. }
pose proof Registry as Info;destruct Info as(_&_&_&_&_&db&rows&count&Cell&_).
destruct(Operands db hash(Db db Cell)Hash)as(DbEn&HashEn).
assert(Param:forall x,memory owner ws=panSem.Word x ->Ya(set_locals ls(dec_clock s))(strlit "db")x).
{ intros x Hx;rewrite Cell in Hx;injection Hx as<-;exact DbEn. }
destruct(Ydwa start owner(set_locals ls(dec_clock s))z ws lo hi hash val fence Fence
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At First))Low Room Registry Range Param HashEn Arenas Alloc Dom Byte Keep Run)
as(h&kinds&live&root& -> &Pool&Child&Paths&Up&Nodes&Keys).
lazymatch type of Tail with evaluate(_,?en)=_=>set(caller:=en)in*end.
pose proof(Yn _ _ _ _ _ _ At Second)as CallerAt.
pose proof(YP _ _(proj1 M)_ _ CallerAt)as Cc.
destruct(ProofBatch0064.QamW.Ydpn _ _ _ _ _ Tail)as(body&pars&shape&end_&Enter&Make&Same).
assert(New:reached QG.entry_call start body(set_locals pars(dec_clock caller)))by(eapply reached_child;[exact CallerAt|apply called_run with(rt:=shape);exact Enter]).
destruct Enter as(us&A&L&_);cbn[OPT_MMAP eval]in A;unfold caller in A;cbn[set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE,Sec in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cc,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Make with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "root_node")root)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(S:Ya entry(strlit "secured")sec)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcHN start entry(Yh guestFn_mpt_new)M B eq_refl New)as(out&Installed&HashOut&base&Hbase&Work&Limit).
assert(H:Yo entry h)by(exact(proj1 Pool)).
unfold Yo in H;rewrite H in Hbase;injection Hbase as<-.
assert(Small:Ygs out<=w2n fence).
{ destruct Registry as(Sp&_&_&_&HashRoom&_);destruct Alloc as(top&Pt&Floor&_);unfold Yo in Fence;rewrite Fence in Pt;injection Pt as<-;unfold Ygs;pose proof(HashRoom out Installed);lia. }
assert(Above:forall n,live n ->Ygs out<=w2n n)by(intros n N';pose proof(Nodes n N');lia).
pose proof(YdlW z _ _ live kinds Small Keys)as Cells.
destruct(Ydpm entry end_ h out root sec ret live kinds(path_mapped _ _ _ _ M New)H Limit HashOut Work
N S Pool Child Above Paths Cells Make)as(Value&Graph&PathsBelow).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Installed|]].
destruct(YcFK entry end_ h root sec ret Cc H Limit N S Make)as((_&_&_&_&KeepOld) &_).
assert(After:Ywa end_(w2n fence)live kinds).
{ exact(YdlU entry end_ h _ live kinds kinds Keys(proj1(proj2 Pool))(fun a Fit=>KeepOld a ltac:(left;lia))(fun _ _=>eq_refl)). }
change(Ymf(Yl last)h(Yab h(n2w 16))out root sec live kinds/\Yvk(Yl last)(w2n h)live kinds/\w2n fence<=w2n h/\(forall n,live n ->w2n fence<=w2n n) /\Ywa(Yl last)(w2n fence)live kinds);rewrite Same;exact(conj Graph(conj PathsBelow(conj Up(conj Nodes After)))).
Qed.
End QaoW.

Module QaoX.
Import QRm.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qiq QT QMn Qax Qan QQb QaU QdE QcT QQ Qe8 QaVb Qab Qai Qcz QfM QdW QaWz QfW Qao QJ Qbw QaS QamP QuS QamS Qaku QbH Qaa QN QBC QG QjX Qad Qam Qav Qae.

Open Scope N_scope.

Local Abbreviation replay:= (Yh guestFn_compute_state_root).
Local Abbreviation make_handle:= (Yh guestFn_mpt_from_witness).
Import QamT QamW Qal5 QSB QaoW Q0X.
Theorem Ydwc {F}(start en caller last:state 64 F)
site args body ls rt ret ws hp lo hi lower(fence:word 64):
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start replay en ->
w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en hp ->w2n hp<=w2n Yz ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
You start en ws lo hi ->YpR en ws hi caller ->Yo caller fence ->
reached replay en site caller ->lower<=clock caller ->
YN site(strlit "mpt_from_witness")args ->
QJ.entry_call caller(strlit "mpt_from_witness")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
exists h out root live kinds,ret=ValWord h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
Ymf last h(Yab h(n2w 16))out root(n2w 1)live kinds/\Yvk last(w2n h)live kinds/\w2n fence<=w2n h/\(forall n,live n ->w2n fence<=w2n n) /\Ywa last(w2n fence)live kinds.
Proof.
intros Map Base Standalone Saved Visit Floor Room Heap Limit Fit Hi Ws Layout Interval Fence At Low Here Enter Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Men.
pose proof Layout as Info;destruct Info as(Sp&_&_&_&HashRoom&db&arr&count&Cell&Extent&Protected).
destruct(Ydpg en caller site args body ls rt hp ws db
Men Heap Limit Ws Cell Fit At Here Enter)as(-> &Entered&DB&Sec&hash&Hash).
pose proof(Yn _ _ _ _ _ _ Visit At)as Caller.
destruct(ProofBatch0064.QamT.Ydpi start caller site args lower Map Base Standalone Saved Caller Low Here)
as(top&fp&sp&Pointers&Arena).
assert(Alloc:YaJ(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
destruct Interval as(Live&Keep).
destruct Live as(actual&H&Range).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in H.
rewrite(proj1 Pointers)in H;injection H as<-.
set(z:=set_locals ls(dec_clock caller))in*.
assert(Live:YaJ(w2n ws)(globals z))by(exists top;exact(conj(proj1 Pointers)Range)).
pose proof(path_mapped _ _ _ _ Men At)as Mc.
assert(Domain:memaddrs z=memaddrs en)by exact(eq_trans(proj2 Mc)(eq_sym(proj2 Men))).
assert(Endian:be z=be en)by exact(reached_byte_order _ _ _ _ At).
refine(Ydwb start en z last ws lo hi hash(n2w 1)ret fence Fence Map Base
(Yn _ _ _ _ _ _ Visit Entered)Sec Floor Room Layout Hi _ Hash(ex_intro _ top(ex_intro _ fp(ex_intro _ sp(conj Pointers Arena))))Live Domain Endian Keep Run).
intros key Eq;rewrite Cell in Eq;injection Eq as<-;exact DB.
Qed.
End QaoX.

Module QaoY.
Import QBC.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoU QaoX QamT QamP QuS QaoI Qan QdE QbH Qai Qalv QalX QRm Qal5 QanD QaoR Qane Qaki Qam.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Ydwd {F}(start en s t:state 64 F)(fence:word 64)site args pc ls rt ret ws hp lo hi:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en hp ->w2n hp<=w2n Yz ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->You start en ws lo hi ->YpR en ws hi s ->
Yo s fence ->reached replay en site s ->YN site(strlit "mpt_from_witness")args ->
QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists h out root live kinds,ret=ValWord h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
Ymf t h(Yab h(n2w 16))out root(n2w 1)live kinds/\
YgE t(w2n(Yab h(n2w 16)))(OutsideInterval(Ygs out)(w2n h)(w2n h+16))live kinds/\
(forall n,live n ->w2n fence<=w2n n) /\
forall row,YaP s fence row ->YaP t(Yab h(n2w 16))row/\
forall a,YBK t h(Yab h(n2w 16))root(n2w 1)live kinds a ->YDn(Yab h(n2w 16))row a.
Proof.
intros M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval
Ptr At Here Enter Run.
destruct(Ydwc start en s t site args pc ls rt ret ws hp lo hi 0 fence M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At(N.le_0_l _)Here Enter Run)
as(h&out&root&live&kinds&Value&Hash&Graph&Paths&Rise&Nodes&Slice).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Hash|split;[exact Graph|]]].
pose proof(Yn _ _ _ _ _ _ Outer At)as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.QamT.Ydpi start s site args 0 M B P S Actual(N.le_0_l _)Here)as(old&fp&sp&Arena&Ord).
unfold Yo in Ptr;rewrite(proj1 Arena)in Ptr;injection Ptr as<-.
destruct Enter as(vs&_&Lookup&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.QamT.witness_constructor_decl)Lookup)as ->.
destruct(YdpU(set_locals ls(dec_clock s))t old fp sp ret Ms Arena Ord Run)as((top&End&Up&Limit) &Equal).
pose proof Graph as(Gp&_&Hroom&_&_&_&_&_&_&_&_&_&Above).
unfold Yo in Gp;rewrite Gp in End;injection End as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split.
- exact(YdnF t(Yab h(n2w 16))h(Ygs out)(w2n h+16)live kinds ltac:(lia)Paths Above).
- split;[exact Nodes|]. intros row Row.
assert(Old:YaP t old row).
{ apply(Yep s t old row Row D Byte).
intros base bytes addr Seg Cell;destruct(YcA s old _ _ _ _(proj2(proj2(proj2(proj1 Row))))(proj1(proj1 Row))(proj1(proj2(proj2(proj1 Row))))base bytes Seg)as(Low&Len&Extent).
apply Equal;unfold YB in Cell;lia. }
split;[exact(YdhT _ old _ _ Old Up)|].
destruct(proj1 Interval)as(bound&Ph&Raised&_);rewrite(proj1 Arena)in Ph;injection Ph as<-.
apply(YdwZ t t old row h(Yab h(n2w 16))out root(n2w 1)live kinds(proj1 Old)
ltac:(change(w2n YG)with 2701132496 in Space;lia)Rise(aligned_align _ _)Graph Nodes Slice).
Qed.
End QaoY.

Module QaoZ.
Import QBC.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoU QaoX QamT QamP QuS QaoI Qan QdE QbH Qai Qalv QalX QRm Qal5 QanD QaoR Qane Qaki Qam QaoY.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydwe {F}(s:state 64 F)cache h out sec region:Prop:=
exists hp row root live kinds,Yx row=cache/\Yau row=20/\YaP s hp row/\
Ymf s h hp out root sec live kinds/\YgE s(w2n hp)region live kinds/\
forall a,YBK s h hp root sec live kinds a ->YDn hp row a.
Theorem Ydwf {F}(start en s t:state 64 F)cache roots protect site args pc ls rt ret ws hp lo hi:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en hp ->w2n hp<=w2n Yz ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->You start en ws lo hi ->YpR en ws hi s ->
YzB cache roots protect s ->reached replay en site s ->YN site(strlit "mpt_from_witness")args ->
QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists h out,ret=ValWord h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
Ydwe t cache h out(n2w 1)(OutsideInterval(Ygs out)(w2n h)(w2n h+16)).
Proof.
intros M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval
(fence&row&peer&Ptr&Bound&A&_&Z&_&Row&_)At Here Enter Run.
destruct(Ydwd start en s t fence site args pc ls rt ret ws hp lo hi M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At Here Enter Run)
as(h&out&root&live&kinds&Value&Hash&Graph&Paths&_&Rows).
destruct(Rows row Row)as(New&Away).
exists h,out;split;[exact Value|split;[exact Hash|]].
exists(Yab h(n2w 16)),row,root,live,kinds;exact(conj A(conj Z(conj New(conj Graph(conj Paths Away))))).
Qed.
End QaoZ.

Module Qaoa.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoT QaoZ QanD QaoR QalY Qaki Qane Qal6 Qal5 Qal3 QaO Qq3 QRm QSB QalX QaSf QZ Qa5 Qaw Qalv QfD Q3g QBC.
Import Classical.
Import QyM.
Local Opaque evaluate.
Lemma Ydwg {F}(s t:state 64 F)h hp top root sec live kinds:
Yj6(w2n hp)live kinds ->
(forall a,cells(YMZ h hp kinds live)a ->memory t a=memory s a) ->
forall a,YBK t h top root sec live kinds a ->YBK s h hp root sec live kinds a.
Proof.
intros Blocks Same a[N|[Hdr|(n&key&len&In&K&P&L&C)]];[left;exact N|right;left;exact Hdr|right;right].
assert(Fields:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off O;apply Same;exists n;split;[exact In|];pose proof(proj1 Blocks n In)as Bound.
destruct K as[E|E];rewrite E in Bound|-*;cbn[Ydl]in Bound|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Fields 32(or_introl eq_refl))in P;rewrite(Fields 40(or_intror eq_refl))in L;exists n,key,len;auto.
Qed.
Lemma Ydwh hp next row a:w2n(hp:word 64)<=w2n(next:word 64) ->
YDn hp row a ->YDn next row a.
Proof. intros Rise(b&n&Low&End&Rest);exists b,n;split;[exact Low|split;[lia|exact Rest]]. Qed.
Theorem Ydwi {F}(s t:state 64 F)cache h hp next out root sec row live kinds region p res:
Yx row=cache ->Yau row=20 ->YaP s hp row ->
Ymf s h hp out root sec live kinds ->YgE s(w2n hp)region live kinds ->
(forall a,YBK s h hp root sec live kinds a ->YDn hp row a) ->
Yo t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(res,t) ->
(forall b n a,YZ row b n ->YB b n a ->memory t a=memory s a) ->
(forall a,YBK s h hp root sec live kinds a ->memory t a=memory s a) ->
Ydwe t cache h out sec region.
Proof.
intros A Size Row G Paths Apart Hp Grow Hash Run Tables Words.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
set(writes:=fun a=>~YBK s h hp root sec live kinds a).
assert(Change:YvJ writes(memory s)(memory t)).
{ intros a Not;destruct(classic(YBK s h hp root sec live kinds a));[now apply Words|contradiction]. }
assert(Nodes:Yij(cells(YMZ h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:Yij(cells(Y8z h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:Yij(Ydk5 s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
pose proof(Ydk6 s t h hp next out root sec live kinds p res writes G Hp Grow Hash Run Change Nodes Head Slices)as End.
pose proof G as(_&_&_&_&_&_&Blocks&_).
exists next,row,root,live,kinds;split;[exact A|split;[exact Size|split;[exact(Ydif s t hp row next Row Grow D Byte Tables)|split;[exact End|split]]]].
- exact(YdmL s t h hp next out root sec live kinds region writes Blocks Paths Change Nodes End).
- intros a In;apply(Ydwh hp next row a Grow),Apart.
exact(Ydwg s t h hp next root sec live kinds Blocks(fun a N=>Words a(or_introl N))a In).
Qed.
End Qaoa.

Module Qaob.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaoa QaoZ QanD QaoR Qane Qamy QanC QanB Qams QuS QaVG Qva QbI QbH Qai Qan QdE Qdy Qal6 Qal5 Qal3 QaO Qq3 QRm QSB QalX QaSf QZ Qa5 Qaw Qalv QfD Q3g QBC Qan0 Qjb Qa3 Qah ProtectedGlobal.
Lemma Ydwj {F}(s:state 64 F)h hp out root sec live kinds a:
Ymf s h hp out root sec live kinds ->aligned 3 hp ->YBK s h hp root sec live kinds a ->
Ygs out<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros(_&_&Room&Low&High&_&Blocks&_&_&_&_&Stored&Above)Al[(n&In&L&R)|[Hdr|(n&key&len&In&K&P&L&Cell)]].
- specialize(High n In);pose proof(proj1 Blocks n In);lia.
- destruct Hdr as[->| ->];[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[exact(Above n In K key len P L a Cell)|].
destruct(Stored n In K)as(k&l&P' &L' &Sl&_);rewrite P in P';injection P' as<-;rewrite L in L';injection L' as<-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i&Bound&_);change(i<0)in Bound;lia|].
pose proof(YcF0 key len _ a Fit(w2n_lt hp)Cell)as Small.
destruct Cell as(i&_& ->);unfold byte_align in*;rewrite w2n_align in*.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(key+n2w i)%w/8*8+8<=w2n hp);change(w2n(key+n2w i)%w/8*8<w2n hp)in Small;lia.
Qed.
Theorem Ydwk {F}(start s t:state 64 F)cache h out sec region ret:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start YFr s ->w2n YG<=w2n cache ->
(forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->
Ydwe s cache h out sec region ->evaluate(YFr,s)=(Some(panSem.Return ret),t) ->
Ydwe t cache h out sec region.
Proof.
intros M B Constants P S At Floor Scratch(hp&row&root&live&kinds&Addr&Size&Row&G&Paths&Apart)Run.
destruct(YdsP start s M B At)as(old&Ptr&_&Lim&Al).
pose proof(proj1 G)as H;unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|split;[lia|exact Lim]]).
set(lo:=N.min(w2n cache)(Ygs out)).
assert(Sp:w2n YG<=lo)by(unfold lo,Ygs;lia).
assert(Nib:forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p Found;pose proof(YdsR start s M B At out(proj1(proj2 G))p Found);pose proof(Scratch p Found);unfold lo,Ygs;lia. }
assert(End:lo<=w2n hp)by(destruct G as(_&_&Room&Low&_);unfold lo;lia).
destruct(YdtB true start s t hp lo 0(Some(panSem.Return ret))
M B Constants P S At Run(N.le_0_l _)Sp Nib End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl)))
as((top&Last&Grow&_) &Words).
eapply(Ydwi s t cache h hp top out root sec row live kinds region YFr _ Addr Size Row G Paths Apart Last Grow);
[exact(Yap _ _(proj1 mpt_scratch_checks)(YFr,s)(YP _ _(proj1 M)_ _ At)eq_refl _ _ Run)|exact Run| |].
- intros b n a Seg Cell;destruct(YduF s hp row b n a(proj1 Row)Seg Cell);apply Words;unfold lo;try rewrite<-Addr;lia.
- intros a In;destruct(Ydwj s h hp out root sec live kinds a G Al In);apply Words;unfold lo;lia.
Qed.
End Qaob.

Module Qaoc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoT Qaoa Qaob QaoZ QanD QaoR QalY Qaki Qane Qal6 Qal5 Qal3 QaO Qq3 QRm QSB QalX QaSf QZ Qa5 Qaw Qalv QfD Q3g QBC QuX QiY QfM QdZ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Lemma Ydwl {F}(s t:state 64 F)cache h out sec region:
Yl t=Yl s ->Ydwe s cache h out sec region ->Ydwe t cache h out sec region.
Proof.
intros Frame(hp&row&root&live&kinds&A&Z&Row&G&Paths&P).
exists hp,row,root,live,kinds;split;[exact A|split;[exact Z|split;[exact(Yh3 s t hp row Frame Row)|]]].
change(Ymf(Yl t)h hp out root sec live kinds/\YgE(Yl t)(w2n hp)region live kinds/\
forall a,YBK(Yl t)h hp root sec live kinds a ->YDn hp row a).
rewrite Frame;exact(conj G(conj Paths P)).
Qed.
Theorem Ydwm {F}(start en caller t:state 64 F)cache h out sec region pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en YWT caller ->Ya caller(strlit "cache")cache ->YdtN en cache ->
Ydwe caller cache h out sec region ->
QJ.entry_call caller(strlit "htab_set")[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->Ydwe t cache h out sec region.
Proof.
intros M B Outer At Tab Items Prior Enter Run.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct QanE.cache_heap_checked as(W&I).
destruct(YBN _ W I eq_refl eq_refl eq_refl start caller YWT M B eq_refl Site)as(top&Ptr&_&Lim&Al).
set(args:=[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]:list(exp 64))in*.
destruct(Ydh caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter QanE.table_decl eq_refl eq_refl)as(tab& -> &E&T).
change(Ya caller(strlit "cache")tab)in E;unfold Ya in E,Tab;rewrite Tab in E;injection E as<-.
destruct(Ydh caller _ args _ ls rt _ _ _ 1%nat _ _(proj1 Ms)Enter QanE.table_decl eq_refl eq_refl)as(key&_&Ev&K).
destruct(Ydh caller _ args _ ls rt _ _ _ 2%nat _ _(proj1 Ms)Enter QanE.table_decl eq_refl eq_refl)as(value&_&_&V).
pose proof(YdsI en caller cache key(path_mapped _ _ _ _ M Outer)At Ev(fun x Site=>Items _ x(or_introl eq_refl)Site))as Fit.
set(z:=set_locals ls(dec_clock caller))in*.
destruct(Ydwl caller z cache h out sec region eq_refl Prior)as(hp&row&root&live&kinds&A&Sz&R&G&Paths&Apart).
pose proof(proj1 G)as H;change(Yo caller hp)in H;unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(YdwX z t h hp out root sec live kinds row key value ret region G Paths R Al Lim ltac:(rewrite Sz,A;exact Fit)
Ms ltac:(rewrite A;exact T)K V Apart Run)as(next&r&Ht&Grow&Addr&Size&New&Graph&Zone&Sep).
exists next,r,root,live,kinds;split;[congruence|split;[congruence|exact(conj New(conj Graph(conj Zone Sep)))]].
Qed.
End Qaoc.

Module Qaod.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QamB Qel QdZ QbL.
Local Definition reset_index:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition Y6x:=match account_tail with Seq _(Seq loop _)=>loop|_=>Skip end.
Local Definition Ydwn:=match account_tail with Seq _(Seq _ later)=>later|_=>Skip end.
Local Example tail_shape:account_tail=Seq reset_index(Seq Y6x Ydwn) /\
List.filter QanE.YdtD(subs Ydwn)=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydwo {F}(en caller:state 64 F):
lreach account_tail en YWT caller ->
exists u,Yl u=Yl en/\lreach account_tail en Y6x u/\lreach Y6x u YWT caller.
Proof.
intros Path;rewrite(proj1 tail_shape)in Path|-*.
destruct(lreach_seq _ _ _ _ _ Path)as[(Bad&_)|[Bad|(u&Assign&Inside)]];[discriminate Bad| |].
{ pose proof(lreach_first _ _ _ _ Bad)as[(E&_)|(child&st&Edge&Tail)];[discriminate E|inversion Edge]. }
destruct(lreach_seq _ _ _ _ _ Inside)as[(Bad&_)|[Loop|(z&_&Tail)]];[discriminate Bad| |].
- exists u;split;[destruct(YcX _ _ _ _ Assign)as(w&_& ->);reflexivity|split;[|exact Loop]].
eapply lrs;[eapply lrs;[apply lr0|exact(l_seqr _ _ _ _ Assign)]|apply l_seql].
- assert(In:List.In YWT(List.filter QanE.YdtD(subs Ydwn)))
by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Tail)|reflexivity]).
rewrite(proj2 tail_shape)in In;contradiction.
Qed.
End Qaod.

Module Qaoe.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhw Qaoc Qaob QaoZ Qaod QamB Qalb QamC QanE QdZ QbL Qfu Qva QbI QbH Qai Qan QdE QaVG Qams Qam QcR Qel.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition leaf(p:prog 64):=match p with Skip|Assign Local _ _=>true|_=>Y4o p||QanE.YdtD p end.
Local Definition bound f:=YdiZ f||bool_decide(f=strlit "ws_get_account_optional").
Local Example loop_check:normal_region_check leaf bound Y6x=true/\
List.filter QanE.YdtD(subs Y6x)=[YWT] /\
forallb(fun p=>negb(leaf p)||match p with While _ _=>false|_=>forallb(fun x=>negb(QanE.YdtD x))(List.tl(subs p))end)(subs Y6x)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydwp {F}(start en u caller:state 64 F)cache h out sec region:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start replay en ->lreach replay en Y6x u ->Ya u(strlit "cache")cache ->
w2n YG<=w2n cache ->
(forall ptr,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
YdtN en cache ->Ydwe u cache h out sec region ->
(forall p,Y4o p=true ->YQH Y6x u(fun s=>Ydwe s cache h out sec region)p) ->
lreach Y6x u YWT caller ->Ydwe caller cache h out sec region.
Proof.
intros M B Constants P S En Loop Cache Floor Nib Items Init Block Site.
set(Own:=fun s:state 64 F=>Ydwe s cache h out sec region).
assert(Same:forall s t,Yl t=Yl s ->Own s ->Own t)by(intros;apply(Ydwl s t);assumption).
assert(Atom:forall p,leaf p=true ->YQH Y6x u Own p).
{ intros p Mark;destruct(Y4o p)eqn:Alloc;[exact(Block p Alloc)|].
intros s t At Prior Run;destruct(QanE.YdtD p)eqn:Write.
- assert(In:List.In p(List.filter QanE.YdtD(subs Y6x)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Write]).
rewrite(proj1(proj2 loop_check))in In;destruct In as[<-|[]].
destruct(call_none _ _ _ _ Run)as(pc&ls&rt&ret&last&Enter&Body& ->).
assert(C:Ya s(strlit "cache")cache)by(unfold Ya;rewrite(YiH(strlit "cache")Y6x u YWT s ltac:(vm_compute;reflexivity)At);exact Cache).
apply(Same last);[reflexivity|exact(Ydwm start en s last cache h out sec region pc ls rt ret M B En
(QanJ.YLx _ _ _ _ _ _ Loop At)C Items Prior Enter Body)].
- destruct p;cbn[leaf]in Mark;try solve[rewrite Alloc,Write in Mark;discriminate];try discriminate.
+rewrite evaluate_eqn in Run;injection Run as<-;exact Prior.
+destruct v;try discriminate;destruct(YcX _ _ _ _ Run)as(x&_& ->);apply(Same s);[reflexivity|exact Prior]. }
assert(Bind:forall key sh f args tail(s t:state 64 F),bound f=true ->lreach Y6x u(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail t ->Own s ->Own t).
{ intros key sh f args tail s t Name At Edge Prior;inversion Edge;subst.
pose proof(QanJ.YLx _ _ _ _ _ _ Loop At)as Route.
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _ Route))as Actual.
pose proof(YP _ _(proj1 M)_ _ Actual)as C.
match goal with E:QJ.entry_call s f args ?pc ?ls ?rt|- _=>pose proof(YbK _ _ _ _ _ _ _ _ _ Actual(conj eq_refl eq_refl)E)as Visit;destruct E as(vs&_&Lookup&_)end.
unfold bound in Name;apply orb_true_iff in Name as[Read|Name].
- rewrite C in Lookup;match goal with R:evaluate(?p,set_locals ?ls(dec_clock s))=(Some(panSem.Return _),?z) |- _=>
pose proof(ProofBatch0063.Qakz.Ydic f Read vs p ls _ Lookup(set_locals ls(dec_clock s))z _ C R)as Eq end.
apply(Same s);[exact Eq|exact Prior].
- apply bool_decide_spec in Name;subst f;pose proof(Yai _ _ _ _ _ _ _ _ _ C(proj1 ProofBatch0064.Qams.storage_frame_decls)Lookup)as ->.
match goal with R:evaluate(_,?st)=(Some(panSem.Return ?ret),?z) |- _=>apply(Same z);[reflexivity|exact(Ydwk start st z cache h out sec region ret M B Constants P S Visit Floor Nib(Same s st eq_refl Prior)R)]end. }
destruct(Ydoi Y6x u Own leaf bound Same Atom Bind YWT caller(proj1 loop_check)Init Site)
as[(_&Done)|(p&s&Leaf&Reach&Prior&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&t&Edge&Route)];[exact Prior|].
pose proof(proj1(forallb_forall _ _)(proj2(proj2 loop_check))p(lreach_sub _ _ _ _ Reach))as Clear.
cbn beta in Clear;rewrite Leaf in Clear;cbn[negb orb]in Clear.
pose proof(lreach_sub _ _ _ _ Route)as In;exfalso;destruct Edge;try discriminate;
match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In YWT xs)end;
try solve[cbn[subs List.tl];exact In|cbn[subs List.tl];apply in_app_iff;auto|destruct(negb _)in In;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear YWT Incl)as Bad;discriminate Bad.
Qed.
End Qaoe.

Module Qaof.
Import Base Classical.
Import words.
Import panSem.
Import Qal6 Qal5 Qal3 QaO Qq3 Q3g Q0X QRm QSB Qaeu Qaw QyM QZ Qad QBy QBC.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QamA Qalv QalX QN QT Qaf.
Import Ast.
Import Qyw Qas QaI Qib Qjb QU QaS QQ QJ ProtectedGlobal Qah Qa3 Qae.
Import QanD QaoR.
Theorem Ydwq {F}(s t:state 64 F)h hp out root sec live kinds row key value ret:
Ymf s h hp out root sec live kinds ->
YgE s(w2n hp)(OutsideInterval(Ygs out)(w2n h)(w2n h+16))live kinds ->
mapped s ->w2n hp<=w2n Yz ->Ybe s hp row ->
Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(forall a,YBK s h hp root sec live kinds a ->YDn hp row a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YN1 t h out sec.
Proof.
intros Graph Paths M Lim Ready T KeyArg V Apart Run.
pose proof(proj1 Graph)as Hp;pose proof Graph as(_&_&_&_&_&_&Blocks&_).
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact Hp|lia]).
destruct(YGk(w2n hp)s t _ M Alloc Run Logic.I)as(next&Next&Rise&_).
set(writes:=fun a=>~YBK s h hp root sec live kinds a).
assert(Change:YvJ writes(memory s)(memory t)).
{ intros a Off;apply(YdwU s t hp row key value ret a Ready Hp Lim M T KeyArg V Run),Apart.
destruct(classic(YBK s h hp root sec live kinds a));[assumption|contradiction]. }
assert(Nodes:Yij(cells(YMZ h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:Yij(cells(Y8z h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:Yij(Ydk5 s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
assert(Hash:FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch")).
{ exact(Yap _ _(proj1 mpt_scratch_checks)(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run). }
pose proof(Ydk6 s t h hp next out root sec live kinds(Yh guestFn_htab_set) (Some(panSem.Return ret))writes Graph Next Rise Hash Run Change Nodes Head Slices)as End.
exists next,root,live,kinds;split;[exact End|split;[destruct End as(_&_&_&_&_&_&_&_&_&_&_&E&_);exact E|]].
intros n In K digits len P L a Cell.
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;refine(Nodes(n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;cbn[Ydl]in Fit|-*;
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
Import QamY QamC QamB QamA Qald Qalb Qamm Qad QamN QamL QamK QamZ QamH QamM Q4L Qamg Qamf Qamd QYa QMn Qal5 Qal4 Qaml QalX QBC Qal7 Qal9 QbH Qai QJ Qaf Qa2 QQ QG Qaa Qao QN QT QdZ QcH QU Qci Qae Qamq Qcn Qhw QsP Qamr Qams Qfu QPA Qam QaVG Qac Qamt Qamx QanC QanD QlS QaI Qyw Qas Qm6 Qva QbI Qab QuX QiY QfM QjX Qax.
Open Scope N_scope.
Import QanE.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydwr {F}(start:state 64 F):Prop:=forall en s caller h out,
reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->
lreach account_tail s YWT caller ->YN1 caller h out(n2w 1) ->
exists hp root live kinds row,Ya caller(strlit "cache")(Yx row) /\
Ymf caller h hp out root(n2w 1)live kinds/\
YgE caller(w2n hp)(OutsideInterval(Ygs out)(w2n h)(w2n h+16))live kinds/\
Ybe caller hp row/\
forall a,YBK caller h hp root(n2w 1)live kinds a ->YDn hp row a.
Theorem Ydws {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
YgD start ->Ydwr start ->YdsJ start.
Proof.
intros M B Constants P S Sites Rows en s h out Outer Visit H.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Visit))as Tail.
refine(Yds1 start en s h out(n2w 1)M B Sites Outer Visit H _ _).
2:{ intros u t ret At Run Own;exact(YdtC start u t h out(n2w 1)ret M B Constants P S
(Yn _ _ _ _ _ _ Tail At)Own Run). }
intros caller t At Own Run;destruct(Rows en s caller h out Outer Visit H At Own)as(hp&root&live&kinds&row&Tab&Graph&Paths&Ready&Apart).
pose proof(Yn _ _ _ _ _ _ Tail(Yac _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as MC.
destruct QanE.cache_heap_checked as(W&I).
destruct(YBN _ W I eq_refl eq_refl eq_refl start caller YWT M B eq_refl Site)as(old&Ptr&_&Lim&_).
pose proof(proj1 Graph)as Hp;unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(call_none _ _ _ _ Run)as(body&ls&rt&ret&last&Enter&Exec& ->).
let args:=eval hnf in YWT in lazymatch args with Call _ _ ?xs=>set(av:=xs)end.
destruct(Ydh caller _ av body ls rt _ _ _ 0%nat _ _(proj1 MC)Enter QanE.table_decl eq_refl eq_refl)
as(tab& -> &Addr&T).
change(FLOOKUP(locals caller)(strlit "cache")=Some(ValWord tab))in Addr;rewrite Tab in Addr;injection Addr as<-.
destruct(Ydh caller _ av _ ls rt _ _ _ 1%nat _ _(proj1 MC)Enter QanE.table_decl eq_refl eq_refl)as(key&_&_&K).
destruct(Ydh caller _ av _ ls rt _ _ _ 2%nat _ _(proj1 MC)Enter QanE.table_decl eq_refl eq_refl)as(value&_&_&V).
set(entry:=set_locals ls(dec_clock caller)).
assert(Row:Ybe entry hp row).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Yly caller entry hp hp _ _ _(table_lanes row)_ Content(N.le_refl _)Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
exact(Ydwq(set_locals ls(dec_clock caller))last h hp out root(n2w 1)live kinds row key value ret Graph Paths MC Lim Row T K V Apart Exec).
Qed.
End Qaof.

Module Qaog.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QcH Qva QbI QBC Qaoe Qaoc QaoZ Qaod QamC QamB Qaof Qalb QdZ QbH Qai Qan QdE Qalv QalX QRm Qal5 QanD QaoR Qcp Qam.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Ydwt {F}(start en s caller:state 64 F)cache h out sec:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzD ->YhL start key) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "cache")cache ->
w2n YG<=w2n cache ->
(forall ptr,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
YdtN en cache ->Ydwe s cache h out sec(OutsideInterval(Ygs out)(w2n h)(w2n h+16)) ->
(forall u,lreach account_tail s Y6x u ->forall p,Y4o p=true ->
YQH Y6x u(fun st=>Ydwe st cache h out sec(OutsideInterval(Ygs out)(w2n h)(w2n h+16)))p) ->
lreach account_tail s YWT caller ->
exists hp root live kinds row,Ya caller(strlit "cache")(Yx row) /\
Ymf caller h hp out root sec live kinds/\
YgE caller(w2n hp)(OutsideInterval(Ygs out)(w2n h)(w2n h+16))live kinds/\
Ybe caller hp row/\
forall a,YBK caller h hp root sec live kinds a ->YDn hp row a.
Proof.
intros M B Constants P S En Tail Cache Floor Nib Items Init Block Site.
destruct(Ydwo s caller Site)as(u&Frame&Loop&At).
assert(Keep:keeps_local(strlit "cache")account_tail&&nobind(strlit "cache")account_tail=true)by(vm_compute;reflexivity).
assert(C:Ya u(strlit "cache")cache)by(unfold Ya;rewrite(YiH _ _ _ _ _ Keep Loop);exact Cache).
destruct(Ydwp start en u caller cache h out sec _ M B Constants P S En
(QanJ.YLx _ _ _ _ _ _ Tail Loop)C Floor Nib Items
(Ydwl s u _ _ _ _ _ Frame Init)(Block u Loop)At)as(hp&row&root&live&kinds&Addr&Size&Row&Graph&Paths&Apart).
exists hp,root,live,kinds,row;split;[rewrite Addr;unfold Ya;rewrite(YiH _ _ _ _ _ Keep Site);exact Cache|exact(conj Graph(conj Paths(conj(proj1 Row)Apart)))].
Qed.
End Qaog.

Module Qaoh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaoU QaoQ QaoR QanD Qane Qal6 Qal5 Qal3 QaO Qq3 QRm QSB QalX QaSf QZ Qa5 Qaw Qalv QfD Q3g Qaob Qaoa Qam4 Qale QBC.
Theorem Ydwu {F}(s t:state 64 F)h hp next out root r sec live kinds more ks row fence:
Ybe s fence row ->88<=w2n fence ->w2n fence<=w2n hp ->w2n fence+24<=w2n next ->
aligned 3 next ->Ymf t h next out r sec more ks ->
Y9E hp live kinds next more ks ->YdmX s t hp live kinds more ks ->
(forall a,YBK s h hp root sec live kinds a ->YDn hp row a) ->
forall a,YBK t h next r sec more ks a ->YDn next row a.
Proof.
intros Ready Low Old Room Al G(Rise&Stay&Born)Paths Prior a At.
pose proof(Ydwj t h next out r sec more ks a G Al At)as(_&End).
assert(Fresh:w2n hp<=w2n a ->YDn next row a).
{ intros Floor;exists fence,(w2n next-w2n fence).
assert(C:YB fence(w2n next-w2n fence)a)by(unfold YB;lia).
split;[exact Low|split;[lia|split;[apply(YdwY s fence row);[exact Ready|lia]|split;[exact C|]]]].
eapply(Ybld _ _ _ next Low);[lia|lia|exact C]. }
assert(FromOld:YBK s h hp root sec live kinds a ->YDn next row a)by(intro It;exact(Ydwh hp next row a Rise(Prior a It))).
destruct At as[(n&In&Left&Right)|[Head|Path]].
- destruct(Born n In)as[Was|Above];[apply FromOld;left;exists n;destruct(Stay n Was)as(_&Eq);rewrite Eq in Right;auto|apply Fresh;lia].
- apply FromOld;right;left;exact Head.
- destruct(Paths a Path)as[Was|New];[apply FromOld;right;right;exact Was|exact(Fresh New)].
Qed.
End Qaoh.

Module Qaoi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import Qal5 Qalw QalX Qam4 Qam6 Qal4 QJ Qaf QG QQ QEQ QqC QaY QU QN QT QBC Q0X QaLl Q0c QaKw QaN Qaw QaB QaZ QaD QalU Qa6I Qao Qrh Qbx QfR Qq3 QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QUh QalY Qale Qal6 Qal3 QaO Qq3.
Theorem Ydwv {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->
vp<>n2w 0 ->vn<>n2w 0 ->YzI hp h kinds live vp vn ->
Ymf s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
YgE s(w2n hp)(OutsideInterval(Ygs out)(w2n h)end_)live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,Ymf t h next out r sec more ks/\
YgE t(w2n next)(OutsideInterval(Ygs out)(w2n h)end_)more ks/\
Y9E hp live kinds next more ks/\YdmX s t hp live kinds more ks.
Proof.
intros M B At H P L Pnz Lnz Val Graph Gap Room Paths Run.
set(region:=InheritedOrFresh(w2n hp)(fun x=>Ydk5 s live kinds(n2w x))).
assert(Origin:YgE s(w2n hp)region live kinds).
{ split;[exact(proj1 Paths)|];intros n In K k l KP KL a Cell;left;rewrite n2w_w2n;exists n,k,l;auto. }
assert(Fit:YQO region<=w2n hp).
{ unfold region;cbn[YQO];destruct Graph as(_&_&_&Low&_);lia. }
destruct(YcHt _ _ _ _ _ _ _ _ Run)as(en&last&Edge&Tail& ->).
destruct(YdnI start s en h hp out root sec live kinds vp vn region M B At H Graph Val Origin Fit Edge)
as(Hm&top&len&Data&Value&Key&Fresh&Al&Buf&Grow&Region).
assert(Locs:Ya en(strlit "vptr")vp/\Ya en(strlit "vlen")vn).
{ destruct(Yl4 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YP _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr&Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&endstate&Read&Rest& ->).
destruct(YDe _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFO en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_&_&_&_&_&_&_&_&_& (R&_) &_);exact R. }
rewrite Cell in Stored;injection Stored as<-;clear Cell.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in*;destruct(YaD p q caller endstate ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h/\Ya caller(strlit "root")old/\Ya caller(strlit "vptr")vp/\Ya caller(strlit "vlen")vn/\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah&Ar&Ap&An&Ak).
let g:=eval hnf in YHo in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBn YxX,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(YnV _ _ _ _ G)in Step.
destruct(YdoY start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)
as(r&Hret&Rret&next&more&ks&Pool&New& (Rise&Same&Born) &Child).
assert(Zone:YgE before(w2n next)(OutsideInterval(Ygs out)(w2n h)end_)more ks).
{ split;[exact(proj1 New)|];intros n In K k l KP KL a Cell.
destruct(proj2 New n In K k l KP KL a Cell)as[Was|Above].
- rewrite n2w_w2n in Was;destruct Was as(oldnode&oldkey&oldlen&WA&WK&WP&WL&WC).
exact(proj2 Paths oldnode WA WK oldkey oldlen WP WL a WC).
- apply Ydm8;cbn[YQO];destruct Graph as(_&_&_&Low&_);lia. }
destruct(Ydob before endstate h next out r sec more ks ret end_ Hret Rret Pool Zone Child Gap Store)as(Done&Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|]].
split;[split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]]|].
destruct Pool as(_&_&_&_&_&Apart&Blocks&_).
destruct(YcHq before endstate h r ret Hret Rret Store)as(_&_&Writes).
assert(Change:YvJ(fun a=>a=h)(memory before)(memory endstate))by(intros a Ne;rewrite Writes;destruct(decide _);congruence).
assert(Nodes:Yij(cells(YMZ h next ks more))(fun a=>a=h)).
{ intros a(n&In&Lower&Upper) ->;destruct(Apart n In);lia. }
pose proof(YdmL before endstate h next next out r sec more ks region _ Blocks New Change Nodes Done)as After.
intros a(n&k&l&In&K&Pk&Ln&Cell);destruct(proj2 After n In K k l Pk Ln a Cell)as[Was|Allocated];
[rewrite n2w_w2n in Was;now left|now right].
Qed.
End Qaoi.

Module Qaoj.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw.
Import Parameters.
Import Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QanG QanI QanH QanJ QuX QaS Qbj QeP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaog Qaoh Qaoi Qaoc QaoZ QaoU QaoQ QaoR QanD Qane Qal6 Qal5 Qal3 QaO Qq3 QRm QSB QalX QaSf QZ Qa5 Qaw Qalv QfD Q3g Qam4 Qale QBC.
Lemma Ydww hp row w base bytes:
YDn hp row w ->YZ row base bytes ->YB base bytes w ->False.
Proof.
intros(b&n&Low&End& (Header&Keys&Nodes&Ord) &C&_)Seg In.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YB,YU in*;lia.
Qed.

Import QyM.
Lemma Ydwx {F}(s:state 64 F)h hp root sec live kinds row base bytes w:
Yj6(w2n hp)live kinds ->
(forall x,YBK s h hp root sec live kinds x ->YDn hp row x) ->
YZ row base bytes ->YB base bytes w ->~YvT live kinds w.
Proof.
intros(Fits&_)Away Seg Word(node&Inside&Bounds).
pose proof(Fits node Inside)as Top.
set(stop:=w2n node+Ydl(kinds node)).
assert(Size:8<=Ydl(kinds node))by(destruct(kinds node);cbn;lia).
set(pos:=N.min(w2n w)(stop-8)).
assert(At:w2n(n2w pos:word 64)=pos)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold pos;pose proof(w2n_lt w);lia]).
assert(G:YBK s h hp root sec live kinds(n2w pos)).
{ left;exists node;split;[exact Inside|];rewrite At;unfold pos,stop;lia. }
destruct(Away _ G)as(b&n&Low&End& (Header&Keys&Nodes&Ord) &C&_).
unfold YB in Word,C;rewrite At in C;unfold pos,stop in C.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YU in*;unfold YcZ in*;lia.
Qed.
End Qaoj.

Module Qaok.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbK Qdo QaS Qgh.
Import Qib Qa3 ProtectedGlobal Qah QQ.
Import finite_map.
Definition Ydwy:=List.map strlit["memzero";"memcpy";"mpt_fail";"node_invalidate";"memeq";"min";"common_prefix_length";"node_new_leaf";"node_new_ext";"node_new_branch";"_create_branch_from_two_leaves";"_insert_into_leaf";"_split_extension";"_mpt_insert_node"].
Definition Ydwz:=fold_left Yqa Ydwy YL4.
Import QaKw.
Example mpt_heap_checked:arena_check Ydwz YxX=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydx0 {F}:@Y6T YEA F YxX.
Proof.
refine(YpB _ Y8B _ _ _ mpt_heap_checked).
exact(Yoz Yqa(@Yso YEA F)
(@YCx YEA Y8B F)Ydwy YL4 Ybk8).
Qed.
End Qaok.

Module Qaol.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME Qa6J Qa6K Qqg QG6 Qsc QaML Qyg Qp4 QSB Q0X QaKx Qalx Qaly QalX QalR QRm Qaf QaLO Qa7U QaLP Qaw QUo Qfo QaLQ QaKO Qdu Qab Qa7B Qa6 QalW QalV QalU QaSf QalG Qal4 Qal3 QalS QalT QBy Qad Qalz.
Theorem Ydx1 {F}(start s t:state 64 F)h hp out sec live kinds x y z nib len child ret lo:
let call:=panLang.Call None(strlit "node_new_ext")[x;y;z]in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
Ymg s h hp out sec live kinds ->YgC live child ->
eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
YgE s(w2n hp)lo live kinds ->Yp9 s(w2n hp)lo live kinds nib len ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros call M B At Pool Ch X Y Z Paths Ks E.
destruct(evaluate_invariants _ _ _ _ E)as(DE&_&BeE&_).
destruct(YcJ1 s t _ _ ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Cn).
assert(Pe:Ymg entry h hp out sec live kinds)by exact Pool.
destruct(Ydm5 start entry u h hp out sec live kinds nib len child ret M B Site Pe Ch N Len Cn Run)as(_&_&Old&_).
intros w Small;rewrite(f_equal fst MG:memory t=memory u);exact(Old w Small).
Qed.
Theorem Ydx2 {F}(start s t:state 64 F)h hp out sec live kinds nib pl br ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y27 s ->
Ymg s h hp out sec live kinds ->live br ->
Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->
YgE s(w2n hp)lo live kinds ->Yp9 s(w2n hp)lo live kinds nib pl ->
evaluate(Y27,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In X Y Z Paths Ks E.
let p:=eval hnf in Y27 in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w).
{ intro R;destruct(YlZ s t(Var Local(strlit "br"))br ret Z R)as(-> & ->);auto. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb8q s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
exact(Ydx1 start s t h hp out sec live kinds _ _ _ nib pl br ret lo M B Side Pool(or_intror In)X Y Z Paths Ks Tail).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
Theorem Ydx3 {F}(start s t:state 64 F)h hp out sec live kinds node ek el rk rl pl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJ3 s ->
Ymg s h hp out sec live kinds ->live node ->kinds node=leaf_block ->
Ya s(strlit "node")node ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->
Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->
Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YzI hp h kinds live vp vn ->
((el-pl)%w<>n2w 0 ->exists i,i<16/\w2n(byte_align(ek+pl)%w)<w2n hp/\eval s(LoadByte(panLang.Const(ek+pl)%w))=Some(ValWord(n2w i))) ->
((rl-pl)%w<>n2w 0 ->exists i,i<16/\w2n(byte_align(rk+pl)%w)<w2n hp/\eval s(LoadByte(panLang.Const(rk+pl)%w))=Some(ValWord(n2w i))) ->
aligned 3 hp ->YgE s(w2n hp)lo live kinds ->
Yp9 s(w2n hp)lo live kinds ek el ->Yp9 s(w2n hp)lo live kinds rk rl ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
evaluate(YcJ3,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Pl Vp Vn V Key1 Key2 HAl Paths KsE KsR Le1 Le2 E.
pose proof(w2n_lt hp)as HpL.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof Mem as((_&Values&_) &_).
destruct(Values node 48 In ltac:(rewrite Kn;reflexivity))as(D48&D56&_).
pose proof(Ydlr h hp kinds live(memory s)node 48 Mem In ltac:(rewrite Kn;reflexivity))as V1.
let p:=eval hnf in YcJ3 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y27,s)=(Some(panSem.Return ret),t))in E.
pose proof(YZU _ _ _ _ _ _ _ _ E)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&Args&L&Run&End& ->).
assert(Enter:QJ.entry_call s(strlit "_create_branch_from_two_leaves")es pc ls rt)by(exists vs;split;[exact Args|split;[exact L|lia]]).
assert(AtB:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Enter]).
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
assert(L48:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]))=Some(ValWord(theWord(memory s(node+n2w 48)%w))))
by(apply Ydm6;[exact N|rewrite(proj2 Ms);exact D48]).
assert(L56:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 56)]))=Some(ValWord(theWord(memory s(node+n2w 56)%w))))
by(apply Ydm6;[exact N|rewrite(proj2 Ms);exact D56]).
unfold es in Args;cbn[extra.OPT_MMAP]in Args;rewrite L48,L56 in Args;cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Pc:Ymg callee h hp out sec live kinds)by exact Pool.
assert(I1:Ydm0 callee h hp hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,(theWord(memory s(node+n2w 48)%w)),(theWord(memory s(node+n2w 56)%w)).
unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[change(56)with(48+8);exact V1|exact Key1]. }
assert(I2:Ydm0 callee h hp hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,vp,vn.
unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[exact V|exact Key2]. }
assert(SK1:YdnQ callee(w2n hp)lo live kinds(strlit "k1")(strlit "l1")).
{ exists(ek+pl)%w,(el-pl)%w;split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(YdnY el pl Le1);rewrite<-(n2w_w2n pl)at 1;exact(YdmE s _ lo live kinds ek el(w2n pl)HpL KsE Le1). }
assert(SK2:YdnQ callee(w2n hp)lo live kinds(strlit "k2")(strlit "l2")).
{ exists(rk+pl)%w,(rl-pl)%w;split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(YdnY rl pl Le2);rewrite<-(n2w_w2n pl)at 1;exact(YdmE s _ lo live kinds rk rl(w2n pl)HpL KsR Le2). }
assert(Pac:YgE callee(w2n hp)lo live kinds)by exact Paths.
destruct(YdnS start callee z h hp out sec live kinds v lo M B AtB Pc I1 I2 Pac SK1 SK2 Run)
as(-> &next&more&ks&P&R&T&G&Up&Old&Frz&PZ).
destruct(evaluate_invariants _ _ _ _ Run)as(DZ&_&BZ&_).
lazymatch type of End with evaluate(_,?state)=_=>set(en:=state)in*end.
assert(Site:reached QG.entry_call start Y27 en).
{ eapply reached_child;[exact At|eapply continuation_run;[exact Enter|exact Run|reflexivity|reflexivity]]. }
assert(Ls:Ya en(strlit "ek")ek/\Ya en(strlit "pl")pl/\Ya en(strlit "br")hp).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Ls as(A&Pq&C).
assert(Pen:Ymg en h next out sec more ks)by exact P.
assert(PE:YgE en(w2n next)lo more ks)by exact PZ.
assert(KE:Yp9 en(w2n next)lo more ks ek pl).
{ change(Yp9 z(w2n next)lo more ks ek pl).
apply(YdmC callee z hp next lo live kinds more ks ek pl HAl G DZ BZ);
[intros a A0;apply Frz;lia|exact Up|intros n I;exact(proj2(Old n I))|exact(YdmF s _ lo live kinds ek el pl KsE Le1)]. }
intros w Small;etransitivity;[exact(Ydx2 start en u h next out sec more ks ek pl hp ret lo M B Site Pen R A Pq C PE KE End w ltac:(lia))|exact(Frz w Small)].
Qed.
Theorem Ydx4 {F}(start s t:state 64 F)h hp out sec live kinds node ek el rk rl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y7w s ->
Ymg s h hp out sec live kinds ->live node ->kinds node=leaf_block ->
Ya s(strlit "node")node ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->
Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YzI hp h kinds live vp vn ->
aligned 3 hp ->YgE s(w2n hp)lo live kinds ->
Yp9 s(w2n hp)lo live kinds ek el ->Yp9 s(w2n hp)lo live kinds rk rl ->
evaluate(Y7w,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Vp Vn V HAl Paths KsE KsR E.
pose proof KsE as(Old&_);pose proof KsR as(Incoming&_).
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPg(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6K.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb0s en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
assert(Mem:memory after=memory s)by exact(f_equal fst Obs).
assert(G:globals after=globals s)by exact(f_equal snd Obs).
assert(Pa:Ymg after h hp out sec live kinds)by exact(YdnK s after h hp out sec live kinds Mem G Pool).
pose proof(YdnL s after ek el(w2n hp)Mem D BE Old)as OldA.
pose proof(YdnL s after rk rl(w2n hp)Mem D BE Incoming)as IncA.
pose proof(w2n_lt hp)as HpL.
assert(Lw:forall k w,k<>strlit "pl" ->Ya s k w ->Ya after k w).
{ intros k w Ne W;unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W. }
pose proof(YdnW s after _ _ _ _ Mem D BE Paths)as PA.
pose proof(YdnX s after _ _ _ _ _ _ Mem D BE KsE)as KA.
pose proof(YdnX s after _ _ _ _ _ _ Mem D BE KsR)as RA.
intros w Small;change(memory u w=memory s w);rewrite<-Mem.
apply(Ydx3 start after u h hp out sec live kinds node ek el rk rl pl vp vn ret lo M B Site Pa In Kn);
try(apply Lw;[discriminate 1|assumption]).
- unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact V.
- intros Nz;exact(YdnJ after ek el pl(w2n hp)HpL OldA B1 Nz).
- intros Nz;exact(YdnJ after rk rl pl(w2n hp)HpL IncA B2 Nz).
- exact HAl.
- exact PA.
- exact KA.
- exact RA.
- exact B1.
- exact B2.
- exact End.
- exact Small.
Qed.
End Qaol.

Module Qaom.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME QG6 Qsc QaML Qyg QSB Q0X QaKx QalR QRm Qaf QaLO Qa7U QaLP Qaw QUo Qfo QaLQ QaKO Qdu Qa7B Qa6 QalW QalG QBy Qad QaKI Q4Z QalJ QalL Qaly Qa6H QDb Qli Qa0L Qfu Qam0 QaFm Qoc Qws QyM QaSj QfD QaU3 QaSf Qo4 QalT QalS Qal3 QalU QalV QalX QaG QaD QfR Qam1 Qam2 Qalx QbL QjG QAH Qa0 Qa6J Qa6K Qqg Qp4 Qab QU Qal4 Qay QHp Qaol Qam3 Qalz.
Theorem Ydx5 {F}(start s t:state 64 F)h hp out sec live kinds node rk rl ptr len ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->
Ydll s h ptr len hp out sec live kinds ->live node ->kinds node=leaf_block ->
aligned 3 hp ->YgE s(w2n hp)lo live kinds ->Yp9 s(w2n hp)lo live kinds rk rl ->
Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->
forall w,w2n w<w2n hp ->~YvT live kinds w ->memory t w=memory s w.
Proof.
intros M B At St In Kn HAl WP KsR N Rk Rl P L E.
pose proof(proj1(Ydlv s h ptr len hp out sec live kinds)St)as(Pool&V).
destruct(Ydm9 s(w2n hp)lo live kinds node WP In ltac:(left;exact Kn))as(ek&el&K&Lk&KsE).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(Yzc s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(Yzc a node 40 el v Na Lk A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&Pv&Ln).
change(evaluate(Seq YUI Y7w,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YUI Y7w)en)in Site.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
assert(Sen:Ydll en h ptr len hp out sec live kinds)by exact St.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YUI,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-.
rewrite YdnM in Probe;apply YcI5 in Probe.
destruct(Ya8 _ _ _ _ _ _ _ _ Probe)as(vs&pc&ls&rt&vq&z' &u' &Args&Look&Compare&Tail& ->).
apply YcI5 in Tail;rewrite C in Look.
pose proof(YPg(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock en))z' _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Wl:forall k w,k<>strlit "eq" ->Ya en k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Se:Ydll entry h ptr len hp out sec live kinds).
{ unfold Ydll,Yo in*;rewrite(f_equal fst Obs:memory entry=memory en),(f_equal snd Obs:globals entry=globals en);exact Sen. }
assert(WN:Ya entry(strlit "node")node)by(apply Wl;[discriminate|exact Nd]).
assert(WPv:Ya entry(strlit "vptr")ptr)by(apply Wl;[discriminate|exact Pv]).
assert(WL:Ya entry(strlit "vlen")len)by(apply Wl;[discriminate|exact Ln]).
destruct(Ydnd entry u' node ptr len ret WN WPv WL Tail)as(Dt&Bt&Wt).
intros w Small Apart;change(memory u' w=memory s w);assert(Eq:memory entry=memory s)by exact(f_equal fst Obs).
rewrite<-Eq;destruct(classic(memory u' w=memory entry w))as[Done|Ne];[exact Done|].
exfalso;apply Apart;exists node;split;[exact In|];pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp);rewrite Kn in Fit|-*;cbn[Ydl]in Fit|-*;
destruct(Wt w Ne)as[->| ->];rewrite Yq by lia;lia.
- destruct(YcL1 en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Pm:Ymg mid h hp out sec live kinds)by(apply(YdnK en mid h hp out sec live kinds Mem G);exact Pool).
intros w Small _;change(memory z w=memory s w);rewrite<-(Mem:memory mid=memory s).
apply(Ydx4 start mid z h hp out sec live kinds node ek el rk rl ptr len ret lo M B Next Pm In Kn);
try(unfold Ya;rewrite Loc;assumption).
+exact V.
+exact HAl.
+exact(YdnW en mid _ _ _ _ Mem D BE WP).
+exact(YdnX en mid _ _ _ _ _ _ Mem D BE KsE).
+exact(YdnX en mid _ _ _ _ _ _ Mem D BE KsR).
+exact Run.
+exact Small.
Qed.
Theorem Ydx6 {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydnx s ->aligned 3 hp ->
Y2y s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=leaf_block ->
Ya s(strlit "go")(n2w 0) ->evaluate(Ydnx,s)=(None,t) ->forall w,w2n w<w2n hp ->~YvT live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(Yq6 _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Ck:clock s<>0).
{ intro Z;unfold Ydnx,Ydnv in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "_insert_into_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite N,K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
pose proof(YP _ _(proj1 M)_ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
assert(Hc:Ya c(strlit "node")node/\Ya c(strlit "rk")(key+level)%w/\Ya c(strlit "rl")(klen-level)%w/\
Ya c(strlit "vptr")vp/\Ya c(strlit "vlen")vn).
{ unfold c,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4&H5).
assert(Sc:Ydll c h vp vn hp out sec live kinds)by(apply(proj2(Ydlv c h vp vn hp out sec live kinds));exact(conj Pool V)).
assert(Pac:YgE c(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:Yp9 c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(YdnY klen level Le);rewrite<-(n2w_w2n level)at 1.
change(Yp9 s(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(YdmE s _ lo live kinds key klen(w2n level)HpL Ks Le). }
exact(Ydx5 start c z h hp out sec live kinds node(key+level)%w(klen-level)%w vp vn v lo M B AtL Sc In Kn HAl Pac Ksc H1 H2 H3 H4 H5 Call).
Qed.
End Qaom.

Module Qaon.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME QG6 Qsc QaML Qyg QSB Q0X QaKx QalR QRm Qaf QaLO Qa7U QaLP Qaw QUo Qfo QaLQ QaKO Qdu Qa7B Qa6 QalW QalG QBy Qad QaKI Q4Z QalJ QalL Qaly Qa6H QDb Qli Qa0L Qfu Qam0 QaFm Qoc Qws QyM QaSj QfD QaU3 QaSf Qo4 QalT QalS Qal3 QalU QalV QalX QaG QaD QfR Qam1 Qam2 Qalz Qalx QbL QjG QAH Qa0 Qa6J Qa6K Qqg Qp4 Qab QU Qal4 Qay QHp Qam3 Qoe Qac.
Theorem Ydx7 {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydnw s ->
Y2y s h hp out sec live kinds lo key klen level vp vn(n2w 0) ->Ya s(strlit "go")(n2w 0) ->
evaluate(Ydnw,s)=(None,t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&_&_)Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(Yq6 _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Ck:clock s<>0).
{ intro Z;unfold Ydnw,Ydnv in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
pose proof(YP _ _(proj1 M)_ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hc:Ya callee(strlit "nib")(key+level)%w/\Ya callee(strlit "nlen")(klen-level)%w/\
Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vn).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4).
assert(Pc:Ymg callee h hp out sec live kinds)by exact Pool.
destruct(Ydlx start callee z h hp out sec live kinds _ _ vp vn v M B AtL Pc V H1 H2 H3 H4 Call)as(_&_&Old&_).
exact Old.
Qed.
Theorem Ydx8 {F}(s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
Y2y s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=branch_block ->
Ya s(strlit "go")(n2w 0) ->evaluate(Ydo1,s)=(None,t) ->forall w,~YvT live kinds w ->memory t w=memory s w.
Proof.
intros(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Ydl]in NF;pose proof(w2n_lt hp)as HpL.
unfold Ydo1 in Run;destruct(Ya4 _ _ _ _ Run)as(u&W1&Rest);destruct(Ya4 _ _ _ _ Rest)as(u2&W2&A3).
destruct(header_store s u(strlit "node")node 160(lv "vptr")vp N Vp W1)as(Lu&Gu&S1).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact N).
assert(Vu:Ya u(strlit "vlen")vn)by(unfold Ya;rewrite Lu;exact Vn).
destruct(header_store u u2(strlit "node")node 168(lv "vlen")vn Nu Vu W2)as(Lu2&Gu2&S2).
destruct(YcX _ _ _ _ A3)as(rv&Rv& ->).
assert(Nu2:Ya u2(strlit "node")node)by(unfold Ya;rewrite Lu2;exact Nu).
cbn[eval lv]in Rv;rewrite Nu2 in Rv;injection Rv as<-.
destruct(evaluate_invariants _ _ _ _ W1)as(D1&_&B1&_);destruct(evaluate_invariants _ _ _ _ W2)as(D2&_&B2&_).
intros w Outside;change(memory u2 w=memory s w);rewrite S2,S1.
destruct(decide _)as[->|_];[|destruct(decide _)as[->|_];[|reflexivity]].
all:exfalso;apply Outside;exists node;split;[exact In|];rewrite Kn;cbn[Ydl];rewrite Yq by lia;lia.
Qed.
Theorem Ydx9 {F}(s t:state 64 F):
code s=Yi ->evaluate(Ydo2,s)=(None,t) ->memory t=memory s.
Proof. intros C Run;exact(f_equal(@memory 64 F)(YHX Ydo2 ltac:(vm_compute;reflexivity)s t None C Run)). Qed.
End Qaon.

Module Qaoo.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag.
Import alignment.
Import QCz Qzv QVv QjO QaME QG6 Qsc QaML Qyg QSB Q0X QaKx QalR QRm Qaf QaLO Qa7U QaLP Qaw QUo Qfo QaLQ QaKO Qdu Qa7B Qa6 QalW QalG QBy Qad QaKI Q4Z QalJ QalL Qaly Qa6H QDb Qli Qa0L Qfu Qam0 QaFm Qoc Qws QyM QaSj QfD QaU3 QaSf Qo4 QalT QalS Qal3 QalU QalV QalX QaG QaD QfR Qam1 Qam2 Qalz Qalx QbL QjG QAH Qa0 Qa6J Qa6K Qqg Qp4 Qab QU Qal4 Qay QHp Qam3 Qoe Qac.
Theorem YdxA {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydo0 s ->aligned 3 hp ->
Y2y s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=extension_block ->
Ya s(strlit "go")(n2w 0) ->
evaluate(Ydo0,s)=(None,t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At HAl(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ydm9 s(w2n hp)lo live kinds node Paths In ltac:(right;exact Kn))as(seg&sl&K32&K40&KsE).
destruct(memory s(node+n2w 48)%w)as[child]eqn:K48.
pose proof Mem as((Graph&_&_&Edges&_) &_).
assert(Lc:YgC live child)by(destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YHq]in Ed;rewrite K48 in Ed;exact Ed).
assert(Cn:child<>node)by(pose proof(Edges node In)as En;rewrite Kn in En;rewrite K48 in En;exact En).
unfold Ydo0 in Run,At.
destruct(YdU _ _ _ _ _ _ Run)as(v1&u1&A1&R1& ->).
pose proof(Yzc s node 32 seg v1 N K32 A1)as ->.
set(a1:=set_var(strlit "seg")(ValWord seg)s)in*.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ A1 eq_refl))as At1.
assert(N1:Ya a1(strlit "node")node)by(unfold a1;apply Yat;[discriminate|exact N]).
destruct(YdU _ _ _ _ _ _ R1)as(v2&u2&A2&R2& ->).
pose proof(Yzc a1 node 40 sl v2 N1 K40 A2)as ->.
set(a2:=set_var(strlit "sl")(ValWord sl)a1)in*.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ a1 _ A2 eq_refl))as At2.
assert(W2:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->Ya s k w ->Ya a2 k w)
by(intros k w X Y W;unfold a2,a1;apply Yat;[congruence|apply Yat;[congruence|exact W]]).
pose proof(YHU _ _ _ _ _ _ _ R2)as Ck.
destruct(Yhk _ _ _ _ _ _ _ R2)as(vs&b&ls&sh&pv&z&u3&Args&Look&Cpl&Rest& ->).
assert(Seg2:Ya a2(strlit "seg")seg)by(unfold a2;apply Yat;[discriminate|apply YaS]).
assert(Sl2:Ya a2(strlit "sl")sl)by apply YaS.
assert(K2:Ya a2(strlit "key")key)by(apply W2;[discriminate..|exact K]).
assert(Lv2:Ya a2(strlit "level")level)by(apply W2;[discriminate..|exact Lv]).
assert(Kl2:Ya a2(strlit "klen")klen)by(apply W2;[discriminate..|exact Kl]).
assert(Lk:lookup_code Yi(strlit "common_prefix_length")vs=Some(b,(ls,sh)))by(rewrite<-C;exact Look).
pose proof(YPg(strlit "common_prefix_length")eq_refl vs b ls sh Lk(set_locals ls(dec_clock a2))z _ C Cpl)as Obs.
assert(Enter:QJ.entry_call a2(strlit "common_prefix_length")[lv "seg";lv "sl";key_at;key_rest]b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite Seg2,Sl2,K2,Lv2,Kl2 in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;change(code a2)with(code s)in Look;rewrite C,Qa6K.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cpl with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")sl/\Ya en(strlit "bl")(klen-level)%w)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb0s en z sl(klen-level)%w pv C(proj1 Al)(proj2 Al)Cpl)as(pl& -> &B1&B2).
rewrite(YdnY klen level Le),w2n_n2w,N.mod_small in B2 by(pose proof(w2n_lt klen);lia).
lazymatch type of Rest with evaluate(_,?st)=_=>set(a3:=st)in*end.
assert(Mem3:memory a3=memory s)by exact(f_equal fst Obs).
assert(G3:globals a3=globals s)by exact(f_equal snd Obs).
destruct(evaluate_invariants _ _ _ _ Cpl)as(D3&_&Be3&_).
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
assert(Pool3:Ymg a3 h hp out sec live kinds)by exact(YdnK s a3 h hp out sec live kinds Mem3 G3 Pool).
assert(Paths3:YgE a3(w2n hp)lo live kinds)by exact(YdnW s a3 _ _ _ _ Mem3 D3 Be3 Paths).
assert(Ks3:Yp9 a3(w2n hp)lo live kinds key klen)by exact(YdnX s a3 _ _ _ _ _ _ Mem3 D3 Be3 Ks).
destruct(bool_decide(pl=sl))eqn:Eq.
- rewrite YrY in Rest by exact G.
pose proof(YHX Ydny ltac:(vm_compute;reflexivity)a3 u3 None(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)Rest)as Same.
intros w _;change(memory u3 w=memory s w);rewrite(f_equal(@memory 64 F)Same:memory u3=memory a3),Mem3;reflexivity.
-
assert(Ne:pl<>sl)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
rewrite YnV in Rest by exact G.
unfold Ydnz in Rest.
assert(LtS:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[E0|E0];[exfalso;apply Ne;rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),E0;reflexivity|lia]).
pose proof(YHU _ _ _ _ _ _ _ Rest)as Ck2.
destruct(Yhk _ _ _ _ _ _ _ Rest)as(vs2&b2&ls2&sh2&bv&z5&u5&Args2&Look2&Split&Cont& ->).
assert(Enter2:QJ.entry_call a3(strlit "_split_extension")[lv "node";key_at;key_rest;lv "vptr";lv "vlen";lv "pl"]b2 ls2 sh2)
by(exists vs2;split;[exact Args2|split;[exact Look2|exact Ck2]]).
pose proof(reached_child _ _ _ _ _ _ AtB(bound_run _ _ _ _ _ _ _ _ _ Enter2))as AtS.
assert(D2:FLOOKUP Yi(strlit "_split_extension")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One);(strlit "pl",One)],(Yh guestFn__split_extension,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args2;rewrite Np,Kp,Lvp,Klp,Vpp,Vnp,Pl3 in Args2;cbn in Args2;rewrite !(proj1 WORD_ADD_0)in Args2;injection Args2 as<-.
unfold lookup_code in Look2;change(code a3)with(code z)in Look2.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C),D2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Split with evaluate(_,?st)=_=>set(c:=st)in*end.
assert(Hc:Ya c(strlit "node")node/\Ya c(strlit "rk")(key+level)%w/\Ya c(strlit "rl")(klen-level)%w/\
Ya c(strlit "vptr")vp/\Ya c(strlit "vlen")vn/\Ya c(strlit "pl")pl).
{ unfold c,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(Hn&Hrk&Hrl&Hvp&Hvn&Hpl).
assert(Pc:Ymg c h hp out sec live kinds)by exact Pool3.
assert(Pac:YgE c(w2n hp)lo live kinds)by exact Paths3.
assert(Ksc:Yp9 c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(YdnY klen level Le);rewrite<-(n2w_w2n level)at 1.
change(Yp9 a3(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(YdmE a3 _ lo live kinds key klen(w2n level)HpL Ks3 Le). }
assert(LeR:w2n pl<=w2n(klen-level)%w)by(rewrite(YdnY klen level Le),w2n_n2w,N.mod_small by(pose proof(w2n_lt klen);lia);lia).
assert(Lsl:forall key' len',memory c(node+n2w 32)%w=panSem.Word key' ->memory c(node+n2w 40)%w=panSem.Word len' ->w2n pl<w2n len').
{ intros key' len' _ L40;change(memory a3(node+n2w 40)%w=panSem.Word len')in L40;rewrite Mem3,K40 in L40;injection L40 as<-;exact LtS. }
destruct(Ydns start c z5 h hp out sec live kinds node(key+level)%w(klen-level)%w pl vp vn bv lo M B AtS Pc HAl In Kn V
Hn Hrk Hrl Hpl Hvp Hvn Pac Ksc LeR Lsl Split)as(-> & (hp1&more&ks&P1&Rh1&G1&Up1&Old1&Q1) &Dz5&Bz5&Fz5).
assert(Dm5:memaddrs z5=memaddrs s)by(rewrite Dz5;exact D3).
assert(Be5:be z5=be s)by(rewrite Bz5;exact Be3).
assert(Mm5:forall a,w2n a<w2n hp ->memory z5 a=memory s a)by(intros a A0;rewrite Fz5 by exact A0;change(memory a3 a=memory s a);rewrite Mem3;reflexivity).
set(e:=set_var(strlit "br")(ValWord hp)(set_locals(locals a3)z5))in Cont.
assert(We:forall k w,k<>strlit "br" ->Ya a3 k w ->Ya e k w)by(intros k w X W;unfold e;apply Yat;[congruence|exact W]).
assert(Br5:Ya e(strlit "br")hp)by apply YaS.
assert(Pe1:Ymg e h hp1 out sec more ks)by exact P1.
assert(Qe1:YgE e(w2n hp1)lo more ks)by exact Q1.
assert(PlE:Ya e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
assert(GE:exists w0,eval e(Cmp asm.Lower(panLang.Const(n2w 0))(lv "pl"))=Some(ValWord w0))by(eexists;cbn[eval lv];unfold Ya in PlE;rewrite PlE;reflexivity).
destruct(Ydnq e _ _ _ u5 GE Cont)as(gw&Gw&Rb).
pose proof(reached_child _ _ _ _ _ _ AtB(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter2 Split eq_refl eq_refl))as AtC.
pose proof(reached_child _ _ _ _ _ _ AtC(branch_run _ _ _ e _ Gw))as AtW.
destruct(negb(bool_decide(gw=n2w 0))).
+destruct(Yq6 _ _ _ _ _ Rb)as(vs3&pc3&ls3&rt3&v3&z6&Args3&Look3&Call3& ->).
assert(Ck3:clock e<>0).
{ intro Z0;unfold Ydnv in Rb;rewrite evaluate_eqn in Rb;cbn[evaluate_body]in Rb;rewrite Args3,Look3,Z0 in Rb;discriminate Rb. }
assert(Enter3:QJ.entry_call e(strlit "node_new_ext")_ pc3 ls3 rt3)by(exists vs3;split;[exact Args3|split;[exact Look3|exact Ck3]]).
pose proof(reached_child _ _ _ _ _ _ AtW(called_run _ _ _ _ _ _ _ Enter3))as AtX.
assert(D3x:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
assert(Se:Ya e(strlit "seg")seg)by(apply We;[discriminate|exact Segp]).
assert(Pe:Ya e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
cbn[extra.OPT_MMAP eval lv]in Args3;rewrite Se,Pe,Br5 in Args3;injection Args3 as<-.
unfold lookup_code in Look3;change(code e)with(code z5)in Look3.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Split)(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)),D3x in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in*end.
assert(Hx:Ya c3(strlit "nib")seg/\Ya c3(strlit "nlen")pl/\Ya c3(strlit "child")hp).
{ unfold c3,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hx as(X1&X2&X3).
assert(Pc3:Ymg c3 h hp1 out sec more ks)by exact P1.
destruct(Ydm5 start c3 z6 h hp1 out sec more ks seg pl hp v3 M B AtX Pc3 Rh1 X1 X2 X3 Call3)as(_&_&Old&_).
intros w Small;change(memory z6 w=memory s w);rewrite Old by lia;exact(Mm5 w Small).
+destruct(YcX _ _ _ _ Rb)as(rv&Rv& ->);exact Mm5.
Qed.
End Qaoo.
