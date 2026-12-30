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
Import Qamc QamG QamF QamE Qalh Qalf Qamq Qae QamR QamP QamO Qamd QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu Qch Qhv Qtl Qamv Qamw Qfv QPV Qam QaVI Qac.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition YXo:=Call(Some(None,None))(strlit "htab_set")[loc "cache";RField 1(loc "s2");Const(n2w 1)].
Definition Yds7:=Call(Some(Some(Local,strlit "sr2"),None))(strlit "cache_get_root")[loc "cache";loc "addr3"].
Local Example cached_root_decl:FLOOKUP Yh(strlit "cache_get_root")=Some([(strlit "cache",One);(strlit "addr",One)],(Yi guestFn_cache_get_root,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example writers:List.filter ProofBatch0064.QamF.Ydow(subs account_tail)=[YXo;Ydou;Yds7].
Proof. vm_compute;reflexivity. Qed.
Theorem Yds8 {F}(start en s:state 64 F)h out sec:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->YRc account_tail s(fun st=>YOn st h out sec)YXo ->Qamw.optional_account_frame account_tail s(fun st=>YOn st h out sec) ->Ydox s h out sec/\Ydoy s h out sec.
Proof.
intros M B Sites Outer Visit H Table Optional.
assert(Code:code s=Yh)by exact(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ Outer)Visit).
split.
- intros p Mark caller t At Own Run.
assert(In:List.In p(List.filter ProofBatch0064.QamF.Ydow(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite writers in In;destruct In as[<-|[<-|[<-|[]]]].
+exact(Table caller t At Own Run).
+exact(Yds2 start en s h out sec M B Sites Outer Visit H caller t At Own Run).
+destruct(Yrh _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&Args&Lookup&Body& ->).
pose proof(Yc2 _ _ _ _ Code At)as C.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C cached_root_decl Lookup)as ->.
assert(R:reached account_tail s(Yi guestFn_cache_get_root)(set_locals ls(dec_clock caller))).
{ eapply reached_child;[exact(Yac _ _ _ _ At)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Lookup|eapply YET;exact Run]]]. }
apply(Yds6(set_locals ls(dec_clock caller))z val(fun st=>YOn st h out sec)C).
*intros a b Eq;exact(ProofBatch0064.QamF.account_frame a b h out sec Eq).
*intros a b v Reach;exact(Optional a b v(Yn _ _ _ _ _ _ R Reach)).
*exact Own.
*exact Body.
- intros key sh args tail caller u At Edge Own.
pose proof(Yc2 _ _ _ _ Code At)as C.
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>pose proof Enter as(vs&_&Lookup&_)end.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C(proj1 ProofBatch0064.Qamw.storage_frame_decls)Lookup)as Eq;subst.
match goal with Enter:QJ.entry_call caller _ _ _ _ ?rt|- _=>pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ At)
(bound_run key(shape_of val)_ args tail caller _ ls rt Enter))as Inner end.
exact(Optional _ u0 val Inner H9 Own).
Qed.
End Qamx.
Module Qamy.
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
Import QaE4.
Lemma Yds9 {F}(s t:state 64 F)ret:evaluate(Yi guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);key;value].
Proof.
change(evaluate(Seq(If Ybkh Ybki Skip)Ybkd,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);key;value]).
intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body]in Run;destruct(eval s Ybkh)as[[[test]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body Ybki eval extra.OPT_MMAP]in Run;injection Run as<- _;now left.
- rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
do 4(let v:=fresh "v" in let u:=fresh "u" in let R:=fresh "R" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&_&R& ->);clear Run;rename R into Run).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in Run;rewrite !FLOOKUP_UPDATE in Run;cbn in Run.
destruct(_<=?_)in Run;[injection Run as<- _;right;do 2 eexists;reflexivity|discriminate Run].
Qed.
End Qamy.
Module Qamz.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qor Qal5 Qamx QamF Qalg Qci QcA Qeq SiteTracker Qd0 Qnq QJ QaE4 Qamy QaI Qas Qaks Qakp Qakw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation args:=([Var Local(strlit "sw");Var Local(strlit "i")]:list(exp 64)).
Definition YdsA:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "cache");Var Local(strlit "addr");Const(n2w 1)].
Local Definition YdsB(p:prog 64):=match p with Call _ f[_;Var Local k;_]=>bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "addr")|_=>false end.
Local Definition YdsC(p:prog 64):=match p with Dec k _(RField 1(Var Local x))_=>bool_decide(k=strlit "addr") &&bool_decide(x=strlit "s")|_=>false end.
Local Definition YdsD(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "s") &&bool_decide(f=strlit "htab_item")|_=>false end.
Definition YdsE:=Eval vm_compute in List.hd Skip(List.filter YdsD(subs replay)).
Definition YdsF:=Eval vm_compute in List.hd Skip(List.filter YdsC(subs replay)).
Definition YdsG:=match YdsE with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YdsH:=match YdsF with Dec _ _ _ q=>q|_=>Skip end.
Local Example key_origin_checks:inside_mark YdsC YdsB replay=true/\List.filter YdsC(subs replay)=[YdsF] /\
inside_mark YdsD YdsC replay=true/\List.filter YdsD(subs replay)=[YdsE] /\
keeps_local(strlit "s")YdsG&&nobind(strlit "s")YdsG=true/\
keeps_local(strlit "addr")YdsH&&nobind(strlit "addr")YdsH=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example item_proto:FLOOKUP Yh(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(Yi guestFn_htab_item,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YdsI:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "new_roots");Var Local(strlit "addr");Var Local(strlit "root")].
Import QaM.
Theorem YdsJ(roots:bool){F}(en caller:state 64 F)fence key:mapped en ->lreach replay en(if roots then YdsI else YdsA)caller ->Ya caller(strlit "addr")key ->
(forall s,lreach replay en YdsE s ->clock caller<=clock s ->exists row,Ya s(strlit "sw")(Yx row) /\Ybd s fence row/\Yau row=20) ->w2n key+20+7<=w2n fence.
Proof.
intros M Site Key Source;destruct key_origin_checks as(EncA&SitesA&EncI&SitesI&KeepS&KeepA).
destruct(Y1H YdsC YdsB replay en caller _ EncA Site ltac:(destruct roots;reflexivity))as(q&a&Mark&A&Path).
assert(In:List.In q(List.filter YdsC(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ A)|exact Mark]).
rewrite SitesA in In;destruct In as[<-|[]].
destruct(lreach_dec(strlit "addr")One(RField 1(Var Local(strlit "s")))YdsH a _ caller Path)as[(Bad&_)|(v&Read&Rest)];[destruct roots;discriminate Bad|].
unfold Ya in Key;rewrite(YiR _ _ _ _ _ KeepA Rest)in Key;cbn[set_var set_locals locals]in Key;rewrite FLOOKUP_UPDATE in Key;injection Key as ->.
destruct(Y1H YdsD YdsC replay en a YdsF EncI A eq_refl)as(q&s&MarkI&At&PathI).
assert(In:List.In q(List.filter YdsD(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact MarkI]).
rewrite SitesI in In;destruct In as[<-|[]].
destruct(Source s At ltac:(pose proof(YaE _ _ _ _(Yac _ _ _ _ PathI))as Earlier;pose proof(YaE _ _ _ _(Yac _ _ _ _ Path))as Later;lia))as(row&R&Ready&Size);pose proof(Yc2 _ _ _ _(proj1 M)At)as Code.
destruct(Yl0(strlit "s")(Comb[One;One;One])(strlit "htab_item")args YdsG s _ a PathI)as[(Bad&_)|(body&ls&rt&val&z&Enter&Body&_&Tail)];[discriminate Bad|].
destruct(Ydl s _ args body ls rt _ _ _ 0%nat _ _ Code Enter item_proto eq_refl eq_refl)as(tab& -> &Addr&T);change(Ya s(strlit "sw")tab)in Addr;unfold Ya in Addr,R;rewrite R in Addr;injection Addr as<-.
destruct(Ydl s _ args _ ls rt _ _ _ 1%nat _ _ Code Enter item_proto eq_refl eq_refl)as(idx&_&_&I).
pose proof(YiR _ _ _ _ _ KeepS Tail)as Same.
cbn[eval]in Read;rewrite Same in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(Yds9 _ _ _ Body)as[->|(k&v&Eq)];subst.
- cbn[empty_item]in Read;injection Read as<-;destruct Ready as(Base&_&_&_&_&_&_&End&pos&nx&live&slots& ((Tn&No&Eo) &_) &_).
change sourceBase with 2701131776 in Base;change(w2n(n2w 0:word 64))with 0;lia.
- change(Some k=Some(ValWord key))in Read;injection Read as ->.
set(entry:=set_locals ls(dec_clock s));assert(Re:Ybd entry fence row)by exact(Ydi8 s entry fence row Ready eq_refl eq_refl eq_refl).
pose proof(Ydin entry z fence row idx key v Re T I Body)as Bound;now rewrite Size in Bound.
Qed.
Theorem YdsK(roots:bool){F}(en caller:state 64 F)fence key:mapped en ->lreach replay en(if roots then YdsI else YdsA)caller ->Ya caller(strlit "addr")key ->
(forall s,lreach replay en YdsE s ->exists row,Ya s(strlit "sw")(Yx row) /\Ybd s fence row/\Yau row=20) ->w2n key+20+7<=w2n fence.
Proof. intros M At K Source;exact(YdsJ roots en caller fence key M At K(fun s Reach _=>Source s Reach)). Qed.
End Qamz.
Module Qan0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal5 Qamx QamF Qalg Qci QcA Qeq SiteTracker Qd0 Qnq QJ QaE4 Qamy QaI Qas Qaks Qakp Qakw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation args:=([Var Local(strlit "sw");Var Local(strlit "i")]:list(exp 64)).
Local Definition YdsL(p:prog 64):bool:=match p with DecCall key _ f _ _=>bool_decide(key=strlit "s2") &&bool_decide(f=strlit "htab_item")|_=>false end.
Local Definition cache_site(p:prog 64):bool:=match p with Call _ f[_;RField 1(Var Local k);_] =>bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "s2")|_=>false end.
Definition YdsM:=Eval vm_compute in List.hd Skip(List.filter YdsL(subs replay)).
Definition YdsN:=match YdsM with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example item_encloses:inside_mark YdsL cache_site replay=true/\List.filter YdsL(subs replay)=[YdsM] /\
keeps_local(strlit "s2")YdsN&&nobind(strlit "s2")YdsN=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example item_proto:FLOOKUP Yh(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(Yi guestFn_htab_item,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QaM.
Theorem YdsO {F}(en caller:state 64 F)fence key:mapped en ->lreach replay en YXo caller ->eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord key) ->
(forall s,lreach replay en YdsM s ->clock caller<=clock s ->exists row,Ya s(strlit "sw")(Yx row) /\Ybd s fence row/\Yau row=20) ->w2n key+20+7<=w2n fence.
Proof.
intros M Site Key Source.
destruct(Y1H YdsL cache_site replay en caller YXo(proj1 item_encloses)Site eq_refl)as(q&s&Mark&At&Path).
assert(In:List.In q(List.filter YdsL(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 item_encloses))in In;destruct In as[<-|[]].
destruct(Source s At ltac:(exact(YaE _ _ _ _(Yac _ _ _ _ Path))))as(row&R&Ready&Size);pose proof(Yc2 _ _ _ _(proj1 M)At)as Code.
destruct(Yl0(strlit "s2")(Comb[One;One;One])(strlit "htab_item")args YdsN s _ caller Path)as[(Bad&_)|(body&ls&rt&val&z&Enter&Body&_&Tail)];[discriminate Bad|].
destruct(Ydl s _ args body ls rt _ _ _ 0%nat _ _ Code Enter item_proto eq_refl eq_refl)as(tab& -> &Addr&T);change(Ya s(strlit "sw")tab)in Addr;unfold Ya in Addr,R;rewrite R in Addr;injection Addr as<-.
destruct(Ydl s _ args _ ls rt _ _ _ 1%nat _ _ Code Enter item_proto eq_refl eq_refl)as(idx&_&_&I).
pose proof(YiR _ _ _ _ _(proj2(proj2 item_encloses))Tail)as Same.
cbn[eval]in Key;rewrite Same in Key;cbn[set_var set_locals locals]in Key;rewrite FLOOKUP_UPDATE in Key.
destruct(Yds9 _ _ _ Body)as[->|(k&v&Eq)];subst.
- cbn[empty_item]in Key;injection Key as<-;destruct Ready as(Base&_&_&_&_&_&_&End&pos&nx&live&slots& ((Tn&No&Eo) &_) &_).
change sourceBase with 2701131776 in Base;change(w2n(n2w 0:word 64))with 0;lia.
- change(Some k=Some(ValWord key))in Key;injection Key as ->.
set(entry:=set_locals ls(dec_clock s));assert(Re:Ybd entry fence row)by exact(Ydi8 s entry fence row Ready eq_refl eq_refl eq_refl).
pose proof(Ydin entry z fence row idx key v Re T I Body)as Bound;now rewrite Size in Bound.
Qed.
Theorem YdsP {F}(en caller:state 64 F)fence key:mapped en ->lreach replay en YXo caller ->eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord key) ->
(forall s,lreach replay en YdsM s ->exists row,Ya s(strlit "sw")(Yx row) /\Ybd s fence row/\Yau row=20) ->w2n key+20+7<=w2n fence.
Proof. intros M At K Source;exact(YdsO en caller fence key M At K(fun s Reach _=>Source s Reach)). Qed.
End Qan0.
Module Qan1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamc QamG QamF QamE Qalh Qalf Qamq Qae QamR QamP QamO Qamd QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition YdsQ {F}(start:state 64 F):Prop:=forall en s h out,reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->Ydox s h out(n2w 1) /\ Ydoy s h out(n2w 1).
Lemma YdsR {F}(start en caller:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YdqE start ->YdsQ start ->reached QG.entry_call start replay en ->lreach replay en p caller ->Ydp0 p=true ->exists h out,Ya caller(strlit "state_mpt")h/\YOn caller h out(n2w 1).
Proof.
intros M B P S Registry Frames Outer At Target.
destruct(Registry en Outer)as(ws&hp&lo&hi&Floor&Space&Heap&Lim&Fit&Hi&Ws&Layout&Calls).
destruct(Ydpx start en caller ws hp lo hi p M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Calls At Target)as(s&h&out&Visit&Tail&H&Init).
destruct(Frames en s h out Outer Visit H)as(Plain&Optional).
exists h,out;split.
- unfold Ya;assert(K:keeps_local(strlit "state_mpt")account_tail&&nobind(strlit "state_mpt")account_tail=true)by(vm_compute;reflexivity);rewrite(YiR _ _ _ _ _ K Tail);exact H.
- exact(Ydp2 start en s caller h out(n2w 1)p M B Outer Visit H Plain Optional Init Tail Target).
Qed.
Local Definition YdsS(p:prog 64):=match p with|Call _ f(Var Local m::_)=>bool_decide(f=strlit "mpt_set") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Example actual_accounts:List.filter YdsS(subs replay)=
[account_insert_site(RField 1(loc "s2"))(strlit "enc")(strlit "n");Ydou;account_insert_site(loc "addr3")(strlit "enc2")(strlit "n2")].
Proof. vm_compute;reflexivity. Qed.
Theorem YdsT {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YdqE start ->YdsQ start ->Ydrq start.
Proof.
intros M B P S Registry Frames en caller kind a b c d Outer At.
pose proof(lreach_sub _ _ _ _ At)as In.
match type of In with List.In ?p _=>assert(Seen:List.In p(List.filter YdsS(subs replay)))by(apply filter_In;split;[exact In|reflexivity])end.
rewrite actual_accounts in Seen;destruct Seen as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <- <- <- <-.
2:{ destruct(YdsR start en caller _ M B P S Registry Frames Outer At eq_refl)as(h&out&H&hp&root&live&kinds&G&_).
exists h;split;[exact H|apply YdqD;do 6 eexists;exact G]. }
all:destruct(Ydmc start en caller _ _ _ M B Outer At)as(st&site&hp&Parent&Heap&Value);destruct(YdsR start en st _ M B P S Registry Frames Outer Parent eq_refl)as(h&out&H&ptr&root&live&kinds&G&_);pose proof(proj1 G)as Hp;unfold Yo in Hp,Heap;rewrite Hp in Heap;injection Heap as<-;destruct(Value h out root(n2w 1)live kinds H G)as(n&_&_&_&Handle&End&_);exists h;split;[exact Handle|apply YdqD;do 6 eexists;exact End].
Qed.
End Qan1.
Module Qan2.
Import Base.
Import words.
Import panSem.
Import QalA Qal9 Qal7 QaP Qrr Q3M Q1H QRR QS9 Qaex Qaw Qzl QZ Qae QBS QCh.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QamE Qalz Qalb QN QT Qaf.
Theorem YdsU {F}(s t:state 64 F)h hp out root sec live kinds next p r:Ymn s h hp out root sec live kinds ->YgL s(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds ->aligned 3 hp ->Yo t next ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->evaluate(p,s)=(r,t) ->
(forall a,Ygy out<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YOn t h out sec.
Proof.
intros Graph Paths Al Next Rise Hash Run Keep.
pose proof Graph as(_&_&Room&Low&Above&_&Blocks&_&_&_&_&Stored&_).
set(writes:=fun a:word 64=>~(Ygy out<=w2n a/\w2n a+8<=w2n hp)).
assert(Nodes:Yin(cells(YNl h hp kinds live))writes).
{ intros a(n&In&L&R)W;apply W;specialize(Above n In);pose proof(proj1 Blocks n In);lia. }
assert(Head:Yin(cells(Y80 h root sec))writes).
{ intros a[->| ->]W;apply W;[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Slices:Yin(YdkB s live kinds)writes).
{ intros a At W;apply W;split;[exact(proj1(YdnM _ _ _ _ _ _ _ _ Paths At))|].
destruct At as(n&key&len&In&K&P&L&Cell).
destruct(Stored n In K)as(k&l&P' &L' &Sl&_).
rewrite P in P';injection P' as<-;rewrite L in L';injection L' as<-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i&Bound&_);change(i<0)in Bound;lia|].
pose proof(YcF3 key len _ a Fit(w2n_lt hp)Cell)as Small.
destruct Cell as(i&_& ->);unfold byte_align in*;rewrite w2n_align in*.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(key+n2w i)%w/8*8+8<=w2n hp);change(w2n(key+n2w i)%w/8*8<w2n hp)in Small;lia. }
assert(Change:YvQ writes(memory s)(memory t)).
{ intros a Off;apply Keep;unfold writes in Off;lia. }
pose proof(YdkC s t h hp next out root sec live kinds p r writes Graph Next Rise Hash Run Change Nodes Head Slices)as End.
exists next,root,live,kinds;split;[exact End|split;[destruct End as(_&_&_&_&_&_&_&_&_&_&_&E&_);exact E|]].
intros n In K key len P L a Cell.
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;refine(Nodes(n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;cbn[Ydr]in Fit|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L.
exact(proj2 Paths n In K key len P L a Cell).
Qed.
End Qan2.
Module Qan3.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import QaKU Qjg ProtectedGlobal Qag Qax QcG Qmd Qeu QaS Qdx Qc4.
Import Qcz.
Theorem YdsV {F}(s t:state 64 F)hp ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists buf hash,FLOOKUP(globals t)YaH=Some(ValWord buf) /\ FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord hash) /\w2n buf+64<=w2n hash/\YaJ(w2n buf+64)(globals t).
Proof.
intros C H Hi E;change(evaluate(allocation_prefix YcT1(Seq(Yls YaH 64)YcT2),s)=(Some(panSem.Return ret),t))in E.
pose proof(YcEk YcT1 _ s t hp ret eq_refl C H Hi E)as First.
destruct(allocation_result YcT1 hp(globals s))as[buf gs].
destruct First as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaD(Yls YaH 64)YcT2 u t ret eq_refl Tail)as(b&Alloc&Rest).
destruct(Ysx u b YaH 64 buf Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(nh:=Yab buf(n2w 64))in*.
assert(Hb:Yo b nh)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaD YcEn _ b t ret eq_refl Rest)as(v&Hash&Next).
destruct(Ysx b v _ 40 nh Cb Hb High eq_refl Hash)as(Rh&Vh&_&Gv).
set(kh:=Yab nh(n2w 40))in*.
assert(Hv:Yo v kh)by(unfold Yo;rewrite Gv,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cb)as Cv.
destruct(YaD YcEo _ v t ret eq_refl Next)as(z&Key&End).
destruct(Ysx v z _ 16 kh Cv Hv Vh eq_refl Key)as(Rk&Zk&_&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cv)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcEm=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k)by(intros k Q;exact(YbI k _(Ybx k 6)_ Q z t _ Cz End)).
exists buf,nh;split;[rewrite(G _ eq_refl),Gz,Gv,Gb,!FLOOKUP_UPDATE;reflexivity|].
split;[rewrite(G _ eq_refl),Gz,Gv,!FLOOKUP_UPDATE;reflexivity|split;[exact Room|]].
exists(Yab kh(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qan3.
Module Qan4.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD Qcz Qdq Qbr Qc1 Qdx Qc4 Qaf Qan3 QU.
Import QaVI Qvi Qi3 QfR.
Local Definition leaf_call(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_account_leaf")|_=>false end.
Local Example leaf_heap_checks:forallb(YaG leaf_call writer_family)(functions guestAst)=true/\
forallb(YaG leaf_call Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdsW {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YFF s ->Ygg s.
Proof. intros M B At;destruct leaf_heap_checks as(W&I);exact(YB1 leaf_call W I eq_refl eq_refl eq_refl start s YFF M B eq_refl At). Qed.
Lemma YdsX {F} a b(s u:state 64 F):List.forallb(YaG leaf_call YGR)(functions guestAst)=true ->code s=Yh ->leaf_call(Seq a b)=false ->excludes_site leaf_call YGR a=true ->reached(Seq a b)s YFF u ->exists t,evaluate(a,s)=(None,t) /\reached b t YFF u.
Proof.
intros Early C Off Clean Path;assert(Mark:leaf_call YFF=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem YdsY {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YFF u ->forall out,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) ->forall nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->w2n nib+64<=w2n out.
Proof.
intros M Base Path.
assert(Early:List.forallb(YaG leaf_call YGR)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry YFF u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YdsX Yf3 _ entry u Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YdsX Ymr _ a u Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YdsX YmX _ b u Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YdsX mpt_ssz_start _ c u Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YdsX YCX _ d u Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy6 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(Yv9 _ YIE ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf hash,FLOOKUP(globals e)YaH=Some(ValWord buf) /\FLOOKUP(globals e)(strlit "mpt_hash_scratch")=Some(ValWord hash) /\w2n buf+64<=w2n hash).
{ destruct(YbE _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yh(strlit "mpt_init")=Some([],(Yi guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
destruct(YdsV(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval)as(buf&hash&N&H&Order&_).
exists buf,hash;auto. }
destruct Init as(buf&hash&Nib&Hash&Order).
intros out Out nib N;destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite(proj2(Yal _ _ Closed _ _ _ _ Ce Safe T5)),Hash in Out;injection Out as<-.
unfold YcC in N;cbn[List.fold_left]in N;fold entry in N;rewrite Mem in N;cbn[snd]in N;rewrite Sha in N;cbn[snd]in N;rewrite Sponge in N;cbn[snd]in N;rewrite SSZ in N;cbn[snd]in N;rewrite Mpt in N;cbn[snd]in N;rewrite Nib in N;injection N as<-;exact Order.
Qed.
End Qan4.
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
Import QN QT QG QJ Qaf Qaa Qao QaCv QbX Qkf QnJ QdY FrameIterationWork Qak.
Open Scope N_scope.
 
Inductive ep_lchild {F}:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
|ep_l_dec x sh e p s val:eval s e=Some val ->sh=shape_of val ->ep_lchild(Dec x sh e p)s p(set_var x val s)
|ep_l_seql p q s:ep_lchild(Seq p q)s p s|ep_l_seqr p q s u:evaluate(p,s)=(None,u) ->ep_lchild(Seq p q)s q u|ep_l_branch g p q s w:eval s g=Some(ValWord w) ->ep_lchild(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s|ep_l_wbody g p s w:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->ep_lchild(While g p)s p(dec_clock s)
|ep_l_wnext g p s w r u:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->ep_lchild(While g p)s(While g p)u|ep_l_handler dst tag key h f args s body ls rt exn u sh:entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->FLOOKUP(eshapes s)tag=Some sh ->shape_of exn=sh ->is_valid_value s Local key exn=true ->ep_lchild(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s h(set_var key exn(set_locals(locals s)u))
|ep_l_cont key sh f args q s body ls rt val u:entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->ep_lchild(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).
Lemma YdsZ {F} p(s:state 64 F)q u:child_run p s q u ->ep_lchild p s q u \/exists f args ls rt,YN p f args/\entry_call s f args q ls rt/\u=set_locals ls(dec_clock s).
Proof.
destruct 1;try(left;econstructor;eassumption).
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
Qed.
Inductive ep_lreach {F}(root:prog 64)(start:state 64 F):prog 64 ->state 64 F ->Prop:=
|ep_lr0:ep_lreach root start root start|ep_lrs p s q u:ep_lreach root start p s ->ep_lchild p s q u ->ep_lreach root start q u.
Fixpoint ep_subs(p:prog 64):list(prog 64):=p::match p with|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>ep_subs b|Seq a b|If _ a b=>ep_subs a++ep_subs b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>ep_subs h|_=>[]end.
Lemma Ydsa p:In p(ep_subs p).
Proof. destruct p;left;reflexivity. Qed.
Lemma Ydsb:forall p q r,In q(ep_subs p) ->In r(ep_subs q) ->In r(ep_subs p).
Proof.
fix IH 1;intros p q r Iq Ir;destruct p;cbn[ep_subs]in Iq|-*;destruct Iq as[<-|Iq];try exact Ir;right;try match goal with o:option _|- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-*end;first[exact(IH _ _ _ Iq Ir)|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ Iq Ir))].
Qed.
Lemma Ydsc {F} p(s:state 64 F)q u:ep_lchild p s q u ->In q(ep_subs p).
Proof.
destruct 1;cbn[ep_subs];try(right;apply Ydsa);try(right;apply in_app_iff;left;apply Ydsa);try(right;apply in_app_iff;right;apply Ydsa).
- destruct(negb _);right;apply in_app_iff;[left|right];apply Ydsa.
- left;reflexivity.
Qed.
Fixpoint ep_callees(p:prog 64):list funname:=match p with|Dec _ _ _ b|While _ b=>ep_callees b|Seq a b|If _ a b=>ep_callees a++ep_callees b|DecCall _ _ g _ b=>g::ep_callees b|panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>ep_callees h|_=>[]end|_=>[]end.
Lemma Ydsd:forall p q f args,In q(ep_subs p) ->YN q f args ->In f(ep_callees p).
Proof.
fix IH 1;intros p q f args Iq Here;destruct p;cbn[ep_subs]in Iq;cbn[ep_callees];destruct Iq as[<-|Iq];try(cbn[YN]in Here;try contradiction;destruct Here as[->_];left;reflexivity);try match goal with o:option _|- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-*end;first[exact(IH _ _ _ _ Iq Here)|(right;exact(IH _ _ _ _ Iq Here))|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ _ Iq Here))].
Qed.
Definition YnD(f:funname):prog 64:=match FLOOKUP Yh f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Lemma YDT {F}(s:state 64 F)f args b ls rt:code s=Yh ->entry_call s f args b ls rt ->b=YnD f.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L;unfold YnD.
destruct(FLOOKUP Yh f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_&&_)%bool;[injection L as<- _ _;reflexivity|discriminate L].
Qed.
 
Theorem reached_split {F} root(start:state 64 F)q u:reached root start q u ->ep_lreach root start q u \/exists p x f args body ls rt,ep_lreach root start p x/\YN p f args/\
QJ.entry_call x f args body ls rt/\reached body(set_locals ls(dec_clock x))q u.
Proof.
induction 1 as[|p s q u R IH Step];[left;apply ep_lr0|].
destruct IH as[A|(p0&x&f&args&body&ls&rt&A&Here&En&Rb)].
- destruct(YdsZ p s q u Step)as[L|(f&args&ls&rt&Here&En& ->)].
+left;exact(ep_lrs _ _ _ _ _ _ A L).
+right;exists p,s,f,args,q,ls,rt;split;[exact A|split;[exact Here|split;[exact En|apply reached_root]]].
- right;exists p0,x,f,args,body,ls,rt;split;[exact A|split;[exact Here|split;[exact En|exact(reached_child _ _ _ _ _ _ Rb Step)]]].
Qed.
Lemma YbN {F} root(s:state 64 F)p x f args body ls rt:reached root s p x ->YN p f args ->QJ.entry_call x f args body ls rt ->reached root s body(set_locals ls(dec_clock x)).
Proof.
intros R H E;destruct p;try contradiction H;destruct H as[-> ->];
(eapply reached_child;[exact R|econstructor;exact E]).
Qed.
 
Local Opaque Yh evaluate YnD.
 
 
End QcR.
Module Qan5.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SiteTracker QcA QY QJ Qaf QN QT QU QaS Qad Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Ydse span f(args:list(exp 64)):bool:=bool_decide(f=strlit "alloc") &&match args with[Const n]=>bool_decide(w2n n=span)|_=>false end.
Fixpoint retains_allocated_buffer(key:varname)span(target:prog 64->bool)live(p:prog 64):bool:=
(negb(target p) ||live) &&match p with|Seq a b|If _ a b=>retains_allocated_buffer key span target live a&&retains_allocated_buffer key span target live b|While _ b=>retains_allocated_buffer key span target live b|Dec k _ _ b=>negb(bool_decide(k=key)) &&retains_allocated_buffer key span target live b|DecCall k _ f args b=>if bool_decide(k=key)then retains_allocated_buffer key span target(Ydse span f args)b
else retains_allocated_buffer key span target live b|Call(Some(_,Some(_,(k,b))))_ _=>negb(bool_decide(k=key)) &&retains_allocated_buffer key span target live b|_=>true
end.
Definition YN0 {F}(s:state 64 F)key span floor:Prop:=exists addr,Ya s key addr/\floor<=w2n addr/\w2n addr+span<=w2n Yz.
Local Lemma Ydsf {F}(s t:state 64 F)floor span f args body ls sh ret key:code s=Yh ->YaJ floor(globals s) ->Ydse span f args=true ->entry_call s f args body ls sh ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YN0(set_var key ret(set_locals(locals s)t))key span floor.
Proof.
intros Code(hp&Heap&Fit&Limit)Check(vs&Args&Lookup&_)Run.
apply andb_true_iff in Check as(Name&Size);apply bool_decide_spec in Name;subst f.
destruct args as[|a rest];[discriminate Size|destruct rest;[|destruct a;discriminate Size]].
destruct a;try discriminate Size;apply bool_decide_spec in Size.
cbn[OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Code,Yew in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct(YdU entry t w ret Code eq_refl Run)as(old&Old&Grow&Max& -> &_&_).
change(Yo s old)in Old;unfold Yo in Old;rewrite Heap in Old;injection Old as<-.
exists hp;split.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact Fit|specialize(Grow Limit);lia].
Qed.
Theorem Ydsg {F}(root:prog 64)(start:state 64 F)key span floor target p s:code start=Yh ->keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->
(forall p' s',lreach root start p' s' ->match p' with DecCall k _ f args _=>k=key ->Ydse span f args=true ->YaJ floor(globals s')|_=>True end) ->lreach root start p s ->target p=true ->YN0 s key span floor.
Proof.
intros Code Safe Check Heaps At Target.
assert(Track:exists live,retains_allocated_buffer key span target live p=true/\
keeps_local key p=true/\(live=true ->YN0 s key span floor)).
{ clear Target;induction At as[|p0 s0 p1 s1 At(live&Q&Keep&Buffer)Edge].
- exists false;split;[exact Check|split;[exact Safe|discriminate]].
- pose proof(Yc2 root start p0 s0 Code At)as C.
assert(Frame:forall(u:state 64 F),FLOOKUP(locals u)key=FLOOKUP(locals s0)key ->live=true ->YN0 u key span floor).
{ intros u Eq Live;destruct(Buffer Live)as(addr&Val&Lo&Hi).
exists addr;split;[unfold Ya;rewrite Eq;exact Val|exact(conj Lo Hi)]. }
pose proof(Heaps p0 s0 At)as Bounded.
destruct Edge;cbn[retains_allocated_buffer keeps_local]in Q,Keep;apply andb_true_iff in Q as[Watch Q];repeat rewrite andb_true_iff in Q;repeat rewrite andb_true_iff in Keep.
+destruct Q as[Ne Next];exists live;split;[exact Next|split;[exact Keep|]].
apply Frame;apply YgA;intro Eq;apply(YcLV x key Ne);symmetry;exact Eq.
+exists live;exact(conj(proj1 Q)(conj(proj1 Keep)Buffer)).
+exists live;split;[exact(proj2 Q)|split;[exact(proj2 Keep)|]].
apply Frame;exact(YeJ key(p,s) (proj1 Keep)_ _ H(or_introl eq_refl)).
+destruct(negb(bool_decide(w=n2w 0)));exists live;[exact(conj(proj1 Q)(conj(proj1 Keep)Buffer))|exact(conj(proj2 Q)(conj(proj2 Keep)Buffer))].
+exists live;split;[exact Q|split;[exact Keep|exact(Frame(dec_clock s)eq_refl)]].
+exists live;split.
*cbn[retains_allocated_buffer];apply andb_true_iff;exact(conj Watch Q).
*split;[exact Keep|].
apply Frame;apply(YeJ key(p,dec_clock s)Keep _ _ H2).
destruct H3 as[L|R];[now left|right;now right].
+destruct Q as[Ne Next];exists live;split;[exact Next|split;[tauto|]].
apply Frame;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key0=key))as[Eq|Other];[exfalso;apply(YcLV key0 key Ne);symmetry;exact Eq|reflexivity].
+destruct(bool_decide(key0=key))eqn:Is.
*apply bool_decide_spec in Is;subst key0.
destruct(Ydse span f args)eqn:Allocation.
-- exists true;split;[exact Q|split;[exact Keep|intros _]].
exact(Ydsf s u floor span f args body ls rt val key C(Bounded eq_refl eq_refl)Allocation H H0).
-- exists false;split;[exact Q|split;[exact Keep|discriminate]].
*exists live;split;[exact Q|split;[exact Keep|]].
apply Frame;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key0=key))as[Eq|Other];[rewrite(proj2(bool_decide_spec _)Eq)in Is;discriminate Is|reflexivity]. }
destruct Track as(live&Q&_&Owned).
destruct p;cbn[retains_allocated_buffer]in Q;apply andb_true_iff in Q as[Needed _];rewrite Target in Needed;exact(Owned Needed).
Qed.
End Qan5.
Module Qan6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QcG Qco Qmd QbL Qfl QfE Qao QaS QJ Qaf QN QT Qdm.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Definition Ydsh(p:prog 64):=List.existsb(fun f=>invokes_name(strlit f)p)
["alloc";"htab_new";"htab_copy";"mpt_from_witness";"htab_set";"ws_storage_root_of";
"ws_get_account_optional";"cache_get_root";"mpt_set";"mpt_root";
"u256_to_be_min";"rlp_encode_bytes";"memcpy";"encode_account"].
Local Example replay_heap_observers_checked:YjY[]replay_body=true/\Yhm replay_body=true/\
excludes_site Yl1 Ymb replay_body=true/\
List.forallb(YaG Ydsh writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydsi {F}(en s:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->reached replay_body en p s ->Ydsh p=true ->YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct replay_heap_observers_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached replay_body en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Ynf replay_body en floor Code NoReset Ydsh
Table Marks Pure Alloc p s Site Observer).
Qed.
End Qan6.
Module Qan7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qya QzG QT QcA Qan5 Qaf QJ QaS Qan6 Qaa QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Local Lemma Ydsj {F}(en entry caller:state 64 F)root p floor span key target:code en=Yh ->YaJ floor(globals en) ->reached replay_body en root entry ->keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->lreach root entry p caller ->target p=true ->YN0 caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YP _ _ Code _ _ From)as EntryCode.
refine(Ydsg root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(Ydsi en state floor _ Code Alloc(Yn _ _ _ _ _ _ From(Yac _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.
Theorem Ydsk {F}(en entry caller:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->reached replay_body en(Yi guestFn_ws_account_leaf)entry ->lreach(Yi guestFn_ws_account_leaf)entry p caller ->hash_site p=true ->YN0 caller(strlit "h")32 floor.
Proof.
intros Code Alloc From Here Mark.
exact(Ydsj en entry caller _ p floor 32(strlit "h")hash_site
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.
Theorem Ydsl {F}(en entry caller:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->reached replay_body en(Yi guestFn_ws_get_account_optional)entry ->lreach(Yi guestFn_ws_get_account_optional)entry p caller ->YHt p=true ->YN0 caller(strlit "a")56 floor.
Proof.
intros Code Alloc From Here Mark.
exact(Ydsj en entry caller _ p floor 56(strlit "a")YHt
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.
End Qan7.
Module Qan8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qya QzG QT QcA Qan5 Qaf QJ QaS Qan6 Qaa QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation optional_body:=(Yi guestFn_ws_get_account_optional).
Import Qax QcG Qco Qmd QbL Qfl QfE Qao Qdm.
Local Example optional_checks:YjY[]optional_body=true/\Yhm optional_body=true/\
excludes_site Yl1 Ymb optional_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydsm {F}(en s:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->reached optional_body en p s ->Ydsh p=true ->YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct optional_checks as(Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached optional_body en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Ynf optional_body en floor Code NoReset Ydsh(proj2(proj2(proj2 Qan6.replay_heap_observers_checked)))Marks Pure Alloc p s Site Observer).
Qed.
Local Lemma Ydsn {F}(en entry caller:state 64 F)root p floor span key target:code en=Yh ->YaJ floor(globals en) ->reached optional_body en root entry ->keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->lreach root entry p caller ->target p=true ->YN0 caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YP _ _ Code _ _ From)as EntryCode.
refine(Ydsg root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(Ydsm en state floor _ Code Alloc(Yn _ _ _ _ _ _ From(Yac _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.
Theorem Ydso {F}(en entry caller:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->reached optional_body en(Yi guestFn_ws_account_leaf)entry ->lreach(Yi guestFn_ws_account_leaf)entry p caller ->hash_site p=true ->YN0 caller(strlit "h")32 floor.
Proof.
intros Code Alloc From Here Mark.
exact(Ydsn en entry caller _ p floor 32(strlit "h")hash_site
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.
Theorem Ydsp {F}(en entry caller:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->reached optional_body en(Yi guestFn_ws_get_account_optional)entry ->lreach(Yi guestFn_ws_get_account_optional)entry p caller ->YHt p=true ->YN0 caller(strlit "a")56 floor.
Proof.
intros Code Alloc From Here Mark.
exact(Ydsn en entry caller _ p floor 56(strlit "a")YHt
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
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
Import Parameters.
Import QzG Qnq QT Qa2 Qan QaP QaZ QeA QfH Qcd Qan5 QQ Qaf QJ QaS Qaky Qan7 Qaa QN SiteTracker QG Qad Qzk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Local Abbreviation account_leaf_body:=(Yi guestFn_ws_account_leaf).
Local Example replay_leaf_keccak_decl:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)).
Proof. vm_compute;reflexivity. Qed.
Import Qal1 Qan8.
Theorem Ydsq {F}(local:bool)(start en entry caller fin:state 64 F)ws hi body ls rt ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YdiY local)en ->YaJ(w2n ws)(globals en) ->reached(YdiY local)en account_leaf_body entry ->lreach account_leaf_body entry YJ5 caller ->w2n YG<=hi ->QJ.entry_call caller(strlit "keccak256")YbpF body ls rt ->Yp4 en ws hi caller ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),fin) ->Yp4 en ws hi fin.
Proof.
intros Map Base From Alloc Scope Visit Low Enter((hp&Heap&Ws&Limit) &Keep)Run.
pose proof(YP _ _(proj1 Map)_ _ From)as Code.
pose proof(Yn _ _ _ _ _ _ From(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _ Visit)))as Actual.
pose proof(YP _ _(proj1 Map)_ _ Actual)as CallerCode.
assert(Placed:YN0 caller(strlit "h")32(w2n ws)).
{ destruct local;[exact(Ydso en entry caller _ _ Code Alloc Scope Visit eq_refl)|exact(Ydsk en entry caller _ _ Code Alloc Scope Visit eq_refl)]. }
destruct Placed as(out&At&Fresh&Extent).
destruct(YbpN start caller YJ5 Map Base eq_refl Actual)as(St&Pad&AlignedSt&AlignedPad&StRoom&PadRoom).
destruct(Ydl caller(strlit "keccak256")YbpF body ls rt _ _ _
2%nat(strlit "out")(Var Local(strlit "h"))CallerCode Enter replay_leaf_keccak_decl eq_refl eq_refl)as(dst& -> &Addr&Destination).
change(eval caller(Var Local(strlit "h"))=Some(ValWord out))in At.
rewrite At in Addr;injection Addr as<-.
destruct(Ydl caller(strlit "keccak256")YbpF _ ls rt _ _ _
1%nat(strlit "n")(Const(n2w 20))CallerCode Enter replay_leaf_keccak_decl eq_refl eq_refl)as(n&_& [= <-] &Len).
set(z:=set_locals ls(dec_clock caller))in*.
assert(Width:w2n YG<dimword 64)by apply w2n_lt.
split.
- exists hp;split;[|lia].
rewrite(YbI(strlit "heap_ptr")_(@Ybx F _ 6)Yuz
ltac:(vm_compute;reflexivity)z fin _ CallerCode Run).
exact Heap.
- intros a Above Below.
set(frame:=YiE a(memory en a)).
assert(Own:holds frame(memory z))by exact(Keep a Above Below).
refine(Ybmn z fin Yc9 Yc8 out 20 ret
CallerCode St Pad Destination Len ltac:(vm_compute;reflexivity)AlignedSt AlignedPad
ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt Yz);lia)Run frame _ Own).
unfold Yx3,Yin,YnF;repeat split;intros cell Member Over;change(cell=a)in Member;subst cell;lia.
Qed.
End Qan9.
Module QanA.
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
Import QvU QT Qag Qax Qbj QdD QcU QQ Qdm Qao QJ Qkc Qjg QN QG Qj1.
Local Opaque evaluate Yh.
Local Definition Ydsr(p:prog 64):=invokes_name(strlit "encode_account")p||invokes_name(strlit "key_to_nibbles")p.
Local Definition Ydss:=[Yf3;Ymr;YmX;mpt_ssz_start;YCX].
Local Definition Ydst stages tail:=List.fold_right(@Seq 64)tail stages.
Local Example workspace_use_after_initializers:forallb(YaG Ydsr YGR)(functions guestAst)=true/\
forallb(excludes_site Ydsr YGR)Ydss=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma Ydsu {F}(en caller:state 64 F)stages tail p:code en=Yh ->forallb(excludes_site Ydsr YGR)stages=true ->Ydsr p=true ->reached(Ydst stages tail)en p caller ->let ready:=List.fold_left(fun s q=>snd(evaluate(q,s)))stages en in
code ready=Yh/\reached tail ready p caller.
Proof.
revert en;induction stages as[|q rest IH];[auto|].
intros en Code Checks Mark At;cbn[forallb]in Checks;apply andb_true_iff in Checks as(Q&Rest).
change(reached(Seq q(Ydst rest tail))en p caller)in At.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(body&u&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _(proj1 workspace_use_after_initializers)_ _ _ _ Code Q Within)as Impossible.
rewrite Mark in Impossible;discriminate Impossible.
- cbn[List.fold_left];lazymatch goal with H:evaluate(q,en)=(None,u)|-_=>rewrite H;exact(IH u(eq_trans(evaluate_code_invariant _ _ _ _ H)Code)Rest Mark Within)end.
Qed.
Local Lemma Ydsv {F}(start caller:state 64 F)p:mapped start ->reached QG.entry_call start p caller ->Ydsr p=true ->code(YcC start)=Yh/\
reached YEQ(YcC start)p caller.
Proof.
intros Map At Mark.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(body&entry&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Map),entry_declaration in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
change(reached(Ydst Ydss YEQ)(set_locals FEMPTY(dec_clock start))p caller)in Within.
destruct(Ydsu(set_locals FEMPTY(dec_clock start))caller Ydss YEQ p(proj1 Map)(proj2 workspace_use_after_initializers)Mark Within)as(Code&Rest).
change(reached YEQ(YcC start)p caller)in Rest.
change(code(YcC start)=Yh)in Code.
exact(conj Code Rest).
Qed.
Theorem Ydsw {F}(start caller:state 64 F)p args:mapped start ->reached QG.entry_call start p caller ->YN p(strlit "encode_account")args ->FLOOKUP(globals caller)(strlit "mpt_hash_scratch")=FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch").
Proof.
intros Map At Here.
assert(Mark:Ydsr p=true).
{ unfold Ydsr;apply orb_true_iff;left.
unfold invokes_name;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ydsv start caller p Map At Mark)as(Code&Rest).
destruct mpt_scratch_checks as(Closed&Safe&_).
exact(proj2(Yal _ _ Closed _ _ _ _ Code Safe Rest)).
Qed.
Local Example nibble_workspace_kept:forallb(entry_ok(strlit "mpt_nib_scratch")Ys1)(functions guestAst)=true/\
keeps_key(strlit "mpt_nib_scratch")Ys1 YEQ=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydsx {F}(start caller:state 64 F)p args:mapped start ->reached QG.entry_call start p caller ->YN p(strlit "key_to_nibbles")args ->FLOOKUP(globals caller)(strlit "mpt_nib_scratch")=FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch").
Proof.
intros Map At Here.
assert(Mark:Ydsr p=true).
{ unfold Ydsr;apply orb_true_iff;right.
unfold invokes_name;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ydsv start caller p Map At Mark)as(Code&Rest).
destruct nibble_workspace_kept as(Closed&Safe).
exact(proj2(Yal _ _ Closed _ _ _ _ Code Safe Rest)).
Qed.
End QanA.
Module QanB.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB Qnq QT QU Qhv QdD QQ Qcz Qbb Qaf Qao QJ Qac QaS QanA Qaky Qaa QN QG Qam QPk Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition Ydsy:=Var Global(strlit "mpt_nib_scratch"):exp 64.
Local Definition nibble_args:=[loc "key_hash32";Const(n2w 32);Ydsy].
Local Definition Ydsz:=Call(Some(None,None))(strlit "key_to_nibbles")nibble_args.
Local Definition Ydt0:=Call None(strlit "trie_walk")[loc "root";Ydsy;Const(n2w 64)].
Local Example replay_lookup_checked:Yi guestFn_trie_lookup=Seq Ydsz Ydt0.
Proof. reflexivity. Qed.
Local Example replay_nibble_decl:FLOOKUP Yh(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],
(Yi guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.
Local Definition Ydt1 f:=bool_decide(f=strlit "trie_walk").
Local Lemma Ydt2 {F}:@Ya8f F _(fun s=>s)Ydt1.
Proof.
unfold Ydt1;intros f Name;apply bool_decide_spec in Name;subst f.
eapply(YaIG _[(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)]
(Yi guestFn_trie_walk)(Comb[One;One;One])).
- vm_compute;reflexivity.
- exact(@YCt F _(fun s=>s)YaIF YaII(Yi guestFn_trie_walk)ltac:(vm_compute;reflexivity)).
Qed.
Local Lemma Ydt3 {F}(s t:state 64 F)ret:code s=Yh ->evaluate(Ydt0,s)=(Some(panSem.Return ret),t) ->Yl t=Yl s.
Proof.
intros Code Run;unfold Ydt0 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]in Run;[|discriminate Run].
rewrite Code in Run;destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:E in Run;
[destruct r|];try discriminate Run.
destruct(negb _)in Run;[discriminate Run|].
injection Run as _<-.
exact(@Ydt2 F(strlit "trie_walk")eq_refl vs body ls rt Lookup(set_locals ls(dec_clock s))mid(Some(panSem.Return v))Code E).
Qed.
Theorem Ydt4 {F}(start en s t:state 64 F)ws hi ret:mapped start ->reached QG.entry_call start(Yi guestFn_trie_lookup)s ->
(forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=hi) ->hi<=w2n ws ->Yp4 en ws hi s ->evaluate(Yi guestFn_trie_lookup,s)=(Some(panSem.Return ret),t) ->Yp4 en ws hi t.
Proof.
intros Map Scope Workspace Hi((hp&Heap&Ws&Limit) &Keep)Run.
pose proof(YP _ _(proj1 Map)_ _ Scope)as Code.
rewrite replay_lookup_checked in Scope,Run.
destruct(YaD Ydsz Ydt0 s t ret eq_refl Run)as(u&Fill&Walk).
assert(Here:YN Ydsz(strlit "key_to_nibbles")nibble_args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Scope(seq_left_run _ _ _))as Site.
pose proof(Ydsx start s Ydsz nibble_args Map Site Here)as Binding.
destruct(call_none _ _ _ _ Fill)as(body&ls&rt&value&mid&Enter&Body& ->).
destruct(Ydl s(strlit "key_to_nibbles")nibble_args
body ls rt _ _ _ 2%nat(strlit "out")Ydsy Code Enter replay_nibble_decl eq_refl eq_refl)as(dst& -> &Addr&Dst).
change(FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord dst))in Addr.
rewrite Binding in Addr;pose proof(Workspace dst Addr)as End.
destruct(Ydl s(strlit "key_to_nibbles")nibble_args
_ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 32))Code Enter replay_nibble_decl eq_refl eq_refl)as(n&_& [= <-] &Len).
assert(Room:w2n dst+64<=dimword 64)by(pose proof(w2n_lt Yz);lia).
destruct(YaGO _ mid dst(n2w 32)value Dst Len
ltac:(vm_compute;reflexivity)ltac:(change(w2n dst+64<=dimword 64);exact Room)Body)as(Globals&Outside).
pose proof(YP _ _(proj1 Map)_ _(reached_child _ _ _ _ _ _ Scope(seq_right_run _ _ _ _ Fill)))as MidCode.
pose proof(Ydt3(set_locals(locals s)mid)t ret MidCode Walk)as Data.
assert(G:globals t=globals mid)by exact(f_equal(@globals 64 F)Data).
assert(M:memory t=memory mid)by exact(f_equal(@memory 64 F)Data).
split;[exists hp;rewrite G,Globals;auto|].
intros a L U;rewrite M,Outside;[exact(Keep a L U)|right;change(w2n dst+64<=w2n a);lia].
Qed.
End QanB.
Module QanC.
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
Import QzG QEi QaB QT QU QcR Qhv Qan QdA QdD QQ Qab QaC QaI3 Qaf Qao QJ Qah QaS Qal2 Qan9 Qaky QanB Qaa QN SiteTracker QG Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Local Abbreviation leaf_body:=(Yi guestFn_ws_account_leaf).
Local Abbreviation lookup_body:=(Yi guestFn_trie_lookup).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition Ydt5:prog 64:=Seq Yc4w(panLang.Return(loc "r")).
Local Definition Ydt6:prog 64:=DecCall(strlit "r")(Comb[One;One;One])(strlit "trie_lookup")
[panLang.Load One(Op Add[Var Global(strlit "ws");Const(n2w 24)]);loc "h"]Ydt5.
Local Definition Ydt7:prog 64:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)](Seq YJ5 Ydt6).
Local Definition Ydt8:prog 64:=DecCall(strlit "mark")One(strlit "heap_mark")[]Ydt7.
Local Example replay_leaf_shape:leaf_body=Ydt8.
Proof. reflexivity. Qed.
Local Example replay_leaf_trie_decl:FLOOKUP Yh(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(lookup_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma Ydt9 {F} key shape f args tail(s t:state 64 F)ret:evaluate(DecCall key shape f args tail,s)=(Some(panSem.Return ret),t) ->exists body ls rt value mid last,QJ.entry_call s f args body ls rt/\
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
Local Lemma YdtA {F}(s t:state 64 F)ret:code s=Yh ->evaluate(Yi guestFn_heap_mark,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
exact(Yf7(fun _=>false)ltac:(intros f No;discriminate No)
(Yi guestFn_heap_mark)eq_refl s t _).
Qed.
Import Qal1.
Theorem YdtB {F}(local:bool)(start en s t:state 64 F)ws hi ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YdiY local)en ->reached(YdiY local)en leaf_body s ->YaJ(w2n ws)(globals en) ->w2n YG<=hi ->hi<=w2n ws ->
(forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=hi) ->Yp4 en ws hi s ->evaluate(leaf_body,s)=(Some(panSem.Return ret),t) ->Yp4 en ws hi t.
Proof.
intros Map Base From Scope Alloc Sponge Hi Nibbles P0 Total.
pose proof(path_mapped _ _ _ _ Map From)as EntryMap.
pose proof(YP _ _(proj1 EntryMap)_ _ Scope)as Code.
assert(Preserve:forall a b:state 64 F,Yy b=Yy a ->Yp4 en ws hi a ->Yp4 en ws hi b)by(intros a b Frame Own;exact(YdiQ en a b ws hi Frame Own)).
pose proof Total as Run;rewrite replay_leaf_shape in Run.
destruct(Ydt9 _ _ _ _ _ s t ret Run)as(body&ls&rt&value&mid&last&Enter&Mark&AllocEdge&AllocRun&Output).
pose proof Enter as(vs&Args&Look&Time).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Code YOL Look)as ->.
lazymatch type of AllocRun with evaluate(_,?state)=_=>set(pre:=state)in*end.
assert(AtAlloc:lreach leaf_body s Ydt7 pre).
{ rewrite replay_leaf_shape;exact(lrs _ _ _ _ _ _(lr0 _ _)AllocEdge). }
pose proof(YdtA(set_locals ls(dec_clock s))mid value Code Mark)as Same.
assert(Ppre:Yp4 en ws hi pre)by exact(Preserve s pre Same P0).
destruct(Ydt9 _ _ _ _ _ pre last ret AllocRun)as(callee&ls2&rt2&ptr&malloc&last2&Enter2&AllocBody&HashEdge&HashRun&Exit).
pose proof(Ydid local en ws hi Ydt7(strlit "alloc")[Const(n2w 32)]EntryMap eq_refl pre callee ls2 rt2 _ malloc(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _ AtAlloc))Ppre Enter2 AllocBody Logic.I)as Palloc.
lazymatch type of HashRun with evaluate(_,?state)=_=>set(h:=state)in*end.
assert(HashPrefix:lreach leaf_body s(Seq YJ5 Ydt6)h)by exact(lrs _ _ _ _ _ _ AtAlloc HashEdge).
destruct(YaD YJ5 Ydt6 h last2 ret eq_refl HashRun)as(read&Hash&TrieRun).
assert(HashSite:lreach leaf_body s YJ5 h)by exact(lrs _ _ _ _ _ _ HashPrefix(l_seql YJ5 Ydt6 h)).
destruct(call_none _ _ _ _ Hash)as(hashfn&hls&hrt&hval&hashed&EntHash&HashBody& ->).
pose proof(Ydsq local start en s h hashed ws hi hashfn hls hrt hval
Map Base From Alloc Scope HashSite Sponge EntHash Palloc HashBody)as Phash.
set(lookup:=set_locals(locals h)hashed)in*.
assert(LookScope:reached(YdiY local)en Ydt6 lookup).
{ apply(Yn _ _ _ _ _ _ Scope),Yac.
exact(lrs _ _ _ _ _ _ HashPrefix(l_seqr YJ5 Ydt6 h lookup Hash)). }
destruct(Ydt9 _ _ _ _ _ lookup last2 ret TrieRun)as(trie&tls&trt&result&walked&last3&EntTrie&Walk&DropEdge&Drop&Return).
pose proof(YbN _ _ _ _ _ _ _ _ _ LookScope(conj eq_refl eq_refl)EntTrie)as TrieAt.
pose proof(YP _ _(proj1 EntryMap)_ _ LookScope)as LookupCode.
pose proof EntTrie as(av&A&L&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _ LookupCode replay_leaf_trie_decl L)as ->.
pose proof(Ydt4 start en(set_locals tls(dec_clock lookup))walked ws hi result
Map(Yn _ _ _ _ _ _ From TrieAt)Nibbles Hi Phash Walk)as(_&Words).
lazymatch type of Drop with evaluate(_,?state)=_=>set(done:=state)in*end.
assert(Done:reached(YdiY local)en Ydt5 done).
{ exact(reached_child _ _ _ _ _ _ LookScope(Yvh _ _ _ _ DropEdge)). }
destruct(YaD Yc4w(panLang.Return(loc "r"))done last3 ret eq_refl Drop)as(after&Release&End).
pose proof(Yc4y done after(YP _ _(proj1 EntryMap)_ _ Done)Release)as Memory.
pose proof(YbVT _ _ _ _ End)as Final.
destruct(P0)as((old&Heap&Room) &_).
split.
- exists old;split;[exact(YbVV s t old ret Code Heap Total)|exact Room].
- intros a Above Below;rewrite Output,Exit,Return,Final.
change(memory after a=memory en a);rewrite Memory;exact(Words a Above Below).
Qed.
End QanC.
Module QanD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QcG Qco Qmd QbL Qfl QfE Qao QaS QJ Qaf QN QT Qdm.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdx Qc4 Qi3 QaM.
Local Abbreviation decoder:=(Yi guestFn_decode_account_from_leaf).
Theorem YdtC {F}(s t:state 64 F)low ret:code s=Yh ->YaJ low(globals s) ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Init Run.
assert(Marks:YjY[]decoder=true)by(vm_compute;reflexivity).
assert(Pure:Yhm decoder=true)by(vm_compute;reflexivity).
assert(NoInit:forall q y args,reached decoder s q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed decoder s _ _ C eq_refl Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdO decoder s low 0).
{ apply(YbdR decoder s low C Marks);intros lower Old k sh tail u Site Bound.
exact(YbdK decoder s lower(Yky low)C(Y0d decoder s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YbdH decoder s 0(Yky low)C(Y0d decoder s low C NoInit 0 Saved)
(decoder,s)(reached_root _ _)Pure _ _ Run Logic.I(N.le_0_l _)Init).
Qed.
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
Import Qya Qix Qnq QT QU Qax Qvu QbG QcU QQ QDw Qai Qcw QfR Qaf QfZ Qao QJ QaS Qaky Qan7 QbE Qaa QN SiteTracker QG Qj1 Qau Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Local Abbreviation optional_body:=(Yi guestFn_ws_get_account_optional).
Local Example replay_decode_observer_checked:forallb(YaG YHt Yl4)(functions guestAst)=true/\
forallb(YaG YHt Yjn)(functions guestAst)=true/\
excludes_site YHt Yjn Yf3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example replay_decoder_decl:FLOOKUP Yh(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],
(Yi guestFn_decode_account_from_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Import Qal1 Qan8 QanD.
Theorem YdtD {F}(local:bool)(start en entry caller t final:state 64 F)ws hi lower args body ls rt ret outcome:mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(YdiY local)en ->evaluate(YdiY local,en)=(outcome,final) ->lower<=clock final ->YaJ(w2n ws)(globals en) ->8<=w2n ws ->reached(YdiY local)en optional_body entry ->lreach optional_body entry YvV caller ->QJ.entry_call caller(strlit "decode_account_from_leaf")args body ls rt ->args=decode_args ->Yp4 en ws hi caller ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->Yp4 en ws hi t.
Proof.
intros Map Base Constants Standalone Saved From Whole Low Alloc Ws Scope Visit Enter -> (Live&Keep)Run.
pose proof(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _ Visit))as Replay.
pose proof(Yn _ _ _ _ _ _ From Replay)as Actual.
pose proof(YP _ _(proj1 Map)_ _ From)as Code.
pose proof(YP _ _(proj1 Map)_ _ Actual)as CallerCode.
pose proof(Ywm _ _ _ _ Replay)as Seen;rewrite Whole in Seen.
destruct replay_decode_observer_checked as(ArenaTable&InitTable&First).
destruct(YkO YHt start caller YvV lower
ArenaTable InitTable eq_refl eq_refl First ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)Map Base Standalone Saved eq_refl Actual(N.le_trans _ _ _ Low Seen))as(hp&fp&sp&Ptr&Arenas).
destruct Live as(actual&Heap&Live).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in Heap.
rewrite(proj1 Ptr)in Heap;injection Heap as<-.
assert(Placed:Qan5.YN0 caller(strlit "a")56(w2n ws)).
{ destruct local;[exact(Ydsp en entry caller _ _ Code Alloc Scope Visit eq_refl)|exact(Ydsl en entry caller _ _ Code Alloc Scope Visit eq_refl)]. }
destruct Placed as(out&Out&Fresh&Extent).
destruct(Ydl caller(strlit "decode_account_from_leaf")decode_args body ls rt _ _ _
2%nat(strlit "acct_out")(Var Local(strlit "a"))CallerCode Enter replay_decoder_decl eq_refl eq_refl)as(dst&_&Address&Destination).
change(eval caller(Var Local(strlit "a"))=Some(ValWord out))in Out.
rewrite Out in Address;injection Address as<-.
assert(Here:YN YvV(strlit "decode_account_from_leaf")decode_args)by(split;reflexivity).
assert(Fit:w2n out+56<=dimword 64)by(pose proof(w2n_lt Yz);lia).
set(z:=set_locals ls(dec_clock caller))in*.
assert(Decl:body=Yi guestFn_decode_account_from_leaf).
{ pose proof Enter as(vs&_&Lookup&_).
exact(Qam.Yaj _ _ _ _ _ _ _ _ _ CallerCode replay_decoder_decl Lookup). }
split.
- subst body;refine(YdtC z t(w2n ws)ret CallerCode _ Run).
exists hp;split;[exact(proj1 Ptr)|exact Live].
- intros a Above Below;rewrite<-(Keep a Above Below).
refine(Ycws start caller t YvV decode_args body ls rt ret a out Map Base Actual Here Enter Constants
Destination ltac:(lia)Fit _ Run).
exists hp,fp,sp;split;[exact Ptr|split;[exact Arenas|]];lia.
Qed.
End QanE.
Module QanF.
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
Import Qya QEi QaB QT QU QcR Qhv Qan Qvu QbG QdD QQ Qcz Qab Qai QaC Qaf Qao QJ Qah QaS QanC Qal2 Qamw QanE Qaky QbE Qaa QN SiteTracker QG QaVI Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Local Abbreviation leaf_body:=(Yi guestFn_ws_account_leaf).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition YdtE:prog 64:=If(Cmp Equal(RField 0(loc "leaf"))(Const(n2w 0)))(panLang.Return(Const(n2w 1)))Skip.
Local Definition YdtF:prog 64:=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]
(Seq YvV(panLang.Return(loc "a"))).
Local Definition YdtG:=Seq YdtE YdtF.
Local Example replay_optional_shape:YFF=DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[loc "addr"]YdtG.
Proof. reflexivity. Qed.
Local Example replay_account_leaf_decl:FLOOKUP Yh(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(leaf_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma YdtH {F}(en s t:state 64 F)ws hi r:code s=Yh ->Yp4 en ws hi s ->evaluate(YdtE,s)=(r,t) ->Yp4 en ws hi t.
Proof.
intros Code Own Run;apply(YdiQ en s t ws hi);[|exact Own].
exact(Yf7(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)YdtE
eq_refl s t r Code Run).
Qed.
Import Qal1.
Theorem YdtI {F}(local:bool)(start en final:state 64 F)ws hi lower outcome:mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(YdiY local)en ->evaluate(YdiY local,en)=(outcome,final) ->lower<=clock final ->w2n YG<=hi ->
(forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=hi) ->hi<=w2n ws ->YaJ(w2n ws)(globals en) ->optional_account_frame(YdiY local)en(Yp4 en ws hi).
Proof.
intros Map Base Constants Standalone Saved From Whole Low Sponge Nibble Hi Alloc s t ret Scope Run Prior.
pose proof(path_mapped _ _ _ _ Map From)as EntryMap.
pose proof(YP _ _(proj1 EntryMap)_ _ Scope)as Code.
assert(Eight:8<=w2n YG)by(change(8<=2701132496);lia).
assert(Ws:8<=w2n ws)by lia.
rewrite replay_optional_shape in Run.
destruct(Ydt9 _ _ _ _ _ s t ret Run)as(body&ls&rt&value&mid&last&Enter&Leaf&Edge&Tail& ->).
pose proof Enter as(vs&Args&Lookup&Time).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Code replay_account_leaf_decl Lookup)as ->.
assert(LeafAt:reached(YdiY local)en leaf_body(set_locals ls(dec_clock s))).
{ refine(YbN _ _ _ _ _ _ _ _ _ Scope _ Enter).
rewrite replay_optional_shape;split;reflexivity. }
assert(Nib:forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=hi)by exact Nibble.
pose proof(YdtB local start en(set_locals ls(dec_clock s))mid ws hi value
Map Base From LeafAt Alloc Sponge Hi Nib Prior Leaf)as AfterLeaf.
lazymatch type of Tail with evaluate(_,?state)=_=>set(z:=state)in*end.
assert(Later:lreach YFF s YdtG z).
{ rewrite replay_optional_shape;exact(lrs _ _ _ _ _ _(lr0 _ _)Edge). }
pose proof(YP _ _ Code _ _(Yac _ _ _ _ Later))as CodeZ.
change(evaluate(Seq YdtE YdtF,z)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YdtE,z))as[[r|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(YdtH en z u ws hi _ CodeZ AfterLeaf Guard).
- assert(AtAlloc:lreach YFF s YdtF u)by exact(lrs _ _ _ _ _ _ Later(l_seqr YdtE YdtF z u Guard)).
pose proof(YdtH en z u ws hi _ CodeZ AfterLeaf Guard)as PriorAlloc.
unfold YdtF in Tail.
destruct(Ydt9 _ _ _ _ _ u last ret Tail)as(alloc&als&art&record&allocated&last' &AllocEnter&Allocate&AllocEdge&Rest& ->).
pose proof(Ydid local en ws hi YdtF(strlit "alloc")[Const(n2w 56)]EntryMap eq_refl u alloc als art _ allocated(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _ AtAlloc))PriorAlloc AllocEnter Allocate Logic.I)as AfterAlloc.
lazymatch type of Rest with evaluate(_,?state)=_=>set(d:=state)in*end.
assert(DecodePrefix:lreach YFF s(Seq YvV(panLang.Return(loc "a")))d)by exact(lrs _ _ _ _ _ _ AtAlloc AllocEdge).
assert(DecodeSite:lreach YFF s YvV d)by exact(lrs _ _ _ _ _ _ DecodePrefix(l_seql YvV _ d)).
destruct(YaD YvV(panLang.Return(loc "a"))d last' ret eq_refl Rest)as(w&Decode&End).
destruct(call_none _ _ _ _ Decode)as(decoder&dls&drt&dval&decoded&DecoderEnter&Decoder& ->).
pose proof(YdtD local start en s d decoded final ws hi lower decode_args decoder dls drt dval outcome
Map Base Constants Standalone Saved From Whole Low Alloc Ws Scope DecodeSite DecoderEnter eq_refl AfterAlloc Decoder)as P.
pose proof(YbVT _ _ _ _ End)as Final;subst last'.
exact P.
Qed.
End QanF.
Module QanG.
Import Base.
Import words.
Import panSem.
Import QalA Qal9 Qal7 QaP Qrr Q3M Q1H QRR QS9 Qaex Qaw Qzl QZ Qae QBS QCh.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QamE Qalz Qalb QN QT Qaf.
Import finite_map.
Import Parameters.
Import Qan2 Qan4 QanF QdD Qamw Qvu QbG QbE Qai QaVI QdA Qcs Qad Qaky QaS QJ QQ QG QU Qa2 Qag ProtectedGlobal Qan Qjg Qal1 Qaa Qao.
Theorem YdtJ {F}(start s t:state 64 F)h out sec ret:mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start YFF s ->YOn s h out sec ->evaluate(YFF,s)=(Some(panSem.Return ret),t) ->YOn t h out sec.
Proof.
intros M B Constants P S At(hp&root&live&kinds&Graph&Paths)Run.
pose proof(proj1 Graph)as Hp;pose proof(proj1(proj2 Graph))as Hash.
destruct(YdsW start s M B At)as(old&Old&_&Lim&Al).
unfold Yo in Hp;rewrite Hp in Old;injection Old as<-.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact Hp|split;[lia|exact Lim]]).
set(lo:=Ygy out).
assert(Front:w2n YG<=lo)by(unfold lo,Ygy;apply N.le_max_l).
assert(Nib:forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p N;pose proof(YdsY start s M B At out Hash p N);unfold lo,Ygy;pose proof(N.le_max_r(w2n YG)(w2n out+40));lia. }
assert(Fit:lo<=w2n hp)by(destruct Graph as(_&_&Size&Low&_);unfold lo;lia).
assert(Prior:Yp4 s hp lo s)by(split;[exact Alloc|intros;reflexivity]).
pose proof(YdtI true start s t hp lo 0(Some(panSem.Return ret))M B Constants P S At Run(N.le_0_l _)Front Nib Fit Alloc s t ret(reached_root _ _)Run
Prior)as((next&Next&Rise&_) &Words).
refine(YdsU s t h hp out root sec live kinds next YFF _ Graph Paths Al Next Rise _ Run Words).
exact(Yar _ _(proj1 mpt_scratch_checks)(YFF,s)(YP _ _(proj1 M)_ _ At)eq_refl _ _ Run).
Qed.
End QanG.
Module QanH.
Import Base Classical.
Import words.
Import panSem.
Import QalA Qal9 Qal7 QaP Qrr Q3M Q1H QRR QS9 Qaex Qaw Qzl QZ Qae QBS QCh.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QamE Qalz Qalb QN QT Qaf.
Import Ast.
Import QyJ Qas QaI Qip Qjg QU QaS QQ QJ ProtectedGlobal Qag Qa2 Qad.
Definition YBZ {F}(s:state 64 F)h hp root sec live kinds a:Prop:=cells(YNl h hp kinds live)a \/cells(Y80 h root sec)a \/YdkB s live kinds a.
End QanH.
Module QanI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamc QamG QamF QamE Qalh Qalf Qamq Qae QamR QamP QamO Qamd QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu Qch Qhv Qtl Qamv Qamw Qfv QPV Qam QaVI Qac Qamx Qan1 QanG QanH Ql7 QaI QyJ Qas Qnq Qvu QbG Qab Qvi Qi3 QfR Qj1 Qax.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition YdtK(p:prog 64):=match p with Call _ f(Var Local m::_)=>bool_decide(f=strlit "htab_set") &&bool_decide(m=strlit "cache")|_=>false end.
Local Example cache_heap_checked:forallb(YaG YdtK writer_family)(functions guestAst)=true/\
forallb(YaG YdtK Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example table_decl:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae QaB Qac Qaw.
Import Q5h Qao QJ Qaf SiteTracker Qfv Qhv QPV QbJ Qeq.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YdtL(family:funname->bool)(p:prog 64):bool:=match p with Skip|Assign Local _ _|panLang.Return _=>true|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>family f|_=>false end.
Definition YdtM {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)p f args:=forall s body ls rt ret t,lreach root en p s ->P s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->P t.
Theorem YdtN {F} root(en:state 64 F)(P:state 64 F->Prop)family:normal_region_check(YdtL family)family root=true ->
(forall s t,Yl t=Yl s ->P s ->P t) ->
(forall p f args,family f=true ->YN p f args ->YdtM root en P p f args) ->P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Same Calls Initial q s Site.
assert(Atom:forall p,YdtL family p=true ->YRc root en P p).
{ intros p Mark u t At Own Run;destruct p;cbn[YdtL]in Mark;try discriminate.
- rewrite evaluate_eqn in Run;injection Run as<-;exact Own.
- destruct v;try discriminate;destruct(YcY _ _ _ _ Run)as(x&_& ->);eapply(Same u);[reflexivity|exact Own].
- destruct o as[[dst handler]|];try discriminate;destruct dst as[[scope key]|];[destruct scope|];destruct handler;try discriminate.
+destruct(Yrh _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&Args&Lookup&Body& ->).
eapply(Same z);[reflexivity|];eapply(Calls(Call(Some(Some(Local,key),None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own);[exists vs;exact(conj Args(conj Lookup(YET _ _ _ _ _ Run)))|exact Body].
+destruct(call_none _ _ _ _ Run)as(body&ls&rt&val&z&Enter&Body& ->).
eapply(Same z);[reflexivity|];exact(Calls(Call(Some(None,None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own Enter Body).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
assert(Bind:forall key sh f args tail(st u:state 64 F),family f=true ->lreach root en(DecCall key sh f args tail)st ->lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Name At Edge Own;inversion Edge;subst.
match goal with Body:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>eapply(Same z);[reflexivity|]end;eapply(Calls(DecCall key(shape_of val)f args tail)f args Name(conj eq_refl eq_refl));eassumption. }
destruct(Ydop root en P(YdtL family)family Same Atom Bind q s Check Initial Site)as[(_&Done)|(p&u&Leaf&At&Own&Last)];[exact Done|].
destruct(lreach_first _ _ _ _ Last)as[(_& ->)|(? & ? &Edge&_)];[exact Own|].
inversion Edge;subst;cbn[YdtL]in Leaf;try discriminate.
match type of Leaf with context[match ?dst with _=>_ end]=>destruct dst as[[sc k]|];[destruct sc|];discriminate end.
Qed.
End QanJ.
Module QanK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw Qakm Qabj Qp2 Qcp QyJ Qaq Qa3 QaI Qas QaS Qip.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YzO {F} primary secondary(protect:word 64->Prop)(s:state 64 F):=exists hp r peer,Yo s hp/\w2n hp<=w2n Yz/\Yx r=primary/\Yx peer=secondary/\
Yau r=20/\Yau peer=20/\YaP s hp r/\YaP s hp peer/\Yaw(YZ peer)r/\
forall a,protect a ->YdhX hp r a/\YdhX hp peer a.
Lemma YdtO {F} primary secondary protect(s:state 64 F):YzO primary secondary protect s ->YzO secondary primary protect s.
Proof.
intros(hp&r&peer&H&L&A&B&X&Y&R&Q&Apart&P).
exists hp,peer,r;split;[exact H|split;[exact L|split;[exact B|split;[exact A|split;[exact Y|split;[exact X|split;[exact Q|split;[exact R|split;[exact(YBD _ _ Apart)|]]]]]]]]].
intros a Hit;destruct(P a Hit);auto.
Qed.
Lemma YdtP(hp stop:word 64)row a:w2n hp<=w2n stop ->YdhX hp row a ->YdhX stop row a.
Proof.
intros Grow(b&n&Low&Sz&Top&Apart&Own);exists b,n;split;[exact Low|split;[exact Sz|split;[lia|exact(conj Apart Own)]]].
Qed.
Theorem YdtQ {F}(s t:state 64 F)primary secondary protect key value ret:YzO primary secondary protect s ->(forall hp,Yo s hp ->aligned 3 hp) ->w2n key+20+7<=w2n primary ->mapped s ->Ya s(strlit "t")primary ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YzO primary secondary protect t/\forall a,protect a ->memory t a=memory s a.
Proof.
intros(hp&r&peer&H&Lim& <- & <- &Size&Bytes&Row&Peer&Apart&Protect)A Fit M T K V Run.
rewrite<-Size in Fit.
split;[|intros a Hit;exact(YHg s t hp r key value ret a(proj1 Row)H Lim M T K V Run(proj1(Protect a Hit)))].
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YGG(w2n hp)s t _ M Alloc Run Logic.I)as(top&Ptr&Grow&Limit).
destruct(Yd7H s t hp r peer key value ret Row Peer Apart H(A hp H)Lim Fit M T K V Run)as(P& [Same|(nodes&ord&stop&S&Al&New&Siblings)]).
- exists top,r,peer;split;[exact Ptr|split;[exact Limit|split;[reflexivity|split;[reflexivity|split;[exact Size|split;[exact Bytes|split;[exact(YdhZ _ hp top _ Same Grow)|split;[exact(YdhZ _ hp top _ P Grow)|split;[exact Apart|]]]]]]]]].
intros a Hit;destruct(Protect a Hit)as(X&Y);split;apply(YdtP hp top);assumption.
- unfold Yo in S;rewrite Ptr in S;injection S as<-.
exists top,(relocated_row r hp nodes ord),peer;split;[exact Ptr|split;[exact Limit|split;[reflexivity|split;[reflexivity|split;[exact Size|split;[exact Bytes|split;[exact New|split;[exact(YdhZ _ hp top _ P Grow)|split;[exact Siblings|]]]]]]]]].
intros a Hit;destruct(Protect a Hit)as(X&Y);split;[exact(Ydha t hp top r nodes ord a(proj1 New)Grow X)|exact(YdtP hp top peer a Grow Y)].
Qed.
End QanK.
Module QanL.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qakw Qal4 Qakm QbQ Qa9 Qbd QaQ Qfh Qa3 QaI Qas Qcp Qo0 QcQ Qaq Qbh Qnq QJ SiteTracker Qal2 Qao.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YpD:prog 64:=match YDN with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example new_decl:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdtR {F}(en caller:state 64 F)hp cache target:mapped en ->Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaP en hp cache ->target<>YDN ->lreach YDN en target caller ->exists u last roots,Yx roots=hp/\Yau roots=20/\Ya u(strlit "new_roots")hp/\
mapped u/\Yo u last/\aligned 3 last/\w2n hp+88<=w2n last<=w2n Yz/\
YaP u last cache/\YaP u last roots/\Yaw(YZ cache)roots/\
lreach YDN en YpD u/\lreach YpD u target caller.
Proof.
intros M H Al L Cache Diff At.
destruct(ProofBatch0063.Qakw.Ydi9 _ _ _ _ YpD en caller target Diff At)as(pc&ls&rt&val&z&Enter&Body&Step&Tail).
set(args:=[Const(n2w 20);Const(n2w 64)]:list(exp 64)).
destruct(Ydl en _ args pc ls rt _ _ _ 0%nat _ _(proj1 M)Enter new_decl eq_refl eq_refl)as(size& -> &Sz&K);change(Some(ValWord(n2w 20:word 64))=Some(ValWord size))in Sz;injection Sz as<-.
destruct(Ydl en _ args _ ls rt _ _ _ 1%nat _ _(proj1 M)Enter new_decl eq_refl eq_refl)as(cap&_&Cp&C);change(Some(ValWord(n2w 64:word 64))=Some(ValWord cap))in Cp;injection Cp as<-.
pose proof(proj1 Cache)as(Base&Width&Wide&Content).
assert(Top:w2n(Yx cache)+88<=w2n hp).
{ pose proof(Ycw en hp _ _ _ _ Content Base Wide(Yx cache)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit);exact Fit. }
set(entry:=set_locals ls(dec_clock en))in*.
destruct(Y2j entry z hp 20 24 32 val M H ltac:(lia)L Al ltac:(vm_compute;reflexivity)K C Body)as(-> &stop&Ptr&Az&Ext&Empty).
destruct(YcnE z hp stop YaF ltac:(lia)ltac:(apply YcnD;apply in_or_app;right;left;reflexivity)Empty)as(row&Addr&Bytes&Stride&BaseR&WidthR&WideR&ContentsR).
assert(New:YaP z stop row).
{ split;[exact(conj BaseR(conj WidthR(conj WideR(YJz _ _ _ _ _ _ ContentsR))))|].
left;rewrite Addr;destruct Empty as(ks&ns&ord&half&_&_&E&_);exact E. }
destruct Enter as(vs&_&Lookup&_);rewrite(proj1 M)in Lookup.
destruct(Ydic en z(strlit "htab_new")vs _ ls rt hp(ValWord hp)eq_refl M H L Lookup Body)as(_&Old).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
assert(Updated:YaP z stop cache)by exact(Ydim en z hp cache stop Cache ltac:(lia)D Byte Old).
set(u:=set_var(strlit "new_roots")(ValWord hp)(set_locals(locals en)z))in*.
exists u,stop,row;split;[exact Addr|split;[exact Bytes|split]].
- unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact(YQ _ _ _ _ Body M)|split;[exact Ptr|split;[exact Az|split;[exact Ext|split;[exact(YhF z u stop cache eq_refl eq_refl eq_refl Updated)|split;[exact(YhF z u stop row eq_refl eq_refl eq_refl New)|split;[|exact(conj Step Tail)]]]]]]].
intros b len d n Seg Target;pose proof(Ycw en hp _ _ _ _ Content Base Wide b len Seg)as(_&_&Bound).
destruct(proj1 New)as(_&_&_&_&_&_&_&_&pos&next&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_).
destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;rewrite<-Addr in Bound;lia.
Qed.
End QanL.
Module QanM.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import QanL Qakw QanK Qal4 Qcp QaI Qas Qaq QyJ SiteTracker Qd0.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition YFE(fence a:word 64):Prop:=exists b n,88<=w2n b/\24<=n/\w2n b+n<=w2n fence/\YB b n a.
Lemma YdtS {F}(en caller:state 64 F)roots target:Ya en(strlit "new_roots")roots ->lreach YpD en target caller ->Ya caller(strlit "new_roots")roots.
Proof.
intros R S;unfold Ya;rewrite(YiR(strlit "new_roots")YpD en target caller ltac:(vm_compute;reflexivity)S);exact R.
Qed.
Theorem YdtT {F}(en caller:state 64 F)hp row bs target:mapped en ->Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaP en hp row ->Yau row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yx row) ->target<>replay ->target<>YDN ->lreach replay en target caller ->exists copied u roots,lreach replay en YDN copied/\lreach YDN copied YpD u/\
Ya copied(strlit "cache")hp/\Ya u(strlit "new_roots")roots/\w2n hp+88<=w2n roots/\
mapped u/\YzO hp roots(YFE hp)u/\lreach YpD u target caller.
Proof.
intros M H Al L Row Size Bs Slot Diff D2 Visit.
destruct(YdiA true en caller hp row bs target(proj2 Row)M H Al L(proj1 Row)Bs Slot Diff Visit)as(copied&c&next&Addr&Bytes&Cache&Mc&Hc&Ac&Lc&Rc&Jc&Old&Step&Rest).
pose proof Rc as(_&_&_&_&_&_&_&End&pos&nx&live&slots& ((Tn&No&Eo) &_) &_).
assert(Edge:w2n hp+88<=w2n next)by(rewrite<-Addr;lia).
destruct(YdtR copied caller next c target Mc Hc Ac Lc(conj Rc Jc)D2 Rest)as(u&stop&roots&RootAddr&RootSize&Root&Mu&Hu&Au&Cap&C&R&Apart&Route&Tail).
exists copied,u,next;split;[exact Step|split;[exact Route|split;[exact Cache|split;[exact Root|split;[exact Edge|split;[exact Mu|split;[|exact Tail]]]]]]].
exists stop,c,roots;split;[exact Hu|split;[exact(proj2 Cap)|split;[exact Addr|split;[exact RootAddr|split;[congruence|split;[exact RootSize|split;[exact C|split;[exact R|split;[apply YBD;exact Apart|]]]]]]]]].
intros a(b&n&Low&Sz&Top&Own);split.
- eapply(YdiC u stop c b n a(proj1 C)Low Sz);[now rewrite Addr|exact Own].
- eapply(YdiC u stop roots b n a(proj1 R)Low Sz);[rewrite RootAddr;lia|exact Own].
Qed.
End QanM.
Module QanN.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition cache_site:=QanI.YdtK.
Definition YdtU {F}(en:state 64 F)cache:Prop:=forall p s,(p=YdsM \/p=YdsE) ->lreach replay en p s ->exists row,Ya s(strlit "sw")(Yx row) /\Ybd s cache row/\Yau row=20.
Local Lemma YLW {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.
End QanN.
Module QanO.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qan5 Qan6 Qdm SiteTracker QcA QT QN QJ Qaf QaS.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Definition YdtV(p:prog 64):=invokes_name(strlit "u256_to_be_min")p||invokes_name(strlit "rlp_encode_bytes")p.
Definition YdtW:=invokes_name(strlit "memcpy").
Definition YdtX key(p:prog 64):=match p with|DecCall _ _ name[_;_;_;_;Var Local output]_=>bool_decide(name=strlit "encode_account") &&bool_decide(output=key)
|_=>false
end.
Local Lemma YdtY {F}(en:state 64 F)floor key span p s:code en=Yh ->YaJ floor(globals en) ->lreach replay_body en p s ->match p with|DecCall k _ f args _=>k=key ->Ydse span f args=true ->YaJ floor(globals s)
|_=>True
end.
Proof.
intros Code Alloc Site;destruct p;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_).
apply bool_decide_spec in Name;subst m0.
refine(Ydsi en s floor _ Code Alloc(Yac _ _ _ _ Site)_).
vm_compute;reflexivity.
Qed.
Theorem YdtZ {F}(en s:state 64 F)key span floor p target:code en=Yh ->YaJ floor(globals en) ->keeps_local key replay_body=true ->retains_allocated_buffer key span target false replay_body=true ->lreach replay_body en p s ->target p=true ->YN0 s key span floor.
Proof.
intros Code Alloc Keep Check Site Mark.
exact(Ydsg replay_body en key span floor target p s Code Keep Check(fun p0 s0 At=>YdtY en floor key span p0 s0 Code Alloc At)Site Mark).
Qed.
Theorem Ydta {F}(en s:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->lreach replay_body en p s ->YdtV p=true ->YN0 s(strlit "vbuf")96 floor.
Proof.
intros Code Alloc At Site.
exact(YdtZ en s(strlit "vbuf")96 floor p YdtV Code Alloc
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
Qed.
Theorem Ydtb {F}(en s:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->lreach replay_body en p s ->YdtW p=true ->YN0 s(strlit "enc")40 floor.
Proof.
intros Code Alloc At Site.
exact(YdtZ en s(strlit "enc")40 floor p YdtW Code Alloc
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
Qed.
Theorem Ydtc {F}(en s:state 64 F)floor p key:code en=Yh ->YaJ floor(globals en) ->lreach replay_body en p s ->(key=strlit "enc" \/key=strlit "enc2") ->YdtX key p=true ->YN0 s key 128 floor.
Proof.
intros Code Alloc At[First|Second]Site;subst key.
- exact(YdtZ en s(strlit "enc")128 floor p(YdtX(strlit "enc"))Code Alloc
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
- exact(YdtZ en s(strlit "enc2")128 floor p(YdtX(strlit "enc2"))Code Alloc
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
Qed.
End QanO.
Module QanP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qd0 Qmd Qnq QT QU Qax QcA Qco QbL QcG Qan5 Qdm Qfl QfE Qao QJ QaS QanO QN SiteTracker Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation YiU:=(Yi guestFn_execute_block).
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Local Definition Ydtd(p:prog 64):=match p with DecCall k _ f args _=>bool_decide(k=strlit "root") &&Ydse 32 f args|_=>false end.
Local Example replay_output_decl:FLOOKUP Yh(strlit "compute_state_root")=Some([(strlit "out",One)],(replay_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Definition Ydte(p:prog 64):=match p with|panLang.Call _ f[Var Local k;Var Local dst]
|DecCall _ _ f[Var Local k;Var Local dst]_=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "mpt") &&bool_decide(dst=strlit "root")
|_=>false
end.
Local Example root_output_routes:keeps_local(strlit "root")replay_body=true/\
retains_allocated_buffer(strlit "root")32 Ydte false replay_body=true/\
keeps_local(strlit "out")replay_body&&nobind(strlit "out")replay_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydtf {F}(en caller:state 64 F)floor p args:code en=Yh ->YaJ floor(globals en) ->YN0 en(strlit "out")32 floor ->lreach replay_body en p caller ->YN p(strlit "mpt_root")args ->exists out expr,List.nth_error args 1=Some expr/\eval caller expr=Some(ValWord out) /\
floor<=w2n out/\w2n out+32<=w2n Yz.
Proof.
intros Code Alloc External At Here.
destruct root_output_routes as(Keep&Track&Output).
pose proof(YfF _ _ _ _ _ _ At Here)as Shape.
change(In args[[Var Local(strlit "mpt");Var Local(strlit "root")];
[Var Local(strlit "state_mpt");Var Local(strlit "out")]])in Shape.
destruct Shape as[<-|[<-|[]]].
- assert(Mark:Ydte p=true).
{ unfold Ydte;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[Name Arguments];subst;reflexivity. }
destruct(YdtZ en caller(strlit "root")32 floor p Ydte
Code Alloc Keep Track At Mark)as(out&Val&Low&High).
exists out,(Var Local(strlit "root"));auto.
- destruct External as(out&Val&Low&High).
assert(OutWord:Ya caller(strlit "out")out).
{ unfold Ya;rewrite(YiR _ _ _ _ _ Output At);exact Val. }
exists out,(Var Local(strlit "out"));auto.
Qed.
End QanP.
Module Qet.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Qew Qao SiteTracker.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F ->Prop).
Definition Ydtg p:=forall s t r,lreach root start p s ->evaluate(p,s)=(r,t) ->YYf r ->P(Yl s) ->P(Yl t).
Definition YlF(allow:mlstring->bool) :=forall site caller f args body ls rt,lreach root start site caller ->YN site f args ->allow f=true ->entry_call caller f args body ls rt ->forall z v,evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->P(Yl caller) ->P(Yl z).
Hypothesis Code:code start=Yh.
Lemma Ydth g b:Ydtg b ->Ydtg(While g b).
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
Lemma Y2V special allow:YlF allow ->
(forall p,special p=true ->Ydtg p) ->forall p,checked_frame_control special allow p=true ->Ydtg p.
Proof.
intros Env Special p;induction p;cbn[checked_frame_control];intros Q;match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;try solve[apply Ydth,IHp,Q].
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
Import QiA.
Lemma Ydti {F} root(start:state 64 F)P p:YFD root start P p ->Ydtg root start P p.
Proof. intros All s t r Site;exact(All s t r(Yac _ _ _ _ Site)). Qed.
Lemma Ydtj {F} root(start:state 64 F)P allow site u f args body ls rt:code start=Yh ->Yxj root start P allow ->lreach root start site u ->YN site f args ->allow f=true ->entry_call u f args body ls rt ->forall z v,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P(Yl u) ->P(Yl z).
Proof.
intros C All Visit Here A Entry;pose proof(Yac _ _ _ _ Visit)as At.
pose proof(YeU root start site u f args body ls rt At Here Entry)as Body.
destruct Entry as(vs&_&L&_);rewrite(Yc2 _ _ _ _ C Visit)in L.
intros z v E;exact(All _ _ _ _ _ A L _ _ _ Body E).
Qed.
Import QPl QaN QaP.
Theorem Ydtk {F} root(start:state 64 F)frame special mark allow q u p s:code start=Yh ->(forall p,special p=true ->Ydtg root start(fun st=>holds frame(memory st))p) ->YlF root start(fun st=>holds frame(memory st))allow ->caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->lreach root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply lrs;[exact At|apply l_dec;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head&Rest);apply(IHTrail Rest);[eapply lrs;[exact At|apply l_seqr;assumption]|].
exact(Y2V root start _ C special allow Calls Special
a Head s mid None(lrs _ _ _ _ _ _ At(l_seql _ _ _))H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+eapply lrs;[exact At|eapply l_cont;eassumption].
+exact(Calls _ _ _ _ _ _ _ At(conj eq_refl eq_refl)Allowed H0 mid v H1 Held).
Qed.
End Qet.
Module QanQ.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Qew Qao SiteTracker.
Import string.
Import Ast.
Import Qet QPl QaN QtI QmO Qafq Qb2 QTc Qak.
Theorem Ydtl {F} root(start:state 64 F)(P:state 64 F->Prop)special mark allow q u p s:code start=Yh ->(forall p,special p=true ->Ydtg root start P p) ->YlF root start P allow ->caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->lreach root start p s ->P(Yl s) ->P(Yl u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply lrs;[exact At|apply l_dec;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head&Rest);apply(IHTrail Rest);[eapply lrs;[exact At|apply l_seqr;assumption]|].
exact(Y2V root start _ C special allow Calls Special
a Head s mid None(lrs _ _ _ _ _ _ At(l_seql _ _ _))H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+eapply lrs;[exact At|eapply l_cont;eassumption].
+exact(Calls _ _ _ _ _ _ _ At(conj eq_refl eq_refl)Allowed H0 mid v H1 Held).
Qed.
Definition Ydtm f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";"decode_transaction";
"process_transaction";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit"]).
Definition Ydtn(p:prog 64):=match p with Assign Global key _=>bool_decide(key=strlit "bal_index")|_=>false end.
Definition Ydto:=Yu0(strlit "root").
Definition Ydtp:=Eval vm_compute in match first_mark_before_call Ydto(strlit "compute_state_root")YaV with Some p=>p|None=>Skip end.
End QanQ.
Module QanR.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Qew Qao SiteTracker.
Import string.
Import Ast.
Import Qet QPl QaN QtI QmO Qafq Qb2 QTc Qak QanQ Qdw QOt Qda Qay Qam Qab QQ.
Local Abbreviation block:=(Yi guestFn_execute_block).
Local Abbreviation system:=(Yi guestFn_process_unchecked_system_transaction).
Theorem Ydtq {F}(en caller:state 64 F)site args:mapped en ->lreach block en site caller ->YN site(strlit "compute_state_root")args ->exists b sys before,reached block en YaV b/\reached YaV b system sys/\
caller_path Ydto Ydtp before YaV b/\lreach Ydtp before site caller.
Proof.
intros M At Here.
destruct(Yyn YIB(strlit "compute_state_root")block YaV en caller site args eq_refl At Here)as(b&Prefix&Rest).
pose proof(Yac _ _ _ _(YCJ _ _ _ _ _ Prefix))as Beacon.
destruct(Yyn Ydto(strlit "compute_state_root")YaV Ydtp b caller site args eq_refl Rest Here)as(before&Trail&End).
pose proof Trail as Copy;rewrite(proj1 beacon_call_shape)in Copy.
inversion Copy;subst;try discriminate.
match goal with Run:evaluate(Yj8,b)=(None,?mid) |- _=>rewrite(proj2 beacon_call_shape)in Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_)end.
assert(Fn:FLOOKUP Yh(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(system,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ Beacon)Fn Look)as ->.
exists b,(set_locals ls(dec_clock b)),before;split;[exact Beacon|split;[|exact(conj Trail End)]].
rewrite(proj1 beacon_call_shape);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
rewrite(proj2 beacon_call_shape);apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YkH;eassumption]].
Qed.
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QanP Qalg Qan5 Qeq Qd0 QoW QcA QamQ QbL QQ Qo0 QbI Qdm.
Local Abbreviation block:=(Yi guestFn_execute_block).
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation mark:=QanP.Ydtd.
Local Abbreviation target:=(invokes_name(strlit "compute_state_root")).
Definition Ydtr:=Eval vm_compute in List.hd Skip(List.filter mark(subs block)).
Local Definition following:=match Ydtr with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Definition Ydts:prog 64:=Call(Some(None,None))(strlit "compute_state_root")[Var Local(strlit "root")].
Local Example allocation_scan:inside_mark mark target block=true/\List.filter mark(subs block)=[Ydtr] /\
allcalls(strlit "compute_state_root")following=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydtt {F}(before caller:state 64 F)p args body ls rt:mapped before ->lreach Ydtr before p caller ->YN p(strlit "compute_state_root")args ->QJ.entry_call caller(strlit "compute_state_root")args body ls rt ->exists upper,Yo before upper/\
let entry:=set_locals ls(dec_clock caller)in
body=replay/\Ya entry(strlit "out")upper/\Yo entry(Yab upper(n2w 32)) /\
memory entry=memory before/\memaddrs entry=memaddrs before/\be entry=be before/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n Yz ->w2n upper+32<=w2n(Yab upper(n2w 32))) /\w2n(Yab upper(n2w 32))<=w2n Yz.
Proof.
intros M Path Here Enter.
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq Ydts following))before p caller)in Path.
destruct(Yl0 _ _ _ _ _ _ _ _ Path)as[(-> &_)|(pc&al&ar&value&last&Allocation&Run&_&Tail)];[discriminate(proj1 Here)|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> &_)|[Direct|(mid&_&After)]];[contradiction Here| |].
2:{ pose proof(YfF _ _ _ _ _ _ After Here)as Bad;rewrite(proj2(proj2 allocation_scan))in Bad;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(-> & ->)|(q&u&E&_)];[|inversion E].
destruct Here as[_<-].
pose proof(proj1 M)as Code.
destruct(Ydl before _ _ pc al ar _ _ _ 0%nat _ _ Code Allocation ProofBatch0064.QamQ.alloc_decl eq_refl eq_refl)as(bytes& -> &Eq&Narg).
change(Some(ValWord(n2w 32))=Some(ValWord bytes))in Eq;injection Eq as<-.
destruct(YdU(set_locals al(dec_clock before))last _ value Code Narg Run)as(upper&Hp&Grow&Lim& -> &Mem&G).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
match type of Enter with QJ.entry_call ?st _ _ _ _ _=>set(callstate:=st)in*end.
assert(C:code callstate=Yh)by(exact(proj1(YQ _ _ _ _ Run M))).
destruct(Ydl callstate _ _ body ls rt _ _ _ 0%nat _ _ C Enter QanP.replay_output_decl eq_refl eq_refl)as(ptr& -> &Local&Out).
change(FLOOKUP(locals callstate)(strlit "root")=Some(ValWord ptr))in Local;unfold callstate in Local;cbn[set_var set_locals locals]in Local;try rewrite FLOOKUP_UPDATE in Local;injection Local as<-.
exists upper;split;[exact Hp|split;[reflexivity|split;[exact Out|split;[|split;[exact Mem|split;[exact D|split;[exact Byte|split;[|exact(conj Grow Lim)]]]]]]]].
- unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(Yab upper(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intros k Diff;change(FLOOKUP(globals last)k=FLOOKUP(globals before)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QanS QanP Qaem Qaep Qcl QPX Qd0 QcR.
Local Abbreviation block:=(Yi guestFn_execute_block).
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition shape(p:prog 64):bool:=match p with
DecCall _ _ f _(DecCall _ _ g _ _)=>bool_decide(f=strlit "htab_copy") &&bool_decide(g=strlit "htab_new")|_=>false end.
Local Definition named(f:funname):=bool_decide(f=strlit "compute_state_root").
Local Example origin_checked:forallb(YqQ shape named)(functions guestAst)=true/\
forallb(YaG(YhY shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\
guest_callers(strlit "compute_state_root")=[strlit "execute_block"].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Transparent Yh.
Local Opaque guestAst.
Theorem Ydtu {F}(start entry:state 64 F):code start=Yh ->reached QG.entry_call start replay entry ->exists en site caller args ls rt,reached QG.entry_call start block en/\lreach block en site caller/\
YN site(strlit "compute_state_root")args/\QJ.entry_call caller(strlit "compute_state_root")args replay ls rt/\entry=set_locals ls(dec_clock caller).
Proof.
intros C At;destruct origin_checked as(D&Parents&Names).
destruct(Yf2 shape(fun _=>false)named D Parents QG.entry_call start entry replay C eq_refl eq_refl At eq_refl)as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(YNo _ _ _ _ Path)as[Local|(p&s&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(YfF _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YP _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yh name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
pose proof(YbN _ _ _ _ _ _ _ _ _ Earlier Call Act)as Visited.
pose proof(YfF _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yh in DF.
pose proof(YdQY(functions guestAst)name params pc r(strlit "compute_state_root")args DF A)as Owner.
change(List.In name(guest_callers(strlit "compute_state_root")))in Owner;rewrite Names in Owner;destruct Owner as[<-|[]].
rewrite(proj2 ProofBatch0060.QPX.declarations)in Decl;injection Decl as _<- _.
exists(set_locals bindings(dec_clock s)),q,u,args,ls,sh;auto.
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QanP Qalg Qan5 Qeq Qd0 QoW QcA QamQ QbL QQ Qo0 QbI Qdm QtI QanQ QanR Qb2 QTc QanT QPl QaN Qet QmO QanS.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation system:=(Yi guestFn_process_unchecked_system_transaction).
Theorem Ydtv {F}(start entry:state 64 F)(P:state 64 F->Prop):mapped start ->reached QG.entry_call start replay entry ->
(forall b sys,reached QG.entry_call start YaV b ->reached YaV b system sys ->P(Yl b)) ->
(forall b,reached QG.entry_call start YaV b ->forall p,Ydtn p=true ->Ydtg YaV b P p) ->
(forall b,reached QG.entry_call start YaV b ->YlF YaV b P Ydtm) ->exists before upper,P(Yl before) /\Yo before upper/\Ya entry(strlit "out")upper/\
Yo entry(Yab upper(n2w 32)) /\memory entry=memory before/\memaddrs entry=memaddrs before/\be entry=be before/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n Yz ->w2n upper+32<=w2n(Yab upper(n2w 32))) /\w2n(Yab upper(n2w 32))<=w2n Yz.
Proof.
intros M Visit Seed Index Calls.
destruct(Ydtu start entry(proj1 M)Visit)as(en&p&caller&args&ls&rt&Block&At&Here&Enter& ->).
destruct(Ydtq en caller p args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before&Beacon&First&Prefix&End).
pose proof(Yn _ _ _ _ _ _ Block Beacon)as Global.
pose proof(YCJ _ _ _ _ _ Prefix)as Path.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Path)))as Before.
assert(Checked:contextual_prefix_check Ydtn Ydto Ydtm YaV=true)by(vm_compute;reflexivity).
pose proof(Ydtl YaV b P Ydtn Ydto Ydtm _ _ _ _(YP _ _(proj1 M)_ _ Global)(Index b Global)(Calls b Global)Prefix Checked(lr0 _ _)(Seed b sys Global First))as Held.
destruct(Ydtt before caller p args replay ls rt Before End Here Enter)as(upper&Hp&_&Facts).
exists before,upper;exact(conj Held(conj Hp Facts)).
Qed.
End QanU.
Module QanV.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Definition Y2Q {F}(start before:state 64 F)upper ws lo hi bs storage:Prop:=w2n upper<=w2n Yz/\w2n YG<=lo/\w2n YG+16<=hi/\hi<=w2n ws/\w2n ws+8<=w2n upper/\
FLOOKUP(globals before)(strlit "ws")=Some(ValWord ws) /\Yoz start before ws lo hi/\
FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=w2n upper/\YcG before bs/\
Yan before bs 32(Yx storage) /\Ybd before upper storage/\Yau storage=20/\hi<=w2n(Yx storage).
End QanV.
Module QanW.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas QanT QanS QT QJ Qaf QU QG QQ Qcp Qakm Qakw QY Qae Qan5 QanV.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Theorem Ydtw {F}(start s entry:state 64 F)upper:Yo s upper ->Ya entry(strlit "out")upper ->Yo entry(Yab upper(n2w 32)) ->memory entry=memory s ->memaddrs entry=memaddrs s ->be entry=be s ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals s)k) ->
(w2n upper<=w2n Yz ->w2n upper+32<=w2n(Yab upper(n2w 32))) ->w2n(Yab upper(n2w 32))<=w2n Yz ->
(exists ws lo hi bs storage,Y2Q start s upper ws lo hi bs storage) ->exists ws lo hi bs storage upper cache,Yo entry cache/\aligned 3 cache/\w2n cache<=w2n Yz/\
Ya entry(strlit "out")upper/\YN0 entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache/\Y2Q start entry upper ws lo hi bs storage.
Proof.
intros H Out Hp Mem D Byte Globals Grow Cap(ws&lo&hi&bs&storage&Lim&Floor&Room&Hi&Fit&Ws&Layout&Bs&BsFit&Index&Slot&Ready&Width&Low).
specialize(Grow Lim);set(cache:=Yab upper(n2w 32))in*.
exists ws,lo,hi,bs,storage,upper,cache;split;[exact Hp|split;[apply aligned_align|split;[exact Cap|split;[exact Out|split;[exists upper;split;[exact Out|lia]|split;[exact Grow|]]]]]].
unfold Y2Q;split;[exact Lim|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[rewrite Globals by discriminate;exact Ws|split;[exact(YL9 start s entry ws lo hi Layout D Byte ltac:(now rewrite Mem)ltac:(intros;now rewrite Mem))|]].
split;[rewrite Globals by discriminate;exact Bs|split;[exact BsFit|]].
assert(Slots:forall off tab,Yan s bs off tab ->Yan entry bs off tab).
{ intros off tab(Dom&V);split;[now rewrite D|unfold Yj in*;now rewrite Mem]. }
split.
- destruct Index as(old&row&Old&Field&Row&Size);unfold Yo in H,Old;rewrite H in Old;injection Old as<-.
exists cache,row;split;[exact Hp|split;[exact(Slots _ _ Field)|split;[|exact Size]]].
exact(YdhZ entry upper cache row(YhF s entry upper row Mem D Byte Row)ltac:(lia)).
- exact(conj(Slots _ _ Slot)(conj(Ydi8 s entry upper storage Ready D Byte Mem)(conj Width Low))).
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
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp Qae QY QU.
Definition Ydtx {F}(start s:state 64 F):Prop:=exists hp ws lo hi bs storage,Yo s hp/\Y2Q start s hp ws lo hi bs storage.
Lemma Ydty {F}(start s t:state 64 F):memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
(forall key,key<>strlit "bal_index" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Ydtx start s ->Ydtx start t.
Proof.
intros M D B G(hp&ws&lo&hi&bs&storage&H&Limit&Floor&Room&Hi&Fit&Ws&Layout&Bs&BsFit&Index&Slot&Ready&Width&Bound).
assert(Heap:forall top,Yo s top ->Yo t top)by(intros top;unfold Yo;rewrite G by discriminate;auto).
assert(Slots:forall off tab,Yan s bs off tab ->Yan t bs off tab).
{ intros off tab(Dom&V);split;[now rewrite D|unfold Yj in*;now rewrite M]. }
exists hp,ws,lo,hi,bs,storage;split;[exact(Heap _ H)|].
unfold Y2Q;split;[exact Limit|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[rewrite G by discriminate;exact Ws|split;[exact(YL9 start s t ws lo hi Layout D B ltac:(now rewrite M)ltac:(intros;now rewrite M))|]].
assert(NewReady:Ybd t hp storage).
{ destruct Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YlA s t hp hp _ _ _(table_lanes storage)_ Content(N.le_refl _)W eq_refl D B);intros;now rewrite M. }
split;[rewrite G by discriminate;exact Bs|split;[exact BsFit|split;[|exact(conj(Slots _ _ Slot)(conj NewReady(conj Width Bound)))]]].
destruct Index as(top&row&Old&Field&Rep&Size);exists top,row;exact(conj(Heap _ Old)(conj(Slots _ _ Field)(conj(YhF s t top row M D B Rep)Size))).
Qed.
Lemma Ydtz {F}(start s t:state 64 F)e r:evaluate(Assign Global(strlit "bal_index")e,s)=(r,t) ->Ydtx start s ->Ydtx start t.
Proof.
intros E Own;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;try exact Own.
lazymatch goal with|- Ydtx _ ?fin=>apply(Ydty start s fin eq_refl eq_refl eq_refl);[|exact Own]end.
intros key Ne;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ydu0 {F}(start s t:state 64 F):Yl t=Yl s ->Ydtx start s ->Ydtx start t.
Proof.
intros E;apply(Ydty start s t(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
intros key _;change(FLOOKUP(globals(Yl t))key=FLOOKUP(globals(Yl s))key);now rewrite E.
Qed.
End QanX.
Module QanY.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp Qae QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ.
Lemma Ydu1 {F}(s t:state 64 F)hp row:Ybd s hp row ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->forall b n a,YZ row b n ->YB b n a ->memory t a=memory s a.
Proof.
intros(Base&Width&Wide&Content)Old b n a Seg Cell.
destruct(Ycw s hp _ _ _ _ Content Base Wide b n Seg)as(_&_&Top).
apply Old;unfold YB in Cell;lia.
Qed.
Theorem Ydu2 {F}(start s t:state 64 F)old next:Yo s old ->Yo t next ->w2n old<=w2n next ->w2n next<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n old ->memory t a=memory s a) ->Ydtx start s ->Ydtx start t.
Proof.
intros H N Grow Max D Byte W B Old(hp&ws&lo&hi&bs&storage&Ptr&Lim&Floor&Room&Hi&Fit&Ws&Layout&Bs&BsFit&Index&Slot&Ready&Width&Low).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Slots:forall off tab,off+8<=80 ->Yan s bs off tab ->Yan t bs off tab).
{ intros off tab Bound(Dom&V);split;[now rewrite D|unfold Yj in*;rewrite Old;[exact V|rewrite Yq by(pose proof(w2n_lt old);lia);lia]]. }
assert(Rows:forall row,YaP s old row ->YaP t next row).
{ intros row R;apply(YqF t old next row Grow);apply(Yeq s t old row R D Byte);exact(Ydu1 s t old row(proj1 R)Old). }
exists next,ws,lo,hi,bs,storage;split;[exact N|]. unfold Y2Q.
split;[exact Max|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[lia|]]]]].
split;[now rewrite W|split;[exact(YL9 start s t ws lo hi Layout D Byte(Old ws Fit)ltac:(intros a L U;apply Old;lia))|]].
split;[now rewrite B|split;[lia|split]].
- destruct Index as(top&row&Hp&Field&Rep&Size);unfold Yo in Hp;rewrite H in Hp;injection Hp as<-.
exists next,row;exact(conj N(conj(Slots 72 _ ltac:(lia)Field)(conj(Rows row Rep)Size))).
- split;[exact(Slots 32 _ ltac:(lia)Slot)|split;[|exact(conj Width Low)]].
pose proof(Ydu1 s t old storage Ready Old)as Equal.
destruct Ready as(Base&Wd&Wide&Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
exact(YlA s t old next _ _ _(table_lanes storage)_ Content Grow Wd eq_refl D Byte Equal).
Qed.
End QanY.
Module QanZ.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagt Qagr Qb2 QG QN QT QJ Qaf Qao SiteTracker Qab QQ Qch Qc8 Qai Qcw QkR QaS QaP Qae QcG Qc4 Qeu Qax Qew Qac Qan Qc2 Qam Qav Qaj QbE Qix QfR Qau Qad Qc1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QanY QanX Qag Qne QaYI Qa7 QkR Qagu.
Local Abbreviation fresh:=(Yi guestFn_state_fresh_tx).
Import Qmd Qi3 Qdx QfE Qfl Qgm Qll Qcs QbL Qah2 Qah1 Qmw Qco.
Local Abbreviation decode:=(Yi guestFn_decode_transaction).
Lemma Ydu3 {F}(p:prog 64)(s t:state 64 F)low ret:code s=Yh ->YjY[]p=true ->Yhm p=true ->excludes_site Yl1 Ymb p=true ->YaJ low(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdO p s low 0).
{ apply(YbdR p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdK p s lower(Yky low)C(Y0d p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YbdH p s 0(Yky low)C(Y0d p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.
Theorem Ydu4 {F}(start s t:state 64 F)ret:mapped s ->Y8 s ->evaluate(decode,s)=(Some(panSem.Return ret),t) ->Ydtx start s ->Ydtx start t.
Proof.
intros M(hp&fp&sp&Ptr&Ord)Run Own.
assert(Cap:w2n hp<=w2n Yz)by exact(proj1(proj2 Ord)).
destruct(Ydu3 decode s t(w2n hp)ret(proj1 M)eq_refl eq_refl eq_refl
ltac:(exists hp;exact(conj(proj1 Ptr)(conj(N.le_refl _)Cap)))Run)as(next&Pn&Grow&Max).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
exact(Ydu2 start s t hp next(proj1 Ptr)Pn Grow Max D Byte(Yar(strlit "ws")Ynm(proj1 decoder_keeps_ws)(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)
(Yar(strlit "bs")Ydm(proj2(proj2 fresh_call_visible))(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)
(fun a Low=>YdYG s t hp fp sp a ret M Ptr Ord Low Run)Own).
Qed.
End QanZ.
Module Qana.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagt Qagr Qb2 QG QN QT QJ Qaf Qao SiteTracker Qab QQ Qch Qc8 Qai Qcw QkR QaS QaP Qae QcG Qc4 Qeu Qax Qew Qac Qan Qc2 Qam Qav Qaj QbE Qix QfR Qau Qad Qc1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QanY QanX Qag Qne QaYI Qa7 QkR Qagu.
Local Abbreviation fresh:=(Yi guestFn_state_fresh_tx).
Lemma Ydu5 {F}(start s t:state 64 F)ret:mapped s ->Y8 s ->evaluate(fresh,s)=(Some(panSem.Return ret),t) ->Ydtx start s ->Ydtx start t.
Proof.
intros M(hp&fp&sp&Ptr&Ord)Run Own.
pose proof(YbDL s t ret(n2w 0)M Run hp fp sp Ptr Ord ltac:(pose proof(proj1 Ord);change(w2n(n2w 0:word 64))with 0;assert(8<=sourceBase)by(vm_compute;discriminate);lia))as(next&Pn&On&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Ydu2 start s t hp next(proj1 Ptr)(proj1 Pn)Grow ltac:(change(w2n Yz)with 2952790016;exact(proj1(proj2 On)))D Byte);[| | |exact Own].
- exact(Yar(strlit "ws")Ynm(proj1 decoder_keeps_ws)(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yar(strlit "bs")Ydm(proj2(proj2 fresh_call_visible))(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Low;destruct(YbDL s t ret a M Run hp fp sp Ptr Ord Low)as(q&_&_&_&Equal);exact Equal.
Qed.
End Qana.
Module Qanb.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qew Qfw Qac Q9C QlJ QN QJ QanQ Qet.
Open Scope N_scope.
Local Opaque evaluate Yh.
Fixpoint returning_frame_reader(depth:nat)f:bool:=if bool_decide(f=strlit "trap_with")then true else match depth with|O=>false|S d=>match FLOOKUP Yh f with|Some(_, (p,_))=>checked_frame_control YOF(returning_frame_reader d)p|None=>false end end.
Lemma Ydu6 {F} root(start:state 64 F)P depth:code start=Yh ->Yxj root start P(returning_frame_reader depth).
Proof.
intros C;induction depth as[|d IH];intros f vs p ls rt Safe L;cbn[returning_frame_reader]in Safe;destruct(bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply bool_decide_spec in Leaf;subst f;unfold lookup_code in L;rewrite YNe in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t ret R Run;exact(False_rect _(YPg _ _ _ Run)).
- discriminate Safe.
- destruct(FLOOKUP Yh f)as[[args[b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
intros s t ret R Run;exact(YLL root start P C YOF(returning_frame_reader d)IH(YcsU root start P)b Safe s t _ R Run Logic.I).
Qed.
Definition Ydu7 f:=Ydtm f&&negb(returning_frame_reader 8 f).
Example validation_preserves_block_state:returning_frame_reader 8(strlit "validate_block_access_list_gas_limit")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydu8 {F} root(start:state 64 F)P:code start=Yh ->YlF root start P Ydu7 ->YlF root start P Ydtm.
Proof.
intros C Other site caller f args body ls rt At Here Mark Enter.
destruct(returning_frame_reader 8 f)eqn:Pure.
- exact(Ydtj root start P _ site caller f args body ls rt C(Ydu6 root start P 8 C)At Here Pure Enter).
- exact(Other site caller f args body ls rt At Here ltac:(unfold Ydu7;now rewrite Mark,Pure)Enter).
Qed.
End Qanb.
Module Qanc.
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
Import Qagt Qagr Qb2 QG QN QT QJ Qaf Qao SiteTracker Qab QQ Qch Qc8 Qai Qcw QkR QaS QaP Qae QcG Qc4 Qeu Qax Qew Qac Qan Qc2 Qam Qav Qaj QbE Qix QfR Qau Qad Qc1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QanY QanX Qag Qne QaYI Qa7 QkR Qagu.
Local Abbreviation fresh:=(Yi guestFn_state_fresh_tx).
Import QcR Qana Qanb Qet QanQ QH2.
Definition Ydu9 f:=Ydu7 f&&negb(bool_decide(f=strlit "state_fresh_tx")).
End Qanc.
Module Qand.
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
Import Qagt Qagr Qb2 QG QN QT QJ Qaf Qao SiteTracker Qab QQ Qch Qc8 Qai Qcw QkR QaS QaP Qae QcG Qc4 Qeu Qax Qew Qac Qan Qc2 Qam Qav Qaj QbE Qix QfR Qau Qad Qc1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QanY QanX Qag Qne QaYI Qa7 QkR Qagu.
Local Abbreviation decode:=(Yi guestFn_decode_transaction).
Import QanZ Qanc Qah2 QcR Qana Qanb Qet QanQ QH2.
Definition YduA f:=Ydu9 f&&negb(bool_decide(f=strlit "decode_transaction")).
End Qand.
Module Qane.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Definition YduB {F}(s:state 64 F)(ws bs:word 64)storage:Prop:=w2n ws+8<=w2n bs/\w2n bs+80<=w2n(Yx storage) /\
forall tab,Yan s bs 72 tab ->w2n bs+80<=w2n tab.
End Qane.
Module Qanf.
Import Qi3 QfR.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma YduC {F} primary secondary protect(s t:state 64 F):Yl t=Yl s ->YzO primary secondary protect s ->YzO primary secondary protect t.
Proof.
intros Frame(hp&a&b&H&L&A&B&X&Y&R&Q&Apart&P).
exists hp,a,b;split;[unfold Yo;rewrite(f_equal(@globals 64 F)Frame:globals t=globals s);exact H|].
exact(conj L(conj A(conj B(conj X(conj Y(conj(Yib s t hp a Frame R)(conj(Yib s t hp b Frame Q)(conj Apart P)))))))).
Qed.
Lemma YduD {F}(s t:state 64 F)primary secondary protect f args pc ls rt ret:mapped s ->YdiZ f=true ->YzO primary secondary protect s ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YzO primary secondary protect t.
Proof.
intros M A(hp&a&b&H&L&X&Y&Sa&Sb&R&Q&Apart&P)(vs&_&Lookup&_)Run;rewrite(proj1 M)in Lookup.
destruct(Ydic s t f vs pc ls rt hp ret A M H L Lookup Run)as((top&Ptr&Grow&Limit) &Old).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
exists top,a,b;split;[exact Ptr|split;[exact Limit|split;[exact X|split;[exact Y|split;[exact Sa|split;[exact Sb|split;[exact(Ydim s t hp a top R Grow D Byte Old)|split;[exact(Ydim s t hp b top Q Grow D Byte Old)|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply YdtP;eassumption.
Qed.
Definition YduE(p:prog 64):=match p with Call _ f(Var Local m::_)=>bool_decide(f=strlit "htab_set") &&bool_decide(m=strlit "new_roots")|_=>false end.
Local Example roots_heap_checked:forallb(YaG YduE writer_family)(functions guestAst)=true/\
forallb(YaG YduE Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YduF name k v:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local name;k;v].
Lemma YduG {F}(start caller t:state 64 F)primary secondary protect name k v pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YduF name k v)caller ->
(name=strlit "cache" \/name=strlit "new_roots") ->Ya caller name primary ->YzO primary secondary protect caller ->
(forall key,eval caller k=Some(ValWord key) ->w2n key+20+7<=w2n primary) ->QJ.entry_call caller(strlit "htab_set")[Var Local name;k;v]pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->YzO primary secondary protect t/\forall a,protect a ->memory t a=memory caller a.
Proof.
intros M B At Names Table Pair Fit Enter Run.
pose proof(path_mapped _ _ _ _ M At)as Mc.
assert(Al:forall hp,Yo caller hp ->aligned 3 hp).
{ intros hp H;destruct Names as[->| ->].
- destruct QanI.cache_heap_checked as(W&I).
destruct(YB1 _ W I eq_refl eq_refl eq_refl start caller(YduF(strlit "cache")k v)M B eq_refl At)as(old&Ptr&_&_&A).
unfold Yo in H;rewrite H in Ptr;now injection Ptr as<-.
- destruct roots_heap_checked as(W&I).
destruct(YB1 _ W I eq_refl eq_refl eq_refl start caller(YduF(strlit "new_roots")k v)M B eq_refl At)as(old&Ptr&_&_&A).
unfold Yo in H;rewrite H in Ptr;now injection Ptr as<-. }
set(args:=[Var Local name;k;v]:list(exp 64))in*.
destruct(Ydl caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Mc)Enter QanI.table_decl eq_refl eq_refl)as(tab& -> &Eq&T);change(Ya caller name tab)in Eq;unfold Ya in Eq,Table;rewrite Table in Eq;injection Eq as<-.
destruct(Ydl caller _ args _ ls rt _ _ _ 1%nat _ _(proj1 Mc)Enter QanI.table_decl eq_refl eq_refl)as(key&_&Ev&K).
destruct(Ydl caller _ args _ ls rt _ _ _ 2%nat _ _(proj1 Mc)Enter QanI.table_decl eq_refl eq_refl)as(value&_&_&V).
set(en:=set_locals ls(dec_clock caller))in*.
exact(YdtQ en t primary secondary protect key value ret(YduC _ _ _ caller en eq_refl Pair)Al(Fit key Ev)Mc T K V Run).
Qed.
End Qanf.
Module Qang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaWS QaC Qah Qaf QJ Qal3 Qaa QN QaVI Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Abbreviation Yds3:=(Yi guestFn_cache_get_root).
Local Definition read_cached_root:prog 64:=DecCall(strlit "r")One(strlit "ws_storage_root_of")[loc "addr"](panLang.Return(loc "r")).
Local Definition cache_root_tail:prog 64:=Seq(If(Cmp Equal(loc "has")(Const(n2w 0)))(panLang.Return(Var Global(strlit "empty_trie_root")))Skip)read_cached_root.
Local Example storage_root_frame_shape:YckP=DecCall(strlit "a")One(strlit "ws_get_account_optional")[loc "addr"]YckR.
Proof. reflexivity. Qed.
Local Example cache_root_frame_shape:Yds3=DecCall(strlit "has")One(strlit "htab_has")[loc "cache";loc "addr"]cache_root_tail.
Proof. reflexivity. Qed.
Local Example storage_frame_decls:FLOOKUP Yh(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YFF,One)) /\
FLOOKUP Yh(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(YckP,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YduH {F}(s t:state 64 F)p r:YlJ(fun _=>false)p=true ->code s=Yh ->evaluate(p,s)=(r,t) ->Yy t=Yy s.
Proof.
intros Checked Code Run.
exact(Yf7(fun _=>false)ltac:(intros f No;discriminate No)p Checked s t r Code Run).
Qed.
Definition optional_account_frame {F}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop):Prop:=forall en fin ret,reached root start YFF en ->evaluate(YFF,en)=(Some(panSem.Return ret),fin) ->P en ->P fin.
Theorem YduI {F}(s t:state 64 F)ret(P:state 64 F->Prop):code s=Yh ->
(forall a b,Yy b=Yy a ->P a ->P b) ->optional_account_frame YckP s P ->P s ->evaluate(YckP,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite storage_root_frame_shape in Run.
destruct(YRv _ _ _ _ _ YckP s s t ret
ltac:(rewrite<-storage_root_frame_shape;apply reached_root)Run)as(vs&body&ls&rt&value&mid&last&_&Lookup&Enter&Body&Later&Tail& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Code(proj1 storage_frame_decls)Lookup)as ->.
pose proof(Optional _ mid value Enter Body(Frame s(set_locals ls(dec_clock s))eq_refl Own))as Keep.
pose proof(YP _ _ Code _ _ Later)as C.
lazymatch type of Tail with evaluate(_,?next)=_=>set(z:=next)in*end.
pose proof(YduH z last YckR _ eq_refl C Tail)as Pure.
exact(Frame mid(YcQ s last(strlit "a"))Pure Keep).
Qed.
Theorem YduJ {F}(s t:state 64 F)ret(P:state 64 F->Prop):code s=Yh ->
(forall a b,Yy b=Yy a ->P a ->P b) ->optional_account_frame Yds3 s P ->P s ->evaluate(Yds3,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite cache_root_frame_shape in Run.
destruct(YRv _ _ _ _ _ Yds3 s s t ret
ltac:(rewrite<-cache_root_frame_shape;apply reached_root)Run)as(vs&body&ls&rt&value&mid&last&_&Lookup&Enter&Body&Later&Tail& ->).
set(z:=set_var(strlit "has")value(set_locals(locals s)mid))in*.
pose proof(Ydij s mid(strlit "htab_has")vs body ls rt(Some(panSem.Return value))Code eq_refl Lookup Body)as Read.
assert(OwnZ:P z)by(exact(Frame s z Read Own)).
assert(CodeZ:code z=Yh)by exact(YP _ _ Code _ _ Later).
unfold cache_root_tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(If ?guard ?left ?right,z)] =>set(q:=If guard left right)in*end.
destruct(evaluate(q,z))as[[out|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(Frame z(YcQ s u(strlit "has"))
(YduH z u q _ eq_refl CodeZ Guard)OwnZ).
- assert(Next:reached Yds3 s read_cached_root u).
{ change(reached Yds3 s(Seq q read_cached_root)z)in Later.
exact(reached_child _ _ _ _ _ _ Later(seq_right_run _ _ _ _ Guard)). }
pose proof(YduH z u q _ eq_refl CodeZ Guard)as G.
pose proof(YP _ _ Code _ _ Next)as CodeU.
unfold read_cached_root in Tail.
destruct(YRv _ _ _ _ _ Yds3 s u last ret Next Tail)as(vs' &callee&ls' &rt' &result&post&fin&_&L&At&Body' &Later' &Tail' & ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ CodeU(proj2 storage_frame_decls)L)as ->.
set(inner:=set_locals ls'(dec_clock u))in*.
assert(Inner:P inner)by exact(Frame z inner G OwnZ).
assert(Local:optional_account_frame YckP inner P).
{ intros a b v Visit E OwnA;exact(Optional a b v(Yn _ _ _ _ _ _ At Visit)E OwnA). }
pose proof(YduI inner post result P CodeU Frame Local Inner Body')as Post.
lazymatch type of Tail' with evaluate(?phrase,?state)=_=>set(next:=state)in*end.
pose proof(YP _ _ Code _ _ Later')as CodeNext.
exact(Frame post(YcQ s(YcQ u fin(strlit "r"))(strlit "has"))
(YduH next fin(panLang.Return(loc "r"))_ eq_refl CodeNext Tail')Post).
Qed.
End Qang.
Module Qanh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QcR QaU Qfb QdT Qaf Qao QJ QhC Qang Qaky Qaa QN SiteTracker QaVI Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Definition YduK f:bool:=bool_decide(f=strlit "ws_get_account_optional") ||bool_decide(f=strlit "ws_storage_root_of") ||bool_decide(f=strlit "cache_get_root").
Local Example replay_optional_decl:FLOOKUP Yh(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YFF,One)) /\
YeH(strlit "ws_get_account_optional")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example replay_storage_root_decl:FLOOKUP Yh(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(YckP,One)) /\
YeH(strlit "ws_storage_root_of")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example replay_cache_root_decl:FLOOKUP Yh(strlit "cache_get_root")=Some([(strlit "cache",One);(strlit "addr",One)],(Yi guestFn_cache_get_root,One)) /\
YeH(strlit "cache_get_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YduL {F}(en:state 64 F)ws hi p f args:code en=Yh ->YduK f=true ->YN p f args ->optional_account_frame replay_body en(Yp4 en ws hi) ->Yhn replay_body en(Yp4 en ws hi)p f args.
Proof.
intros Code Reader Here Optional s body ls rt r t At Own Enter Run Flow.
pose proof(Yc2 _ _ _ _ Code At)as C.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here Enter)as Visit.
destruct Enter as(vs&Args&Lookup&Time).
assert(Enter:QJ.entry_call s f args body ls rt)by(exists vs;auto).
set(ready:=set_locals ls(dec_clock s))in*.
set(P:=Yp4 en ws hi)in*.
assert(In:P ready)by exact Own.
assert(Frame:forall a b,Qah.Yy b=Qah.Yy a ->P a ->P b)by(intros a b Change Preserve;exact(YdiQ en a b ws hi Change Preserve)).
unfold YduK in Reader;repeat rewrite orb_true_iff in Reader.
destruct Reader as[[Op|Storage]|Cache];apply bool_decide_spec in Op||apply bool_decide_spec in Storage||apply bool_decide_spec in Cache.
- subst f.
destruct(YcD s t _ _ _ _ _ r C(proj2 replay_optional_decl)Enter Run Flow)as(ret& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C(proj1 replay_optional_decl)Lookup)as ->.
exact(Optional ready t ret Visit Run In).
- subst f.
destruct(YcD s t _ _ _ _ _ r C(proj2 replay_storage_root_decl)Enter Run Flow)as(ret& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C(proj1 replay_storage_root_decl)Lookup)as ->.
refine(YduI ready t ret P C Frame _ In Run).
intros a b v Reached;exact(Optional a b v(Yn _ _ _ _ _ _ Visit Reached)).
- subst f.
destruct(YcD s t _ _ _ _ _ r C(proj2 replay_cache_root_decl)Enter Run Flow)as(ret& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C(proj1 replay_cache_root_decl)Lookup)as ->.
refine(YduJ ready t ret P C Frame _ In Run).
intros a b v Reached;exact(Optional a b v(Yn _ _ _ _ _ _ Visit Reached)).
Qed.
End Qanh.
Module Qani.
Import Qa3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qanf QanF Qamw Qu7 QaVI Qvu QbG QbE Qai Qan QdD QdA.
Lemma YduM {F}(s:state 64 F)hp row b n a:Ybd s hp row ->YZ row b n ->YB b n a ->w2n(Yx row)<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_)Seg Cell.
unfold YB in Cell;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcX in*;lia.
Qed.
Lemma YduN {F}(s t:state 64 F)cache roots protect:w2n cache<=w2n roots ->YzO cache roots protect s ->memaddrs t=memaddrs s ->be t=be s ->
(forall hp,Yo s hp ->w2n hp<=w2n Yz ->w2n cache<=w2n hp ->Yp4 s hp(w2n cache)t) ->YzO cache roots protect t.
Proof.
intros Order(hp&a&b&H&L&A&B&X&Y&R&Q&Apart&P)D Byte Preserve.
assert(End:w2n cache<=w2n hp).
{ destruct(proj1 R)as(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);rewrite<-A;lia. }
destruct(Preserve hp H L End)as((top&Ptr&Grow&Limit) &Words).
assert(Keep:forall row,YaP s hp row ->w2n cache<=w2n(Yx row) ->YaP t top row).
{ intros row Row Lo;apply(Ydil s t hp row top Row Grow D Byte).
intros base bytes addr Seg Cell;destruct(YduM s hp row base bytes addr(proj1 Row)Seg Cell);apply Words;lia. }
exists top,a,b;split;[exact Ptr|split;[exact Limit|split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[apply Keep;[exact R|rewrite A;lia]|split;[apply Keep;[exact Q|now rewrite B]|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply YdtP;eassumption.
Qed.
Theorem YduO {F}(start s t:state 64 F)cache roots protect ret:mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start YFF s ->w2n YG<=w2n cache ->
(forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->w2n cache<=w2n roots ->YzO cache roots protect s ->evaluate(YFF,s)=(Some(panSem.Return ret),t) ->YzO cache roots protect t.
Proof.
intros M B Constants P S At Floor Scratch Order Own Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YduN s t cache roots protect Order Own D Byte).
intros hp H Lim End.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|split;lia]).
exact(YdtI true start s t hp(w2n cache)0(Some(panSem.Return ret))M B Constants P S At Run(N.le_0_l _)Floor Scratch End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl))).
Qed.
Import Qanh QcR Qam.
Theorem YduP {F}(start s t:state 64 F)cache roots protect p f args pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->w2n YG<=w2n cache ->
(forall ptr,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->w2n cache<=w2n roots ->YduK f=true ->reached QG.entry_call start p s ->YN p f args ->YzO cache roots protect s ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YzO cache roots protect t.
Proof.
intros M B Constants P S Floor Nib Order Read At Here Own Enter Run.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Enter as(vs&_&Lookup&_).
pose proof(YP _ _(proj1 M)_ _ At)as Code.
set(ready:=set_locals ls(dec_clock s))in*.
pose proof(YduC cache roots protect s ready eq_refl Own)as Initial.
assert(Optional:optional_account_frame pc ready(YzO cache roots protect)).
{ intros a b v V E OwnA;exact(YduO start a b cache roots protect v M B Constants P S(Yn _ _ _ _ _ _ Visit V)Floor Nib Order OwnA E). }
unfold YduK in Read;repeat rewrite orb_true_iff in Read.
destruct Read as[[N|N]|N];apply bool_decide_spec in N;subst f.
- pose proof(Yaj _ _ _ _ _ _ _ _ _ Code(proj1 Qanh.replay_optional_decl)Lookup)as ->.
exact(Optional ready t ret(reached_root _ _)Run Initial).
- pose proof(Yaj _ _ _ _ _ _ _ _ _ Code(proj1 Qanh.replay_storage_root_decl)Lookup)as ->.
exact(Yds5 ready t ret _ Code(YduC _ _ _)Optional Initial Run).
- pose proof(Yaj _ _ _ _ _ _ _ _ _ Code(proj1 Qanh.replay_cache_root_decl)Lookup)as ->.
exact(Yds6 ready t ret _ Code(YduC _ _ _)Optional Initial Run).
Qed.
End Qani.
Module Qud.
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
Import QT QN QZ QaG QaL Qa0 QaB Qru QU QaYG Qk2 Qad.
Open Scope N_scope.
Local Opaque evaluate.
Import QPH.
Definition YduQ(p:prog 64):=forall F(s t:state 64 F)bs offset a,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset ->w2n bs+80<dimword 64 ->
(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(p,s)=(None,t) ->globals t=globals s/\ locals t=locals s/\ memory t a=memory s a.
Lemma YduR off e:56<=off<=64 ->
(forall F(s:state 64 F)offset,Ya s(strlit "offset")offset ->exists w,eval s e=Some(ValWord w)) ->YduQ(panLang.Store(YcwB off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Limit Room Run.
assert(A:eval s(YcwB off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[YcwB eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w&V).
destruct(Ybl _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite Yq in E by lia;lia.
Qed.
Lemma YduS g p q:YduQ p ->YduQ q ->YduQ(If g p q).
Proof.
intros P Q F s t bs off a B O Limit Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YduT p q:YduQ p ->YduQ q ->YduQ(Seq p q).
Proof.
intros P Q F s t bs off a B O Limit Room Run;destruct(Ya3 _ _ _ _ Run)as(u&X&Y).
destruct(P _ s u bs off a B O Limit Room X)as(G&L&M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Limit Room Y)as(H&J&K).
split;[congruence|split;congruence].
Qed.
Lemma YduU:YduQ YcwG.
Proof.
apply YduS;[apply YduT|apply YduS].
- apply(YduR 56);[lia|intros;eexists;reflexivity].
- apply(YduR 64);[lia|intros;eexists;eassumption].
- apply(YduR 64);[lia|intros;eexists;eassumption].
- intros F s t bs offset a B O Limit Room Run;rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Lemma YXs {F}(s t:state 64 F)bs off a v:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off ->w2n bs+80<dimword 64 ->
(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(Yi guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->globals t=globals s/\ memory t a=memory s a.
Proof.
intros B O Limit Room Run.
destruct(YaD YcwG(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u&Stores&Tail).
destruct(YduU _ s u bs off a B O Limit Room Stores)as(G&L&M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-;auto.
Qed.
End Qud.
Module Qanj.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp Qae QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qani Qud QT Qane.
Theorem YduV {F}(start s t:state 64 F)hp ws lo hi bs storage off ret:Yo s hp ->Y2Q start s hp ws lo hi bs storage ->YduB s ws bs storage ->Ya s(strlit "offset")off ->evaluate(Yi guestFn_track_ancestor_access,s)=(Some(panSem.Return ret),t) ->Yo t hp/\Y2Q start t hp ws lo hi bs storage/\YduB t ws bs storage.
Proof.
intros Hp(Lim&Floor&Room&Hi&Fit&Ws&Layout&Bs&BsFit&Index&Slot&Ready&Width&Low)(Earlier&Storage&Idx)Offset Run.
assert(Extent:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
set(away:=fun a:word 64=>w2n a<w2n bs+56 \/w2n bs+72<=w2n a).
assert(Word:forall a,away a ->memory t a=memory s a)by(intros a Good;exact(proj2(YXs s t bs off a ret Bs Offset Extent Good Run))).
assert(G:globals t=globals s)by(exact(proj1(YXs s t bs off bs ret Bs Offset Extent ltac:(left;lia)Run))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Slots:forall i,i=32 \/i=72 ->forall tab,Yan t bs i tab<->Yan s bs i tab).
{ intros i Is tab;unfold Yan,Yj;rewrite D,Word;[reflexivity|unfold away;rewrite Yq by(destruct Is as[->| ->];lia);destruct Is as[->| ->];lia]. }
assert(Rows:forall row,Ybd s hp row ->w2n bs+80<=w2n(Yx row) ->forall b n a,YZ row b n ->YB b n a ->memory t a=memory s a).
{ intros row R Bg b n a Seg Cell;apply Word;right;destruct(YduM s hp row b n a R Seg Cell);lia. }
assert(Heap:Yo t hp)by(unfold Yo;now rewrite G).
split;[exact Heap|split].
- unfold Y2Q;split;[exact Lim|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[now rewrite G|split;[apply(YL9 start s t ws lo hi Layout D Byte);[apply Word;left;lia|intros a _ End;apply Word;left;lia]|]].
split;[now rewrite G|split;[exact BsFit|split]].
+destruct Index as(top&row&Old&Field&Rep&Size);unfold Yo in Hp,Old;rewrite Hp in Old;injection Old as<-.
exists hp,row;split;[exact Heap|split;[now apply(Slots 72(or_intror eq_refl)_)|split;[|exact Size]]].
exact(Yeq s t hp row Rep D Byte(Rows row(proj1 Rep)(Idx _ Field))).
+split;[now apply(Slots 32(or_introl eq_refl)_)|split;[|exact(conj Width Low)]].
pose proof(Rows storage Ready Storage)as Equal;destruct Ready as(Base&W&Wide&Content).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YlA s t hp hp _ _ _(table_lanes storage)_ Content(N.le_refl _)W eq_refl D Byte Equal).
- split;[exact Earlier|split;[exact Storage|intros tab Ts;apply Idx;now apply(Slots 72(or_intror eq_refl)tab)]].
Qed.
End Qanj.
Module Qjv.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp Qae QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qane Qanj QT.
Definition YduW {F}(s:state 64 F):Prop:=forall ws bs storage,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s bs 32(Yx storage) ->YduB s ws bs storage.
Definition YiX {F}(start s:state 64 F):=Ydtx start s/\YduW s.
Lemma YduX {F}(s:state 64 F)ws bs storage:FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s bs 32(Yx storage) ->YduB s ws bs storage ->YduW s.
Proof.
intros W B(_&S)(Early&St&Index)ws' bs' r W' B' (_&S').
rewrite W in W';injection W' as<-;rewrite B in B';injection B' as<-.
rewrite S in S';injection S' as Eq;unfold YduB;now rewrite<-Eq.
Qed.
Lemma YduY {F}(start s:state 64 F)hp ws lo hi bs storage:Yo s hp ->Y2Q start s hp ws lo hi bs storage ->YduB s ws bs storage ->YiX start s.
Proof.
intros H Layout O;split;[exists hp,ws,lo,hi,bs,storage;exact(conj H Layout)|].
destruct Layout as(_&_&_&_&_&Ws&_&Bs&_&_&Slot&_).
exact(YduX s ws bs storage Ws Bs Slot O).
Qed.
Theorem YduZ {F}(start s t:state 64 F)off ret:YiX start s ->Ya s(strlit "offset")off ->evaluate(Yi guestFn_track_ancestor_access,s)=(Some(panSem.Return ret),t) ->YiX start t.
Proof.
intros((hp&ws&lo&hi&bs&r&H&Layout) &O)Arg E.
pose proof Layout as(_&_&_&_&_&Ws&_&Bs&_&_&Slot&_).
destruct(YduV start s t hp ws lo hi bs r off ret H Layout(O _ _ _ Ws Bs Slot)Arg E)as(Ht&L&Order).
exact(YduY start t hp ws lo hi bs r Ht L Order).
Qed.
End Qjv.
Module Qank.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp Qae QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qane Qanj QT Qjv QanY.
Lemma Ydua {F}(s t:state 64 F):FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall bs off tab,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->(off=32 \/off=72) ->Yan t bs off tab ->Yan s bs off tab) ->YduW s ->YduW t.
Proof.
intros W B Slots O ws bs storage Ws Bs S;rewrite W in Ws;rewrite B in Bs.
destruct(O ws bs storage Ws Bs(Slots _ _ _ Bs(or_introl eq_refl)S))as(Early&St&Idx).
split;[exact Early|split;[exact St|intros tab T;exact(Idx tab(Slots _ _ _ Bs(or_intror eq_refl)T))]].
Qed.
Lemma Ydub {F}(start s t:state 64 F)hp:Yo s hp ->memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YiX start s ->Ydtx start t ->YiX start t.
Proof.
intros H D W B Old((p&ws&lo&hi&bs&r&Ptr&L) &O)Final;split;[exact Final|].
destruct L as(_&_&_&_&_&_&_&Bs&Fit&_).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
apply(Ydua s t W B);[|exact O].
intros base off tab K Off(Dom&V);rewrite Bs in K;injection K as<-.
split;[now rewrite<-D|unfold Yj in*;rewrite Old in V;[exact V|rewrite Yq by(destruct Off as[->| ->];pose proof(w2n_lt hp);lia);destruct Off as[->| ->];lia]].
Qed.
Lemma Ytv {F}(start s t:state 64 F):Yl t=Yl s ->YiX start s ->YiX start t.
Proof.
intros E(L&O);split;[exact(Ydu0 start s t E L)|].
apply(Ydua s t);[rewrite(f_equal(@globals 64 F)E:globals t=globals s);reflexivity|rewrite(f_equal(@globals 64 F)E:globals t=globals s);reflexivity| |exact O].
intros bs off tab _ _ T;change(Yan(Yl s)bs off tab);rewrite<-E;exact T.
Qed.
Lemma Yduc {F}(start s t:state 64 F)e r:evaluate(Assign Global(strlit "bal_index")e,s)=(r,t) ->YiX start s ->YiX start t.
Proof.
intros E(L&O);split;[exact(Ydtz start s t e r E L)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;try exact O.
Qed.
End Qank.
Module Qanl.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagt Qagr Qb2 QG QN QT QJ Qaf Qao SiteTracker Qab QQ Qch Qc8 Qai Qcw QkR QaS QaP Qae QcG Qc4 Qeu Qax Qew Qac Qan Qc2 Qam Qav Qaj QbE Qix QfR Qau Qad Qc1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QanY QanX Qag Qne QaYI Qa7 QkR Qagu.
Local Abbreviation fresh:=(Yi guestFn_state_fresh_tx).
Import Qmd Qi3 Qdx QfE Qfl Qgm Qll Qcs QbL Qah2 Qah1 Qmw Qco.
Local Abbreviation decode:=(Yi guestFn_decode_transaction).
Import Qjv Qank QanZ Qana.
Theorem Ydud {F}(start s t:state 64 F)ret:mapped s ->Y8 s ->evaluate(decode,s)=(Some(panSem.Return ret),t) ->YiX start s ->YiX start t.
Proof.
intros M A Run Own;pose proof(Ydu4 start s t ret M A Run(proj1 Own))as Live.
destruct A as(hp&fp&sp&Ptr&Ord).
apply(Ydub start s t hp(proj1 Ptr)(proj1(evaluate_invariants _ _ _ _ Run)));[| | |exact Own|exact Live].
- exact(Yar(strlit "ws")Ynm(proj1 decoder_keeps_ws)(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yar(strlit "bs")Ydm(proj2(proj2 fresh_call_visible))(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(fun a Low=>YdYG s t hp fp sp a ret M Ptr Ord Low Run).
Qed.
Theorem Ydue {F}(start s t:state 64 F)ret:mapped s ->Y8 s ->evaluate(fresh,s)=(Some(panSem.Return ret),t) ->YiX start s ->YiX start t.
Proof.
intros M A Run Own;pose proof(Ydu5 start s t ret M A Run(proj1 Own))as Live.
destruct A as(hp&fp&sp&Ptr&Ord).
apply(Ydub start s t hp(proj1 Ptr)(proj1(evaluate_invariants _ _ _ _ Run)));[| | |exact Own|exact Live].
- exact(Yar(strlit "ws")Ynm(proj1 decoder_keeps_ws)(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yar(strlit "bs")Ydm(proj2(proj2 fresh_call_visible))(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Low;destruct(YbDL s t ret a M Run hp fp sp Ptr Ord Low)as(q&_&_&_&Equal);exact Equal.
Qed.
End Qanl.
Module QrW.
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
Import Qagt Qagr Qb2 QG QN QT QJ Qaf Qao SiteTracker Qab QQ Qch Qc8 Qai Qcw QkR QaS QaP Qae QcG Qc4 Qeu Qax Qew Qac Qan Qc2 Qam Qav Qaj QbE Qix QfR Qau Qad Qc1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QanY QanX Qag Qne QaYI Qa7 QkR Qagu.
Local Abbreviation decode:=(Yi guestFn_decode_transaction).
Import QanZ Qanc Qah2 QcR Qana Qanb Qet QanQ QH2 Qand Qanl Qjv Qank QbI.
Local Abbreviation fresh:=(Yi guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(Yi guestFn_track_ancestor_access).
Definition Yduf f:=Qand.YduA f&&negb(bool_decide(f=strlit "track_ancestor_access")).
Lemma Ydug {F}(start b:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start YaV b ->YlF YaV b(YiX start)Yduf ->YlF YaV b(YiX start)Ydtm.
Proof.
intros M Base Prior Saved Outer Other;pose proof(YP _ _(proj1 M)_ _ Outer)as C.
apply(Ydu8 _ _ _ C).
intros p caller f args body ls rt At Here Mark Enter t ret Run Own.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
pose proof(YbN _ _ _ _ _ _ _ _ _ Site Here Enter)as Act.
pose proof(YP _ _(proj1 M)_ _ Site)as Code.
assert(Pre:YiX start(set_locals ls(dec_clock caller)))by exact(Ytv start(Yl caller)(set_locals ls(dec_clock caller))eq_refl Own).
destruct(bool_decide(f=strlit "state_fresh_tx"))eqn:freshTest.
{ apply bool_decide_spec in freshTest;subst f;destruct Enter as(vs&_&Found&_).
assert(Decl:FLOOKUP Yh(strlit "state_fresh_tx")=Some([],(fresh,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Code Decl Found)as ->.
apply(Ytv start t(Yl t)eq_refl).
apply(Ydue start _ t ret(path_mapped _ _ _ _ M Act));[|exact Run|exact Pre].
destruct ProofBatch0061.Qagu.fresh_tx_exclusions as(A&I&W).
refine(YkO ProofBatch0061.Qagu.YdXw start _ fresh 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl Act(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(bool_decide(f=strlit "decode_transaction"))eqn:decodeTest.
{ apply bool_decide_spec in decodeTest;subst f;destruct Enter as(vs&_&Found&_).
assert(Decl:FLOOKUP Yh(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decode,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Code Decl Found)as ->.
apply(Ytv start t(Yl t)eq_refl).
apply(Ydud start _ t ret(path_mapped _ _ _ _ M Act));[|exact Run|exact Pre].
destruct ProofBatch0061.Qah2.tx_decode_exclusions as(A&I&W).
refine(YkO ProofBatch0061.Qah2.YdYH start _ decode 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl Act(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(bool_decide(f=strlit "track_ancestor_access"))eqn:Anc.
{ apply bool_decide_spec in Anc;subst f;destruct Enter as(vs&_&Found&_).
assert(Decl:FLOOKUP Yh(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(ancestor,One)))by(vm_compute;reflexivity).
rewrite Code in Found.
destruct(Yd2 _ _ _ _ _ _ _ _ Decl Found)as(off&_&Arg& ->).
apply(Ytv start t(Yl t)eq_refl).
exact(YduZ start _ t off ret Pre Arg Run). }
exact(Other p caller f args body ls rt At Here ltac:(unfold Yduf,YduA,Ydu9;now rewrite Mark,freshTest,decodeTest,Anc)Enter t ret Run Own).
Qed.
End QrW.
Module Qanm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcF QeB QaNK QDy Qne QaNO Qcf Qbp QaN Qe8 QlD QaB QbH Qau Qad Qae Qcd QaS QaNg Qa50 Qfc QfS QaH QJ Qac QQ QN QT Qag QZ Qas Qa3 Qab Qbg Qah QaL Qaa QY QbA.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation root:=(Yi guestFn_state_init).
Definition Yduh:=match root with Seq _ tail=>tail|_=>Skip end.
Lemma Ydui:root=Seq(Yls(strlit "ws")40)Yduh/\
prefix_target YcQw[]Yduh=Some root_binding.
Proof. split;reflexivity. Qed.
Local Lemma Yduj {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YOv,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord hp).
Proof.
intros M H Limit Run.
destruct(YaD(Yls(strlit "bs")80)YBc
s t ret eq_refl Run)as(mid&Alloc&Fields).
destruct(Ysx s mid(strlit "bs")80 hp(proj1 M)H Limit eq_refl Alloc)as(_&_&_&Globals).
pose proof(YQ _ _ _ _ Alloc M)as Mm.
rewrite(Yar _ _ block_state_unchanged_by_tables(YBc,mid)(proj1 Mm)ltac:(vm_compute;reflexivity)_ _ Fields).
change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord hp)).
rewrite Globals,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yduk {F}(s t:state 64 F)ret:mapped s ->Y8 s ->evaluate(root,s)=(Some(panSem.Return ret),t) ->exists hp ws bs item,Yo t hp/\w2n hp<=w2n Yz/\
sourceBase<=w2n ws/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Yo s ws/\YbX t hp ws item.
Proof.
intros M A Run;pose proof A as(ws&fp&sp&Ptr&Geo).
pose proof Geo as(Low&Limit&_).
destruct(YaD(Yls(strlit "ws")40)Yduh
s t ret eq_refl Run)as(mid&Alloc&Tail).
destruct(Ysx s mid(strlit "ws")40 ws(proj1 M)(proj1 Ptr)Limit eq_refl Alloc)as(Room&Top&Al&Globals).
set(next:=Yab ws(n2w 40))in*.
assert(H:Yo mid next)by(unfold Yo;rewrite Globals,!FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws))by(rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(YQ _ _ _ _ Alloc M)as Mm.
pose proof(Qa50.Yame s mid M A Alloc)as Am.
destruct(YgK _ _ _ _(proj2 Ydui)_ mid mid t ret(reached_root _ _)Tail)as(pre&last&Path&At&_&Decode).
destruct(YfJ _ _ _ _ _ Path)as(cut&Cut&Data).
set(prefix:=before_mark YcQw Yduh)in Cut.
pose proof(f_equal snd Data)as G;change(globals cut=globals pre)in G.
assert(Ar:Y8 pre).
{ destruct(Yv9 _ YcQy prefix ltac:(vm_compute;reflexivity)mid cut _ Mm Am Cut Logic.I)as(h&f&p&Ps&O).
exists h,f,p;split;[unfold YaK in*;now rewrite<-G|exact O]. }
assert(Funded:YaJ(w2n ws+40)(globals pre)).
{ rewrite<-G.
exact(Y2v mid cut prefix _ _ ltac:(vm_compute;reflexivity)Mm(ex_intro _ next(conj H(conj Room Top)))Cut(or_introl eq_refl)). }
assert(Placed:FLOOKUP(globals pre)(strlit "ws")=Some(ValWord ws)).
{ rewrite<-G, (Yar _ _ world_state_unchanged_by_tables(before_mark YcQw Yduh,mid)(proj1 Mm)ltac:(vm_compute;reflexivity)_ _ Cut).
exact Ws. }
pose proof(path_mapped _ _ _ _ Mm At)as Mp.
destruct(YeS _ _ _ _ _ _ _ _ _ _ At Decode)as(vs&body&ls&rt&rv&fin&end_&Args&Lookup&Enter&Get&Post&Initialise&End&_).
rewrite(proj1 Mp)in Lookup.
pose proof(YcQy(strlit "decode_witness_to_mpt")eq_refl
vs body ls rt Lookup(dec_clock pre)fin rv Mp Ar Get)as Af.
assert(Decl:FLOOKUP Yh(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yi guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct Ar as(h&f&p&Arenas&Order).
destruct Funded as(h' &P&Bound&Max).
rewrite(proj1 Arenas)in P;injection P as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YcQj entry fin h f p rv Mp Arenas Order Get)as(upper&U&Ug&Um).
destruct Af as(tab&f' &p' &AP&O).
unfold Yo in U;rewrite(proj1 AP)in U;injection U as<-.
destruct O as(TabLow&TabMax&_&_&_&TabAl&_).
lazymatch type of Initialise with evaluate(_,?st)=_=>set(fields:=st)in*end.
change(evaluate(YcQZ,fields)=(Some(panSem.Return ret),end_))in Initialise.
rewrite witness_cache_initializer_shape in Initialise.
set(install_root:=Store(YQQ(strlit "ws")(n2w 24))(Var Local(strlit "root")))in Initialise.
destruct(YaD install_root YcnM fields end_ ret eq_refl Initialise)as(cache&Store&RunCache).
destruct(Ybl _ _ _ _ Store)as(_&StoreG).
assert(CacheWs:FLOOKUP(globals cache)(strlit "ws")=Some(ValWord ws)).
{ destruct decoder_keeps_ws as(C&Checked).
rewrite StoreG;change(FLOOKUP(globals fin)(strlit "ws")=Some(ValWord ws)).
rewrite(Yar _ _ C(Yi guestFn_decode_witness_to_mpt,entry)(proj1 Mp)Checked _ _ Get).
exact Placed. }
assert(Mcache:mapped cache).
{ exact(YQ _ _ _ _ Store(YQ _ _ _ _ Get Mp)). }
destruct(YcnN cache end_ ws tab ret Mcache
ltac:(unfold Yo;rewrite StoreG;exact(proj1 AP))TabAl TabLow TabMax CacheWs ltac:(lia)RunCache)as(z&heap&item&Where& (final&Block&Efinal) &HZ&AZ&Span&Zws&Slot&Address&Size&Ready).
pose proof(path_mapped _ _ _ _ Mcache Where)as Mz.
assert(Witness:YbX z heap ws item).
{ unfold YbX;rewrite Address.
split;[exact Zws|split;[exact Slot|split;[exact Size|split;[|exact Ready]]]].
eapply N.le_trans;[exact Bound|exact Ug]. }
destruct(YcnO z final heap ws item ret Mz HZ(proj2 Span)Witness Block)as(hp&Hf&Hg&Cache).
destruct(YrC _ _ _ _ _ Path _ _ Decode)as(done&Whole&Last).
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
pose proof(Yduj z final heap ret Mz HZ(proj2 Span)Block)as Bs.
destruct Cache as(Fws& (D&W) &Width&Older&Base&Key&Wide&Layout).
exists hp,ws,heap,item;split;[unfold Yo;now rewrite Gl|split;[exact(proj2 Hg)|]].
split;[exact Low|split;[now rewrite Gl|split;[|]]].
{ intros b len Seg;exact(proj2(Yde z heap item b len Ready Seg)). }
split;[exact(proj1 Ptr)|].
split;[now rewrite Gl|split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|]].
split;[exact Width|split;[exact Older|split;[exact Base|split;[exact Key|split;[exact Wide|]]]]].
apply(YfL final t hp hp _ _ _(table_lanes item)_ Layout(N.le_refl _)Key eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qanm.
Module Qxk.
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
Import QdK QjC QdD QfE Qmd Qcs Qax Qbj QG QJ Qaf QN QT QaZ QcU Qkc QQ QmV Qau Qad Qae QaS Qam Qj1 Qjg Qi3 Qao.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Ydul(f:funname):=YGR f||bool_decide(f=strlit "u256_ws_init").
Definition Ydum:=
[Yf3;Ymr;YmX;mpt_ssz_start;YCX;Ybea].
Fixpoint digit_startup_prefix_checked observer prefix:=match prefix with| []=>true|p::tail=>negb(observer(List.fold_right Seq after_workspace prefix)) &&excludes_site observer Ydul p&&digit_startup_prefix_checked observer tail
end.
Definition Ydun observer:=negb(observer QG.entry_call) &&List.forallb(YaG observer Ydul)(functions guestAst) &&digit_startup_prefix_checked observer Ydum&&List.forallb(YaG observer writer_family)(functions guestAst).
Local Lemma Yduo {F} mark a b(s u:state 64 F)p:List.forallb(YaG mark Ydul)(functions guestAst)=true ->code s=Yh ->mark(Seq a b)=false ->excludes_site mark Ydul a=true ->mark p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\ reached b t p u.
Proof.
intros Closed C Off Excluded At Visit.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst.
- pose proof(YaU _ _ Closed _ _ _ _ C Excluded Rest);congruence.
- eauto.
Qed.
Theorem Ydup {F}(start u:state 64 F)observer p:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->Ydun observer=true ->observer p=true ->reached QG.entry_call start p u ->exists digits,Yo(YcC start)digits/\
FLOOKUP(globals u)Yhy=Some(ValWord digits) /\
YaJ(w2n digits+640)(globals u).
Proof.
intros M Base Zero Checked Mark Visit.
unfold Ydun in Checked.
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
change(reached(List.fold_right Seq after_workspace Ydum)entry p u)in Tail.
cbn[List.fold_right Ydum]in Tail.
cbn[digit_startup_prefix_checked Ydum List.fold_right]in Prefix.
repeat rewrite andb_true_iff in Prefix.
destruct Prefix as((O1&X1) & (O2&X2) & (O3&X3) & (O4&X4) & (O5&X5) & (O6&X6) &_).
apply negb_true_iff in O1,O2,O3,O4,O5,O6.
assert(Me:mapped entry)by exact M.
destruct(Yduo observer Yf3 _ entry u p Early(proj1 Me)O1 X1 Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem Me)as Ma.
destruct(Yduo observer Ymr _ a u p Early(proj1 Ma)O2 X2 Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(Yduo observer YmX _ b u p Early(proj1 Mb)O3 X3 Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(Yduo observer mpt_ssz_start _ c u p Early(proj1 Mc)O4 X4 Mark T3)as(d&Ssz&T4).
pose proof(YQ _ _ _ _ Ssz Mc)as Md.
destruct(Yduo observer YCX _ d u p Early(proj1 Md)O5 X5 Mark T4)as(e&Mpt&T5).
pose proof(YQ _ _ _ _ Mpt Md)as Mm.
destruct(Yduo observer Ybea _ e u p Early(proj1 Mm)O6 X6 Mark T5)as(f&Init&Rest).
assert(Before:evaluate(YY4,a)=(None,e)).
{ unfold YY4;eapply normal_sequence;[exact Sha|].
eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption. }
destruct(Ybee _ _ None Ma(Yx1 entry a Me Base Mem)Before Logic.I)as(digits&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yhy=Some(ValWord(n2w 0))).
{ rewrite(Ybef YY4 _ _(proj1 Ma)eq_refl Before),
(Ybef Yf3 entry a(proj1 Me)eq_refl Mem);exact Zero. }
destruct(Ybec e f digits(proj1 Mm)H Hi Ze Init)as(Room&Max&Ptr&Stable).
exists digits;split.
- unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u Rest)|].
pose proof(YQ _ _ _ _ Init Mm)as Mf.
refine(Ynf after_workspace f(w2n digits+640)(proj1 Mf)_ observer Writers
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yab digits(n2w 640));auto)p u Rest Mark).
intros q y args Path Call.
pose proof(YaU _ _(proj1 permanent_sponge_checks)after_workspace f _ _(proj1 Mf)ltac:(vm_compute;reflexivity)Path)as Bad.
destruct q;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate Bad.
Qed.
Example state_init_digit_observer:Ydun Y0E=true.
Proof. vm_compute;reflexivity. Qed.
End Qxk.
Module Qb8.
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
Import Qanm QcF QfC Qgb QGs QQ Qau Qae Qad Qas QJ QN QT Qbm QaC QaNQ QaZ Qay Qa7 Qda QcU QbE QbC QG Qaf Qab Qaj Qam QaZ1 Qha QaX Qd9 Qcf QfB QcD Qah Qac Qbg Qa3 QaH QY Q4u QdD Qan Qav Qxk QjC Qax Qcz QaX4 QaWv QaWx QaWw Qu7.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Definition Yba {F}(start:state 64 F)(ws:word 64):=w2n YG<=w2n ws/\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n ws) /\
(exists digits,Yo(YcC start)digits/\w2n digits+640<=w2n ws) /\
(exists nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) /\w2n nib+64<=w2n ws).
Theorem Y5G input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->exists hp ws bs item,Yo st hp/\w2n hp<=w2n Yz/\sourceBase<=w2n ws/\
FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Yba start ws/\YbX st hp ws item/\
(forall nib digits,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->Yo(YcC start)digits ->w2n nib+64<=w2n digits).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D). }
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:Yeo<>discard "state_init" YGK)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
pose proof(YP _ _(proj1 M)_ _ P)as C.
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkH _ _ _ _ Returned). }
destruct(Yduk(set_locals ls(dec_clock pre))last v(path_mapped _ _ _ _ M At) (YbL0 input ctxt s0 k D _ At)Run)as(hp&ws&bs&item&Ptr&Bound&Low&Named&Older&Incoming&Own).
destruct(Yd90 start(set_locals ls(dec_clock pre))M(Yae _ _ _ D)At)as(base&Frame&Sponge&Key& (nib&StartupNib&_&NibRoom&NibBeforeDigits)).
unfold Yo in Frame,Incoming;rewrite Incoming in Frame;injection Frame as<-.
destruct(Ydup start(set_locals ls(dec_clock pre))Y0E(Yi guestFn_state_init)M(Yae _ _ _ D)
(YGW _ _ D)state_init_digit_observer state_init_signature At)as(digits&Origin&_& (ptr&Here&Room&_)).
rewrite Incoming in Here;injection Here as<-.
assert(Workspace:Yba start ws).
{ split;[exact Sponge|split;[exact Key|split]].
- exists digits;exact(conj Origin Room).
- exists nib;exact(conj StartupNib NibRoom). }
exists hp,ws,bs,item;split;[exact Ptr|split;[exact Bound|split;[exact Low|split;[exact Named|split;[exact Older|]]]]].
split;[exact Workspace|split;[exact Own|]].
intros buf first Binding First;rewrite StartupNib in Binding;injection Binding as<-.
exact(NibBeforeDigits first First).
Qed.
Lemma Yduq {F}(s t:state 64 F)hp ws item:memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->globals t=globals s ->YbX s hp ws item ->YbX t hp ws item.
Proof.
intros Dom Byte Mem Globals(Ws& (Domain&Pointer) &Width&Older&Base&Key&Wide&Layout).
split;[now rewrite Globals|split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|]].
split;[exact Width|split;[exact Older|split;[exact Base|split;[exact Key|split;[exact Wide|]]]]].
apply(YfL s t hp hp _ _ _(table_lanes item)_ Layout(N.le_refl _)Key eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qb8.
Module Qann.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcF QaZ0 Qcn QdS QcE QeV QgD QdD QaYo Qan Qai QJ Qaf Qab Qac QN QT QU Qae Qad QaH QY Qas Qa3 Qaq QbA Qag Qne Qax QG Qaj QaWx QaS QZ Qc9.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Local Example payload_header_keeps_witness_pointer:keeps_key(strlit "ws")Ynm Yf6=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydur input ctxt s0 k en fin hdr si pl arr n ret lower floor ws(bs:word 64)item lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf6 en ->Yo en hdr ->w2n hdr<=w2n Yz ->YcA en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YG<=w2n arr/\YxL start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoF en arr hdr n ->YbX en hdr ws item ->Ys4 en ws bs lo hi ->w2n YG<=floor ->floor<=w2n ws ->
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=floor) ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs) ->w2n bs+8<=w2n hdr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yf6,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists hp,Yo fin hp/\w2n hdr<=w2n hp<=w2n Yz/\YbX fin hp ws item/\
Ys4 fin ws bs lo hi/\
(forall a,floor<=w2n a ->w2n a+8<=w2n hdr ->memory fin a=memory en a).
Proof.
intros D start Site Hp Limit Table Si Obj PlLo PlHi Arr Count Bound Order Room Indexed(Ws& (Domain&Pointer) &Size&Older&Ready)Forest Floor WsFloor KeyFloor SegBelow Below Prior Saved Run Time.
assert(Code:code start=Yh).
{ change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YP _ _ Code _ _ Site)as C.
assert(Header:YZ item(Yx item)88)by(left;auto).
pose proof(SegBelow _ _ Header)as End.
assert(Pair:forall a first second,floor<=w2n a ->w2n a+16<=w2n hdr ->YJP en a first second ->YJP fin a first second).
{ intros a first second Lo Hi Values.
assert(Placement:YxL start hdr a)by(right;intros key H;specialize(KeyFloor key H);lia).
exact(YcyO input ctxt s0 k en fin hdr si pl arr n ret lower a first second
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
assert(Values:YJP en prev first second).
{ split;[exact A|rewrite Next;exact B]. }
pose proof(proj2(Pair prev first second ltac:(lia)ltac:(lia)Values))as LastWord.
change(memory fin(prev+n2w 8)%w=Word second)in LastWord.
rewrite Next in LastWord;exact LastWord. }
destruct(YcqT en fin(w2n hdr)ret C(ex_intro _ hdr(conj Hp(conj(N.le_refl _)Limit)))Run)as(hp&Ptr&Grow&Max).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yar _ _(proj1 decoder_keeps_ws) (Yf6,en)C
payload_header_keeps_witness_pointer _ _ Run)as Key.
exists hp;split;[exact Ptr|split;[exact(conj Grow Max)|split;[|]]].
2:{ split;[|exact Keep].
pose proof(Yar _ _(proj1 block_pointer_after_init) (Yf6,en)C
eq_refl _ _ Run)as KeepBlock.
exact(Ycpk en fin ws bs hdr lo hi Forest Hp(ex_intro _ hp(conj Ptr(conj Grow Max)))KeepBlock Key(fun a Lower Upper=>Keep a ltac:(lia)Upper)). }
split;[now rewrite Key|].
split.
- split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Pointer| |]].
+rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
+rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
- split;[exact Size|split;[exact Older|]].
pose proof Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(YfL en fin hdr hp _ _ _(table_lanes item)_
Contents Grow Width eq_refl Dom Byte _).
intros b len a Part Cell.
pose proof(proj1(Yde en hdr item b len Ready Part))as L.
pose proof(SegBelow b len Part)as R.
unfold YB in Cell;apply Keep;lia.
Qed.
End Qann.
Module Qano.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QaHz QGs QaLN QaIx QaIK QaHx QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaUq Qjg Qag QaB QaVC QaV6 QaVD QaVE Qbi QdD QaHG QaVf QaVh QjC.
Theorem Ydus input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygs d ->evaluate(Ygs,d)=(None,c) ->reached YnP c p u ->Yd4 p=true ->exists si pl fin key b,reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\
Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\
FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\Y9G b pl fin/\Y8 b/\Yb5 b Yc9 Yc8 YG/\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824/\Yj b si 64=Word(n2w m) /\m<1073741824) /\
w2n si+96<=w2n fin/\
(forall digits,Yo(YcC start)digits ->w2n digits+640<=w2n si) /\
(exists lo arr count,w2n YG+16<=lo/\Ycm4 b si arr count lo/\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycjp input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(YciI input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Ycjw c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yal _ _ Post YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YciL h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(YciJ _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3K input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
destruct(Ycib start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc36 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yz)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yz)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAH si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yz-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Hash));exact Sih).
pose proof(YQ _ _ _ _ Hash Mh)as Mt.
destruct(YckC _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(YcjX c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y8,YaK in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcEv start d Ygs M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yar _ _(proj1 mpt_scratch_checks)(Ygs,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yal _ _(proj1 mpt_scratch_checks)YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yar _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+split.
*destruct(Ycip input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ycip input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yj in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
*split;[lia|split].
{ intros digits Before.
destruct(YcmF start d Ygs M Base(YGW _ _ D)eq_refl At)as(w&Startup&_&limit&DigitHeap&Fits&_).
unfold Yo in Before,Startup;rewrite Before in Startup;injection Startup as<-.
rewrite Hp in DigitHeap;injection DigitHeap as<-;lia. }
destruct(YcmB input ctxt s0 k d c D At Dec)as(original&Origin&_&arr&count&Rows&top&Top&Fit).
unfold Yo in Origin;rewrite Hp in Origin;injection Origin as<-.
rewrite Hfin in Top;injection Top as<-;fold si in Rows.
exists(w2n base),arr,count;split.
{ lia. }
split;[|lia].
apply(Ycm6 c b si arr fin count(w2n base)ltac:(lia)ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.
Qed.
End Qano.
Module Qanp.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QaHz QGs QaLN QaIx QaIK QaHx QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaUq Qjg Qag QaB QaVC QaV6 QaVD QaVE Qbi QdD QaHG QaVi QaVm QaVl QaW4 QaW5 QaW6 QfC Qa7 QaNI QaVf QaX3 QaVd QaX1 QaWO QpC QaWN QaWx Qano.
Theorem Ydut input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yeo u ->exists si pl fin key,Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\
w2n si+96<=w2n pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\YaJ(w2n fin)(globals u) /\Y9G u pl fin/\
(exists lo ws bs,w2n YG+16<=lo/\Ys4 u ws bs lo(w2n si) /\
exists tab arr count,memory u ws=panSem.Word tab/\YwD u tab arr count lo(w2n si) /\
w2n arr+16*count<=w2n ws/\sourceBase<=w2n tab/\(0<count ->sourceBase<=w2n arr) /\
Ycpo u ws tab arr(w2n si)count lo(w2n si) /\
(forall digits,Yo(YcC start)digits ->w2n digits+640<=w2n si) /\
(forall hash,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si)).
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Mk:Yd4 Yeo=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Ycjv HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(Ydus input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YcmI b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YsD v(w2n fin)Yc9 Yc8 out)by(unfold YsD;change(YsD b(w2n fin)Yc9 Yc8 out);unfold YsD;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YcmK v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycmw h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
pose proof(Ycm6 b db si arr fin count lo ltac:(lia)Extent Slots Rows)as(Small&RowPtr&RowCount&RowData&RowOrder).
destruct(Ycpt db u si arr Yc9 Yc8 out
count m lo(w2n si) (w2n fin)Yeo
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder
As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)as(tab&z0&finish&en&last0&hash&decoded&_&Route&Code&_&_&_&_&_&_&ws&bs&Forest&Pointer&Registry&RegistryRange&RegistryLow&RowsLow&Protect).
pose proof(Ycmz finish u Code Route)as Equal;subst finish.
destruct(Ycmx db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycmy z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycmz last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,key;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[exact Gap|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Fl|]]]]].
split.
- apply(YcjX b u pl fin fin Desc(N.le_refl _));intros;apply Keep;lia.
- exists lo,ws,bs;split;[exact Lo|split;[exact Forest|]].
exists tab,arr,count.
assert(HashFit:forall hash,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si).
{ intros YFu Binding.
change(FLOOKUP(globals(YcC(set_clock k s0)))(strlit "mpt_hash_scratch")=Some(ValWord YFu))in Binding.
rewrite OutStart in Binding;injection Binding as<-;exact OutRoom. }
exact(conj Pointer(conj Registry(conj RegistryRange(conj RegistryLow(conj RowsLow(conj Protect(conj DigitFit HashFit))))))).
Qed.
End Qanp.
Module Qanq.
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
Import Qanm QcF QfC Qgb QGs QQ Qau Qae Qad Qas QJ QN QT Qbm QaC QaNQ QaZ Qay Qa7 Qda QcU QbE QbC QG Qaf Qab Qaj Qam QaZ1 Qha QaX Qd9 Qcf QfB QcD Qah Qac Qbg Qa3 QaH QY Q4u QdD Qan Qav Qxk QjC Qax Qcz QaX4 QaWv QaWx QaWw Qu7.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Import Qb8 Qanp.
Theorem reached_header_witness_workspace input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxO h ->exists hp ws bs item,Yo h hp/\w2n hp<=w2n Yz/\sourceBase<=w2n ws/\
FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Yba start ws/\YbX h hp ws item/\
(exists lo hi,w2n YG+16<=lo/\w2n YG+16<=hi/\Ys4 h ws bs lo hi/\Yoz start h ws lo hi).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D). }
destruct header_scan_checked as(U&Check&Read).
destruct(YeG _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(Y5G input ctxt s0 k st D Origin)as(hp&ws&bs&item&Ptr&Bound&Low&Bs&Older&Workspaces&Own&NibOrder).
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t&Run&Mg).
pose proof(Yf7 _(@Yhb _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite<-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
assert(Dom:memaddrs h=memaddrs st)by(rewrite(proj2(path_mapped _ _ _ _ M Site)),(proj2 Ms);reflexivity).
assert(Byte:be h=be st)by(rewrite(reached_byte_order _ _ _ _ Site),(reached_byte_order _ _ _ _ Origin);reflexivity).
exists hp,ws,bs,item;split;[unfold Yo;now rewrite Gl|split;[exact Bound|split;[exact Low|]]].
split;[now rewrite Gl|split;[exact Older|split;[exact Workspaces|]]].
split;[exact(Yduq st h hp ws item Dom Byte Mem Gl Own)|].
destruct(Ydut input ctxt s0 k st D Origin)as(si&pl&fin&key&_&_&_&_&StartKey&Sponge&KeyEnd&_&_&lo&world&block&Lo&Forest&tab&arr&count&Db&_&Extent&_&_&Registry&DigitFit&HashFit).
assert(Where:FLOOKUP(globals st)(strlit "ws")=Some(ValWord world)).
{ destruct(Ycpj st world block lo(w2n si)Forest)as(bound&kinds&live&root&W&_);exact W. }
rewrite(proj1 Own)in Where;injection Where as<-.
assert(Block:FLOOKUP(globals st)(strlit "bs")=Some(ValWord block))by exact(proj1 Forest).
rewrite Bs in Block;injection Block as<-.
exists lo,(w2n si);split;[exact Lo|split;[lia|split]].
- unfold Ys4,YFJ in*;rewrite Mem,Gl;exact Forest.
- assert(Layout:Yoz start st ws lo(w2n si)).
{ split;[lia|split].
- intros ptr Named.
change(FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key))in StartKey.
change(FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord ptr))in Named.
rewrite StartKey in Named;injection Named as<-;exact KeyEnd.
- split;[exact DigitFit|split].
+intros nib Binding;destruct(proj1(proj2(proj2 Workspaces)))as(digits&StartupDigits&_).
pose proof(NibOrder nib digits Binding StartupDigits);pose proof(DigitFit digits StartupDigits);lia.
+split;[exact HashFit|exists tab,arr,count;exact(conj Db(conj Extent Registry))]. }
exact(YL9 start st h ws lo(w2n si)Layout Dom Byte
ltac:(now rewrite Mem) (fun a _ _=>ltac:(now rewrite Mem))).
Qed.
End Qanq.
Module Qanr.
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
Import Qb8 Qann QcF Qhk QeC QfB QdS Qf8 QcE Qc9 Qag Qhq Qai QaM Qax Qbj Qaf QJ QN QT QU Qae Qad Qas Qam QG QaWx.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Import Qu7 Qas Qanq Qan.
Definition Y7E(lo hi:N):Prop:=w2n YG+16<=lo/\w2n YG+16<=hi.
Theorem Yduu input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out hp ws bs item,reached QG.entry_call start constructor_tail out/\
reached constructor_tail out(Yi guestFn_process_unchecked_system_transaction)sys/\
Yo out hp/\w2n hp<=w2n Yz/\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Yba start ws/\YbX out hp ws item/\YcA out hp/\
(exists lo hi,Y7E lo hi/\Ys4 out ws bs lo hi/\Yoz start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(Code:code start=Yh).
{ change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(YcqA input ctxt s0 k sys D Sys)as(h&hdr&si&pl&arr&n&Site&Route&H&Max&Table&Si&Obj&PlLo&PlHi&Arr&Count&Bound&Order&Room&Values).
destruct(reached_header_witness_workspace input ctxt s0 k h D Site)as(heap&ws&bs&item&Ptr&_&_&Bs&Older&Workspaces&Cache&lo&hi&Low&High&Forest&Registry).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Table as(bs' &read&Block&_&_&Below&Fit&_).
rewrite Bs in Block;injection Block as<-.
assert(C:code h=Yh)by exact(YP _ _ Code _ _ Site).
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yi guestFn_process_unchecked_system_transaction)sys)in Route.
destruct(Ya2 _ _ _ _ Route)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->end.
pose proof(YaU _ _(proj1 header_excludes_system)Yf6(set_locals ls(dec_clock h)) (Yi guestFn_process_unchecked_system_transaction)sys C(proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&Lookup&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_&&_)%bool in Lookup;
[injection Lookup as PC Binds Res;subst;try clear Res|discriminate Lookup].
lazymatch goal with Run:evaluate(Yf6,?entry)=(Some(panSem.Return ?rv),?fin) |- _=>set(en:=entry)in*;set(ret:=rv)in*;set(last:=fin)in*;rename Run into Main
end.
assert(At:reached QG.entry_call start Yf6 en)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(Arg:Ya en(strlit "si")si)by reflexivity.
pose proof(YaE _ _ _ _ Tail)as Time;change(clock sys<=clock last)in Time.
pose proof(proj2(proj2(proj2 Forest)))as RegistryCeiling.
destruct(Ydur input ctxt s0 k en last hdr si pl arr n ret lower hi ws bs item lo hi
D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Cache Forest(proj1 Registry)RegistryCeiling(proj1(proj2 Registry))Older ltac:(lia)Prior Saved Main ltac:(lia))as(hp&Hp&Span&New&Graph&Keep).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)last)).
exists out,hp,ws,bs,item;split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[exact Hp|split;[exact(proj2 Span)|]].
split.
+change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
rewrite(Yar _ _(proj1 block_pointer_after_init)(Yf6,en)C eq_refl _ _ Main);exact Bs.
+split;[exact Older|split;[exact Workspaces|split;[exact New|]]].
pose proof(YcqS input ctxt s0 k en last hdr si pl arr n ret lower
D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Prior Saved Main ltac:(lia))as BlockTable.
split.
*change(YcA last hp).
exact(Yqk last last hdr hp BlockTable(proj1 Span)eq_refl eq_refl(fun _ _ _=>eq_refl)).
*exists lo,hi;split;[exact(conj Low High)|split;[exact Graph|]].
assert(WsFit:w2n ws+8<=w2n hdr).
{ pose proof Cache as(_&_&_&Record&_).
pose proof(Older(Yx item)88(or_introl(conj eq_refl eq_refl)))as Space;lia. }
destruct(evaluate_invariants _ _ _ _ Main)as(Domain&_&Endian&_).
change(Yoz start last ws lo hi).
exact(YL9 start en last ws lo hi Registry Domain Endian(Keep ws RegistryCeiling WsFit) (fun a Low High=>Keep a Low ltac:(lia))).
Qed.
End Qanr.
Module QOh.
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
Import Qanr Qb8 QcF QhA QhB QaB QaXX Qg7 Qf8 QcE Qai QaS QQ QG QJ Qaf Qbj Qab Qaa Qae Qad Qas Qa3 Qaq QbA QZ QaH QY Qbg Qaj Qav Qag Qc9 Qax Qne Qan QN QT Qau Qgi Q7Z Qa7 QaWx.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Lemma YB8 {F}(s t:state 64 F)hp stop ws item:YbX s hp ws item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YbX t stop ws item.
Proof.
intros(Ws& (D&W) &Size&Older&Ready)Grow Dom Byte Same Keep.
assert(Header:YZ item(Yx item)88)by(left;auto).
pose proof(proj2(Yde s hp item _ _ Ready Header))as End.
split;[now rewrite Same|split].
- split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact W| |]].
+rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
pose proof Ready as(B&K&S&R).
split;[exact B|split;[exact K|split;[exact S|]]].
refine(YfL s t hp stop _ _ _(table_lanes item)_ R Grow K eq_refl Dom Byte _).
intros b len a Part Cell;pose proof(Yde s hp item b len Ready Part)as Span.
unfold YB in Cell;apply Keep;lia.
Qed.
Local Example constructor_hash_shape:Qf8.constructor_tail=Seq Skip Yp5.
Proof. vm_compute;reflexivity. Qed.
Local Lemma constructor_route_after_skip {F}(s sys:state 64 F):reached Qf8.constructor_tail s(Yi guestFn_process_unchecked_system_transaction)sys ->reached Yp5 s(Yi guestFn_process_unchecked_system_transaction)sys.
Proof.
rewrite constructor_hash_shape.
intros Visit;destruct(Ya2 _ _ _ _ Visit)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(p&u&SkipStep&_)];[discriminate Bad|inversion SkipStep].
- match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<-;exact Tail
end.
Qed.
Local Example hash_prefix_retains_witness_pointer:keeps_key(strlit "ws")Ynm Yp5=true.
Proof. vm_compute;reflexivity. Qed.
Local Example hash_prefix_retains_block_pointer:keeps_key(strlit "bs")Ydm Yp5=true.
Proof. vm_compute;reflexivity. Qed.
Import Qu7.
Theorem Yduv input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start YsQ t/\
reached YsQ t(Yi guestFn_process_unchecked_system_transaction)sys/\
Y8 t/\Yo t hp/\w2n hp<=w2n Yz/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Yba start ws/\YbX t hp ws item/\YcA t hp/\
(exists lo hi,Y7E lo hi/\Ys4 t ws bs lo hi/\Yoz start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
destruct(Yduu input ctxt s0 k sys lower D Sys Cut Prior Saved)as(out&hp&ws&bs&item&Ctor&Desc&H&Max&Bs&Older&Workspace&Cache&Read&lo&hi&SourceLow&Forest&Registry).
assert(At:reached QG.entry_call start Yp5 out).
{ rewrite constructor_hash_shape in Ctor.
eapply reached_child;[exact Ctor|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(constructor_route_after_skip out sys Desc)as Route.
destruct(YcsY start out sys hp lower M(Yae _ _ _ D)At Route(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read Prior Saved Cut)as(t&Vvh&Prefix&End&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YP _ _(proj1 M)_ _ At)as C.
assert(Dom:memaddrs t=memaddrs out).
{ rewrite(proj2(path_mapped _ _ _ _ M Vvh)),(proj2(path_mapped _ _ _ _ M At));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yal _ _(proj1 decoder_keeps_ws)_ _ _ _ C
hash_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C
hash_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact Vvh|split;[exact End|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YB8 out t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(Yqk t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+exists lo,hi;split;[exact SourceLow|split].
*refine(Ycpk out t ws bs hp lo hi Forest H(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(Y2A _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YL9 start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
Local Example versioned_prefix_retains_witness_pointer:keeps_key(strlit "ws")Ynm YsQ=true.
Proof. vm_compute;reflexivity. Qed.
Local Example versioned_prefix_retains_block_pointer:keeps_key(strlit "bs")Ydm YsQ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yduw input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start Yna t/\
reached Yna t(Yi guestFn_process_unchecked_system_transaction)sys/\
Y8 t/\Yo t hp/\w2n hp<=w2n Yz/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Yba start ws/\YbX t hp ws item/\YcA t hp/\
(exists lo hi,Y7E lo hi/\Ys4 t ws bs lo hi/\Yoz start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
destruct(Yduv input ctxt s0 k sys lower D Sys Cut Prior Saved)as(b&hp&ws&bs&item&Vvh&End&Ab&H&Max&Bs&Older&Workspace&Cache&Read&lo&hi&SourceLow&Forest&Registry).
destruct(Ycsb start b sys hp M Vvh End Ab(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read)as(t&At&Prefix&Rest&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YP _ _(proj1 M)_ _ Vvh)as C.
assert(Dom:memaddrs t=memaddrs b).
{ rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2(path_mapped _ _ _ _ M Vvh));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yal _ _(proj1 decoder_keeps_ws)_ _ _ _ C
versioned_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C
versioned_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact At|split;[exact Rest|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YB8 b t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(Yqk t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+exists lo,hi;split;[exact SourceLow|split].
*refine(Ycpk b t ws bs hp lo hi Forest H(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(Y2A _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YL9 start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
End QOh.
Module Qans.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QOh Qhx QcF Qne QaB QaXf QcE Qc9 Qag Qax QeB QQ Qau Qae Qad QaS Qcd Qan QN QT QU Qas Qaq QaWx.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Example validation_keeps_witness_pointer:keeps_key(strlit "ws")Ynm Yxn=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydux {F}(en out:state 64 F)hp fp sp digits ws bs item lo hi rv:mapped en ->YaK en hp fp sp ->Ybz hp fp sp ->Yb5 en Yc9 Yc8 YG ->w2n YG<=w2n ws ->w2n digits+640<=w2n ws ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs) ->YbX en hp ws item ->YcA en hp ->Ys4 en ws bs lo hi ->Ycsk en digits ->evaluate(Yxn,en)=(Some(panSem.Return rv),out) ->exists stop,Yo out stop/\ w2n hp<=w2n stop/\ w2n stop<=w2n Yz/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
YbX out stop ws item/\ YcA out stop/\Ys4 out ws bs lo hi/\
(forall a,w2n digits+640<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory out a=memory en a).
Proof.
intros M Ptr Ord Scratch Sponge Digit Bs Older Cache Tab Forest Writes Run.
destruct(Ycsl en out hp digits hp fp sp rv M Ptr Ord(N.le_refl _)Scratch Writes Run)as((stop&Stop&Grow&Max) &Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(W:w2n ws<=w2n bs).
{ pose proof Cache as(_&_&_&Low&_).
pose proof(Older(Yx item)88(or_introl(conj eq_refl eq_refl)))as End.
lia. }
pose proof(Yar _ _(proj1 decoder_keeps_ws) (Yxn,en)
(proj1 M)validation_keeps_witness_pointer _ _ Run)as RetWs.
pose proof(Yar _ _(proj1 block_pointer_after_init) (Yxn,en)
(proj1 M)eq_refl _ _ Run)as RetBs.
exists stop;split;[exact Stop|split;[exact Grow|split;[exact Max|split;[now rewrite RetBs|]]]].
split.
- refine(YB8 en out hp stop ws item Cache Grow Dom Byte RetWs _).
intros a A B;apply Keep;lia.
- split.
+refine(Ycsj en out bs hp stop Tab Bs Grow RetBs Dom _).
intros a A B;apply Keep;lia.
+split;[|exact Keep].
refine(Ycpk en out ws bs hp lo hi Forest(proj1 Ptr)
(ex_intro _ stop(conj Stop(conj Grow Max)))RetBs RetWs _).
intros a Low High;apply Keep;lia.
Qed.
End Qans.
Module Qant.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qans QOh Qb8 Qxk QdK QjC Qhx QaXy Qg9 QcF QaB QfB QcE Qf8 Qa7 Qax QaXX QQ QG QJ Qaf QN QT Qbj Qab Qaa Qaj Qav Qae Qau Qad QaS Qai QaM Qhq Qas Qay Qam QeC Qda QaWx Qanr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Local Example validation_digit_observer:Ydun(YkG "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example validation_digit_mark:YkG "validate_header" Yna=true.
Proof. vm_compute;reflexivity. Qed.
Import Qu7.
Theorem Yduy input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out hp ws bs item,reached QG.entry_call start Yow out/\
reached Yow out(Yi guestFn_process_unchecked_system_transaction)sys/\
Yo out hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Yba start ws/\ YbX out hp ws item/\ YcA out hp/\
(exists lo hi,Y7E lo hi/\Ys4 out ws bs lo hi/\Yoz start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yae _ _ _ D)as Base.
destruct(Yduw input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next& (h&fp&sp&P&O) &H&Max&Bs&Older&Workspace&Cache&Tab&lo&hi&SourceLow&Forest&Registry).
unfold Yo in H;rewrite(proj1 P)in H;injection H as<-.
destruct(Ydup start s(YkG "validate_header")Yna M Base(YGW _ _ D)validation_digit_observer validation_digit_mark Visit)as(digits&DigitOrigin&W&_).
pose proof Workspace as(Sponge&_& (d&Orig&Below) &_).
unfold Yo in Orig,DigitOrigin.
pose proof(eq_trans(eq_sym DigitOrigin)Orig)as SameDigits;injection SameDigits as<-.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycsp start s M Base Visit)as Scratch.
change(reached(Seq YJ2 Yow)s(Yi guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)YJ2 _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YJ2,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Run&_& ->)end.
assert(Fn:FLOOKUP Yh(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxn,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start Yxn en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkH _ _ _ _ Normal). }
pose proof(Ycum start en digits M At W)as Writes.
destruct(Ydux en mid _ fp sp digits ws bs item lo hi rv
Ms P O Scratch Sponge Below Bs Older Cache Tab Forest Writes Run)as(stop&Ptr&Grow&Limit&Record&Own&Read&Graph&Keep).
exists(set_locals(locals s)mid),stop,ws,bs,item.
split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[exact Record|split;[exact Older|split;[exact Workspace|]]]]].
split;[exact Own|split;[exact Read|]].
exists lo,hi;split;[exact SourceLow|split;[exact Graph|]].
pose proof(Y2A _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
pose proof(proj1 Registry)as SpongeHi.
pose proof(proj1(proj2(proj2 Registry))digits DigitOrigin)as DigitsHi.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
change(Yoz start mid ws lo hi).
refine(YL9 start en mid ws lo hi Registry Domain Byte _ _).
{ apply Keep;lia. }
intros a Low High;apply Keep;lia.
Qed.
End Qant.
Module Qanu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qant QOh Qb8 QcF Qne QaB QgX Qht QgY Qbp Qd9 Qcf QaX Qbw Qbz QbW QeC Qc9 Qag Qax QfB QQ QG QJ Qaf QN QT Qbj Qab Qaa Qaj Qav Qae Qau Qad QaS Qai QaM Qhq Qas Qay Qam Qbg QcE Qdk Qf4 QnP QaWx Qanr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Local Example environment_keeps_witness_pointer:keeps_key(strlit "ws")Ynm(before_mark(YkG "execute_block")Yow)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qu7.
Theorem Yduz input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start Yzb t/\
reached Yzb t(Yi guestFn_process_unchecked_system_transaction)sys/\
Yo t hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Yba start ws/\ YbX t hp ws item/\ YcA t hp/\
(exists lo hi,Y7E lo hi/\Ys4 t ws bs lo hi/\Yoz start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yae _ _ _ D)as Base.
destruct(Yduy input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&lo&hi&SourceLow&Forest&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(Ycuq start s lower M Base Prior Saved Visit
ltac:(pose proof(YaE _ _ _ _ Next);lia))as(h&fp&sp&P&O).
unfold Yo in H;rewrite(proj1 P)in H;injection H as<-.
destruct(Ycuo _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdJ _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Check&_).
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Check(proj1 Ms)Path))as(last&Run&Mg).
pose proof(f_equal snd Mg:globals last=globals t)as G.
pose proof(f_equal fst Mg:memory last=memory t)as Data.
assert(Credit:YaJ(w2n h)(globals t)).
{ rewrite<-G;refine(YpQ _(YsP _)_(YbJE _)
(before_mark(YkG "execute_block")Yow)_ s last None Ms _ Run Logic.I).
- vm_compute;reflexivity.
- exists h;exact(conj(proj1 P)(conj(N.le_refl _)Max)). }
destruct Credit as(stop&Ptr&Grow&Limit).
assert(WsKeep:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ rewrite<-G;exact(Yar _ _(proj1 decoder_keeps_ws) (_,s)(proj1 Ms)environment_keeps_witness_pointer _ _ Run). }
assert(BsKeep:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-G;exact(Yar _ _(proj1 block_pointer_after_init) (before_mark(YkG "execute_block")Yow,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;rewrite<-Data;exact(Ycr5 s last h fp sp Ms P O Run a Low). }
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ At)as Byte.
exists t,stop,ws,bs,item;split;[eapply Yn;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- exact(YB8 s t h stop ws item Cache Grow Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split.
+exact(Yqk s t h stop Tab Grow BsKeep Dom(fun a _ Low=>Keep a Low)).
+exists lo,hi;split;[exact SourceLow|split].
*exact(Ycpk s t ws bs h lo hi Forest(proj1 P)
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep(fun a _ Low=>Keep a Low)).
*pose proof(Y2A _ _ _ _ Cache)as Fit.
exact(YL9 start s t ws lo hi Registry Dom Byte(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
Theorem Ydv0 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists en hp ws bs item,reached QG.entry_call start YiU en/\
reached YiU en(Yi guestFn_process_unchecked_system_transaction)sys/\
Yo en hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Yba start ws/\ YbX en hp ws item/\ YcA en hp/\
(exists lo hi,Y7E lo hi/\Ys4 en ws bs lo hi/\Yoz start en ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
destruct(Yduz input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next&Facts).
assert(Cs:code start=Yh).
{ change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YP _ _ Cs _ _ Visit)as C.
change(reached(Seq Yoc Yauo)s(Yi guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(p&en&Call&Rest)];[discriminate Bad|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yh(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiU,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(YaU _ _(proj1 header_excludes_system)Yauo _ _ sys(Yfi _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qanu.
Module Qanv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qanu QOh Qb8 QcF Qne QbW QbT QaY1 Qgz QaZ8 Qhp QhP Qht Qcw Qai QaM QaS QeC Qag Qax QfB Qbw QQ QG QJ Qaf QN QT Qbj Qab Qaa Qaj Qav Qae Qau Qad Qas Qam Qbg QcE QaWx Qanr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Local Example execute_block_keeps_witness_pointer:keeps_key(strlit "ws")Ynm YiU=true.
Proof. vm_compute;reflexivity. Qed.
Import Qu7.
Theorem Ydv1 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b hp ws bs bo item,reached QG.entry_call start Yww b/\
reached Yww b(Yi guestFn_process_unchecked_system_transaction)sys/\
Yo b hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,YZ item p len ->w2n p+len<=w2n bs) /\
Yba start ws/\ YbX b hp ws item/\ YKJ b bo bo/\
(exists lo hi,Y7E lo hi/\Ys4 b ws bs lo hi/\Yoz start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yae _ _ _ D)as Base.
destruct(Ydv0 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&lo&hi&SourceLow&Forest&Registry).
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(q&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yi guestFn_process_unchecked_system_transaction)sys)in R2.
change(Yo s hp)in H.
change(YbX s hp ws item)in Cache.
change(YcA s hp)in Tab.
change(Yoz start s ws lo hi)in Registry.
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs))in Bs.
assert(Begin:reached YiU en Yas s)by(eapply reached_child;[eapply reached_child;[constructor|exact E1]|exact E2]).
pose proof(Yn _ _ _ _ _ _ Visit Begin)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ M Visit)as Men.
assert(A:Y8 s).
{ eapply(YkO Yh2 start s Yas lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O).
unfold Yo in H;rewrite(proj1 P)in H;injection H as<-.
change(reached(Seq YtE(Seq Yp7 Ysj))s(Yi guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(q&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtE _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(q&out&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yp7 _ _ sys(Yfi _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with Alloc:evaluate(YtE,s)=(None,?mid),Clear:evaluate(Yp7,?mid)=(None,?out) |- _=>set(output:=out)in*;destruct(Ycv5 s mid output bo bo fp sp Ms P O(N.le_refl _)Tab Alloc Clear)as(Out&Room&Pa&Oa&KeepTable);destruct(Ycyj s mid output bo bo fp sp Ms P O(N.le_refl _)Alloc Clear)as(_&BsClear&KeepClear)end.
assert(Ready:YKJ output bo bo).
{ split;[exact Out|split;[apply N.le_refl|split;[|exact KeepTable]]].
exists(Yab bo(n2w 88));exact(conj(proj1 Pa)(conj Room(proj1(proj2 Oa)))). }
assert(After:reached YiU en Ysj output)by(eapply reached_child;[eapply reached_child;[exact Begin|exact E3]|exact E4]).
pose proof(path_mapped _ _ _ _ Men After)as Mo.
destruct(Ycyi _ output sys bo bo Mo Ready R4)as(b&Path&Tail&Layout& (_&BsFactory&KeepFactory)).
pose proof(Yn _ _ _ _ _ _ After Path)as Reached.
pose proof(Layout)as(_&_& (stop&Ptr&Grow&Limit) &_).
assert(Dom:memaddrs b=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Men Reached));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Reached)as Byte.
pose proof(proj2(Yal _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Men)execute_block_keeps_witness_pointer Reached))as WsKeep.
exists b,stop,ws,bs,bo,item;split;[eapply Yn;[exact Visit|exact Reached]|split;[exact Tail|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsFactory,BsClear|split;[exact Older|split;[exact Workspace|]]]]].
assert(Keep:forall addr,w2n addr+8<=w2n bo ->memory b addr=memory s addr)by(intros addr Space;rewrite KeepFactory,KeepClear by exact Space;reflexivity).
split.
- exact(YB8 s b bo stop ws item Cache ltac:(lia)Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split;[exact Layout|].
exists lo,hi;split;[exact SourceLow|split].
+assert(Frontier:YaJ(w2n bo)(globals b))by(exists stop;split;[exact Ptr|lia]).
assert(Key:FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(now rewrite BsFactory,BsClear).
exact(Ycpk s b ws bs bo lo hi Forest(proj1 P)Frontier Key WsKeep(fun a _ Low=>Keep a Low)).
+pose proof(Y2A _ _ _ _ Cache)as Fit.
exact(YL9 start s b ws lo hi Registry Dom Byte(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End Qanv.
Module Qanw.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qanv QOh Qb8 QcF Qne Qdw Qdp Qb2 Qhp Qgz Qfx QeS QhP Qai QaM QaS QeC Qag Qax QfB Qbw QQ QG QJ Qaf QN QT Qbj Qab Qaa Qaj Qav Qae Qau Qad Qas Qam Qbg QaWx QaWw Qanr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Local Lemma builder_rows_before_buffer {F}(s:state 64 F) (rows:list builder_table)lo buf:initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof.
revert lo;induction rows as[|r rows IH];intros lo Init;[exact Init|].
destruct Init as(stop&_&Room&_&Rest);specialize(IH stop Rest);lia.
Qed.
Local Example builder_prefix_keeps_witness_pointer:keeps_key(strlit "ws")Ynm Yww=true.
Proof. vm_compute;reflexivity. Qed.
Import Qu7.
Theorem Ydv2 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b hp ws bs bo item,reached QG.entry_call start YaV b/\
reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys/\
Yo b hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,YZ item p len ->w2n p+len<=w2n bs) /\
Yba start ws/\ YbX b hp ws item/\ YKJ b bo bo/\
YTN b(w2n bo+88) /\
(exists lo hi,Y7E lo hi/\Ys4 b ws bs lo hi/\Yoz start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
destruct(Ydv1 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&bo&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Layout&fLo&fHi&WitnessLow&Forest&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YcvD start s lower M(Yae _ _ _ D)Prior Saved Visit
ltac:(pose proof(YaE _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&ret&E&Tail)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPo _ _ _(proj1 Ms)eq_refl Tail)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&out&Sk&Rest)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Yfi _ _ _ _(proj1 Ms)E)eq_refl Rest)as Bad;discriminate Bad. }
match goal with Run:evaluate(panLang.Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
match goal with Run:evaluate(YPo,s)=(None,?st)|-_=>set(b:=st)in*;pose proof(YcvE s b bo bo Ms A Layout Run)as Out;destruct(Ycym s b(w2n hp)Ms A(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(Regions&lo&Low&_&BsKeep&Keep);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte
end.
pose proof Regions as(origin&buf&stop&Front&Ptr&Align& (Room&Limit) &Key&Tables).
pose proof(builder_rows_before_buffer b YvS origin buf Tables)as Grow.
assert(At:reached Yww s YaV b).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact Sk]. }
pose proof(proj2(Yal _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)builder_prefix_keeps_witness_pointer At))as WsKeep.
pose proof Layout as(_&_& (cursor&Current&End&_) &_).
unfold Yo in H;rewrite H in Current;injection Current as<-.
exists b,stop,ws,bs,bo,item;split;[eapply Yn;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- refine(YB8 s b hp stop ws item Cache ltac:(lia)Dom Byte WsKeep _).
intros addr _ Bound;apply Keep;lia.
- split;[exact Out|].
split.
+exists origin,buf,stop;split;[lia|exact(conj Ptr(conj Align(conj(conj Room Limit)(conj Key Tables))))].
+exists fLo,fHi;split;[exact WitnessLow|split].
*assert(Frontier:YaJ(w2n hp)(globals b))by(exists stop;split;[exact Ptr|lia]).
refine(Ycpk s b ws bs hp fLo fHi Forest H Frontier BsKeep WsKeep _).
intros addr A0 B0;apply Keep;lia.
*pose proof(Y2A _ _ _ _ Cache)as Fit.
exact(YL9 start s b ws fLo fHi Registry Dom Byte(Keep ws ltac:(lia)) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End Qanw.
Module Qanx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 Qb9 Qoy QnQ QTb QAu QeQ QV6 QjS Qbd Qcm Qa9 QdQ Qd4 QNG QgT QfA Qfh.
Lemma Ydv3 {F}(s:state 64 F)owner lo hi hp rows row:sourceBase<=w2n lo ->w2n hi<=w2n hp ->YOe row ->List.In row rows ->records_in_order s owner lo hi rows ->exists item,Yan s owner(record_offset row)(Yx item) /\
YaP s hp item/\Yau item=record_key_size row/\w2n lo<=w2n(Yx item).
Proof.
intros Base Top Compat In Rs.
destruct(YcR1 s owner lo hi rows row In Rs)as(tab&stop&Low& (Slot&Span&Empty) &Bound).
destruct(YcnE s tab stop row ltac:(lia)Compat Empty)as(item&Addr&Size&Str&B&W&Wide&Contents).
exists item;rewrite Addr;split;[exact Slot|split;[|auto]].
apply(YqF s stop hp item ltac:(lia)).
split;[split;[exact B|split;[exact W|split;[exact Wide|now apply YJz]]]|].
left;rewrite Addr;destruct Empty as(ks&ns&ord&half&_&_&Root&_);exact Root.
Qed.
Theorem Ydv4 {F}(s:state 64 F)bs hp:sourceBase<=w2n(Yab bs(n2w 80)) ->w2n(YE bs)<=w2n hp ->Yo s hp ->Ysf s bs ->YcG s bs.
Proof.
intros Base Top Ptr(_&_&Rs).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ydv3 s bs _ _ hp _ _ Base Top(YcnD _ In)In Rs)as(a&Slot&R&Width&Low).
exists hp,a;exact(conj Ptr(conj Slot(conj R Width))).
Qed.
End Qanx.
Module Qany.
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
Import Qae QN Qaf QJ QG QT Qad Qaw Qan Qu7 QgT QbE Qai Qbd Qa9 QaH Qb2 QaB Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics.
Import QanV Qanw QhL Qanr QaWx Qlg Qanx Qaz QfA QaQ QbQ Qvu Qgz QcF Qau Qha Qam Qav QeR Qane QY.
Theorem Ydv5 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b hp ws lo hi bs storage,reached QG.entry_call start YaV b/\
reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys/\
Yo b hp/\Y2Q start b hp ws lo hi bs storage/\YduB b ws bs storage.
Proof.
intros D start Sys Cut U P.
destruct(Ydv2 input ctxt s0 k sys lower D Sys Cut U P)as(b&hp&ws&bs&bo&item&At&Path&H&Limit&Bs&Older&Work&Cache&Layout&Builder&lo&hi& (Floor&High) &Forest&Reg).
destruct(YczF input ctxt s0 k sys lower D Sys Cut U P)as(b' &hdr&bo' &arr&pl&rows&n&bs' &At' &_& (_&Head& (top&Ptr&Amt) &_) &_&_& (_&Bs' &_&_&Low&End&_) &Key&Initial&_).
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YfH start b b' C At At')as ->.
rewrite Bs in Bs';injection Bs' as<-. unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
pose proof Initial as(Base&KeyLow&Rs).
assert(Member:List.In(Build_record_table 32 20 24 32)(block_rows++[YaF]))by(cbn[block_rows List.app List.In];tauto).
destruct(Ydv3 b' bs(Yab bs(n2w 80))(YE bs)hp(block_rows++[YaF])(Build_record_table 32 20 24 32)ltac:(pose proof Base;lia)ltac:(lia) (YcnD _ Member)Member Rs)as(storage&Slot&Row&Width&Bound).
pose proof(proj2(proj2(proj2 Forest)))as Hi.
pose proof Cache as(Ws&_&_&Gap&_).
assert(WsBs:w2n ws+40<=w2n bs)by(specialize(Older _ _(or_introl(conj eq_refl eq_refl)));lia).
assert(StorageLow:hi<=w2n(Yx storage))by lia.
exists b',hp,ws,lo,hi,bs,storage;split;[exact At'|split;[exact Path|split;[exact H|]]].
split.
2:{ split;[lia|split;[lia|]].
assert(Ix:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ydv3 b' bs(Yab bs(n2w 80))(YE bs)hp _ _ ltac:(lia)ltac:(lia)(YcnD _ Ix)Ix Rs)as(index&Index&_&_&Order).
intros tab(_&Word);destruct Index as(_&Val);change(Yj b' bs 72=panSem.Word(Yx index))in Val;rewrite Word in Val;injection Val as ->;lia. }
unfold Y2Q;split;[exact Limit|split;[lia|split;[exact High|split;[exact Hi|split;[lia|split;[exact Ws|split;[exact Reg|split;[exact Bs|split;[lia|split;[|exact(conj Slot(conj(proj1 Row)(conj Width StorageLow)))]]]]]]]]]].
exact(Ydv4 b' bs hp ltac:(lia)ltac:(lia)H Initial).
Qed.
End Qany.
Module Qanz.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Qeq QT QJ SiteTracker Qakw QanL.
Local Opaque evaluate.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Lemma Ydv6 {F} k sh f args tail(en u caller:state 64 F)target:lchild(DecCall k sh f args tail)en tail u ->target<>DecCall k sh f args tail ->lreach(DecCall k sh f args tail)en target caller ->lreach tail u target caller.
Proof.
intros Edge Ne At;destruct(lreach_first _ _ _ _ At)as[(Eq&_)|(q&v&Step&Rest)];[contradiction|].
inversion Edge;subst;inversion Step;subst.
repeat match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(? & ? & ? & ?)end.
match goal with R:lreach ?p ?x ?t ?c|- lreach ?p ?y ?t ?c=>replace y with x by congruence;exact R end.
Qed.
Theorem Ydv7 {F}(en copied gate site:state 64 F)p:lchild replay en YDN copied ->lchild YDN copied YpD gate ->p<>replay ->p<>YDN ->lreach replay en p site ->lreach YpD gate p site.
Proof.
intros Copy New D1 D2 At.
apply(Ydv6 _ _ _ _ _ copied gate site p New D2).
exact(Ydv6 _ _ _ _ _ en copied site p Copy D1 At).
Qed.
Import Qci.
Local Lemma child_length {F} p(s:state 64 F)q u:lchild p s q u ->
(List.length(subs q)<=List.length(subs p))%nat.
Proof.
destruct 1;cbn[subs List.length];try rewrite List.length_app;try lia.
destruct(negb _);lia.
Qed.
Local Lemma Ydv8 {F} p(s:state 64 F)q u:lreach p s q u ->
(List.length(subs q)<=List.length(subs p))%nat.
Proof. induction 1;[lia|eapply Nat.le_trans;[eapply child_length;eassumption|assumption]]. Qed.
Local Lemma Ydv9 {F} p(s t:state 64 F):
(p=YDN \/p=YpD) ->lreach p s p t ->s=t.
Proof.
intros Is At;destruct(lreach_first _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Tail)];[congruence|].
pose proof(Ydv8 _ _ _ _ Tail)as Le.
assert(Lt:(List.length(subs q)<List.length(subs p))%nat)by(destruct Is as[->| ->];inversion Edge;subst;apply Nat.lt_succ_diag_r);lia.
Qed.
Theorem YdvA {F}(en copied gate:state 64 F):lreach replay en YDN copied ->lreach YDN copied YpD gate ->lchild replay en YDN copied/\lchild YDN copied YpD gate.
Proof.
intros First Second;split.
- destruct(lreach_first _ _ _ _ First)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(E:q=YDN)by(inversion Edge;reflexivity);subst q.
rewrite<-(Ydv9 _ u copied(or_introl eq_refl)Tail);exact Edge.
- destruct(lreach_first _ _ _ _ Second)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(E:q=YpD)by(inversion Edge;reflexivity);subst q.
rewrite<-(Ydv9 _ u gate(or_intror eq_refl)Tail);exact Edge.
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import Qor QZ Qani Qam Qakv Ql7 Qa3 Qo0 QbI Qak Qeq QY Qal2 QanL Qa2 ProtectedGlobal Qag QcA Qd0 QA2 QcX QfS QoW QQw.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition sw_tail:=match YpD with Dec _ _ _ p=>p|_=>Skip end.
Local Example read_checks:call_global_check(strlit "bs")(preserves_key(strlit "bs")6)(Yi guestFn_htab_copy)=true/\
call_global_check(strlit "bs")(preserves_key(strlit "bs")6)(Yi guestFn_htab_new)=true/\
keeps_local(strlit "sw")sw_tail&&nobind(strlit "sw")sw_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdvB {F}(en caller:state 64 F)cache row bs tab p:mapped en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->Ybd en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yx row) ->w2n bs+40<=w2n cache ->Yan en bs 32 tab ->
(p=YdsM \/p=YdsE) ->lreach replay en p caller ->Ya caller(strlit "sw")tab.
Proof.
intros M H Al L Row Bs[Dom Slot]Fit[D32 V32]Item Visit.
assert(Diff:p<>replay/\p<>YDN/\p<>YpD)by(destruct Item as[->| ->];repeat split;discriminate).
destruct Diff as(D1&D2&D3).
assert(Arg:eval en(Ya9(strlit "bs")72)=Some(ValWord(Yx row))).
{ unfold Ya9;cbn[eval];rewrite(YdC _ _ _ _ Bs);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[unfold Yj in Slot;rewrite Slot;reflexivity|contradiction]. }
destruct(ProofBatch0063.Qakw.Ydi9 _ _ _ _ YDN en caller p D1 Visit)as(body&ls&rt&val&z& (vs&Args&Lookup&_) &Run&Step&Tail).
change(OPT_MMAP(eval en)[Ya9(strlit "bs")72]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as<-.
rewrite(proj1 M)in Lookup;destruct(Yd2 _ _ _ _ _ _ _ _ ProofBatch0063.Qakw.copy_decl Lookup)as(q& [= <-] &T& ->).
set(entry:=set_locals ls(dec_clock en))in*.
destruct(Ydi7 false entry z cache row val M(Ydi8 en entry cache row Row eq_refl eq_refl eq_refl)H Al L T Run Logic.I)as(keys&nodes&ord&stop& -> &Hz&Az&Limit&Rc&J&Old).
set(copied:=set_var(strlit "cache")(ValWord cache)(set_locals(locals en)z))in*.
assert(Mc:mapped copied)by exact(YQ _ _ _ _ Run M).
pose proof(YbI(strlit "bs")_(Ybx _ 6)_(proj1 read_checks)entry z _(proj1 M)Run)as Bs1.
destruct(ProofBatch0063.Qakw.Ydi9 _ _ _ _ YpD copied caller p D2 Tail)as(body&ls2&rt2&v&last&Enter&Body&Step2&Rest).
pose proof Enter as(vs&_&Lookup2&_);rewrite(proj1 Mc)in Lookup2.
destruct(Ydic copied last(strlit "htab_new")vs body ls2 rt2 _ v eq_refl Mc Hz Limit Lookup2 Body)as(_&Older).
pose proof(Yaj copied _ vs _ _ _ body ls2 rt2(proj1 Mc)QanL.new_decl ltac:(rewrite(proj1 Mc);exact Lookup2))as ->.
set(gate:=set_var(strlit "new_roots")v(set_locals(locals copied)last))in*.
pose proof(YbI(strlit "bs")_(Ybx _ 6)_(proj1(proj2 read_checks)) (set_locals ls2(dec_clock copied))last _(proj1 Mc)Body)as Bs2.
assert(Global:FLOOKUP(globals gate)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs));rewrite Bs2;change(FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs));rewrite Bs1;exact Bs).
assert(Top:w2n cache<=w2n stop).
{ pose proof(YduM z stop(Ydi3 row cache keys nodes ord)cache 88 cache Rc(or_introl(conj eq_refl eq_refl))ltac:(unfold YB;lia))as(_&Bound);lia. }
assert(Adr:w2n(bs+n2w 32)%w=w2n bs+32)by(rewrite Yq by(pose proof(w2n_lt cache);lia);reflexivity).
assert(Cell:memory gate(bs+n2w 32)%w=panSem.Word tab).
{ change(memory last(bs+n2w 32)%w=panSem.Word tab);rewrite Older by lia;change(memory z(bs+n2w 32)%w=panSem.Word tab);rewrite Old by lia;exact V32. }
change(lreach(Dec(strlit "sw")One(Ya9(strlit "bs")32)sw_tail)gate p caller)in Rest.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Eq&_)|(value&Read&Path)];[contradiction D3|].
destruct(YX9 _ _ _ _(YdC _ _ _ _ Global)Read)as(w& -> &Word).
rewrite Cell in Word;injection Word as<-.
unfold Ya;rewrite(YiR _ _ _ _ _(proj2(proj2 read_checks))Path);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qao0 QQw Ql7 Qa3 Qbf Qani.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Theorem YdvC {F}(en site:state 64 F)cache upper bs row storage hi p:mapped en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->Ybd en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yx row) ->w2n bs+40<=w2n cache ->Yan en bs 32(Yx storage) ->w2n upper<=w2n cache ->Ybd en upper storage ->hi<=w2n(Yx storage) ->
(p=YdsM \/p=YdsE) ->lreach replay en p site ->Yp4 en upper hi site ->Ya site(strlit "sw")(Yx storage) /\Ybd site cache storage.
Proof.
intros M H Al L Row Bs Slot Fit Sw Upper Ready Floor It At(_&Frame).
split;[exact(YdvB en site cache row bs _ p M H Al L Row Bs Slot Fit Sw It At)|].
pose proof Ready as(Base&Key&Wide&Content);split;[exact Base|split;[exact Key|split;[exact Wide|]]].
pose proof(Yac _ _ _ _ At)as Reach.
apply(YlA en site upper cache _ _ _(table_lanes storage)_ Content Upper Key eq_refl(YbD _ _ _ _ Reach)(QQw.reached_byte_order _ _ _ _ Reach)).
intros b n w Seg C;destruct(YduM en upper storage b n w Ready Seg C)as(Lo&Top).
exact(Frame w ltac:(lia)Top).
Qed.
End Qao1.
Module Qao2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SiteTracker QJ Qds QfN Qac QaC Qa0.
Open Scope N_scope.
Local Opaque evaluate.
Import Q5h.
Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis monotone:forall s t,Yl t=Yl s ->clock t<=clock s ->P s ->P t.
Local Abbreviation YRc:= (Q5h.YRc root en P).
Hypothesis atomic:forall p,leaf p=true ->YRc p.
Hypothesis binding:forall key sh f args tail(s u:state 64 F),bound f=true ->lreach root en(DecCall key sh f args tail)s ->lchild(DecCall key sh f args tail)s tail u ->P s ->P u.
Local Lemma YdvD g b:ordinary_with_bytes b=true ->YRc b ->YRc(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(YfT b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(monotone s(dec_clock s)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcQ];lia)Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in*;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.
Theorem YdvE p:normal_region_check leaf bound p=true ->YRc p.
Proof.
induction p;cbn[normal_region_check];match goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&u&Ev&Body& ->).
lazymatch type of At with lreach _ _(Dec _ ?sh _ _)_=>assert(Shape:sh=shape_of v)end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(monotone u(YcQ st u _)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcQ];lia)(IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(monotone st(set_var _ v st)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcQ];lia)Own)Body)).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;destruct(Ya3 _ _ _ _ Run)as(u&Left&Right).
exact(IHp2 B _ _(lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _(lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O&B);apply YdvD;auto.
- rewrite andb_true_iff;intros(C&B)st t At Own Run.
destruct(Ydon _ _ _ _ _ _ _ Run)as(u&v&Edge&Body& ->).
exact(monotone v(YcQ st v _)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcQ];lia)(IHp B _ _(lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem YdvF q t:normal_region_check leaf bound root=true ->P en ->lreach root en q t ->
(normal_region_check leaf bound q=true/\P t) \/exists mark s,leaf mark=true/\lreach root en mark s/\P s/\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe&Own)|(m&u&Hit&Start&Entry&Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(monotone s(set_var x val s)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcQ];lia)Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(YdvE p(proj1 Safe)s u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(monotone s(dec_clock s)eq_refl ltac:(cbn[clock dec_clock set_clock];lia)Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+exact(YdvE p Body(dec_clock s)u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(monotone s(dec_clock s)eq_refl ltac:(cbn[clock dec_clock set_clock];lia)Own)H2).
+pose proof(YfT p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End Qao2.
Module Qao3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae QaB Qac Qaw.
Import Q5h Qao QJ Qaf SiteTracker Qfv Qhv QPV QbJ Qeq.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QanJ Qao2 QaM.
Lemma YdvG {F} root(en:state 64 F)(P:state 64 F->Prop)family:normal_region_check(YdtL family)family root=true ->
(forall s t,Yl t=Yl s ->clock t<=clock s ->P s ->P t) ->
(forall p f args,family f=true ->YN p f args ->YdtM root en P p f args) ->P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Same Calls Initial q s Site.
assert(Atom:forall p,YdtL family p=true ->YRc root en P p).
{ intros p Mark u t At Own Run;destruct p;cbn[YdtL]in Mark;try discriminate.
- rewrite evaluate_eqn in Run;injection Run as<-;exact Own.
- destruct v;try discriminate;destruct(YcY _ _ _ _ Run)as(x&_& ->);eapply(Same u);[reflexivity|apply N.le_refl|exact Own].
- destruct o as[[dst handler]|];try discriminate;destruct dst as[[scope key]|];[destruct scope|];destruct handler;try discriminate.
+destruct(Yrh _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&Args&Lookup&Body& ->).
eapply(Same z);[reflexivity|apply N.le_refl|];eapply(Calls(Call(Some(Some(Local,key),None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own);[exists vs;exact(conj Args(conj Lookup(YET _ _ _ _ _ Run)))|exact Body].
+destruct(call_none _ _ _ _ Run)as(body&ls&rt&val&z&Enter&Body& ->).
eapply(Same z);[reflexivity|apply N.le_refl|];exact(Calls(Call(Some(None,None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own Enter Body).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
assert(Bind:forall key sh f args tail(st u:state 64 F),family f=true ->lreach root en(DecCall key sh f args tail)st ->lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Name At Edge Own;inversion Edge;subst.
match goal with Body:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>eapply(Same z);[reflexivity|apply N.le_refl|]end;eapply(Calls(DecCall key(shape_of val)f args tail)f args Name(conj eq_refl eq_refl));eassumption. }
destruct(YdvF root en P(YdtL family)family Same Atom Bind q s Check Initial Site)as[(_&Done)|(p&u&Leaf&At&Own&Last)];[exact Done|].
destruct(lreach_first _ _ _ _ Last)as[(_& ->)|(? & ? &Edge&_)];[exact Own|].
inversion Edge;subst;cbn[YdtL]in Leaf;try discriminate.
match type of Leaf with context[match ?dst with _=>_ end]=>destruct dst as[[sc k]|];[destruct sc|];discriminate end.
Qed.
 
Theorem YdvH {F} root(en:state 64 F)(P:state 64 F->Prop)family:normal_region_check(YdtL family)family root=true ->
(forall s t,Yl t=Yl s ->P s ->P t) ->
(forall p f args,family f=true ->YN p f args ->forall s pc ls rt ret t,lreach root en p s ->P s ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach root en q prior ->clock t<clock prior ->P prior) ->P t) ->P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Frame Calls Init.
assert(Sweep:forall used q s,lreach root en q s ->clock en-clock s<=used ->P s).
{ induction used as[used IH]using(well_founded_induction N.lt_wf_0).
intros q s Route Bound.
set(Cut:=fun t:state 64 F=>clock en-clock t<=used ->P t).
enough(C:Cut s)by(exact(C Bound)).
eapply(YdvG root en Cut family Check).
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qanf.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition replay_setter_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")|_=>false end.
Local Example pair_sites_checked:normal_region_check(YdtL YdiP)YdiP YpD=true/\
List.filter replay_setter_site(subs YpD)=[YdsA;YdsI;YXo].
Proof. vm_compute;split;reflexivity. Qed.
Definition YdvI f:=YdiP f&&negb(Ydif f||YdiZ f||bool_decide(f=strlit "htab_set")).
Import Qao3.
Definition YdvJ {F} root(en:state 64 F)(P:state 64 F->Prop)p f args:=forall s pc ls rt ret t,lreach root en p s ->P s ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach root en q prior ->clock t<clock prior ->P prior) ->P t.
Theorem YdvK {F}(start en copied u:state 64 F)cache roots protect:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en YDN copied ->lreach YDN copied YpD u ->Ya copied(strlit "cache")cache ->Ya u(strlit "new_roots")roots ->w2n cache<=w2n roots ->YzO cache roots protect u ->YdtU en cache ->
(forall p f args,YdvI f=true ->YN p f args ->YdvJ YpD u(YzO cache roots protect)p f args) ->forall q caller,lreach YpD u q caller ->YzO cache roots protect caller.
Proof.
intros M B Outer Copy Root Cache Roots Order Init Items Writers.
apply(YdvH YpD u _ YdiP(proj1 pair_sites_checked));[exact(YduC _ _ _)| |exact Init].
intros p f args Family Here s pc ls rt ret t At Own Enter Body History.
pose proof(QanN.YLW _ _ _ _ _ _ Root At)as Tail.
pose proof(QanN.YLW _ _ _ _ _ _ Copy Tail)as Route.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Route))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
pose proof(path_mapped _ _ _ _ M Outer)as Me.
destruct(Ydif f)eqn:Read.
{ destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup.
apply(YduC _ _ _ s t);[exact(ProofBatch0063.Qal3.Ydii f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Body)|exact Own]. }
destruct(YdiZ f)eqn:Alloc;[exact(YduD s t cache roots protect f args pc ls rt ret Ms Alloc Own Enter Body)|].
destruct(bool_decide(f=strlit "htab_set"))eqn:Test.
2:{ assert(W:YdvI f=true)by(unfold YdvI;rewrite Family,Read,Alloc,Test;reflexivity).
exact(Writers p f args W Here s pc ls rt ret t At Own Enter Body History). }
apply bool_decide_spec in Test;subst f.
assert(In:List.In p(List.filter replay_setter_site(subs YpD))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[E _];subst;reflexivity. }
rewrite(proj2 pair_sites_checked)in In;destruct In as[<-|[<-|[<-|[]]]];destruct Here as[_<-].
- eapply proj1;eapply(YduG start s t cache roots protect(strlit "cache")(Var Local(strlit "addr"))(Const(n2w 1))pc ls rt ret M B Actual(or_introl eq_refl)(YdiB copied s cache _ Cache Tail)Own);[|exact Enter|exact Body].
intros key V;exact(YdsK false en s cache key Me Route V(fun x Site=>Items _ x(or_intror eq_refl)Site)).
- apply YdtO;eapply proj1;eapply(YduG start s t roots cache protect(strlit "new_roots")(Var Local(strlit "addr"))(Var Local(strlit "root"))pc ls rt ret M B Actual(or_intror eq_refl)(YdtS u s roots _ Roots At)(YdtO _ _ _ _ Own));[|exact Enter|exact Body].
intros key V;pose proof(YdsK true en s cache key Me Route V(fun x Site=>Items _ x(or_intror eq_refl)Site));lia.
- eapply proj1;eapply(YduG start s t cache roots protect(strlit "cache")(RField 1(Var Local(strlit "s2")))(Const(n2w 1))pc ls rt ret M B Actual(or_introl eq_refl)(YdiB copied s cache _ Cache Tail)Own);[|exact Enter|exact Body].
intros key V;exact(YdsP en s cache key Me Route V(fun x Site=>Items _ x(or_introl eq_refl)Site)).
Qed.
End Qao4.
Module Qao5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qao4 Qanf Qani QhC Qfb QdT.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Example YdvL:List.filter replay_setter_site(subs replay)=[YdsA;YdsI;YXo].
Proof. vm_compute;reflexivity. Qed.
Definition YdvM {F}(en:state 64 F)cache:Prop:=forall p caller args,lreach replay en p caller ->YN p(strlit "htab_set")args ->exists roots,Ya caller(strlit "cache")cache/\Ya caller(strlit "new_roots")roots/\
w2n cache+88<=w2n roots/\YzO cache roots(YFE cache)caller.
Local Lemma YdvN {F}(en caller last:state 64 F)ws hi cache roots:88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->Yp4 en ws hi caller ->YzO cache roots(YFE cache)last ->
(forall a,YFE cache a ->memory last a=memory caller a) ->Yp4 en ws hi last.
Proof.
intros Low Enough Old(_&Saved)(hp&r&b&Ptr&Lim&A&_&_&_&R&_)Writes.
assert(End:w2n cache<=w2n hp).
{ destruct(proj1 R)as(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);rewrite<-A;lia. }
split;[exists hp;split;[exact Ptr|split;lia]|].
intros a L U;rewrite Writes;[exact(Saved a L U)|].
exists(n2w 88),(w2n cache-88);change(w2n(n2w 88:word 64))with 88;unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Import QaU.
Theorem YdvO {F}(start en caller t:state 64 F)cache ws hi roots p args pc ls rt r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->
(forall q x,(q=YdsM \/q=YdsE) ->lreach replay en q x ->clock caller<=clock x ->exists row,Ya x(strlit "sw")(Yx row) /\Ybd x cache row/\Yau row=20) ->Ya caller(strlit "cache")cache ->Ya caller(strlit "new_roots")roots ->w2n cache+88<=w2n roots ->YzO cache roots(YFE cache)caller ->YN p(strlit "htab_set")args ->lreach replay en p caller ->Yp4 en ws hi caller ->QJ.entry_call caller(strlit "htab_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(r,t) ->Yaf r ->YzO cache roots(YFE cache)t/\Yp4 en ws hi t.
Proof.
intros M B Scope Low Enough Older Items Cache Roots Order Pair Here At Prior Enter Run Flow.
pose proof(path_mapped _ _ _ _ M Scope)as Me.
pose proof(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _ At))as Actual.
destruct(YcD caller t(strlit "htab_set")args pc ls rt r(YP _ _(proj1 M)_ _ Actual)ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(In:List.In p(List.filter replay_setter_site(subs replay))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
rewrite YdvL in In;destruct In as[<-|[<-|[<-|[]]]];destruct Here as[_<-].
- destruct(YduG start caller t cache roots(YFE cache)(strlit "cache")(Var Local(strlit "addr"))(Const(n2w 1))pc ls rt ret
M B Actual(or_introl eq_refl)Cache Pair(fun key V=>YdsJ false en caller cache key Me At V(fun x Site=>Items _ x(or_intror eq_refl)Site))Enter Run)as(New&Words).
exact(conj New(YdvN en caller t ws hi cache roots Low Enough Older Prior New Words)).
- destruct(YduG start caller t roots cache(YFE cache)(strlit "new_roots")(Var Local(strlit "addr"))(Var Local(strlit "root"))pc ls rt ret
M B Actual(or_intror eq_refl)Roots(YdtO _ _ _ _ Pair)ltac:(intros key V;pose proof(YdsJ true en caller cache key Me At V(fun x Site=>Items _ x(or_intror eq_refl)Site));lia)Enter Run)as(New&Words).
pose proof(YdtO _ _ _ _ New)as PairT;exact(conj PairT(YdvN en caller t ws hi cache roots Low Enough Older Prior PairT Words)).
- destruct(YduG start caller t cache roots(YFE cache)(strlit "cache")(RField 1(Var Local(strlit "s2")))(Const(n2w 1))pc ls rt ret
M B Actual(or_introl eq_refl)Cache Pair(fun key V=>YdsO en caller cache key Me At V(fun x Site=>Items _ x(or_introl eq_refl)Site))Enter Run)as(New&Words).
exact(conj New(YdvN en caller t ws hi cache roots Low Enough Older Prior New Words)).
Qed.
Theorem YdvP {F}(start en:state 64 F)cache ws hi:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->YdtU en cache ->YdvM en cache ->forall p args,YN p(strlit "htab_set")args ->Yhn replay en(Yp4 en ws hi)p(strlit "htab_set")args.
Proof.
intros M B Scope Low Enough Older Items Tables p args Here caller pc ls rt r t At Prior Enter Run Flow.
destruct(Tables p caller args At Here)as(roots&Cache&Roots&Order&Pair).
exact(proj2(YdvO start en caller t cache ws hi roots p args pc ls rt r M B Scope Low Enough Older(fun q x It Reach _=>Items q x It Reach)Cache Roots Order Pair Here At Prior Enter Run Flow)).
Qed.
End Qao5.
Module Qao6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qanz Qao1 Qao5 Qao4 Qao3 Qeq.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition YdvQ {F}(en:state 64 F)cache roots upper hi(s:state 64 F):=YzO cache roots(YFE cache)s/\Yp4 en upper hi s.
Theorem YdvR {F}(start en copied gate:state 64 F)cache roots upper bs row storage hi p args:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->Ybd en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yx row) ->w2n bs+40<=w2n cache ->Yan en bs 32(Yx storage) ->w2n upper<=w2n cache ->Ybd en upper storage ->Yau storage=20 ->88<=hi ->112<=w2n cache ->hi<=w2n(Yx storage) ->lchild replay en YDN copied ->lchild YDN copied YpD gate ->Ya copied(strlit "cache")cache ->Ya gate(strlit "new_roots")roots ->w2n cache+88<=w2n roots ->YN p(strlit "htab_set")args ->YdvJ YpD gate(YdvQ en cache roots upper hi)p(strlit "htab_set")args.
Proof.
intros M B Scope H Al Lim Row Bs Slot Fit Sw Upper Ready Width Hi Enough Floor Copy New Cache Roots Order Here
s pc ls rt ret t At(Pair&Interval)Enter Run History.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(QanN.YLW _ _ _ _ _ _ Second At)as Tail.
pose proof(QanN.YLW _ _ _ _ _ _ First Tail)as All.
assert(Decl:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Lt;destruct Enter as(vs&_&_&Tick);cbn[set_locals dec_clock clock set_clock]in Lt;lia. }
refine(YdvO start en s t cache upper hi roots p args pc ls rt(Some(panSem.Return ret))M B Scope Hi Enough Upper
_(YdiB copied s cache p Cache Tail)(YdtS gate s roots p Roots At)Order Pair Here All Interval Enter Run Logic.I).
intros q x Item Reach Old.
assert(Suffix:lreach YpD gate q x).
{ apply(Ydv7 en copied gate x q Copy New);[destruct Item as[->| ->];discriminate|destruct Item as[->| ->];discriminate|exact Reach]. }
pose proof(proj2(History q x Suffix ltac:(lia)))as Words.
destruct(YdvC en x cache upper bs row storage hi q(path_mapped _ _ _ _ M Scope)H Al Lim Row Bs Slot Fit Sw Upper Ready Floor Item Reach Words)as(Local&Data).
exists storage;exact(conj Local(conj Data Width)).
Qed.
End Qao6.
Module Qao7.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QalI Qnq QT QU Qci QdD QaU Qan5 QQ Qdm Qfb Qab QdT Qaf Qao QJ QaS Qu7 QanA QanO Qaky Qaa QN SiteTracker QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Local Definition YdvS p:=if invokes_name(strlit "encode_account")p
then YdtX(strlit "enc")p||YdtX(strlit "enc2")p
else true.
Local Example replay_account_calls_checked:forallb YdvS(Qci.subs replay_body)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YdvT p key args:YdtX key p=true ->YN p(strlit "encode_account")args ->List.nth_error args 4=Some(Var Local key).
Proof.
destruct p;cbn[YdtX];try discriminate.
lazymatch goal with|-context[match ?ops with _=>_ end] =>destruct ops as[|a[|b[|c[|d[|out[|extra more]]]]]]end;try discriminate.
destruct out;try discriminate;destruct v;try discriminate.
intros Check Here;cbn[YN]in Here;destruct Here as(_& <-).
apply andb_true_iff in Check as(_&Name);apply bool_decide_spec in Name;subst;reflexivity.
all:destruct out;intro Impossible;cbn in Impossible;try discriminate Impossible.
all:match goal with kind:varkind|- _=>destruct kind;discriminate Impossible end.
Qed.
Local Example account_encoder_decl:FLOOKUP Yh(strlit "encode_account")=Some(
[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);
(strlit "code_hash",One);(strlit "out",One)],
(Yi guestFn_encode_account,One)) /\YeH(strlit "encode_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdvU {F}(start en s t:state 64 F)ws lo hi upper p args body ls rt r:mapped start ->reached QG.entry_call start replay_body en ->Yoz start en ws lo hi ->hi<=w2n upper ->YaJ(w2n upper)(globals en) ->lreach replay_body en p s ->YN p(strlit "encode_account")args ->QJ.entry_call s(strlit "encode_account")args body ls rt ->Yp4 en upper hi s ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Yp4 en upper hi t.
Proof.
intros Map Scope Layout Hi Alloc At Here Enter(Heap&Keep)Run Flow.
pose proof(YP _ _(proj1 Map)_ _ Scope)as EntryCode.
pose proof(Yac _ _ _ _ At)as Reach.
pose proof(Yn _ _ _ _ _ _ Scope Reach)as Actual.
pose proof(YP _ _(proj1 Map)_ _ Actual)as Code.
pose proof(Ydsw start s p args Map Actual Here)as HashBinding.
destruct(YcD s t(strlit "encode_account")args body ls rt r
Code(proj2 account_encoder_decl)Enter Run Flow)as(ret& ->).
assert(Mark:invokes_name(strlit "encode_account")p=true).
{ unfold invokes_name;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(proj1(forallb_forall _ _)replay_account_calls_checked p(Qci.lreach_sub _ _ _ _ At))as SiteCheck.
unfold YdvS in SiteCheck;rewrite Mark in SiteCheck.
assert(Site:exists key,(key=strlit "enc" \/key=strlit "enc2") /\YdtX key p=true).
{ apply orb_true_iff in SiteCheck as[First|Second];[exists(strlit "enc")|exists(strlit "enc2")];auto. }
destruct Site as(key&Key&Match).
destruct(Ydtc en s(w2n upper)p key EntryCode Alloc At Key Match)as(out&Out&Low&Extent).
destruct(Ydl s(strlit "encode_account")args body ls rt _ _ _
4%nat(strlit "out")(Var Local key)Code Enter(proj1 account_encoder_decl)eq_refl(YdvT p key args Match Here))as(destination& -> &Eval&Bound).
change(eval s(Var Local key)=Some(ValWord out))in Out.
rewrite Out in Eval;injection Eval as<-.
destruct Layout as(_&_&_&_&HashRoom&_).
assert(Scratch:forall scratch,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch) ->w2n scratch+32<=hi).
{ intros scratch Pointer;rewrite HashBinding in Pointer;pose proof(HashRoom scratch Pointer);lia. }
assert(Width:w2n Yz+134<dimword 64)by(vm_compute;reflexivity).
destruct(Ydl6(set_locals ls(dec_clock s))t out ret Code Bound ltac:(lia)
(fun scratch Pointer=>ltac:(pose proof(Scratch scratch Pointer);lia))Run)as(scratch&Pointer&Globals&Words).
pose proof(Scratch scratch Pointer)as Below.
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Words by(first[left;lia|right;lia]);exact(Keep a L U).
Qed.
End Qao7.
Module Qao8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qani Qalf Qale Qao7 QalI Qu7 QdD Qan Qjg QanA.
Local Example parents:forallb YdmZ(subs YpD)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YdvV {F}(en caller:state 64 F)site xs:lreach YpD en site caller ->YN site(strlit "encode_account")xs ->exists s key a ls rt val t,lreach YpD en(DecCall key One(strlit "alloc")[Const(n2w 128)]site)s/\
QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a ls rt/\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
caller=set_var key val(set_locals(locals s)t) /\List.nth_error xs 4=Some(Var Local key).
Proof.
intros Path Here.
assert(E:YdmU site=Some xs)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(Root:YdmU YpD=None)by reflexivity.
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
pose proof(proj1(forallb_forall _ _)parents p(lreach_sub _ _ _ _ Prior))as Check.
destruct Edge;cbn[YdmZ]in Check;unfold YdmV in Check.
- rewrite E in Check;discriminate.
- rewrite E in Check;discriminate.
- apply andb_true_iff in Check as[_ R];rewrite E in R;discriminate.
- destruct(negb _)in E;apply andb_true_iff in Check as[L R];[rewrite E in L|rewrite E in R];discriminate.
- rewrite E in Check;discriminate.
- discriminate E.
- rewrite E in Check;discriminate.
- rewrite E in Check;apply andb_true_iff in Check as[Binding Arg].
apply YdmX in Binding as(-> & -> & ->).
exists s,key,body,ls,rt,val,u;repeat split;try assumption;now apply YdmY.
Qed.
Theorem YdvW {F}(start en u caller t:state 64 F)cache roots protect ws lo hi p args pc ls rt ret:mapped start ->reached QG.entry_call start(Yi guestFn_compute_state_root)en ->Yoz start en ws lo hi ->hi<=w2n cache ->w2n cache<=w2n roots ->lreach(Yi guestFn_compute_state_root)en YpD u ->lreach YpD u p caller ->YN p(strlit "encode_account")args ->QJ.entry_call caller(strlit "encode_account")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach YpD u q prior ->clock t<clock prior ->YzO cache roots protect prior) ->YzO cache roots protect t.
Proof.
intros M Scope Layout Early Order Begin At Here Enter Run History.
pose proof(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _(QanN.YLW _ _ _ _ _ _ Begin At)))as Actual.
pose proof(Ydsw start caller p args M Actual Here)as Hash.
pose proof(YP _ _(proj1 M)_ _ Actual)as C.
destruct(YdvV u caller p args At Here)as(s&key&a&als&art&val&mid&Parent&Alloc&Returns& -> &Operand).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Scope(Yac _ _ _ _(QanN.YLW _ _ _ _ _ _ Begin Parent))))as Cs.
pose proof Alloc as(_&_&_&Time).
assert(Lt:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in*;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(Ydl s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.Qale.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(YdU(set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp&Ptr&Grow&Limit& -> &Mem&Glob).
set(bound:=set_var key(ValWord hp)(set_locals(locals s)mid))in*.
destruct(Ydl bound _ args pc ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.Qale.account_decl eq_refl Operand)as(dst& -> &Ev&Dst).
change(FLOOKUP(locals s|+ (key,ValWord hp))key=Some(ValWord dst))in Ev.
rewrite FLOOKUP_UPDATE in Ev;destruct(decide(key=key));[injection Ev as<-|contradiction].
destruct(evaluate_invariants _ _ _ _ Returns)as(D&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D2&_&Byte2&_).
apply(YduN s t cache roots protect Order Own ltac:(etransitivity;[exact D2|exact D])ltac:(etransitivity;[exact Byte2|exact Byte])).
intros top H Lim Bound;unfold Yo in H;change(Yo s hp)in Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct Layout as(_&_&_&_&HashRoom&_).
assert(Small:forall ptr,FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord ptr) ->w2n ptr+32<=w2n cache).
{ intros ptr V;rewrite Hash in V;pose proof(HashRoom ptr V);lia. }
assert(Width:w2n Yz+134<dimword 64)by(vm_compute;reflexivity).
destruct(Ydl6(set_locals ls(dec_clock bound))t top ret C Dst ltac:(lia)ltac:(intros ptr V;pose proof(Small ptr V);pose proof(w2n_lt cache);lia)Run)as(buf&Buf&Globals&Words).
split.
- exists(Yab top(n2w 128));split.
+unfold Yo;rewrite Globals;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yab top(n2w 128))));rewrite Glob,FLOOKUP_UPDATE;reflexivity.
+split;[pose proof(Grow Lim);lia|exact Limit].
- intros w Above Below;rewrite Words by(first[left;lia|right;pose proof(Small buf Buf);lia]).
exact(f_equal(fun m=>m w)Mem).
Qed.
End Qao8.
Module Qao9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qd0 QT QU Qdm QaU Qnq Qa84 Qpm Qci QdI Qan5 QQ Qfb Qbb Qab QdT Qao QJ QaS QanO Qaky QN SiteTracker QqX Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Local Lemma YdvX args:In args(allcalls(strlit "memcpy")replay_body) ->exists src len,args=[Var Local(strlit "enc");src;len].
Proof.
assert(Calls:allcalls(strlit "memcpy")replay_body=
[[Var Local(strlit "enc");Op asm.Add[Var Local(strlit "vbuf");Const(n2w 40)];Var Local(strlit "w")]])by(vm_compute;reflexivity).
rewrite Calls;intros[<-|[]];do 2 eexists;reflexivity.
Qed.
Theorem YdvY {F}(en s t:state 64 F)ws hi p args body ls rt r:mapped en ->YaJ(w2n ws)(globals en) ->lreach replay_body en p s ->YN p(strlit "memcpy")args ->entry_call s(strlit "memcpy")args body ls rt ->Yp4 en ws hi s ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Yp4 en ws hi t.
Proof.
intros Map Alloc At Here Enter(Heap&Keep)Run Flow.
pose proof(path_mapped _ _ _ _ Map(Yac _ _ _ _ At))as SiteMap.
destruct(YcD s t(strlit "memcpy")args body ls rt r(proj1 SiteMap)ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
destruct(YdvX args(YfF _ _ _ _ _ _ At Here))as(src&len& ->).
assert(Mark:YdtW p=true).
{ unfold YdtW,invokes_name;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ydtb en s(w2n ws)p(proj1 Map)Alloc At Mark)as(base&Buffer&Low&Extent).
destruct(Ydl s(strlit "memcpy")[Var Local(strlit "enc");src;len]body ls rt _ _ _ 0%nat(strlit "dst")(Var Local(strlit "enc"))(proj1 SiteMap)Enter YdOK eq_refl eq_refl)as(dst& -> &Addr&Destination).
change(eval s(Var Local(strlit "enc"))=Some(ValWord base))in Buffer.
rewrite Buffer in Addr;injection Addr as<-.
destruct(Ydl s(strlit "memcpy")[Var Local(strlit "enc");src;len]_ ls rt _ _ _ 2%nat(strlit "n")len(proj1 SiteMap)Enter YdOK eq_refl eq_refl)as(count&_&_&Length).
set(z:=set_locals ls(dec_clock s))in*.
change(mapped z)in SiteMap.
assert(Frontier:YWl base+32<dimword 64).
{ unfold YWl;pose proof(w2n_lt Yz).
assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Limit:w2n Yz+32<dimword 64)by(vm_compute;reflexivity).
lia. }
pose proof(YbGw z t base count ret SiteMap Destination Length ltac:(lia)Run)as Fits.
assert(Length':Ya z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Length).
pose proof(YXF z t base(w2n count)ret Destination Length' ltac:(lia)ltac:(lia)Run)as Outside.
pose proof(YNT z t _(proj1 SiteMap)Run)as Globals.
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
End Qao9.
Module QaoA.
Import QqX QdI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qani QamL Qao8 Qalg Qeq Qale Qa84 Qpm Qao9 Qdm Qbb QaU.
Local Definition invoke(f:funname)(p:prog 64):=match p with Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Local Definition allocate(p:prog 64):=match p with DecCall _ _ _[Const n]_=>bool_decide(n=n2w 40)|_=>false end.
Local Example copy_shape:inside_mark allocate(invoke(strlit "memcpy"))YpD=true/\
List.filter allocate(subs YpD)=[ProofBatch0064.QamL.alloc_site].
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YdvZ {F}(en caller:state 64 F)site xs:lreach YpD en site caller ->YN site(strlit "memcpy")xs ->exists s a als art val mid,lreach YpD en ProofBatch0064.QamL.alloc_site s/\
QJ.entry_call s(strlit "alloc")[Const(n2w 40)]a als art/\
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),mid) /\
caller=set_var(strlit "enc")val(set_locals(locals s)mid) /\xs=ProofBatch0064.QamL.copy_args.
Proof.
intros Path Here.
assert(Mark:invoke(strlit "memcpy")site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(Y1H _ _ _ en caller site(proj1 copy_shape)Path Mark)as(q&s&M&Parent&Tail).
assert(In:List.In q(List.filter allocate(subs YpD)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Parent)|exact M]).
rewrite(proj2 copy_shape)in In;destruct In as[<-|[]].
destruct(lreach_first _ _ _ _ Tail)as[(-> &_)|(k&v&Edge&Route)];[discriminate(proj1 Here)|].
inversion Edge;subst;destruct(lreach_seq _ _ _ _ _ Route)as[(-> &_)|[At|(w&_&At)]];[contradiction| |].
- destruct(YFC _ _ _ _ _ _ At)as(-> & ->);destruct Here as[_ ->];do 6 eexists;repeat split;eassumption.
- pose proof(lreach_plain _ _ _ _ _ _ At)as ->;discriminate(proj1 Here).
Qed.
Theorem Ydva {F}(u caller t:state 64 F)cache roots protect p args pc ls rt ret:mapped u ->w2n cache<=w2n roots ->lreach YpD u p caller ->YN p(strlit "memcpy")args ->QJ.entry_call caller(strlit "memcpy")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach YpD u q prior ->clock t<clock prior ->YzO cache roots protect prior) ->YzO cache roots protect t.
Proof.
intros M Order At Here Enter Run History.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mc.
destruct(YdvZ u caller p args At Here)as(s&a&als&art&val&mid&Parent&Alloc&Returns& -> & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Parent))as Ms.
pose proof Alloc as(_&_&_&Time).
assert(Lt:clock t<clock s)by(pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in*;lia).
pose proof(History _ s Parent Lt)as Own.
destruct(Ydl s _ _ a als art _ _ _ 0%nat _ _(proj1 Ms)Alloc ProofBatch0064.Qale.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 40))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(YdU(set_locals als(dec_clock s))mid _ val(proj1 Ms)Narg Returns)as(hp&Ptr&Grow&Limit& -> &Mem&Glob).
set(bound:=set_var(strlit "enc")(ValWord hp)(set_locals(locals s)mid))in*.
destruct(Ydl bound _ _ pc ls rt _ _ _ 0%nat _ _(proj1 Mc)Enter YdOK eq_refl eq_refl)as(dst& -> &Ev&Dst).
change(FLOOKUP(locals s|+ (strlit "enc",ValWord hp))(strlit "enc")=Some(ValWord dst))in Ev;rewrite FLOOKUP_UPDATE in Ev;cbn in Ev;injection Ev as<-.
destruct(Ydl bound _ _ _ ls rt _ _ _ 2%nat _ _(proj1 Mc)Enter YdOK eq_refl eq_refl)as(count&_&_&Len).
destruct(evaluate_invariants _ _ _ _ Returns)as(D&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D2&_&Byte2&_).
apply(YduN s t cache roots protect Order Own ltac:(etransitivity;[exact D2|exact D])ltac:(etransitivity;[exact Byte2|exact Byte])).
intros top H Lim Bound;unfold Yo in H;change(Yo s hp)in Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
set(z:=set_locals ls(dec_clock bound))in*.
assert(Frontier:YWl top+32<dimword 64).
{ unfold YWl;assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Max:w2n Yz+32<dimword 64)by(vm_compute;reflexivity);lia. }
pose proof(YbGw z t top count ret Mc Dst Len ltac:(lia)Run)as Fits.
assert(Length:Ya z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Len).
pose proof(YXF z t top(w2n count)ret Dst Length ltac:(lia)ltac:(lia)Run)as Words.
pose proof(YNT z t _(proj1 Mc)Run)as Globals.
split.
- exists(Yab top(n2w 40));split.
+unfold Yo;rewrite Globals;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yab top(n2w 40))));rewrite Glob,FLOOKUP_UPDATE;reflexivity.
+split;[pose proof(Grow Lim);lia|exact Limit].
- intros w Above Below;rewrite Words by(left;lia);exact(f_equal(fun m=>m w)Mem).
Qed.
End QaoA.
Module QaoB.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qani Qao4 Qanh Qu7 QdD Qvu QbG QbE Qai Qan Qao8 QaoA QamX QamT Qam.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition Ydvb f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["u256_to_be_min";"rlp_encode_bytes";"mpt_set";"mpt_root"]).
Local Lemma Ydvc f:YdvI f=true ->YduK f=true \/f=strlit "mpt_from_witness" \/f=strlit "encode_account" \/f=strlit "memcpy" \/Ydvb f=true.
Proof.
intros Check;pose proof Check as Family;unfold YdvI in Family;apply Bool.andb_true_iff in Family as[Family _].
unfold YdiP in Family;apply existsb_exists in Family as(n&In&E);apply bool_decide_spec in E;subst f.
cbn[List.map]in In;repeat(destruct In as[<-|In];[vm_compute in Check|- *;intuition discriminate|]);contradiction.
Qed.
Theorem Ydvd {F}(start en u:state 64 F)cache roots ws lo hi:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->Yoz start en ws lo hi ->hi<=w2n cache ->lreach replay en YpD u ->w2n cache+88<=w2n roots ->forall p f args,Ydvb f=false ->YdvI f=true ->YN p f args ->YdvJ YpD u(YzO cache roots(YFE cache))p f args.
Proof.
intros M B Constants P S En Layout Early Begin Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ En(Yac _ _ _ _ Begin)))as Mu.
intros p f args Other Family Here;destruct(Ydvc f Family)as[Reader|[Constructor|[Encode|[MemCopy|Writer]]]].
5:congruence.
4:{ subst f;intros s pc ls rt ret t Site Own Enter Run History.
exact(Ydva u s t cache roots(YFE cache)p args pc ls rt ret Mu ltac:(lia)Site Here Enter Run History). }
3:{ subst f;intros s pc ls rt ret t Site Own Enter Run History.
exact(YdvW start en u s t cache roots(YFE cache)ws lo hi p args pc ls rt ret M En Layout Early ltac:(lia)Begin Site Here Enter Run History). }
2:{ subst f;intros s pc ls rt ret t Site Own Enter Run _.
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _(QanN.YLW _ _ _ _ _ _ Begin Site)))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.QamX.Ydpp start s p args 0 M B P S Actual(N.le_0_l _)Here)as(hp&fp&sp&Ptr&Ord).
destruct Enter as(vs&_&Lookup&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.QamX.witness_constructor_decl)Lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YduN s t cache roots(YFE cache)ltac:(lia)Own D Byte).
intros top Hp Cap Bound;unfold Yo in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
destruct(Ydpb(set_locals ls(dec_clock s))t hp fp sp ret Ms Ptr Ord Run)as(Ht&Words).
split;[exact Ht|intros a Lo Hi;apply Words;[|exact Hi]].
destruct Layout as(Floor&_);change(w2n YG)with 2701132496 in Floor;lia. }
intros s pc ls rt ret t Site Own Enter Run _.
destruct Layout as(Floor&_&_&Nib&_).
apply(YduP start s t cache roots(YFE cache)p f args pc ls rt ret M B Constants P S ltac:(lia)ltac:(intros ptr Found;pose proof(Nib ptr Found);lia)ltac:(lia)Reader(Yn _ _ _ _ _ _ En(Yac _ _ _ _(QanN.YLW _ _ _ _ _ _ Begin Site)))Here Own Enter Run).
Qed.
Theorem Ydve {F}(start en u:state 64 F)cache roots ws lo hi:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->Yoz start en ws lo hi ->hi<=w2n cache ->lreach replay en YpD u ->w2n cache+88<=w2n roots ->
(forall p f args,Ydvb f=true ->YN p f args ->YdvJ YpD u(YzO cache roots(YFE cache))p f args) ->forall p f args,YdvI f=true ->YN p f args ->YdvJ YpD u(YzO cache roots(YFE cache))p f args.
Proof.
intros M B Constants P S En Layout Early Begin Order Writers p f args Family Here.
destruct(Ydvb f)eqn:Kind;[exact(Writers p f args Kind Here)|exact(Ydvd start en u cache roots ws lo hi M B Constants P S En Layout Early Begin Order p f args Kind Family Here)].
Qed.
Theorem Ydvf {F}(start en caller:state 64 F)cache row bs ws lo hi q:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->YaP en cache row ->Yau row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yx row) ->Yoz start en ws lo hi ->hi<=w2n cache ->YdtU en cache ->
(forall u roots p f args,lreach replay en YpD u ->Ya u(strlit "new_roots")roots ->Ydvb f=true ->YN p f args ->YdvJ YpD u(YzO cache roots(YFE cache))p f args) ->q<>replay ->q<>YDN ->lreach replay en q caller ->exists roots,Ya caller(strlit "cache")cache/\Ya caller(strlit "new_roots")roots/\
w2n cache+88<=w2n roots/\YzO cache roots(YFE cache)caller.
Proof.
intros M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items Writers D1 D2 At.
destruct(YdtT en caller cache row bs q(path_mapped _ _ _ _ M En)H Al Lim Row Size Bs Slot D1 D2 At)as(copied&u&roots&Copy&Root&C&R&Order&Mu&Init&Tail).
pose proof(QanN.YLW _ _ _ _ _ _ Copy Root)as Begin.
exists roots;split;[exact(YdiB copied caller cache _ C(QanN.YLW _ _ _ _ _ _ Root Tail))|split;[exact(YdtS u caller roots _ R Tail)|split;[exact Order|]]].
eapply(YdvK start en copied u cache roots(YFE cache)M B En Copy Root C R ltac:(lia)Init Items);[|exact Tail].
exact(Ydve start en u cache roots ws lo hi M B Constants P S En Layout Early Begin Order(fun p f args Mark Here=>Writers u roots p f args Begin R Mark Here)).
Qed.
End QaoB.
Module QaoC.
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
Import QanO Qan5 Qaky SiteTracker Qd0 Qua Q7q QPU Qbb Qdm Qao QJ Qaf Qab Qae Qad QaS QQ QT QN QU QbB QZ QIV.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Local Definition Ydvg off:exp 64:=Op asm.Add[Var Local(strlit "vbuf");Const(n2w off)].
Local Lemma Ydvh {F}(s:state 64 F)base off:Ya s(strlit "vbuf")base ->eval s(Ydvg off)=Some(ValWord(base+n2w off)%w).
Proof.
intro Buffer;cbn[Ydvg eval OPT_MMAP];rewrite Buffer.
change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Local Definition Ydvi:exp 64:=Op asm.Add[Var Local(strlit "vbuf");Const(n2w 8);Const(n2w 32)].
Local Lemma Ydvj {F}(s:state 64 F)base:Ya s(strlit "vbuf")base ->eval s Ydvi=Some(ValWord(base+n2w 40)%w).
Proof.
intro Buffer;cbn[Ydvi eval OPT_MMAP];rewrite Buffer.
change(Some(ValWord(base+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord(base+n2w 40)%w)).
rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Local Example replay_value_destinations:
(forall args,In args(allcalls(strlit "u256_to_be_min")replay_body) ->exists v,args=[v;Ydvg 8]) /\
(forall args,In args(allcalls(strlit "rlp_encode_bytes")replay_body) ->exists n,args=[Ydvi;Ydvg 8;n]).
Proof.
assert(Scalar:allcalls(strlit "u256_to_be_min")replay_body=[[Var Local(strlit "v");Ydvg 8]])by(vm_compute;reflexivity).
assert(String:allcalls(strlit "rlp_encode_bytes")replay_body=[[Ydvi;Ydvg 8;Var Local(strlit "n")]])by(vm_compute;reflexivity).
split;intros args Present.
- rewrite Scalar in Present;destruct Present as[<-|[]];eexists;reflexivity.
- rewrite String in Present;destruct Present as[<-|[]];eexists;reflexivity.
Qed.
Theorem Ydvk {F}(en s t:state 64 F)ws hi p args body ls sh ret:mapped en ->YaJ(w2n ws)(globals en) ->lreach replay_body en p s ->YN p(strlit "u256_to_be_min")args ->entry_call s(strlit "u256_to_be_min")args body ls sh ->Yp4 en ws hi s ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->Yp4 en ws hi t.
Proof.
intros Map Alloc At Here(values&Values&Lookup&_) (Heap&Keep)Run.
pose proof(YP _ _(proj1 Map)_ _(Yac _ _ _ _ At))as Code.
destruct(proj1 replay_value_destinations args(YfF _ _ _ _ _ _ At Here))as(value& ->).
assert(Mark:YdtV p=true).
{ unfold YdtV;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ydta en s(w2n ws)p(proj1 Map)Alloc At Mark)as(base&Buffer&Low&Extent).
cbn[OPT_MMAP]in Values;rewrite(Ydvh s base 8 Buffer)in Values.
destruct(eval s value)as[val|]in Values;[injection Values as<-|discriminate Values].
assert(Decl:FLOOKUP Yh(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],
(Yi guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
set(dst:=(base+n2w 8)%w)in*.
assert(Destination:Ya(set_locals(FEMPTY|+ (strlit "a",val) |+ (strlit "out",ValWord dst))(dec_clock s))(strlit "out")dst).
{ unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fit:w2n dst=w2n base+8).
{ unfold dst;apply Yq;pose proof(w2n_lt Yz);lia. }
lazymatch type of Run with evaluate(_,?z)=_=>set(entry:=z)in*end.
destruct(YbEA entry t dst ret Code Destination
ltac:(pose proof(w2n_lt Yz);lia)Run)as(length&Word&Bnd&Globals&Outside).
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
Theorem Ydvl {F}(en s t:state 64 F)ws hi p args body ls sh ret:mapped en ->YaJ(w2n ws)(globals en) ->lreach replay_body en p s ->YN p(strlit "rlp_encode_bytes")args ->entry_call s(strlit "rlp_encode_bytes")args body ls sh ->Yp4 en ws hi s ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->Yp4 en ws hi t.
Proof.
intros Map Alloc At Here(values&Values&Lookup&_) (Heap&Keep)Run.
pose proof(path_mapped _ _ _ _ Map(Yac _ _ _ _ At))as M.
destruct(proj2 replay_value_destinations args(YfF _ _ _ _ _ _ At Here))as(n& ->).
assert(Mark:YdtV p=true).
{ unfold YdtV;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ydta en s(w2n ws)p(proj1 Map)Alloc At Mark)as(base&Buffer&Low&Extent).
cbn[OPT_MMAP]in Values;rewrite(Ydvj s base Buffer),(Ydvh s base 8 Buffer)in Values.
destruct(eval s n)as[val|]in Values;[injection Values as<-|discriminate Values].
assert(Decl:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],
(Yi guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Decl in Lookup.
destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
apply andb_true_iff in Shape as(_&Tests);apply bool_decide_spec in Tests;cbn[List.map]in Tests.
destruct(YdLs _ _ _ _ Tests)as(a&as0&Eq&_&Tail);injection Eq as<- <-.
destruct(YdLs _ _ _ _ Tail)as(b&bs0&Eq' &_&Rest);injection Eq' as<- <-.
destruct(YdLs _ _ _ _ Rest)as(c&cs0&Eq'' &LengthShape&_);injection Eq'' as<- <-.
cbn[snd]in LengthShape;destruct(Yfh val(eq_sym LengthShape))as(length& ->).
lazymatch type of Run with evaluate(_,?z)=_=>set(entry:=z)in*end.
set(dst:=(base+n2w 40)%w)in*.
assert(Destination:Ya entry(strlit "dst")dst).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Length:Ya entry(strlit "n")length).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Fit:w2n dst=w2n base+40).
{ unfold dst;apply Yq;pose proof(w2n_lt Yz);lia. }
assert(Room:w2n Yz+128<dimword 64)by(vm_compute;reflexivity).
destruct(YbHH entry t dst length ret M Destination Length ltac:(lia)Run)as(bytes&Positive&Width&Value&Globals&Outside).
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
End QaoC.
Module QaoD.
Import Qd0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoC QanO QamK Qua Q7q QZ.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition Ydvm f:=bool_decide(f=strlit "u256_to_be_min") ||bool_decide(f=strlit "rlp_encode_bytes").
Local Example Ydvn:FLOOKUP Yh(strlit "u256_to_be_min")=Some(
[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yi guestFn_u256_to_be_min,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example Ydkb:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some(
[(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_rlp_encode_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ydvo {F}(en s t:state 64 F)base p f args pc ls rt ret:mapped en ->lreach replay en p s ->Ydvm f=true ->YN p f args ->Ya s(strlit "vbuf")base ->w2n base+96<=w2n Yz ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M At Writer Here Buf Room Enter Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Ms.
assert(Width:w2n Yz+168<dimword 64)by(vm_compute;reflexivity).
unfold Ydvm in Writer;apply orb_true_iff in Writer as[N|N];apply bool_decide_spec in N;subst f.
- destruct(proj1 QaoC.replay_value_destinations args(YfF _ _ _ _ _ _ At Here))as(value& ->).
destruct(Ydl s _ _ pc ls rt _ _ _ 1%nat _ _(proj1 Ms)Enter Ydvn eq_refl eq_refl)as(dst& -> &E&D).
rewrite(QaoC.Ydvh s base 8 Buf)in E;injection E as<-.
pose proof(Yq base 8 ltac:(lia))as Fit.
destruct(YbEA(set_locals ls(dec_clock s))t _ ret(proj1 Ms)D ltac:(lia)Run)as(n&Val&Range&Globals&Words).
split;[exact Globals|intros a Bound;apply Words;left;lia].
- destruct(proj2 QaoC.replay_value_destinations args(YfF _ _ _ _ _ _ At Here))as(n& ->).
destruct(Ydl s _ _ pc ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter Ydkb eq_refl eq_refl)as(dst& -> &E&D).
rewrite(QaoC.Ydvj s base Buf)in E;injection E as<-.
destruct(Ydl s _ _ _ ls rt _ _ _ 2%nat _ _(proj1 Ms)Enter Ydkb eq_refl eq_refl)as(count&_&_&Len).
pose proof(Yq base 40 ltac:(lia))as Fit.
destruct(YbHH(set_locals ls(dec_clock s))t _ count ret Ms D Len ltac:(lia)Run)as(bytes&Pos&End&Val&Globals&Words).
split;[exact Globals|intros a Bound;apply Words;left;lia].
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qani Qakm.
 
Definition Ydvp {F} primary secondary(protect:word 64->Prop)fence(s:state 64 F):Prop:=exists r peer,Yx r=primary/\Yx peer=secondary/\Yau r=20/\Yau peer=20/\
YaP s fence r/\YaP s fence peer/\Yaw(YZ peer)r/\
forall a,protect a ->YdhX fence r a/\YdhX fence peer a.
Definition YF5 {F} primary secondary protect fence(s:state 64 F):=YaJ(w2n fence)(globals s) /\Ydvp primary secondary protect fence s.
Lemma Ydvq {F} primary secondary protect fence(s:state 64 F):Yo s fence ->YzO primary secondary protect s ->YF5 primary secondary protect fence s.
Proof.
intros Hp(hp&a&b&H&L&Rest);unfold Yo in Hp,H;rewrite Hp in H;injection H as<-.
split;[exists fence;exact(conj Hp(conj(N.le_refl _)L))|exists a,b;exact Rest].
Qed.
Lemma Ydvr {F} primary secondary protect fence(s:state 64 F):YF5 primary secondary protect fence s ->YzO primary secondary protect s.
Proof.
intros((top&H&Grow&Limit) &a&b&A&B&X&Y&R&Q&Apart&P).
exists top,a,b;split;[exact H|split;[exact Limit|split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[exact(YdhZ _ fence top _ R Grow)|split;[exact(YdhZ _ fence top _ Q Grow)|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply YdtP;eassumption.
Qed.
Lemma Ydvs {F} primary secondary protect fence(s t:state 64 F):Ydvp primary secondary protect fence s ->memaddrs t=memaddrs s ->be t=be s ->
(forall r,YaP s fence r ->(Yx r=primary \/Yx r=secondary) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a) ->Ydvp primary secondary protect fence t.
Proof.
intros(a&b&A&B&X&Y&R&Q&Apart&P)D Byte Frame.
exists a,b;split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[|split;[|exact(conj Apart P)]]]]]].
- exact(Yeq s t fence a R D Byte(Frame a R(or_introl A))).
- exact(Yeq s t fence b Q D Byte(Frame b Q(or_intror B))).
Qed.
Lemma Ydvt {F} primary secondary protect fence(s t:state 64 F):YF5 primary secondary protect fence s ->YaJ(w2n fence)(globals t) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->YF5 primary secondary protect fence t.
Proof.
intros(_&R)H D B Keep;split;[exact H|apply(Ydvs _ _ _ _ s t R D B)].
intros row Rdy Eq base size addr Seg Cell;apply Keep;exact(proj2(YduM s fence row base size addr(proj1 Rdy)Seg Cell)).
Qed.
Lemma Ydvu {F} primary secondary protect fence(s t:state 64 F):Yl t=Yl s ->YF5 primary secondary protect fence s ->YF5 primary secondary protect fence t.
Proof.
intros E Own;apply(Ydvt _ _ _ _ s t Own).
- rewrite(f_equal(@globals 64 F)E:globals t=globals s);exact(proj1 Own).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros a _;exact(f_equal(fun z=>memory z a)E).
Qed.
End QaoE.
Module QaoF.
Import SiteTracker Qad QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QcG Qco Qmd QbL Qfl QfE Qao QaS QJ Qaf QN QT Qdm.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import lemmas.
Import Parameters.
Import QamP Qan6 Qao9 Qan5 QanO Qd0 Qci QqX Qa84 QdI Qnq Qab Qpm QQ.
Local Abbreviation replay_body:=Ytz.
Local Example pass_heap_checks:YjY[]replay_body=true/\Yhm replay_body=true/\
excludes_site Yl1 Ymb replay_body=true/\
List.forallb(YaG Ydsh writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydvv {F}(en s:state 64 F)floor p:code en=Yh ->YaJ floor(globals en) ->reached replay_body en p s ->Ydsh p=true ->YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct pass_heap_checks as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached replay_body en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Ynf replay_body en floor Code NoReset Ydsh
Table Marks Pure Alloc p s Site Observer).
Qed.
Theorem Ydvw {F}(en caller t:state 64 F)(fence:word 64)p args pc ls rt ret:mapped en ->YaJ(w2n fence)(globals en) ->lreach Ytz en p caller ->YN p(strlit "memcpy")args ->QJ.entry_call caller(strlit "memcpy")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->globals t=globals caller/\forall a,w2n a+8<=w2n fence ->memory t a=memory caller a.
Proof.
intros M H At Here Enter Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mc.
assert(Mark:YdtW p=true)by(unfold YdtW,invokes_name;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(Placed:YN0 caller(strlit "enc")40(w2n fence)).
{ apply(Ydsg Ytz en(strlit "enc")40(w2n fence)YdtW p caller(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity));[|exact At|exact Mark].
intros q s Site;destruct q;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(Ydvv en s(w2n fence)_(proj1 M)H(Yac _ _ _ _ Site)_);vm_compute;reflexivity. }
destruct Placed as(base&Buf&Low&Extent).
assert(Args:List.nth_error args 0=Some(Var Local(strlit "enc"))).
{ pose proof(YfF _ _ _ _ _ _ At Here)as Seen.
let xs:=eval vm_compute in(allcalls(strlit "memcpy")Ytz)in change(List.In args xs)in Seen.
destruct Seen as[<-|[]];reflexivity. }
destruct(Ydl caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Mc)Enter YdOK eq_refl Args)as(dst& -> &E&D).
change(Ya caller(strlit "enc")dst)in E;unfold Ya in E,Buf;rewrite Buf in E;injection E as<-.
pose proof(YfF _ _ _ _ _ _ At Here)as Seen.
let xs:=eval vm_compute in(allcalls(strlit "memcpy")Ytz)in change(List.In args xs)in Seen.
destruct Seen as[<-|[]].
destruct(Ydl caller _ _ _ ls rt _ _ _ 2%nat _ _(proj1 Mc)Enter YdOK eq_refl eq_refl)as(count&_&_&Len).
set(z:=set_locals ls(dec_clock caller))in*.
assert(Frontier:YWl base+32<dimword 64).
{ unfold YWl;assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Max:w2n Yz+32<dimword 64)by(vm_compute;reflexivity);lia. }
pose proof(YbGw z t base count ret Mc D Len ltac:(lia)Run)as Fits.
assert(Length:Ya z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Len).
pose proof(YXF z t base(w2n count)ret D Length ltac:(lia)ltac:(lia)Run)as Words.
split;[exact(YNT z t _(proj1 Mc)Run)|intros a Bound;apply Words;left;lia].
Qed.
End QaoF.
Module QaoG.
Import Qd0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoD QamP QaoE QaoF.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition Ydvx f:=Ydif f||Ydvm f||bool_decide(f=strlit "alloc")||bool_decide(f=strlit "memcpy")||bool_decide(f=strlit "mpt_set").
Local Example checked_storage_calls:normal_region_check(YdtL Ydvx)Ydvx Ytz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydvy {F}(en u:state 64 F)cache roots protect buf:mapped en ->lreach replay en Ytz u ->Ya u(strlit "vbuf")buf ->w2n buf+96<=w2n Yz ->YF5 cache roots protect buf u ->
(forall p args,YN p(strlit "mpt_set")args ->YdtM Ytz u(YF5 cache roots protect buf)p(strlit "mpt_set")args) ->forall q caller,lreach Ytz u q caller ->YF5 cache roots protect buf caller.
Proof.
intros M Loop Buf Room Init Trie.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Loop))as Mu.
apply(YdtN Ytz u _ Ydvx checked_storage_calls);[exact(Ydvu _ _ _ _)| |exact Init].
intros p f args Family Here s pc ls rt ret t At Own Enter Run.
pose proof(QanN.YLW _ _ _ _ _ _ Loop At)as Route.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Ms.
destruct(Ydif f)eqn:Read.
{ destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup;apply(Ydvu _ _ _ _ s t);
[exact(ProofBatch0063.Qal3.Ydii f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Run)|exact Own]. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(Ydvm f)eqn:Encoder.
{ assert(HereBuf:Ya s(strlit "vbuf")buf).
{ unfold Ya;rewrite(YiR(strlit "vbuf")Ytz u p s(proj1(proj2(proj2 ProofBatch0064.QamP.pass_checked)))At);exact Buf. }
destruct(Ydvo en s t buf p f args pc ls rt ret M Route Encoder Here HereBuf Room Enter Run)as(G&Old).
apply(Ydvt _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old]. }
unfold Ydvx in Family;rewrite Read,Encoder in Family;cbn in Family.
repeat rewrite orb_true_iff in Family.
destruct Family as[[A|C]|T];apply bool_decide_spec in A||apply bool_decide_spec in C||apply bool_decide_spec in T;subst f.
- destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup.
destruct(proj1 Own)as(hp&H&Bound&Lim).
destruct(Ydic s t(strlit "alloc")vs pc ls rt hp ret ltac:(vm_compute;reflexivity)Ms H Lim Lookup Run)as((top&Ptr&Grow&Limit) &Words).
apply(Ydvt _ _ _ _ s t Own);[exists top;split;[exact Ptr|split;lia]|exact D|exact Byte|intros a Fit;apply Words;lia].
- destruct(Ydvw u s t buf p args pc ls rt ret Mu(proj1 Init)At Here Enter Run)as(G&Old).
apply(Ydvt _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old].
- exact(Trie p args Here s pc ls rt ret t At Own Enter Run).
Qed.
End QaoG.
Module QaoH.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoD QamP QamR Qalg Qeq QanO.
Local Definition Ydvz(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "vbuf") &&bool_decide(f=strlit "alloc")|_=>false end.
Local Example Ydw0:inside_mark Ydvz YdtV YpD=true/\
List.filter Ydvz(subs YpD)=[YdpX] /\
List.filter YdtV(subs ProofBatch0064.QamR.YdpU)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydw1 {F}(en caller:state 64 F)p:lreach YpD en p caller ->YdtV p=true ->exists s a als art val t,lreach YpD en YdpX s/\QJ.entry_call s(strlit "alloc")[Const(n2w 96)]a als art/\
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) /\
let loop_start:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals s)t))in
lreach YpD en Ytz loop_start/\lreach Ytz loop_start p caller.
Proof.
intros Site Target.
destruct(Y1H Ydvz YdtV YpD en caller p(proj1 Ydw0)Site Target)as(q&s&Mark&At&Path).
assert(Seen:List.In q(List.filter Ydvz(subs YpD)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 Ydw0))in Seen;destruct Seen as[<-|[]].
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q&v&Edge&From)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Pass;inversion Edge;subst.
do 6 eexists;split;[exact At|split;[eassumption|split;[eassumption|]]].
destruct(lreach_first _ _ _ _ From)as[(-> &_)|(q&st&E&Rest)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ Pass E)as Pair;inversion E;subst.
match goal with Eq:eval _(Const _) =Some _|- _=>cbn[eval]in Eq;injection Eq as<- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Inside|(v&Done&Wrong)]];[discriminate Target| |].
- split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|exact Inside].
- assert(Absent:List.In p(List.filter YdtV(subs ProofBatch0064.QamR.YdpU)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Wrong)|exact Target]).
rewrite(proj2(proj2 Ydw0))in Absent;contradiction.
Qed.
End QaoH.
Module QaoI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoD QaoE QaoG QamP QamR QaoH Qale QaM QanO Qdm Qd0.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Theorem Ydw2 {F}(en u caller t:state 64 F)cache roots protect p f args pc ls rt ret:mapped en ->lreach replay en YpD u ->lreach YpD u p caller ->Ydvm f=true ->YN p f args ->QJ.entry_call caller f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach YpD u q prior ->clock t<clock prior ->YzO cache roots protect prior) ->
(forall fence q args,YN q(strlit "mpt_set")args ->YdtM YpD u(YF5 cache roots protect fence)q(strlit "mpt_set")args) ->YzO cache roots protect t.
Proof.
intros M Begin At Encoder Here Enter Run History Trie.
pose proof(QanN.YLW _ _ _ _ _ _ Begin At)as Route.
assert(Mark:YdtV p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Encoder. }
destruct(Ydw1 u caller p At Mark)as(s&a&als&art&val&mid&Parent&Alloc&Returns&Visit&Tail).
pose proof(YP _ _(proj1 M)_ _(Yac _ _ _ _(QanN.YLW _ _ _ _ _ _ Begin Parent)))as Cs.
pose proof Alloc as(_&_&_&Nz).
assert(Lt:clock t<clock s).
{ pose proof(YaE _ _ _ _(Yac _ _ _ _ Tail));pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in*;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(Ydl s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.Qale.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(YdU(set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp&Ptr&Grow&Limit& -> &Mem&Glob).
change(Yo s hp)in Ptr.
set(beg:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")(ValWord hp)(set_locals(locals s)mid)))in*.
pose proof(Ydvq cache roots protect hp s Ptr Own)as Before.
destruct(proj1 Before)as(old&H&_&Lim);unfold Yo in Ptr;rewrite Ptr in H;injection H as<-.
pose proof(Grow Lim)as Room;change(w2n(n2w 96:word 64))with 96 in Room.
assert(Hp:YaJ(w2n hp)(globals beg)).
{ exists(Yab hp(n2w 96));split;[change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 96))));rewrite Glob,FLOOKUP_UPDATE;reflexivity|split;lia]. }
destruct(evaluate_invariants _ _ _ _ Returns)as(D&_&Byte&_).
assert(Init:YF5 cache roots protect hp beg)by(exact(Ydvt _ _ _ _ s beg Before Hp D Byte(fun w _=>f_equal(fun m=>m w)Mem))).
assert(Buf:Ya beg(strlit "vbuf")hp)by(unfold beg,Ya;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Tables:YF5 cache roots protect hp caller).
{ eapply(Ydvy en beg cache roots protect hp M(QanN.YLW _ _ _ _ _ _ Begin Visit)Buf ltac:(lia)Init);[|exact Tail].
intros q as0 Call st b ls0 rt0 r z Path Current In Exec;exact(Trie hp q as0 Call st b ls0 rt0 r z(QanN.YLW _ _ _ _ _ _ Visit Path)Current In Exec). }
assert(Local:Ya caller(strlit "vbuf")hp)by(unfold Ya;rewrite(YiR(strlit "vbuf")Ytz beg p caller(proj1(proj2(proj2 ProofBatch0064.QamP.pass_checked)))Tail);exact Buf).
destruct(Ydvo en caller t hp p f args pc ls rt ret M Route Encoder Here Local ltac:(lia)Enter Run)as(G&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D2&_&B2&_).
apply(Ydvr _ _ _ hp).
apply(Ydvt _ _ _ _ caller t Tables);[rewrite G;exact(proj1 Tables)|exact D2|exact B2|exact W].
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qani Qao4 Qanh Qu7 QdD Qvu QbG QbE Qai Qan Qao8 QaoA QamX QamT Qam.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QaoB QaoI QaoE QaoD.
Theorem Ydw3 {F}(en:state 64 F)cache:mapped en ->
(forall u roots p f args,lreach replay en YpD u ->Ya u(strlit "new_roots")roots ->
(f=strlit "mpt_set" \/f=strlit "mpt_root") ->YN p f args ->forall fence,YdtM YpD u(YF5 cache roots(YFE cache)fence)p f args) ->forall u roots p f args,lreach replay en YpD u ->Ya u(strlit "new_roots")roots ->Ydvb f=true ->YN p f args ->YdvJ YpD u(YzO cache roots(YFE cache))p f args.
Proof.
intros M Trie.
intros u roots p f args Begin R Family Here s pc ls rt ret t At Own Enter Run History.
assert(Cases:Ydvm f=true \/f=strlit "mpt_set" \/f=strlit "mpt_root").
{ unfold Ydvb in Family;apply existsb_exists in Family as(n&In&E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
repeat(destruct In as[<-|In];[vm_compute;tauto|]);contradiction. }
destruct Cases as[Encoder|Writer].
- apply(Ydw2 en u s t cache roots(YFE cache)p f args pc ls rt ret M
Begin At Encoder Here Enter Run History).
intros fence site operands Call;exact(Trie u roots site _ operands Begin R(or_introl eq_refl)Call fence).
- pose proof Own as(hp&a&b&Ptr&Rest).
apply(Ydvr _ _ _ hp).
exact(Trie u roots p f args Begin R Writer Here hp s pc ls rt ret t At(Ydvq _ _ _ hp s Ptr Own)Enter Run).
Qed.
Theorem Ydw4 {F}(start en caller:state 64 F)cache row bs ws lo hi q:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->YaP en cache row ->Yau row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yx row) ->Yoz start en ws lo hi ->hi<=w2n cache ->YdtU en cache ->
(forall u roots p f args,lreach replay en YpD u ->Ya u(strlit "new_roots")roots ->
(f=strlit "mpt_set" \/f=strlit "mpt_root") ->YN p f args ->forall fence,YdtM YpD u(YF5 cache roots(YFE cache)fence)p f args) ->q<>replay ->q<>YDN ->lreach replay en q caller ->exists roots,Ya caller(strlit "cache")cache/\Ya caller(strlit "new_roots")roots/\
w2n cache+88<=w2n roots/\YzO cache roots(YFE cache)caller.
Proof.
intros M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items Trie.
apply(Ydvf start en caller cache row bs ws lo hi q M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items).
exact(Ydw3 en cache(path_mapped _ _ _ _ M En)Trie).
Qed.
End QaoJ.
Module QaoK.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QQ Qab Qfb Qai QdT Qao QJ QaS QhC Qu7 Qao7 Qal2 QamX Qao9 Qal3 Qaky Qang QaoC Qanh QbE QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Definition Ydw5(f:funname):bool:=List.existsb(fun name=>bool_decide(f=name))(List.map strlit["htab_set";"mpt_set";"mpt_root"]).
Definition Ydw6 {F}(en:state 64 F)ws hi:Prop:=forall p f args,Ydw5 f=true ->YN p f args ->Yhn replay_body en(Yp4 en ws hi)p f args.
Local Lemma Ydw7 f:YdiP f=true ->Ydif f=true \/YdiZ f=true \/f=strlit "mpt_from_witness" \/f=strlit "u256_to_be_min" \/f=strlit "rlp_encode_bytes" \/f=strlit "memcpy" \/f=strlit "encode_account" \/YduK f=true \/Ydw5 f=true.
Proof.
unfold YdiP;intro Family.
apply existsb_exists in Family as(name&Seen&Equal);apply bool_decide_spec in Equal;subst f.
cbn[List.map]in Seen.
repeat(destruct Seen as[<-|Seen];[vm_compute;tauto|]);contradiction.
Qed.
Local Example replay_registry_encoders_quiet:YeH(strlit "u256_to_be_min")=true/\YeH(strlit "rlp_encode_bytes")=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydw8 {F}(start en fin:state 64 F)ws lo hi upper lower outcome p f args:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start replay_body en ->evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->Yoz start en ws lo hi ->hi<=w2n upper ->YaJ(w2n upper)(globals en) ->optional_account_frame replay_body en(Yp4 en upper hi) ->YdiP f=true ->YN p f args ->
(Ydw5 f=true ->Yhn replay_body en(Yp4 en upper hi)p f args) ->Yhn replay_body en(Yp4 en upper hi)p f args.
Proof.
intros Map Base Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc Optional Family Here Writers.
pose proof(path_mapped _ _ _ _ Map Scope)as EntryMap.
destruct(Ydw7 f Family)as[Reader|[Allocator|[Constructor|[Scalar|[Rlp|[Copy|[Account|[WitnessReader|Writer]]]]]]]].
- apply Ytu;exact(Ydik en upper hi p f args(proj1 EntryMap)Reader).
- apply Ytu;exact(Ydie en upper hi p f args EntryMap Allocator).
- subst f;apply Ytu.
exact(Ydpq start en fin upper hi lower outcome p args
Map Base Standalone Saved Scope Whole Low Hi Here).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
destruct(YcD s t(strlit "u256_to_be_min")args body ls rt r(Yc2 _ _ _ _(proj1 EntryMap)At)(proj1 replay_registry_encoders_quiet)Enter Run Flow)as(ret& ->).
exact(Ydvk en s t upper hi p args body ls rt ret
EntryMap Alloc At Here Enter Own Run).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
destruct(YcD s t(strlit "rlp_encode_bytes")args body ls rt r(Yc2 _ _ _ _(proj1 EntryMap)At)(proj2 replay_registry_encoders_quiet)Enter Run Flow)as(ret& ->).
exact(Ydvl en s t upper hi p args body ls rt ret
EntryMap Alloc At Here Enter Own Run).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
exact(YdvY en s t upper hi p args body ls rt r
EntryMap Alloc At Here Enter Own Run Flow).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
exact(YdvU start en s t ws lo hi upper p args body ls rt r
Map Scope Layout Ceiling Alloc At Here Enter Own Run Flow).
- exact(YduL en upper hi p f args(proj1 EntryMap)WitnessReader Here Optional).
- exact(Writers Writer).
Qed.
Theorem Ydw9 {F}(start en fin:state 64 F)ws lo hi upper lower outcome:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start replay_body en ->evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->Yoz start en ws lo hi ->hi<=w2n upper ->YaJ(w2n upper)(globals en) ->optional_account_frame replay_body en(Yp4 en upper hi) ->Ydw6 en upper hi ->YdiR en upper hi.
Proof.
intros M B P S At Run Low Hi Layout Ceiling Alloc Opt Writers p f args Family Here.
exact(Ydw8 start en fin ws lo hi upper lower outcome p f args M B P S At Run Low Hi Layout Ceiling Alloc Opt Family Here(fun Writer=>Writers p f args Writer Here)).
Qed.
Theorem YdwA {F}(start en fin:state 64 F)ws lo hi lower outcome:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start replay_body en ->evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->Yoz start en ws lo hi ->hi<=w2n ws ->YaJ(w2n ws)(globals en) ->optional_account_frame replay_body en(Yp4 en ws hi) ->Ydw6 en ws hi ->YdiR en ws hi.
Proof. exact(Ydw9 start en fin ws lo hi ws lower outcome). Qed.
End QaoK.
Module QaoL.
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
Import Qya QEi QaB QT QU QcR Qhv Qan Qvu QbG QdD QQ Qcz Qab Qai QaC Qaf Qao QJ Qah QaS Qu7 QanC Qal2 Qang QanE QaoK Qaky QbE Qaa QN SiteTracker QG QaVI Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Local Abbreviation leaf_body:=(Yi guestFn_ws_account_leaf).
Import QanF.
Theorem YdwB {F}(start en final:state 64 F)ws lo hi lower outcome:mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start replay_body en ->evaluate(replay_body,en)=(outcome,final) ->lower<=clock final ->Yoz start en ws lo hi ->hi<=w2n ws ->YaJ(w2n ws)(globals en) ->optional_account_frame replay_body en(Yp4 en ws hi).
Proof.
intros M B Constants P S At Run Low(Sponge&_&_&Nibble&_)Hi Alloc.
exact(YdtI false start en final ws hi lower outcome M B Constants P S At Run Low Sponge Nibble Hi Alloc).
Qed.
Theorem YdwC {F}(start en final:state 64 F)ws lo hi lower outcome:mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start replay_body en ->evaluate(replay_body,en)=(outcome,final) ->lower<=clock final ->88<=hi ->Yoz start en ws lo hi ->hi<=w2n ws ->YaJ(w2n ws)(globals en) ->Ydw6 en ws hi ->YdiR en ws hi.
Proof.
intros Map Base Constants Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc Writers.
exact(YdwA start en final ws lo hi lower outcome
Map Base Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc(YdwB start en final ws lo hi lower outcome
Map Base Constants Standalone Saved Scope Whole Low Layout Ceiling Alloc)Writers).
Qed.
End QaoL.
Module QaoM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QM0 QQ Qab Qai Qah Qaf Qao QJ QdN QhC Qu7 QamX Qame Qaky QbE QN QXs SiteTracker QG Qae Qad Qamh.
Open Scope N_scope.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Local Opaque evaluate Yh.
Import Qamb Qami Qamj Qal9 Qan.
Import panProps.
Import SourceSemantics.
Import Qamk QaoL QaoK Qvu QbG Qaj Qav Qc8 Qch QaS.
Definition YdwD {F}(start:state 64 F):Prop:=forall en,reached QG.entry_call start replay_body en ->exists ws hp lo hi,w2n YG<=lo/\w2n YG+16<=hi/\
Yo en hp/\w2n hp<=w2n Yz/\w2n ws+8<=w2n hp/\hi<=w2n ws/\
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\
Yoz start en ws lo hi/\Ydw6 en ws hi.
Theorem YdwE {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YdwD start ->YdqE start.
Proof.
intros M B Constants Pr Sv Registry.
intros en At;destruct(Registry en At)as(ws&hp&lo&hi&Floor&Room&Heap&Limit&Fit&Hi&Ws&Layout&Frames).
exists ws,hp,lo,hi;split;[exact Floor|split;[lia|split;[exact Heap|split;[exact Limit|split;[exact Fit|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]].
destruct(evaluate(replay_body,en))as[res fin]eqn:Run.
assert(Small:88<=hi)by(change(w2n YG)with 2701132496 in Room;lia).
assert(Alloc:YaJ(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
exact(YdwC start en fin ws lo hi 0 res M B
Constants Pr Sv At Run(N.le_0_l _)Small Layout Hi
Alloc Frames).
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoJ Qao5 QaoE QaoM QaoK Qu7 QbG Qvu QbE Qai Qan QhC Qao4.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition YdwF f:=f=strlit "mpt_set" \/f=strlit "mpt_root".
Definition YdwG {F}(en:state 64 F)cache:Prop:=forall u roots p f args,lreach replay en YpD u ->Ya u(strlit "new_roots")roots ->YdwF f ->YN p f args ->forall fence,YdtM YpD u(YF5 cache roots(YFE cache)fence)p f args.
Definition YdwH {F}(en:state 64 F)cache:Prop:=exists bs row,YaP en cache row/\Yau row=20/\FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
Yan en bs 72(Yx row) /\YdtU en cache.
Theorem YdwI {F}(start en:state 64 F)ws cache lo hi:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->hi<=w2n ws ->w2n ws<=w2n cache ->Yoz start en ws lo hi ->YdwH en cache ->YdwG en cache ->
(forall p f args,YdwF f ->YN p f args ->Yhn replay en(Yp4 en ws hi)p f args) ->Ydw6 en ws hi.
Proof.
intros M B Constants P S En H Al Lim Hi Older Layout(bs&row&Row&Size&Bs&Slot&Items)Tables Trie.
assert(Setters:YdvM en cache).
{ intros p caller args At Here;eapply(Ydw4 start en caller cache row bs ws lo hi p M B Constants P S En H Al Lim
Row Size Bs Slot Layout ltac:(lia)Items Tables);[| |exact At];intros ->;discriminate(proj1 Here). }
intros p f args Family Here.
unfold Ydw5 in Family;apply existsb_exists in Family as(n&In&E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
destruct In as[<-|[<-|[<-|[]]]];[|apply Trie;[left;reflexivity|exact Here]|apply Trie;[right;reflexivity|exact Here]].
pose proof(proj1 Layout)as Floor;change(w2n YG)with 2701132496 in Floor.
exact(YdvP start en cache ws hi M B En ltac:(lia)ltac:(lia)Older Items Setters p args Here).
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QanP Qalg Qan5 Qeq Qd0 QoW QcA QamQ QbL QQ Qo0 QbI Qdm.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation mark:=QanP.Ydtd.
Local Definition YdwJ(p:prog 64):=match p with|Call _ f[Var Local k;Var Local arg] |DecCall _ _ f[Var Local k;Var Local arg]_=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "mpt") &&bool_decide(arg=strlit "root")|_=>false end.
Definition YdwK:=Eval vm_compute in List.hd Skip(List.filter mark(subs replay)).
Local Definition following:=match YdwK with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Definition call_root:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")].
Local Example allocation_scan:inside_mark mark YdwJ replay=true/\List.filter mark(subs replay)=[YdwK] /\allcalls(strlit "mpt_root")following=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdwL {F}(origin:prog 64)(en caller:state 64 F)p:inside_mark mark YdwJ origin=true ->List.filter mark(subs origin)=[YdwK] ->mapped en ->lreach origin en p caller ->YN p(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")] ->exists before upper,lreach origin en YdwK before/\clock caller<clock before/\Yo before upper/\
Ya caller(strlit "root")upper/\Yo caller(Yab upper(n2w 32)) /\
memory caller=memory before/\memaddrs caller=memaddrs before/\be caller=be before/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals caller)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n Yz ->w2n upper+32<=w2n(Yab upper(n2w 32))) /\w2n(Yab upper(n2w 32))<=w2n Yz.
Proof.
intros Check Marks M At Here.
assert(Mark:YdwJ p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(Y1H mark YdwJ origin en caller p Check At Mark)as(q&before&Is&Visit&Path).
assert(In:List.In q(List.filter mark(subs origin)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq call_root following))before p caller)in Path.
destruct(Yl0 _ _ _ _ _ _ _ _ Path)as[(-> &_)|(pc&al&ar&value&last&Allocation&Run&_&Tail)];[discriminate(proj1 Here)|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> &_)|[Direct|(mid&_&After)]];[contradiction Here| |].
2:{ pose proof(YfF _ _ _ _ _ _ After Here)as Bad;rewrite(proj2(proj2 allocation_scan))in Bad;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(-> & ->)|(q&u&E&_)];[|inversion E].
pose proof(Yc2 _ _ _ _(proj1 M)Visit)as Code.
destruct(Ydl before _ _ pc al ar _ _ _ 0%nat _ _ Code Allocation ProofBatch0064.QamQ.alloc_decl eq_refl eq_refl)as(bytes& -> &Eq&Narg).
change(Some(ValWord(n2w 32))=Some(ValWord bytes))in Eq;injection Eq as<-.
destruct(YdU(set_locals al(dec_clock before))last _ value Code Narg Run)as(upper&Hp&Grow&Lim& -> &Mem&G).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Earlier:clock last<clock before).
{ destruct Allocation as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_locals dec_clock set_clock]in*;lia. }
exists before,upper;split;[exact Visit|split;[exact Earlier|split;[exact Hp|split;[reflexivity|split;[|split;[exact Mem|split;[exact D|split;[exact Byte|split;[|exact(conj Grow Lim)]]]]]]]]].
- unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(Yab upper(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intros k Diff;change(FLOOKUP(globals last)k=FLOOKUP(globals before)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.
Theorem YdwM {F}(en caller:state 64 F)p:mapped en ->lreach YpD en p caller ->YN p(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")] ->exists before upper,lreach YpD en YdwK before/\clock caller<clock before/\Yo before upper/\
Ya caller(strlit "root")upper/\Yo caller(Yab upper(n2w 32)) /\
memory caller=memory before/\memaddrs caller=memaddrs before/\be caller=be before/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals caller)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n Yz ->w2n upper+32<=w2n(Yab upper(n2w 32))) /\w2n(Yab upper(n2w 32))<=w2n Yz.
Proof. exact(YdwL YpD en caller p eq_refl eq_refl). Qed.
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
Import QaH Qaw Qad Qae Qfh Qa3 QaI Qdi QdO QY Qas Qani Qaq.
Open Scope N_scope.
Lemma YdwN {F}(s t:state 64 F)hp top r old:Ybd s hp r ->Ybd t top old ->
(forall off,off=48 \/off=80 ->memory s(Yx r+n2w off)%w=memory t(Yx old+n2w off)%w) ->Yx r=Yx old ->w2n(array_order(table_arrays_at r))+(YcX(table_arrays_at r)+1)*8<=w2n top.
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
Lemma YdwO {F}(s t:state 64 F)hp top r old:Ybd s hp r ->Ybd t top old ->memory s=memory t ->Yx r=Yx old ->w2n(array_order(table_arrays_at r))+(YcX(table_arrays_at r)+1)*8<=w2n top.
Proof.
intros R Old Mem Addr;apply(YdwN s t hp top r old R Old);[intros;now rewrite Mem,Addr|exact Addr].
Qed.
Theorem YdwP {F}(s t:state 64 F)hp top r old:Ybd s hp r ->Ybd t top old ->
(forall off,off=48 \/off=80 ->memory s(Yx r+n2w off)%w=memory t(Yx old+n2w off)%w) ->Yx r=Yx old ->Ybd s top r.
Proof.
intros R Old Words Same;pose proof(YdwN s t hp top r old R Old Words Same)as Bound.
destruct R as(Base&Width&Stride&Half&Ak&An&Ao&End&Rows);repeat first[assumption|split].
Qed.
Theorem YdwQ {F}(s t:state 64 F)hp top r old b n a:Ybd s hp r ->Ybd t top old ->memory s=memory t ->Yx r=Yx old ->YZ r b n ->YB b n a ->w2n a+8<=w2n top.
Proof.
intros Row Old Mem Same Seg Cell. pose proof(YdwO s t hp top r old Row Old Mem Same)as Bound.
destruct Row as(Base&Width&Stride&Half&Ak&An&Ao&End&Rows).
assert(Ready:Ybd s top r)by(repeat first[assumption|split]).
exact(proj2(YduM s top r b n a Ready Seg Cell)).
Qed.
End QaoP.
Module QaoQ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qaw Qad Qae Qfh Qa3 QaI Qdi QdO QY Qas Qani Qaq.
Open Scope N_scope.
Import QaoP QanK Qcp.
Lemma YdwR {F}(s t:state 64 F)cache roots protect dst hp row b n a:YzO cache roots protect s ->Yo s dst ->memory t=memory s ->Ybd t hp row ->(Yx row=cache \/Yx row=roots) ->YZ row b n ->YB b n a ->w2n a+8<=w2n dst.
Proof.
intros(top&primary&secondary&H&_&Prim&Sec&_&_&P&S&_)Hp Mem Row[Addr|Addr]Seg Cell;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
- exact(YdwQ t s hp dst row primary b n a Row(proj1 P)Mem(eq_trans Addr(eq_sym Prim))Seg Cell).
- exact(YdwQ t s hp dst row secondary b n a Row(proj1 S)Mem(eq_trans Addr(eq_sym Sec))Seg Cell).
Qed.
Lemma YdwS {F}(s:state 64 F)cache roots(dst:word 64)hp row b n a:w2n dst+32<=w2n cache ->w2n cache<=w2n roots ->Ybd s hp row ->
(Yx row=cache \/Yx row=roots) ->YZ row b n ->YB b n a ->w2n dst+32<=w2n a.
Proof.
intros Out Ord Row Addr Seg Cell;destruct(YduM s hp row b n a Row Seg Cell)as(Low&_).
destruct Addr as[E|E];rewrite E in Low;lia.
Qed.
End QaoQ.
Module QaoR.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QanP Qalg Qan5 Qeq Qd0 QoW QcA QamQ QbL QQ Qo0 QbI Qdm QaoO QaoQ QanK QanL Qa3.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Example replay_digest_decl:FLOOKUP Yh(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yi guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdwT {F}(en gate caller:state 64 F)cache roots external protect cut p args body ls rt:mapped en ->Ya en(strlit "out")external ->w2n external+32<=w2n cache ->w2n cache<=w2n roots ->lreach replay en YpD gate ->lreach YpD gate p caller ->YN p(strlit "mpt_root")args ->QJ.entry_call caller(strlit "mpt_root")args body ls rt ->cut<=clock caller ->
(forall q prior,lreach YpD gate q prior ->cut<clock prior ->YzO cache roots protect prior) ->exists dst,body=Yi guestFn_mpt_root/\Ya(set_locals ls(dec_clock caller))(strlit "out")dst/\
w2n dst+32<=dimword 64/\
forall fence row b n a,Ybd caller fence row ->(Yx row=cache \/Yx row=roots) ->YZ row b n ->YB b n a ->w2n a+8<=w2n dst \/w2n dst+32<=w2n a.
Proof.
intros M External ExtGap Order Begin At Here Enter Cut History.
pose proof(QanN.YLW _ _ _ _ _ _ Begin At)as Full.
pose proof(Yc2 _ _ _ _(proj1 M)Full)as Code.
pose proof(YfF _ _ _ _ _ _ Full Here)as Shape.
change(In args[[Var Local(strlit "mpt");Var Local(strlit "root")];[Var Local(strlit "state_mpt");Var Local(strlit "out")]])in Shape.
destruct Shape as[<-|[<-|[]]].
- destruct(YdwM gate caller p(path_mapped _ _ _ _ M(Yac _ _ _ _ Begin))At Here)as(before&upper&Path&Time&H&Out&Hp&Mem&D&Byte&Globals&Grow&Limit).
pose proof(History _ _ Path ltac:(lia))as Tables.
pose proof Tables as(top&r&peer&Old&Cap&_);unfold Yo in H,Old;rewrite H in Old;injection Old as<-.
destruct(Ydl caller _ _ body ls rt _ _ _ 1%nat _ _ Code Enter replay_digest_decl eq_refl eq_refl)as(w& -> &Eval&Word);change(Ya caller(strlit "root")w)in Eval;unfold Ya in Eval,Out;rewrite Out in Eval;injection Eval as<-.
exists upper;split;[reflexivity|split;[exact Word|split;[specialize(Grow Cap);pose proof(w2n_lt(Yab upper(n2w 32)));lia|]]].
intros fence row b n a Row Addr Seg Cell;left;exact(YdwR before caller cache roots protect upper fence row b n a Tables H Mem Row Addr Seg Cell).
- assert(Out:Ya caller(strlit "out")external).
{ unfold Ya;rewrite(YiR(strlit "out")replay en p caller ltac:(vm_compute;reflexivity)Full);exact External. }
destruct(Ydl caller _ _ body ls rt _ _ _ 1%nat _ _ Code Enter replay_digest_decl eq_refl eq_refl)as(w& -> &Eval&Word);change(Ya caller(strlit "out")w)in Eval;unfold Ya in Eval,Out;rewrite Out in Eval;injection Eval as<-.
exists external;split;[reflexivity|split;[exact Word|split;[pose proof(w2n_lt cache);lia|]]].
intros fence row b n a Row Addr Seg Cell;right;exact(YdwS caller cache roots external fence row b n a ExtGap Order Row Addr Seg Cell).
Qed.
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
Import QanK Qcp Qakm Qae Qad Qas QaS.
Open Scope N_scope.
Import QaoR QT SiteTracker Qao Qao4 QanL QanM Qaf QJ QQ QU Qa3 Qaq QaI.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QanM QanN Qakw Qd0 Qaa QanL QaH.
Local Example no_table_constructor:allcalls(strlit "htab_copy")YpD=[] /\allcalls(strlit "htab_new")YpD=[].
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdwU {F}(gate prior:state 64 F)q:lreach YpD gate q prior ->q<>replay/\q<>YDN.
Proof.
intros P;split;intros ->.
- pose proof(YfF _ _ _ _ _ _ P(conj eq_refl eq_refl:YN replay(strlit "htab_copy")_))as Bad.
rewrite(proj1 no_table_constructor)in Bad;exact Bad.
- pose proof(YfF _ _ _ _ _ _ P(conj eq_refl eq_refl:YN YDN(strlit "htab_new")_))as Bad.
rewrite(proj2 no_table_constructor)in Bad;exact Bad.
Qed.
Import QanM.
End QaoS.
Module QaoT.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qanz.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Lemma YdwV {F}(en caller last:state 64 F)upper hi k sh f args tail:mapped en ->reached replay en(DecCall k sh f args tail)caller ->YdiZ f=true ->lchild(DecCall k sh f args tail)caller tail last ->Yp4 en upper hi caller ->Yp4 en upper hi last.
Proof.
intros M At Name Edge Prior;inversion Edge;subst.
match goal with Run:evaluate(_,_)=(Some(panSem.Return _),?z),Enter:QJ.entry_call _ _ _ _ _ _|- _=>exact(Ydie en upper hi _ f args M Name caller _ _ _ _ z At Prior Enter Run Logic.I)end.
Qed.
Theorem YdwW {F}(en copied gate:state 64 F)cache hi:mapped en ->Yo en cache ->w2n cache<=w2n Yz ->lchild replay en YDN copied ->lchild YDN copied YpD gate ->Yp4 en cache hi gate.
Proof.
intros M H Lim Copy New.
assert(Init:Yp4 en cache hi en)by(split;[exists cache;exact(conj H(conj(N.le_refl _)Lim))|intros;reflexivity]).
assert(First:Yp4 en cache hi copied).
{ exact(YdwV en en copied cache hi _ _ _ _ _ M(reached_root _ _)eq_refl Copy Init). }
exact(YdwV en copied gate cache hi _ _ _ _ _ M(Yac _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Copy))eq_refl New First).
Qed.
End QaoT.
Module QaoU.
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
Import QmM QmN QaE5 QCg Qaq.
Definition YdwX(base:word 64)bytes(a:word 64):=exists out:word 64,w2n base<=w2n out+80/\w2n out+96<=w2n base+bytes/\cells(YYJ out(n2w 0)(n2w 0))a.
Lemma YdwY {F}(s t:state 64 F)tab keys nodes ord pos size stride cap next heap key value ret base bytes:mapped s ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
((Yd7 s tab/\Ydh s tab(n2w 0)next cap stride/\w2n next<=cap/\w2n pos<cap/\
YdI s tab keys nodes ord pos size stride cap) \/
(YkF size/\YvL s tab keys nodes ord size stride cap pos next/\
0<w2n next/\w2n next<=cap+1/\(w2n next<=cap ->w2n pos<cap))) ->88<=w2n base ->w2n base+bytes<=w2n heap ->YnJ base bytes tab keys nodes ord cap stride ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,YdwX base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Fits(HT&KS&NS&OS)Run a Own.
destruct Own as(out&Low&End&Cell).
refine(Ybjy s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia)Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+intros c Includes;destruct Includes as[->| ->];unfold YvI;rewrite Yq by(pose proof(w2n_lt heap);lia);unfold YV in KS,NS,OS;repeat split;lia.
+destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.
Lemma YdwZ(base hp:word 64)a:88<=w2n base ->w2n base+16<=w2n hp ->(a=base \/a=(base+n2w 8)%w) ->YdwX base 16 a.
Proof.
intros Low Bound Cell;pose proof(w2n_lt hp)as Top.
exists(n2w(w2n base-80));assert(E:w2n(n2w(w2n base-80):word 64)=w2n base-80)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite E;lia|split;[rewrite E;lia|]].
destruct Cell as[->| ->];[left|right];apply w2n_11;rewrite !Yq,E;lia.
Qed.
End QaoU.
Module QaoV.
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
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF Qp2 QX7 QXm QX4 QfV Qb3 Qme QabV QSl Qaq QfU QYN Q3G Qbh QVz Qabb Qabf Qabc QaoU.
Theorem Ydwa {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let cap:=YcX a in
Ybd s hp r ->Yo s hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,88<=w2n base ->YdwX base bytes cell ->w2n base+bytes<=w2n hp ->YnJ base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&pos&frontier&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Routed)].
- exact(Yd71 s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+assert(Room:w2n pos<cap)by(unfold YtN in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,YcX;lia).
assert(Rdy:YvL s tab(array_keys a)(array_nodes a)(array_order a)size(Qas.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier/\w2n frontier<=cap+1/\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(YdwY s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V(or_intror(conj Width(conj Rdy Bounds)))LowBase Top Apart Run cell Len).
+refine(Yd7B s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
Definition YDI hp row w:Prop:=exists base bytes,88<=w2n base/\w2n base+bytes<=w2n(hp:word 64) /\
YnJ base bytes(Yx row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))
(array_order(table_arrays_at row))(YcX(table_arrays_at row))(Qas.table_stride row) /\
YB base bytes w/\YdwX base bytes w.
Theorem Ydwb {F}(s t:state 64 F)hp row key value ret w:Ybd s hp row ->Yo s hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YDI hp row w ->memory t w=memory s w.
Proof.
intros R H L M T K V Run(b&n&Low&End&Apart&Cell&Packet).
exact(Ydwa s t hp row key value ret R H L M T K V Run b n w Low Packet End Apart Cell).
Qed.
Import QyJ.
End QaoV.
Module QaoW.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw Qabh Qp2 Qcp Ql7 QyJ Qaq Qa3 QaI Qas QaS Qip.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qakm QaoU QaoV.
Lemma Ydwc {F}(t:state 64 F)hp stop row nodes ord w:Ybd t stop(relocated_row row hp nodes ord) ->w2n hp<=w2n stop ->YDI hp row w ->YDI stop(relocated_row row hp nodes ord)w.
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots& ((_&NR&_) &_&KN&_) &_)Grow(base&bytes&Low&Top& (Header&_) &Own).
exists base,bytes;split;[exact Low|split;[lia|split;[|exact Own]]].
unfold YnJ;split;[exact Header|].
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;unfold YV;repeat split;left;lia.
Qed.
Theorem Ydwd {F}(s t:state 64 F)hp row key value ret:YaP s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+Yau row+7<=w2n(Yx row) ->mapped s ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop r,Yx r=Yx row/\Yau r=Yau row/\
Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\YaP t stop r/\
forall w,YDI hp row w ->memory t w=memory s w/\YDI stop r w.
Proof.
intros Row H Al Lim Older M T K V Run.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YGG(w2n hp)s t _ M Alloc Run Logic.I)as(top&Ptr&Grow).
destruct(Yd7D s t hp row key(Word value)ret Row H Al Lim Older M T K V Run)as[Same|(ns&ord&stop&P&A&New)].
- exists top,row;split;[reflexivity|split;[reflexivity|split;[exact Ptr|split;[exact Grow|split;[exact(YdhZ t hp top row Same(proj1 Grow))|]]]]].
intros w Sep;split;[exact(Ydwb s t hp row key value ret w(proj1 Row)H Lim M T K V Run Sep)|].
destruct Sep as(b&n&Low&End&Apart&Own);exists b,n;split;[exact Low|split;[lia|exact(conj Apart Own)]].
- unfold Yo in P;rewrite Ptr in P;injection P as<-.
exists top,(relocated_row row hp ns ord);split;[reflexivity|split;[reflexivity|split;[exact Ptr|split;[exact Grow|split;[exact New|]]]]].
intros w Sep;split;[exact(Ydwb s t hp row key value ret w(proj1 Row)H Lim M T K V Run Sep)|].
exact(Ydwc t hp top row ns ord w(proj1 New)(proj1 Grow)Sep).
Qed.
End QaoW.
Module QaoX.
Import Base Classical.
Import words.
Import panSem.
Import QalA Qal9 Qal7 QaP Qrr Q3M Q1H QRR QS9 Qaex Qaw Qzl QZ Qae QBS QCh.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QamE Qalz Qalb QN QT Qaf.
Import Ast.
Import QyJ Qas QaI Qip Qjg QU QaS QQ QJ ProtectedGlobal Qag Qa2 Qad.
Import QanH QaoW QaoV Qcp Qalc.
Theorem Ydwe {F}(s t:state 64 F)h hp out root sec live kinds row key value ret region:Ymn s h hp out root sec live kinds ->YgL s(w2n hp)region live kinds ->YaP s hp row ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+Yau row+7<=w2n(Yx row) ->mapped s ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(forall a,YBZ s h hp root sec live kinds a ->YDI hp row a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists next newrow,Yo t next/\w2n hp<=w2n next<=w2n Yz/\Yx newrow=Yx row/\
Yau newrow=Yau row/\YaP t next newrow/\Ymn t h next out root sec live kinds/\
YgL t(w2n next)region live kinds/\
forall a,YBZ t h next root sec live kinds a ->YDI next newrow a.
Proof.
intros Graph Paths Row Al Lim Fit M T K V Apart Run.
pose proof Graph as(H&_&_&_&_&_&Blocks&_).
destruct(Ydwd s t hp row key value ret Row H Al Lim Fit M T K V Run)as(next&r&A&Z&Ptr&Grow&New&Kept).
set(writes:=fun a=>~YBZ s h hp root sec live kinds a).
assert(Change:YvQ writes(memory s)(memory t)).
{ intros a Not;destruct(classic(YBZ s h hp root sec live kinds a))as[In|Off];[exact(proj1(Kept a(Apart a In)))|contradiction]. }
assert(Nodes:Yin(cells(YNl h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:Yin(cells(Y80 h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:Yin(YdkB s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
assert(Hash:FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch"))by(exact(Yar _ _(proj1 mpt_scratch_checks)(Yi guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
pose proof(YdkC s t h hp next out root sec live kinds _ _ writes Graph Ptr(proj1 Grow)Hash Run Change Nodes Head Slices)as End.
exists next,r;split;[exact Ptr|split;[exact Grow|split;[exact A|split;[exact Z|split;[exact New|split;[exact End|split]]]]]].
- exact(YdmR s t h hp next out root sec live kinds region writes Blocks Paths Change Nodes End).
- intros a In;enough(Old:YBZ s h hp root sec live kinds a)by(exact(proj2(Kept a(Apart a Old)))).
destruct In as[Node|[Handle|(n&keyp&len&Member&Kind&P&L&Cell)]];[left;exact Node|right;left;exact Handle|right;right].
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;eapply(Nodes _);[|exact Hit];exists n;split;[exact Member|].
pose proof(proj1 Blocks n Member)as Room;destruct Kind as[Kind|Kind];rewrite Kind in Room|-*;cbn[Ydr]in Room|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists n,keyp,len;rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L;auto.
Qed.
End QaoX.
Module QaoY.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qas QaoV QaH Qaq Qae QaoU QanH Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M.
Open Scope N_scope.
Lemma Ydwf {F}(s:state 64 F)fence row b size:Ybd s fence row ->w2n fence<=w2n b ->YnJ b size(Yx row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))
(array_order(table_arrays_at row))(YcX(table_arrays_at row))(Qas.table_stride row).
Proof.
intros(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_)Bound.
unfold YnJ,YV;repeat split;right;lia.
Qed.
Theorem Ydwg {F}(s t:state 64 F)fence row h hp out root sec live kinds:Ybd s fence row ->88<=w2n fence ->w2n fence<=w2n h ->aligned 3 hp ->Ymn t h hp out root sec live kinds ->
(forall n,live n ->w2n fence<=w2n n) ->Ywk t(w2n fence)live kinds ->forall a,YBZ t h hp root sec live kinds a ->YDI hp row a.
Proof.
intros R Low Handle Al Graph Nodes Paths a Cell.
pose proof Graph as(_&_&End&_&_&_&Blocks&_&_&_&_&Stored&_).
assert(Head:cells(Y80 h root sec)a ->YDI hp row a).
{ intros At;exists h,16;split;[lia|split;[exact End|split;[exact(Ydwf s fence row h 16 R Handle)|split]]].
- destruct At as[->| ->];unfold YB;[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- apply(YdwZ h hp a ltac:(lia)End);exact At. }
assert(Interior:forall n,live n ->w2n fence<=w2n a ->w2n a+8<=w2n hp ->YDI hp row a).
{ intros n In B E;pose proof(Nodes n In);pose proof(proj1 Blocks n In);pose proof(YoY(kinds n)).
exists fence,(w2n hp-w2n fence);assert(C:YB fence(w2n hp-w2n fence)a)by(unfold YB;lia).
split;[exact Low|split;[lia|split;[apply(Ydwf s fence row);[exact R|lia]|split;[exact C|]]]].
eapply(Yblf _ _ _ hp Low);[lia|lia|exact C]. }
destruct Cell as[(n&In&Start&Finish)|[H|Path]];[apply(Interior n In);pose proof(Nodes n In);pose proof(proj1 Blocks n In);lia|exact(Head H)|].
destruct Path as(n&k&l&In&K&Key&Len&C).
apply(Interior n In(Paths n In K k l Key Len a C)).
destruct(Stored n In K)as(key&len&E&Fld&Slice&_).
rewrite Key in E;injection E as<-;rewrite Len in Fld;injection Fld as<-.
destruct Slice as[->|[Fit _]];[destruct C as(i&Bound&_);change(i<0)in Bound;lia|].
pose proof(YcF3 k l _ a Fit(w2n_lt hp)C)as Bound.
destruct C as(i&_& ->);unfold byte_align in*;rewrite w2n_align in*.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(k+n2w i)%w/8*8+8<=w2n hp);change(w2n(k+n2w i)%w/8*8<w2n hp)in Bound;lia.
Qed.
End QaoY.
Module QaoZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qu7 QaX1 QaVd QG QJ Qaf QT QN QU QQ QdD Qan Qau Qad Qae QaS Qab.
Open Scope N_scope.
Import Qaly QalU Qalu Qal9 QCh QaWO QpC QRR QS9 Qal6 QaWN Qzl QaNO Qalx QBS.
Theorem Ydwh {F}(start owner en t:state 64 F)ws lo hi hash ret(fence:word 64):Yo en fence ->mapped en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yoz start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->Ya en(strlit "db")db) ->Ya en(strlit "root_hash")hash ->Y8 en ->YaJ(w2n ws)(globals en) ->memaddrs en=memaddrs owner ->be en=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory en a=memory owner a) ->evaluate(Yi guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return ret),t) ->exists top kinds live root,ret=ValWord root/\YKe t top live kinds/\YgI live root/\
Yvs t(w2n top)live kinds/\
w2n fence<=w2n top/\(forall n,live n ->w2n fence<=w2n n) /\Ywk t(w2n fence)live kinds.
Proof.
intros Fence M Low Room(Sponge&_&_&_&HashRoom&db&rows&count&Cell&Extent&Registry)Range Db Hash(hp&fp&sp&Arena&Order)Alloc Dom Byte Keep Run.
pose proof(proj1 Arena)as H;destruct Alloc as(top&Top&Fit&Cap);rewrite H in Top;injection Top as<-.
unfold Yo in Fence;rewrite H in Fence;injection Fence as<-.
assert(Credit:YaJ(w2n ws)(globals en))by(exists hp;auto).
destruct(YdnK en t hp fp sp db hash rows count lo hi ret M Arena Order(Registry en Credit Dom Byte Keep)ltac:(lia)ltac:(lia) (Db db Cell)Hash Run)as(bound&kinds&live&root&Result&Final&Forest&Sep&In&Extras&Paths&CA).
destruct Final as(last&Hlast&Bd&Limit).
destruct(YcQj en t hp fp sp ret M Arena Order Run)as(other&Ho&Up&_).
unfold Yo in Ho;rewrite Hlast in Ho;injection Ho as<-.
exists last,kinds,live,root;split;[exact Result|split;[|split;[exact In|split;[exact(YdnE t _ _ live kinds Bd Paths)|]]]].
- apply(YdnC t hp bound last lo hi kinds live Forest Sep Extras Hlast Bd Up Limit Low ltac:(lia)ltac:(lia)).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
- split;[exact Up|split;[|exact CA]].
intros node Member;destruct(Sep node Member)as[Bad|Above];[destruct(kinds node);cbn[Ydr]in Bad;lia|lia].
Qed.
End QaoZ.
Module Qaoa.
Import Base.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qu7 QaX1 QaVd QG QJ Qaf QT QN QU QQ QdD Qan Qau Qad Qae QaS Qab.
Open Scope N_scope.
Import Qaly QalU Qalu Qal9 QCh QaWO QpC QRR QS9 Qal6 QaWN Qzl QaNO Qalx QBS.
Import extra.
Import QamY QamZ QOC Qaw QaN Qaa Qac Qam.
Local Opaque evaluate Yh.
Import QaoZ Qama Qrr.
Theorem Ydwi {F}(start owner s t:state 64 F)ws lo hi hash sec ret(fence:word 64):Yo s fence ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_mpt_from_witness)s ->Ya s(strlit "secured")sec ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yoz start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->Ya s(strlit "db")db) ->Ya s(strlit "root_hash")hash ->Y8 s ->YaJ(w2n ws)(globals s) ->memaddrs s=memaddrs owner ->be s=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory owner a) ->evaluate(Yi guestFn_mpt_from_witness,s)=(Some(panSem.Return ret),t) ->exists h out root live kinds,ret=ValWord h/\
FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
Ymn t h(Yab h(n2w 16))out root sec live kinds/\Yvs t(w2n h)live kinds/\w2n fence<=w2n h/\(forall n,live n ->w2n fence<=w2n n) /\Ywk t(w2n fence)live kinds.
Proof.
intros Fence M B At Sec Low Room Registry Range Db Hash Arenas Alloc Dom Byte Keep E.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Run&Tail& ->).
destruct(Yyx _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(vs2&pc2&ls2&rt2&val2&z2&last2&A2&L2&First&R2&Second&_).
rewrite Args in A2;injection A2 as<-;rewrite Look in L2;injection L2 as<- <- <-;rewrite Run in R2;injection R2 as<- <-.
assert(Fn:FLOOKUP Yh(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yi guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Operands:forall db hash,Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->Ya(set_locals ls(dec_clock s))(strlit "db")db/\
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
destruct(Ydwh start owner(set_locals ls(dec_clock s))z ws lo hi hash val fence Fence(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At First))Low Room Registry Range Param HashEn Arenas Alloc Dom Byte Keep Run)as(h&kinds&live&root& -> &Pool&Child&Paths&Up&Nodes&Keys).
lazymatch type of Tail with evaluate(_,?en)=_=>set(caller:=en)in*end.
pose proof(Yn _ _ _ _ _ _ At Second)as CallerAt.
pose proof(YP _ _(proj1 M)_ _ CallerAt)as Cc.
destruct(ProofBatch0064.Qama.Ydpu _ _ _ _ _ Tail)as(body&pars&shape&end_&Enter&Make&Same).
assert(New:reached QG.entry_call start body(set_locals pars(dec_clock caller)))by(eapply reached_child;[exact CallerAt|apply called_run with(rt:=shape);exact Enter]).
destruct Enter as(us&A&L&_);cbn[OPT_MMAP eval]in A;unfold caller in A;cbn[set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE,Sec in A;injection A as<-.
assert(D:FLOOKUP Yh(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yi guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cc,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Make with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "root_node")root)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(S:Ya entry(strlit "secured")sec)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcHQ start entry(Yi guestFn_mpt_new)M B eq_refl New)as(out&Installed&HashOut&base&Hbase&Work&Limit).
assert(H:Yo entry h)by(exact(proj1 Pool)).
unfold Yo in H;rewrite H in Hbase;injection Hbase as<-.
assert(Small:Ygy out<=w2n fence).
{ destruct Registry as(Sp&_&_&_&HashRoom&_);destruct Alloc as(top&Pt&Floor&_);unfold Yo in Fence;rewrite Fence in Pt;injection Pt as<-;unfold Ygy;pose proof(HashRoom out Installed);lia. }
assert(Above:forall n,live n ->Ygy out<=w2n n)by(intros n N';pose proof(Nodes n N');lia).
pose proof(Ydlc z _ _ live kinds Small Keys)as Cells.
destruct(Ydpt entry end_ h out root sec ret live kinds(path_mapped _ _ _ _ M New)H Limit HashOut Work
N S Pool Child Above Paths Cells Make)as(Value&Graph&PathsBelow).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Installed|]].
destruct(YcFN entry end_ h root sec ret Cc H Limit N S Make)as((_&_&_&_&KeepOld) &_).
assert(After:Ywk end_(w2n fence)live kinds).
{ exact(Ydla entry end_ h _ live kinds kinds Keys(proj1(proj2 Pool))(fun a Fit=>KeepOld a ltac:(left;lia))(fun _ _=>eq_refl)). }
change(Ymn(Yl last)h(Yab h(n2w 16))out root sec live kinds/\Yvs(Yl last)(w2n h)live kinds/\w2n fence<=w2n h/\(forall n,live n ->w2n fence<=w2n n) /\Ywk(Yl last)(w2n fence)live kinds);rewrite Same;exact(conj Graph(conj PathsBelow(conj Up(conj Nodes After)))).
Qed.
End Qaoa.
Module Qaob.
Import QRR.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qix QT QM0 Qax Qan QQw QaU QdD QcU QQ Qfb QaVd Qab Qai Qcw QfR QdT QaX1 QfZ Qao QJ Qbu QaS QamT Qu7 QamW Qaky QbE Qaa QN QCh QG Qj1 Qae Qam Qau Qad.
Open Scope N_scope.
Local Abbreviation replay:= (Yi guestFn_compute_state_root).
Local Abbreviation make_handle:= (Yi guestFn_mpt_from_witness).
Import QamX Qama Qal9 QS9 Qaoa Q1H.
Theorem Ydwj {F}(start en caller last:state 64 F)site args body ls rt ret ws hp lo hi lower(fence:word 64):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en hp ->w2n hp<=w2n Yz ->w2n ws+8<=w2n hp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->Yp4 en ws hi caller ->Yo caller fence ->reached replay en site caller ->lower<=clock caller ->YN site(strlit "mpt_from_witness")args ->QJ.entry_call caller(strlit "mpt_from_witness")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->exists h out root live kinds,ret=ValWord h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
Ymn last h(Yab h(n2w 16))out root(n2w 1)live kinds/\Yvs last(w2n h)live kinds/\w2n fence<=w2n h/\(forall n,live n ->w2n fence<=w2n n) /\Ywk last(w2n fence)live kinds.
Proof.
intros Map Base Standalone Saved Visit Floor Room Heap Limit Fit Hi Ws Layout Interval Fence At Low Here Enter Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Men.
pose proof Layout as Info;destruct Info as(Sp&_&_&_&HashRoom&db&arr&count&Cell&Extent&Protected).
destruct(Ydpn en caller site args body ls rt hp ws db
Men Heap Limit Ws Cell Fit At Here Enter)as(-> &Entered&DB&Sec&hash&Hash).
pose proof(Yn _ _ _ _ _ _ Visit At)as Caller.
destruct(ProofBatch0064.QamX.Ydpp start caller site args lower Map Base Standalone Saved Caller Low Here)as(top&fp&sp&Pointers&Arena).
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
refine(Ydwi start en z last ws lo hi hash(n2w 1)ret fence Fence Map Base(Yn _ _ _ _ _ _ Visit Entered)Sec Floor Room Layout Hi _ Hash(ex_intro _ top(ex_intro _ fp(ex_intro _ sp(conj Pointers Arena))))Live Domain Endian Keep Run).
intros key Eq;rewrite Cell in Eq;injection Eq as<-;exact DB.
Qed.
End Qaob.
Module Qaoc.
Import QCh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoY Qaob QamX QamT Qu7 QaoM Qan QdD QbE Qai Qalz Qalb QRR Qal9 QanH QaoV Qani Qakm Qam.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Theorem Ydwk {F}(start en s t:state 64 F)(fence:word 64)site args pc ls rt ret ws hp lo hi:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en hp ->w2n hp<=w2n Yz ->w2n ws+8<=w2n hp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->Yp4 en ws hi s ->Yo s fence ->reached replay en site s ->YN site(strlit "mpt_from_witness")args ->QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->exists h out root live kinds,ret=ValWord h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
Ymn t h(Yab h(n2w 16))out root(n2w 1)live kinds/\
YgL t(w2n(Yab h(n2w 16)))(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds/\
(forall n,live n ->w2n fence<=w2n n) /\
forall row,YaP s fence row ->YaP t(Yab h(n2w 16))row/\
forall a,YBZ t h(Yab h(n2w 16))root(n2w 1)live kinds a ->YDI(Yab h(n2w 16))row a.
Proof.
intros M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval
Ptr At Here Enter Run.
destruct(Ydwj start en s t site args pc ls rt ret ws hp lo hi 0 fence M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At(N.le_0_l _)Here Enter Run)as(h&out&root&live&kinds&Value&Hash&Graph&Paths&Rise&Nodes&Slice).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Hash|split;[exact Graph|]]].
pose proof(Yn _ _ _ _ _ _ Outer At)as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.QamX.Ydpp start s site args 0 M B P S Actual(N.le_0_l _)Here)as(old&fp&sp&Arena&Ord).
unfold Yo in Ptr;rewrite(proj1 Arena)in Ptr;injection Ptr as<-.
destruct Enter as(vs&_&Lookup&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.QamX.witness_constructor_decl)Lookup)as ->.
destruct(Ydpb(set_locals ls(dec_clock s))t old fp sp ret Ms Arena Ord Run)as((top&End&Up&Limit) &Equal).
pose proof Graph as(Gp&_&Hroom&_&_&_&_&_&_&_&_&_&Above).
unfold Yo in Gp;rewrite Gp in End;injection End as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split.
- exact(YdnL t(Yab h(n2w 16))h(Ygy out)(w2n h+16)live kinds ltac:(lia)Paths Above).
- split;[exact Nodes|]. intros row Row.
assert(Old:YaP t old row).
{ apply(Yeq s t old row Row D Byte).
intros base bytes addr Seg Cell;destruct(Ycw s old _ _ _ _(proj2(proj2(proj2(proj1 Row))))(proj1(proj1 Row))(proj1(proj2(proj2(proj1 Row))))base bytes Seg)as(Low&Len&Extent).
apply Equal;unfold YB in Cell;lia. }
split;[exact(YdhZ _ old _ _ Old Up)|].
destruct(proj1 Interval)as(bound&Ph&Raised&_);rewrite(proj1 Arena)in Ph;injection Ph as<-.
apply(Ydwg t t old row h(Yab h(n2w 16))out root(n2w 1)live kinds(proj1 Old)ltac:(change(w2n YG)with 2701132496 in Space;lia)Rise(aligned_align _ _)Graph Nodes Slice).
Qed.
End Qaoc.
Module Qaod.
Import QCh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoY Qaob QamX QamT Qu7 QaoM Qan QdD QbE Qai Qalz Qalb QRR Qal9 QanH QaoV Qani Qakm Qam Qaoc.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition Ydwl {F}(s:state 64 F)cache h out sec region:Prop:=exists hp row root live kinds,Yx row=cache/\Yau row=20/\YaP s hp row/\
Ymn s h hp out root sec live kinds/\YgL s(w2n hp)region live kinds/\
forall a,YBZ s h hp root sec live kinds a ->YDI hp row a.
Theorem Ydwm {F}(start en s t:state 64 F)cache roots protect site args pc ls rt ret ws hp lo hi:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en hp ->w2n hp<=w2n Yz ->w2n ws+8<=w2n hp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->Yp4 en ws hi s ->YzO cache roots protect s ->reached replay en site s ->YN site(strlit "mpt_from_witness")args ->QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->exists h out,ret=ValWord h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
Ydwl t cache h out(n2w 1)(OutsideInterval(Ygy out)(w2n h)(w2n h+16)).
Proof.
intros M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval(fence&row&peer&Ptr&Bound&A&_&Z&_&Row&_)At Here Enter Run.
destruct(Ydwk start en s t fence site args pc ls rt ret ws hp lo hi M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At Here Enter Run)as(h&out&root&live&kinds&Value&Hash&Graph&Paths&_&Rows).
destruct(Rows row Row)as(New&Away).
exists h,out;split;[exact Value|split;[exact Hash|]].
exists(Yab h(n2w 16)),row,root,live,kinds;exact(conj A(conj Z(conj New(conj Graph(conj Paths Away))))).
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoX Qaod QanH QaoV Qalc Qakm Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M QCh.
Import Classical.
Import Qzl.
Local Opaque evaluate.
Lemma Ydwn {F}(s t:state 64 F)h hp top root sec live kinds:Yke(w2n hp)live kinds ->
(forall a,cells(YNl h hp kinds live)a ->memory t a=memory s a) ->forall a,YBZ t h top root sec live kinds a ->YBZ s h hp root sec live kinds a.
Proof.
intros Blocks Same a[N|[Hdr|(n&key&len&In&K&P&L&C)]];[left;exact N|right;left;exact Hdr|right;right].
assert(Fields:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off O;apply Same;exists n;split;[exact In|];pose proof(proj1 Blocks n In)as Bound.
destruct K as[E|E];rewrite E in Bound|-*;cbn[Ydr]in Bound|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Fields 32(or_introl eq_refl))in P;rewrite(Fields 40(or_intror eq_refl))in L;exists n,key,len;auto.
Qed.
Lemma Ydwo hp next row a:w2n(hp:word 64)<=w2n(next:word 64) ->YDI hp row a ->YDI next row a.
Proof. intros Rise(b&n&Low&End&Rest);exists b,n;split;[exact Low|split;[lia|exact Rest]]. Qed.
Theorem Ydwp {F}(s t:state 64 F)cache h hp next out root sec row live kinds region p res:Yx row=cache ->Yau row=20 ->YaP s hp row ->Ymn s h hp out root sec live kinds ->YgL s(w2n hp)region live kinds ->
(forall a,YBZ s h hp root sec live kinds a ->YDI hp row a) ->Yo t next ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->evaluate(p,s)=(res,t) ->
(forall b n a,YZ row b n ->YB b n a ->memory t a=memory s a) ->
(forall a,YBZ s h hp root sec live kinds a ->memory t a=memory s a) ->Ydwl t cache h out sec region.
Proof.
intros A Size Row G Paths Apart Hp Grow Hash Run Tables Words.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
set(writes:=fun a=>~YBZ s h hp root sec live kinds a).
assert(Change:YvQ writes(memory s)(memory t)).
{ intros a Not;destruct(classic(YBZ s h hp root sec live kinds a));[now apply Words|contradiction]. }
assert(Nodes:Yin(cells(YNl h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:Yin(cells(Y80 h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:Yin(YdkB s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
pose proof(YdkC s t h hp next out root sec live kinds p res writes G Hp Grow Hash Run Change Nodes Head Slices)as End.
pose proof G as(_&_&_&_&_&_&Blocks&_).
exists next,row,root,live,kinds;split;[exact A|split;[exact Size|split;[exact(Ydil s t hp row next Row Grow D Byte Tables)|split;[exact End|split]]]].
- exact(YdmR s t h hp next out root sec live kinds region writes Blocks Paths Change Nodes End).
- intros a In;apply(Ydwo hp next row a Grow),Apart.
exact(Ydwn s t h hp next root sec live kinds Blocks(fun a N=>Words a(or_introl N))a In).
Qed.
End Qaoe.
Module Qaof.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaoe Qaod QanH QaoV Qani Qan2 QanG QanF Qamw Qu7 QaVI Qvu QbG QbE Qai Qan QdD QdA QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M QCh Qan4 Qjg Qa2 Qag ProtectedGlobal.
Lemma Ydwq {F}(s:state 64 F)h hp out root sec live kinds a:Ymn s h hp out root sec live kinds ->aligned 3 hp ->YBZ s h hp root sec live kinds a ->Ygy out<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros(_&_&Room&Low&High&_&Blocks&_&_&_&_&Stored&Above)Al[(n&In&L&R)|[Hdr|(n&key&len&In&K&P&L&Cell)]].
- specialize(High n In);pose proof(proj1 Blocks n In);lia.
- destruct Hdr as[->| ->];[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[exact(Above n In K key len P L a Cell)|].
destruct(Stored n In K)as(k&l&P' &L' &Sl&_);rewrite P in P';injection P' as<-;rewrite L in L';injection L' as<-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i&Bound&_);change(i<0)in Bound;lia|].
pose proof(YcF3 key len _ a Fit(w2n_lt hp)Cell)as Small.
destruct Cell as(i&_& ->);unfold byte_align in*;rewrite w2n_align in*.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(key+n2w i)%w/8*8+8<=w2n hp);change(w2n(key+n2w i)%w/8*8<w2n hp)in Small;lia.
Qed.
Theorem Ydwr {F}(start s t:state 64 F)cache h out sec region ret:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start YFF s ->w2n YG<=w2n cache ->
(forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->Ydwl s cache h out sec region ->evaluate(YFF,s)=(Some(panSem.Return ret),t) ->Ydwl t cache h out sec region.
Proof.
intros M B Constants P S At Floor Scratch(hp&row&root&live&kinds&Addr&Size&Row&G&Paths&Apart)Run.
destruct(YdsW start s M B At)as(old&Ptr&_&Lim&Al).
pose proof(proj1 G)as H;unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|split;[lia|exact Lim]]).
set(lo:=N.min(w2n cache)(Ygy out)).
assert(Sp:w2n YG<=lo)by(unfold lo,Ygy;lia).
assert(Nib:forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p Found;pose proof(YdsY start s M B At out(proj1(proj2 G))p Found);pose proof(Scratch p Found);unfold lo,Ygy;lia. }
assert(End:lo<=w2n hp)by(destruct G as(_&_&Room&Low&_);unfold lo;lia).
destruct(YdtI true start s t hp lo 0(Some(panSem.Return ret))M B Constants P S At Run(N.le_0_l _)Sp Nib End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl)))as((top&Last&Grow&_) &Words).
eapply(Ydwp s t cache h hp top out root sec row live kinds region YFF _ Addr Size Row G Paths Apart Last Grow);
[exact(Yar _ _(proj1 mpt_scratch_checks)(YFF,s)(YP _ _(proj1 M)_ _ At)eq_refl _ _ Run)|exact Run| |].
- intros b n a Seg Cell;destruct(YduM s hp row b n a(proj1 Row)Seg Cell);apply Words;unfold lo;try rewrite<-Addr;lia.
- intros a In;destruct(Ydwq s h hp out root sec live kinds a G Al In);apply Words;unfold lo;lia.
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoX Qaoe Qaof Qaod QanH QaoV Qalc Qakm Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M QCh Qvi Qi3 QfR Qd0.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Lemma Ydws {F}(s t:state 64 F)cache h out sec region:Yl t=Yl s ->Ydwl s cache h out sec region ->Ydwl t cache h out sec region.
Proof.
intros Frame(hp&row&root&live&kinds&A&Z&Row&G&Paths&P).
exists hp,row,root,live,kinds;split;[exact A|split;[exact Z|split;[exact(Yib s t hp row Frame Row)|]]].
change(Ymn(Yl t)h hp out root sec live kinds/\YgL(Yl t)(w2n hp)region live kinds/\
forall a,YBZ(Yl t)h hp root sec live kinds a ->YDI hp row a).
rewrite Frame;exact(conj G(conj Paths P)).
Qed.
Theorem Ydwt {F}(start en caller t:state 64 F)cache h out sec region pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en YXo caller ->Ya caller(strlit "cache")cache ->YdtU en cache ->Ydwl caller cache h out sec region ->QJ.entry_call caller(strlit "htab_set")[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->Ydwl t cache h out sec region.
Proof.
intros M B Outer At Tab Items Prior Enter Run.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct QanI.cache_heap_checked as(W&I).
destruct(YB1 _ W I eq_refl eq_refl eq_refl start caller YXo M B eq_refl Site)as(top&Ptr&_&Lim&Al).
set(args:=[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]:list(exp 64))in*.
destruct(Ydl caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter QanI.table_decl eq_refl eq_refl)as(tab& -> &E&T).
change(Ya caller(strlit "cache")tab)in E;unfold Ya in E,Tab;rewrite Tab in E;injection E as<-.
destruct(Ydl caller _ args _ ls rt _ _ _ 1%nat _ _(proj1 Ms)Enter QanI.table_decl eq_refl eq_refl)as(key&_&Ev&K).
destruct(Ydl caller _ args _ ls rt _ _ _ 2%nat _ _(proj1 Ms)Enter QanI.table_decl eq_refl eq_refl)as(value&_&_&V).
pose proof(YdsP en caller cache key(path_mapped _ _ _ _ M Outer)At Ev(fun x Site=>Items _ x(or_introl eq_refl)Site))as Fit.
set(z:=set_locals ls(dec_clock caller))in*.
destruct(Ydws caller z cache h out sec region eq_refl Prior)as(hp&row&root&live&kinds&A&Sz&R&G&Paths&Apart).
pose proof(proj1 G)as H;change(Yo caller hp)in H;unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(Ydwe z t h hp out root sec live kinds row key value ret region G Paths R Al Lim ltac:(rewrite Sz,A;exact Fit)Ms ltac:(rewrite A;exact T)K V Apart Run)as(next&r&Ht&Grow&Addr&Size&New&Graph&Zone&Sep).
exists next,r,root,live,kinds;split;[congruence|split;[congruence|exact(conj New(conj Graph(conj Zone Sep)))]].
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
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QamF Qeq Qd0 QbJ.
Local Definition reset_index:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition Y6S:=match account_tail with Seq _(Seq loop _)=>loop|_=>Skip end.
Local Definition Ydwu:=match account_tail with Seq _(Seq _ later)=>later|_=>Skip end.
Local Example tail_shape:account_tail=Seq reset_index(Seq Y6S Ydwu) /\
List.filter QanI.YdtK(subs Ydwu)=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydwv {F}(en caller:state 64 F):lreach account_tail en YXo caller ->exists u,Yl u=Yl en/\lreach account_tail en Y6S u/\lreach Y6S u YXo caller.
Proof.
intros Path;rewrite(proj1 tail_shape)in Path|-*.
destruct(lreach_seq _ _ _ _ _ Path)as[(Bad&_)|[Bad|(u&Assign&Inside)]];[discriminate Bad| |].
{ pose proof(lreach_first _ _ _ _ Bad)as[(E&_)|(child&st&Edge&Tail)];[discriminate E|inversion Edge]. }
destruct(lreach_seq _ _ _ _ _ Inside)as[(Bad&_)|[Loop|(z&_&Tail)]];[discriminate Bad| |].
- exists u;split;[destruct(YcY _ _ _ _ Assign)as(w&_& ->);reflexivity|split;[|exact Loop]].
eapply lrs;[eapply lrs;[apply lr0|exact(l_seqr _ _ _ _ Assign)]|apply l_seql].
- assert(In:List.In YXo(List.filter QanI.YdtK(subs Ydwu)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Tail)|reflexivity]).
rewrite(proj2 tail_shape)in In;contradiction.
Qed.
End Qaoh.
Module Qaoi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qhv Qaog Qaof Qaod Qaoh QamF Qalf QamG QanI Qd0 QbJ Qfv Qvu QbG QbE Qai Qan QdD QaVI Qamw Qam QcR Qeq.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition leaf(p:prog 64):=match p with Skip|Assign Local _ _=>true|_=>Y4L p||QanI.YdtK p end.
Local Definition bound f:=Ydif f||bool_decide(f=strlit "ws_get_account_optional").
Local Example loop_check:normal_region_check leaf bound Y6S=true/\
List.filter QanI.YdtK(subs Y6S)=[YXo] /\
forallb(fun p=>negb(leaf p)||match p with While _ _=>false|_=>forallb(fun x=>negb(QanI.YdtK x))(List.tl(subs p))end)(subs Y6S)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydww {F}(start en u caller:state 64 F)cache h out sec region:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->lreach replay en Y6S u ->Ya u(strlit "cache")cache ->w2n YG<=w2n cache ->
(forall ptr,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->YdtU en cache ->Ydwl u cache h out sec region ->
(forall p,Y4L p=true ->YRc Y6S u(fun s=>Ydwl s cache h out sec region)p) ->lreach Y6S u YXo caller ->Ydwl caller cache h out sec region.
Proof.
intros M B Constants P S En Loop Cache Floor Nib Items Init Block Site.
set(Own:=fun s:state 64 F=>Ydwl s cache h out sec region).
assert(Same:forall s t,Yl t=Yl s ->Own s ->Own t)by(intros;apply(Ydws s t);assumption).
assert(Atom:forall p,leaf p=true ->YRc Y6S u Own p).
{ intros p Mark;destruct(Y4L p)eqn:Alloc;[exact(Block p Alloc)|].
intros s t At Prior Run;destruct(QanI.YdtK p)eqn:Write.
- assert(In:List.In p(List.filter QanI.YdtK(subs Y6S)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Write]).
rewrite(proj1(proj2 loop_check))in In;destruct In as[<-|[]].
destruct(call_none _ _ _ _ Run)as(pc&ls&rt&ret&last&Enter&Body& ->).
assert(C:Ya s(strlit "cache")cache)by(unfold Ya;rewrite(YiR(strlit "cache")Y6S u YXo s ltac:(vm_compute;reflexivity)At);exact Cache).
apply(Same last);[reflexivity|exact(Ydwt start en s last cache h out sec region pc ls rt ret M B En(QanN.YLW _ _ _ _ _ _ Loop At)C Items Prior Enter Body)].
- destruct p;cbn[leaf]in Mark;try solve[rewrite Alloc,Write in Mark;discriminate];try discriminate.
+rewrite evaluate_eqn in Run;injection Run as<-;exact Prior.
+destruct v;try discriminate;destruct(YcY _ _ _ _ Run)as(x&_& ->);apply(Same s);[reflexivity|exact Prior]. }
assert(Bind:forall key sh f args tail(s t:state 64 F),bound f=true ->lreach Y6S u(DecCall key sh f args tail)s ->lchild(DecCall key sh f args tail)s tail t ->Own s ->Own t).
{ intros key sh f args tail s t Name At Edge Prior;inversion Edge;subst.
pose proof(QanN.YLW _ _ _ _ _ _ Loop At)as Route.
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _ Route))as Actual.
pose proof(YP _ _(proj1 M)_ _ Actual)as C.
match goal with E:QJ.entry_call s f args ?pc ?ls ?rt|- _=>pose proof(YbN _ _ _ _ _ _ _ _ _ Actual(conj eq_refl eq_refl)E)as Visit;destruct E as(vs&_&Lookup&_)end.
unfold bound in Name;apply orb_true_iff in Name as[Read|Name].
- rewrite C in Lookup;match goal with R:evaluate(?p,set_locals ?ls(dec_clock s))=(Some(panSem.Return _),?z) |- _=>pose proof(ProofBatch0063.Qal3.Ydii f Read vs p ls _ Lookup(set_locals ls(dec_clock s))z _ C R)as Eq end.
apply(Same s);[exact Eq|exact Prior].
- apply bool_decide_spec in Name;subst f;pose proof(Yaj _ _ _ _ _ _ _ _ _ C(proj1 ProofBatch0064.Qamw.storage_frame_decls)Lookup)as ->.
match goal with R:evaluate(_,?st)=(Some(panSem.Return ?ret),?z) |- _=>apply(Same z);[reflexivity|exact(Ydwr start st z cache h out sec region ret M B Constants P S Visit Floor Nib(Same s st eq_refl Prior)R)]end. }
destruct(Ydop Y6S u Own leaf bound Same Atom Bind YXo caller(proj1 loop_check)Init Site)as[(_&Done)|(p&s&Leaf&Reach&Prior&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&t&Edge&Route)];[exact Prior|].
pose proof(proj1(forallb_forall _ _)(proj2(proj2 loop_check))p(lreach_sub _ _ _ _ Reach))as Clear.
cbn beta in Clear;rewrite Leaf in Clear;cbn[negb orb]in Clear.
pose proof(lreach_sub _ _ _ _ Route)as In;exfalso;destruct Edge;try discriminate;match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In YXo xs)end;try solve[cbn[subs List.tl];exact In|cbn[subs List.tl];apply in_app_iff;auto|destruct(negb _)in In;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear YXo Incl)as Bad;discriminate Bad.
Qed.
End Qaoi.
Module Qaoj.
Import Base Classical.
Import words.
Import panSem.
Import QalA Qal9 Qal7 QaP Qrr Q3M Q1H QRR QS9 Qaex Qaw Qzl QZ Qae QBS QCh.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QamE Qalz Qalb QN QT Qaf.
Import Ast.
Import QyJ Qas QaI Qip Qjg QU QaS QQ QJ ProtectedGlobal Qag Qa2 Qad.
Import QanH QaoV.
Theorem Ydwx {F}(s t:state 64 F)h hp out root sec live kinds row key value ret:Ymn s h hp out root sec live kinds ->YgL s(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds ->mapped s ->w2n hp<=w2n Yz ->Ybd s hp row ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(forall a,YBZ s h hp root sec live kinds a ->YDI hp row a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YOn t h out sec.
Proof.
intros Graph Paths M Lim Ready T KeyArg V Apart Run.
pose proof(proj1 Graph)as Hp;pose proof Graph as(_&_&_&_&_&_&Blocks&_).
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact Hp|lia]).
destruct(YGG(w2n hp)s t _ M Alloc Run Logic.I)as(next&Next&Rise&_).
set(writes:=fun a=>~YBZ s h hp root sec live kinds a).
assert(Change:YvQ writes(memory s)(memory t)).
{ intros a Off;apply(Ydwb s t hp row key value ret a Ready Hp Lim M T KeyArg V Run),Apart.
destruct(classic(YBZ s h hp root sec live kinds a));[assumption|contradiction]. }
assert(Nodes:Yin(cells(YNl h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:Yin(cells(Y80 h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:Yin(YdkB s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
assert(Hash:FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch")).
{ exact(Yar _ _(proj1 mpt_scratch_checks)(Yi guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run). }
pose proof(YdkC s t h hp next out root sec live kinds(Yi guestFn_htab_set) (Some(panSem.Return ret))writes Graph Next Rise Hash Run Change Nodes Head Slices)as End.
exists next,root,live,kinds;split;[exact End|split;[destruct End as(_&_&_&_&_&_&_&_&_&_&_&E&_);exact E|]].
intros n In K digits len P L a Cell.
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;refine(Nodes(n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;cbn[Ydr]in Fit|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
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
Import Qamc QamG QamF QamE Qalh Qalf Qamq Qae QamR QamP QamO Qamd QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu Qch Qhv Qtl Qamv Qamw Qfv QPV Qam QaVI Qac Qamx Qan1 QanG QanH Ql7 QaI QyJ Qas Qnq Qvu QbG Qab Qvi Qi3 QfR Qj1 Qax.
Open Scope N_scope.
Import QanI.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition Ydwy {F}(start:state 64 F):Prop:=forall en s caller h out,reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->lreach account_tail s YXo caller ->YOn caller h out(n2w 1) ->exists hp root live kinds row,Ya caller(strlit "cache")(Yx row) /\
Ymn caller h hp out root(n2w 1)live kinds/\
YgL caller(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds/\
Ybd caller hp row/\
forall a,YBZ caller h hp root(n2w 1)live kinds a ->YDI hp row a.
Theorem Ydwz {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->Ydwy start ->YdsQ start.
Proof.
intros M B Constants P S Sites Rows en s h out Outer Visit H.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Visit))as Tail.
refine(Yds8 start en s h out(n2w 1)M B Sites Outer Visit H _ _).
2:{ intros u t ret At Run Own;exact(YdtJ start u t h out(n2w 1)ret M B Constants P S(Yn _ _ _ _ _ _ Tail At)Own Run). }
intros caller t At Own Run;destruct(Rows en s caller h out Outer Visit H At Own)as(hp&root&live&kinds&row&Tab&Graph&Paths&Ready&Apart).
pose proof(Yn _ _ _ _ _ _ Tail(Yac _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as MC.
destruct QanI.cache_heap_checked as(W&I).
destruct(YB1 _ W I eq_refl eq_refl eq_refl start caller YXo M B eq_refl Site)as(old&Ptr&_&Lim&_).
pose proof(proj1 Graph)as Hp;unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(call_none _ _ _ _ Run)as(body&ls&rt&ret&last&Enter&Exec& ->).
let args:=eval hnf in YXo in lazymatch args with Call _ _ ?xs=>set(av:=xs)end.
destruct(Ydl caller _ av body ls rt _ _ _ 0%nat _ _(proj1 MC)Enter QanI.table_decl eq_refl eq_refl)as(tab& -> &Addr&T).
change(FLOOKUP(locals caller)(strlit "cache")=Some(ValWord tab))in Addr;rewrite Tab in Addr;injection Addr as<-.
destruct(Ydl caller _ av _ ls rt _ _ _ 1%nat _ _(proj1 MC)Enter QanI.table_decl eq_refl eq_refl)as(key&_&_&K).
destruct(Ydl caller _ av _ ls rt _ _ _ 2%nat _ _(proj1 MC)Enter QanI.table_decl eq_refl eq_refl)as(value&_&_&V).
set(entry:=set_locals ls(dec_clock caller)).
assert(Row:Ybd entry hp row).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(YlA caller entry hp hp _ _ _(table_lanes row)_ Content(N.le_refl _)Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
exact(Ydwx(set_locals ls(dec_clock caller))last h hp out root(n2w 1)live kinds row key value ret Graph Paths MC Lim Row T K V Apart Exec).
Qed.
End Qaoj.
Module Qaok.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QcA Qvu QbG QCh Qaoi Qaog Qaod Qaoh QamG QamF Qaoj Qalf Qd0 QbE Qai Qan QdD Qalz Qalb QRR Qal9 QanH QaoV Qcp Qam.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Theorem Ydx0 {F}(start en s caller:state 64 F)cache h out sec:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "cache")cache ->w2n YG<=w2n cache ->
(forall ptr,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->YdtU en cache ->Ydwl s cache h out sec(OutsideInterval(Ygy out)(w2n h)(w2n h+16)) ->
(forall u,lreach account_tail s Y6S u ->forall p,Y4L p=true ->YRc Y6S u(fun st=>Ydwl st cache h out sec(OutsideInterval(Ygy out)(w2n h)(w2n h+16)))p) ->lreach account_tail s YXo caller ->exists hp root live kinds row,Ya caller(strlit "cache")(Yx row) /\
Ymn caller h hp out root sec live kinds/\
YgL caller(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds/\
Ybd caller hp row/\
forall a,YBZ caller h hp root sec live kinds a ->YDI hp row a.
Proof.
intros M B Constants P S En Tail Cache Floor Nib Items Init Block Site.
destruct(Ydwv s caller Site)as(u&Frame&Loop&At).
assert(Keep:keeps_local(strlit "cache")account_tail&&nobind(strlit "cache")account_tail=true)by(vm_compute;reflexivity).
assert(C:Ya u(strlit "cache")cache)by(unfold Ya;rewrite(YiR _ _ _ _ _ Keep Loop);exact Cache).
destruct(Ydww start en u caller cache h out sec _ M B Constants P S En(QanN.YLW _ _ _ _ _ _ Tail Loop)C Floor Nib Items(Ydws s u _ _ _ _ _ Frame Init)(Block u Loop)At)as(hp&row&root&live&kinds&Addr&Size&Row&Graph&Paths&Apart).
exists hp,root,live,kinds,row;split;[rewrite Addr;unfold Ya;rewrite(YiR _ _ _ _ _ Keep Site);exact Cache|exact(conj Graph(conj Paths(conj(proj1 Row)Apart)))].
Qed.
End Qaok.
Module Qaol.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoY QaoU QaoV QanH Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M Qaof Qaoe Qam8 Qali QCh.
Theorem Ydx1 {F}(s t:state 64 F)h hp next out root r sec live kinds more ks row fence:Ybd s fence row ->88<=w2n fence ->w2n fence<=w2n hp ->w2n fence+24<=w2n next ->aligned 3 next ->Ymn t h next out r sec more ks ->YdoX hp live kinds next more ks ->Ydmd s t hp live kinds more ks ->
(forall a,YBZ s h hp root sec live kinds a ->YDI hp row a) ->forall a,YBZ t h next r sec more ks a ->YDI next row a.
Proof.
intros Ready Low Old Room Al G(Rise&Stay&Born)Paths Prior a At.
pose proof(Ydwq t h next out r sec more ks a G Al At)as(_&End).
assert(Fresh:w2n hp<=w2n a ->YDI next row a).
{ intros Floor;exists fence,(w2n next-w2n fence).
assert(C:YB fence(w2n next-w2n fence)a)by(unfold YB;lia).
split;[exact Low|split;[lia|split;[apply(Ydwf s fence row);[exact Ready|lia]|split;[exact C|]]]].
eapply(Yblf _ _ _ next Low);[lia|lia|exact C]. }
assert(FromOld:YBZ s h hp root sec live kinds a ->YDI next row a)by(intro It;exact(Ydwo hp next row a Rise(Prior a It))).
destruct At as[(n&In&Left&Right)|[Head|Path]].
- destruct(Born n In)as[Was|Above];[apply FromOld;left;exists n;destruct(Stay n Was)as(_&Eq);rewrite Eq in Right;auto|apply Fresh;lia].
- apply FromOld;right;left;exact Head.
- destruct(Paths a Path)as[Was|New];[apply FromOld;right;right;exact Was|exact(Fresh New)].
Qed.
End Qaol.
Module Qaom.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qal9 Qam0 Qalb Qam8 QamA Qal8 QJ Qaf QG QQ QFB QqT QaX QU QN QT QCh Q1H QaLn Q0C QaKy QaN Qaw QaB QaY QaC QalY Qa6H Qao QrF Qbw QfT Qrr QaP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QU1 Qalc Qali QalA Qal7 QaP Qrr.
Theorem Ydx2 {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->vp<>n2w 0 ->vn<>n2w 0 ->YzV hp h kinds live vp vn ->Ymn s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->YgL s(w2n hp)(OutsideInterval(Ygy out)(w2n h)end_)live kinds ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists next r more ks,Ymn t h next out r sec more ks/\
YgL t(w2n next)(OutsideInterval(Ygy out)(w2n h)end_)more ks/\
YdoX hp live kinds next more ks/\Ydmd s t hp live kinds more ks.
Proof.
intros M B At H P L Pnz Lnz Val Graph Gap Room Paths Run.
set(region:=InheritedOrFresh(w2n hp)(fun x=>YdkB s live kinds(n2w x))).
assert(Origin:YgL s(w2n hp)region live kinds).
{ split;[exact(proj1 Paths)|];intros n In K k l KP KL a Cell;left;rewrite n2w_w2n;exists n,k,l;auto. }
assert(Fit:YRj region<=w2n hp).
{ unfold region;cbn[YRj];destruct Graph as(_&_&_&Low&_);lia. }
destruct(YcHw _ _ _ _ _ _ _ _ Run)as(en&last&Edge&Tail& ->).
destruct(YdnO start s en h hp out root sec live kinds vp vn region M B At H Graph Val Origin Fit Edge)as(Hm&top&len&Data&Value&Key&Fresh&Al&Buf&Grow&Region).
assert(Locs:Ya en(strlit "vptr")vp/\Ya en(strlit "vlen")vn).
{ destruct(Yma _ _ _ _ _ _ _ _ _ _ setter_binding_path(YP _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr&Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&endstate&Read&Rest& ->).
destruct(YDD _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFR en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_&_&_&_&_&_&_&_&_& (R&_) &_);exact R. }
rewrite Cell in Stored;injection Stored as<-;clear Cell.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in*;destruct(YaD p q caller endstate ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h/\Ya caller(strlit "root")old/\Ya caller(strlit "vptr")vp/\Ya caller(strlit "vlen")vn/\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah&Ar&Ap&An&Ak).
let g:=eval hnf in YHP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBy Yx4,caller)=(None,before))in Step;assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(YnW _ _ _ _ G)in Step.
destruct(Ydof start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)as(r&Hret&Rret&next&more&ks&Pool&New& (Rise&Same&Born) &Child).
assert(Zone:YgL before(w2n next)(OutsideInterval(Ygy out)(w2n h)end_)more ks).
{ split;[exact(proj1 New)|];intros n In K k l KP KL a Cell.
destruct(proj2 New n In K k l KP KL a Cell)as[Was|Above].
- rewrite n2w_w2n in Was;destruct Was as(oldnode&oldkey&oldlen&WA&WK&WP&WL&WC).
exact(proj2 Paths oldnode WA WK oldkey oldlen WP WL a WC).
- apply YdmE;cbn[YRj];destruct Graph as(_&_&_&Low&_);lia. }
destruct(Ydoi before endstate h next out r sec more ks ret end_ Hret Rret Pool Zone Child Gap Store)as(Done&Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|]].
split;[split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]]|].
destruct Pool as(_&_&_&_&_&Apart&Blocks&_).
destruct(YcHt before endstate h r ret Hret Rret Store)as(_&_&Writes).
assert(Change:YvQ(fun a=>a=h)(memory before)(memory endstate))by(intros a Ne;rewrite Writes;destruct(decide _);congruence).
assert(Nodes:Yin(cells(YNl h next ks more))(fun a=>a=h)).
{ intros a(n&In&Lower&Upper) ->;destruct(Apart n In);lia. }
pose proof(YdmR before endstate h next next out r sec more ks region _ Blocks New Change Nodes Done)as After.
intros a(n&k&l&In&K&Pk&Ln&Cell);destruct(proj2 After n In K k l Pk Ln a Cell)as[Was|Allocated];
[rewrite n2w_w2n in Was;now left|now right].
Qed.
End Qaom.
Module Qaon.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaok Qaol Qaom Qaog Qaod QaoY QaoU QaoV QanH Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M Qam8 Qali QCh.
Lemma Ydx3 hp row w base bytes:YDI hp row w ->YZ row base bytes ->YB base bytes w ->False.
Proof.
intros(b&n&Low&End& (Header&Keys&Nodes&Ord) &C&_)Seg In.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YB,YV in*;lia.
Qed.
Import Qzl.
Lemma Ydx4 {F}(s:state 64 F)h hp root sec live kinds row base bytes w:Yke(w2n hp)live kinds ->
(forall x,YBZ s h hp root sec live kinds x ->YDI hp row x) ->YZ row base bytes ->YB base bytes w ->~Yv2 live kinds w.
Proof.
intros(Fits&_)Away Seg Word(node&Inside&Bounds).
pose proof(Fits node Inside)as Top.
set(stop:=w2n node+Ydr(kinds node)).
assert(Size:8<=Ydr(kinds node))by(destruct(kinds node);cbn;lia).
set(pos:=N.min(w2n w)(stop-8)).
assert(At:w2n(n2w pos:word 64)=pos)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold pos;pose proof(w2n_lt w);lia]).
assert(G:YBZ s h hp root sec live kinds(n2w pos)).
{ left;exists node;split;[exact Inside|];rewrite At;unfold pos,stop;lia. }
destruct(Away _ G)as(b&n&Low&End& (Header&Keys&Nodes&Ord) &C&_).
unfold YB in Word,C;rewrite At in C;unfold pos,stop in C.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YV in*;unfold YcX in*;lia.
Qed.
End Qaon.
Module Qaoo.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbH Qdk QaS Qf4.
Import Qip Qa2 ProtectedGlobal Qag QQ.
Import finite_map.
Definition Ydx5:=List.map strlit["memzero";"memcpy";"mpt_fail";"node_invalidate";"memeq";"min";"common_prefix_length";"node_new_leaf";"node_new_ext";"node_new_branch";"_create_branch_from_two_leaves";"_insert_into_leaf";"_split_extension";"_mpt_insert_node"].
Definition Ydx6:=fold_left Yqn Ydx5 YMp.
Import QaKy.
Example mpt_heap_checked:arena_check Ydx6 Yx4=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydx7 {F}:@Y7c YER F Yx4.
Proof.
refine(YpQ _ Y82 _ _ _ mpt_heap_checked).
exact(YoE Yqn(@YsC YER F)
(@YCP YER Y82 F)Ydx5 YMp YbkA).
Qed.
End Qaoo.
Module Qaop.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah.
Import alignment.
Import QC6 QzY QWH QjY QaMG Qa6I Qa6J Qql QH2 QsA QaMN Qyk Qqo QS9 Q1H QaKz Qam1 Qam2 Qalb QalV QRR Qaf QaLQ Qa7T QaLR Qaw QVf Qfu QaLS QaKQ Qdq Qab Qa7A Qa5 Qala QalZ QalY QaSh QalK Qal8 Qal7 QalW QalX QBS Qae Qam3.
Theorem Ydx8 {F}(start s t:state 64 F)h hp out sec live kinds x y z nib len child ret lo:let call:=panLang.Call None(strlit "node_new_ext")[x;y;z]in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Ymo s h hp out sec live kinds ->YgI live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->YgL s(w2n hp)lo live kinds ->Yqm s(w2n hp)lo live kinds nib len ->evaluate(call,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros call M B At Pool Ch X Y Z Paths Ks E.
destruct(evaluate_invariants _ _ _ _ E)as(DE&_&BeE&_).
destruct(YcJ4 s t _ _ ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yh(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yi guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Cn).
assert(Pe:Ymo entry h hp out sec live kinds)by exact Pool.
destruct(YdmB start entry u h hp out sec live kinds nib len child ret M B Site Pe Ch N Len Cn Run)as(_&_&Old&_).
intros w Small;rewrite(f_equal fst MG:memory t=memory u);exact(Old w Small).
Qed.
Theorem Ydx9 {F}(start s t:state 64 F)h hp out sec live kinds nib pl br ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y3u s ->Ymo s h hp out sec live kinds ->live br ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->YgL s(w2n hp)lo live kinds ->Yqm s(w2n hp)lo live kinds nib pl ->evaluate(Y3u,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In X Y Z Paths Ks E.
let p:=eval hnf in Y3u in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w).
{ intro R;destruct(Yl7 s t(Var Local(strlit "br"))br ret Z R)as(-> & ->);auto. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb8q s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
exact(Ydx8 start s t h hp out sec live kinds _ _ _ nib pl br ret lo M B Side Pool(or_intror In)X Y Z Paths Ks Tail).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
Theorem YdxA {F}(start s t:state 64 F)h hp out sec live kinds node ek el rk rl pl vp vn ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJ6 s ->Ymo s h hp out sec live kinds ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YzV hp h kinds live vp vn ->
((el-pl)%w<>n2w 0 ->exists i,i<16/\w2n(byte_align(ek+pl)%w)<w2n hp/\eval s(LoadByte(panLang.Const(ek+pl)%w))=Some(ValWord(n2w i))) ->
((rl-pl)%w<>n2w 0 ->exists i,i<16/\w2n(byte_align(rk+pl)%w)<w2n hp/\eval s(LoadByte(panLang.Const(rk+pl)%w))=Some(ValWord(n2w i))) ->aligned 3 hp ->YgL s(w2n hp)lo live kinds ->Yqm s(w2n hp)lo live kinds ek el ->Yqm s(w2n hp)lo live kinds rk rl ->w2n pl<=w2n el ->w2n pl<=w2n rl ->evaluate(YcJ6,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Pl Vp Vn V Key1 Key2 HAl Paths KsE KsR Le1 Le2 E.
pose proof(w2n_lt hp)as HpL.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof Mem as((_&Values&_) &_).
destruct(Values node 48 In ltac:(rewrite Kn;reflexivity))as(D48&D56&_).
pose proof(Ydlx h hp kinds live(memory s)node 48 Mem In ltac:(rewrite Kn;reflexivity))as V1.
let p:=eval hnf in YcJ6 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y3u,s)=(Some(panSem.Return ret),t))in E.
pose proof(Y0n _ _ _ _ _ _ _ _ E)as Tick.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&Args&L&Run&End& ->).
assert(Enter:QJ.entry_call s(strlit "_create_branch_from_two_leaves")es pc ls rt)by(exists vs;split;[exact Args|split;[exact L|lia]]).
assert(AtB:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Enter]).
assert(D:FLOOKUP Yh(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
assert(L48:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]))=Some(ValWord(theWord(memory s(node+n2w 48)%w))))by(apply YdmC;[exact N|rewrite(proj2 Ms);exact D48]).
assert(L56:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 56)]))=Some(ValWord(theWord(memory s(node+n2w 56)%w))))by(apply YdmC;[exact N|rewrite(proj2 Ms);exact D56]).
unfold es in Args;cbn[extra.OPT_MMAP]in Args;rewrite L48,L56 in Args;cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Pc:Ymo callee h hp out sec live kinds)by exact Pool.
assert(I1:Ydm6 callee h hp hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,(theWord(memory s(node+n2w 48)%w)),(theWord(memory s(node+n2w 56)%w)).
unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[change(56)with(48+8);exact V1|exact Key1]. }
assert(I2:Ydm6 callee h hp hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,vp,vn.
unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[exact V|exact Key2]. }
assert(SK1:YdnW callee(w2n hp)lo live kinds(strlit "k1")(strlit "l1")).
{ exists(ek+pl)%w,(el-pl)%w;split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(Ydne el pl Le1);rewrite<-(n2w_w2n pl)at 1;exact(YdmK s _ lo live kinds ek el(w2n pl)HpL KsE Le1). }
assert(SK2:YdnW callee(w2n hp)lo live kinds(strlit "k2")(strlit "l2")).
{ exists(rk+pl)%w,(rl-pl)%w;split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(Ydne rl pl Le2);rewrite<-(n2w_w2n pl)at 1;exact(YdmK s _ lo live kinds rk rl(w2n pl)HpL KsR Le2). }
assert(Pac:YgL callee(w2n hp)lo live kinds)by exact Paths.
destruct(YdnY start callee z h hp out sec live kinds v lo M B AtB Pc I1 I2 Pac SK1 SK2 Run)as(-> &next&more&ks&P&R&T&G&Up&Old&Frz&PZ).
destruct(evaluate_invariants _ _ _ _ Run)as(DZ&_&BZ&_).
lazymatch type of End with evaluate(_,?state)=_=>set(en:=state)in*end.
assert(Site:reached QG.entry_call start Y3u en).
{ eapply reached_child;[exact At|eapply continuation_run;[exact Enter|exact Run|reflexivity|reflexivity]]. }
assert(Ls:Ya en(strlit "ek")ek/\Ya en(strlit "pl")pl/\Ya en(strlit "br")hp).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Ls as(A&Pq&C).
assert(Pen:Ymo en h next out sec more ks)by exact P.
assert(PE:YgL en(w2n next)lo more ks)by exact PZ.
assert(KE:Yqm en(w2n next)lo more ks ek pl).
{ change(Yqm z(w2n next)lo more ks ek pl).
apply(YdmI callee z hp next lo live kinds more ks ek pl HAl G DZ BZ);
[intros a A0;apply Frz;lia|exact Up|intros n I;exact(proj2(Old n I))|exact(YdmL s _ lo live kinds ek el pl KsE Le1)]. }
intros w Small;etransitivity;[exact(Ydx9 start en u h next out sec more ks ek pl hp ret lo M B Site Pen R A Pq C PE KE End w ltac:(lia))|exact(Frz w Small)].
Qed.
Theorem YdxB {F}(start s t:state 64 F)h hp out sec live kinds node ek el rk rl vp vn ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y7S s ->Ymo s h hp out sec live kinds ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YzV hp h kinds live vp vn ->aligned 3 hp ->YgL s(w2n hp)lo live kinds ->Yqm s(w2n hp)lo live kinds ek el ->Yqm s(w2n hp)lo live kinds rk rl ->evaluate(Y7S,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Vp Vn V HAl Paths KsE KsR E.
pose proof KsE as(Old&_);pose proof KsR as(Incoming&_).
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPF(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6J.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb0s en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
assert(Mem:memory after=memory s)by exact(f_equal fst Obs).
assert(G:globals after=globals s)by exact(f_equal snd Obs).
assert(Pa:Ymo after h hp out sec live kinds)by exact(YdnQ s after h hp out sec live kinds Mem G Pool).
pose proof(YdnR s after ek el(w2n hp)Mem D BE Old)as OldA.
pose proof(YdnR s after rk rl(w2n hp)Mem D BE Incoming)as IncA.
pose proof(w2n_lt hp)as HpL.
assert(Lw:forall k w,k<>strlit "pl" ->Ya s k w ->Ya after k w).
{ intros k w Ne W;unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W. }
pose proof(Ydnc s after _ _ _ _ Mem D BE Paths)as PA.
pose proof(Ydnd s after _ _ _ _ _ _ Mem D BE KsE)as KA.
pose proof(Ydnd s after _ _ _ _ _ _ Mem D BE KsR)as RA.
intros w Small;change(memory u w=memory s w);rewrite<-Mem.
apply(YdxA start after u h hp out sec live kinds node ek el rk rl pl vp vn ret lo M B Site Pa In Kn);try(apply Lw;[discriminate 1|assumption]).
- unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact V.
- intros Nz;exact(YdnP after ek el pl(w2n hp)HpL OldA B1 Nz).
- intros Nz;exact(YdnP after rk rl pl(w2n hp)HpL IncA B2 Nz).
- exact HAl.
- exact PA.
- exact KA.
- exact RA.
- exact B1.
- exact B2.
- exact End.
- exact Small.
Qed.
End Qaop.
Module Qaoq.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah.
Import alignment.
Import QC6 QzY QWH QjY QaMG QH2 QsA QaMN Qyk QS9 Q1H QaKz QalV QRR Qaf QaLQ Qa7T QaLR Qaw QVf Qfu QaLS QaKQ Qdq Qa7A Qa5 Qala QalK QBS Qae QaKK Q5q QalN QalP Qam2 Qa6G QDV Qlf Qa0L Qfv Qam4 QaFm Qoi Qw0 Qzl QaSl QfD QaU5 QaSh QpC QalX QalW Qal7 QalY QalZ Qalb QaG QaC QfT Qam5 Qam6 Qam1 QbJ QjP QA2 Qa0 Qa6I Qa6J Qql Qqo Qab QU Qal8 Qay QIr Qaop Qam7 Qam3.
Theorem YdxC {F}(start s t:state 64 F)h hp out sec live kinds node rk rl ptr len ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn__insert_into_leaf)s ->Ydlr s h ptr len hp out sec live kinds ->live node ->kinds node=leaf_block ->aligned 3 hp ->YgL s(w2n hp)lo live kinds ->Yqm s(w2n hp)lo live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yi guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->~Yv2 live kinds w ->memory t w=memory s w.
Proof.
intros M B At St In Kn HAl WP KsR N Rk Rl P L E.
pose proof(proj1(Ydm1 s h ptr len hp out sec live kinds)St)as(Pool&V).
destruct(YdmF s(w2n hp)lo live kinds node WP In ltac:(left;exact Kn))as(ek&el&K&Lk&KsE).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(Yzj s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(Yzj a node 40 el v Na Lk A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&Pv&Ln).
change(evaluate(Seq YVk Y7S,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YVk Y7S)en)in Site.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
assert(Sen:Ydlr en h ptr len hp out sec live kinds)by exact St.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YVk,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-.
rewrite YdnS in Probe;apply YcI8 in Probe.
destruct(Ybb _ _ _ _ _ _ _ _ Probe)as(vs&pc&ls&rt&vq&z' &u' &Args&Look&Compare&Tail& ->).
apply YcI8 in Tail;rewrite C in Look.
pose proof(YPF(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock en))z' _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Wl:forall k w,k<>strlit "eq" ->Ya en k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Se:Ydlr entry h ptr len hp out sec live kinds).
{ unfold Ydlr,Yo in*;rewrite(f_equal fst Obs:memory entry=memory en),(f_equal snd Obs:globals entry=globals en);exact Sen. }
assert(WN:Ya entry(strlit "node")node)by(apply Wl;[discriminate|exact Nd]).
assert(WPv:Ya entry(strlit "vptr")ptr)by(apply Wl;[discriminate|exact Pv]).
assert(WL:Ya entry(strlit "vlen")len)by(apply Wl;[discriminate|exact Ln]).
destruct(Ydnj entry u' node ptr len ret WN WPv WL Tail)as(Dt&Bt&Wt).
intros w Small Apart;change(memory u' w=memory s w);assert(Eq:memory entry=memory s)by exact(f_equal fst Obs).
rewrite<-Eq;destruct(classic(memory u' w=memory entry w))as[Done|Ne];[exact Done|].
exfalso;apply Apart;exists node;split;[exact In|];pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp);rewrite Kn in Fit|-*;cbn[Ydr]in Fit|-*;destruct(Wt w Ne)as[->| ->];rewrite Yq by lia;lia.
- destruct(YcL5 en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Pm:Ymo mid h hp out sec live kinds)by(apply(YdnQ en mid h hp out sec live kinds Mem G);exact Pool).
intros w Small _;change(memory z w=memory s w);rewrite<-(Mem:memory mid=memory s).
apply(YdxB start mid z h hp out sec live kinds node ek el rk rl ptr len ret lo M B Next Pm In Kn);try(unfold Ya;rewrite Loc;assumption).
+exact V.
+exact HAl.
+exact(Ydnc en mid _ _ _ _ Mem D BE WP).
+exact(Ydnd en mid _ _ _ _ _ _ Mem D BE KsE).
+exact(Ydnd en mid _ _ _ _ _ _ Mem D BE KsR).
+exact Run.
+exact Small.
Qed.
Theorem YdxD {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydo3 s ->aligned 3 hp ->Y2W s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=leaf_block ->Ya s(strlit "go")(n2w 0) ->evaluate(Ydo3,s)=(None,t) ->forall w,w2n w<w2n hp ->~Yv2 live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(Yrh _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Ck:clock s<>0).
{ intro Z;unfold Ydo3,Ydo1 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "_insert_into_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP Yh(strlit "_insert_into_leaf")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite N,K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
pose proof(YP _ _(proj1 M)_ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
assert(Hc:Ya c(strlit "node")node/\Ya c(strlit "rk")(key+level)%w/\Ya c(strlit "rl")(klen-level)%w/\
Ya c(strlit "vptr")vp/\Ya c(strlit "vlen")vn).
{ unfold c,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4&H5).
assert(Sc:Ydlr c h vp vn hp out sec live kinds)by(apply(proj2(Ydm1 c h vp vn hp out sec live kinds));exact(conj Pool V)).
assert(Pac:YgL c(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:Yqm c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(Ydne klen level Le);rewrite<-(n2w_w2n level)at 1.
change(Yqm s(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(YdmK s _ lo live kinds key klen(w2n level)HpL Ks Le). }
exact(YdxC start c z h hp out sec live kinds node(key+level)%w(klen-level)%w vp vn v lo M B AtL Sc In Kn HAl Pac Ksc H1 H2 H3 H4 H5 Call).
Qed.
End Qaoq.
Module Qaor.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah.
Import alignment.
Import QC6 QzY QWH QjY QaMG QH2 QsA QaMN Qyk QS9 Q1H QaKz QalV QRR Qaf QaLQ Qa7T QaLR Qaw QVf Qfu QaLS QaKQ Qdq Qa7A Qa5 Qala QalK QBS Qae QaKK Q5q QalN QalP Qam2 Qa6G QDV Qlf Qa0L Qfv Qam4 QaFm Qoi Qw0 Qzl QaSl QfD QaU5 QaSh QpC QalX QalW Qal7 QalY QalZ Qalb QaG QaC QfT Qam5 Qam6 Qam3 Qam1 QbJ QjP QA2 Qa0 Qa6I Qa6J Qql Qqo Qab QU Qal8 Qay QIr Qam7 Qou Qac.
Theorem YdxE {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydo2 s ->Y2W s h hp out sec live kinds lo key klen level vp vn(n2w 0) ->Ya s(strlit "go")(n2w 0) ->evaluate(Ydo2,s)=(None,t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&_&_)Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(Yrh _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Ck:clock s<>0).
{ intro Z;unfold Ydo2,Ydo1 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP Yh(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
pose proof(YP _ _(proj1 M)_ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hc:Ya callee(strlit "nib")(key+level)%w/\Ya callee(strlit "nlen")(klen-level)%w/\
Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vn).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4).
assert(Pc:Ymo callee h hp out sec live kinds)by exact Pool.
destruct(Ydm3 start callee z h hp out sec live kinds _ _ vp vn v M B AtL Pc V H1 H2 H3 H4 Call)as(_&_&Old&_).
exact Old.
Qed.
Theorem YdxF {F}(s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:Y2W s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=branch_block ->Ya s(strlit "go")(n2w 0) ->evaluate(Ydo7,s)=(None,t) ->forall w,~Yv2 live kinds w ->memory t w=memory s w.
Proof.
intros(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Ydr]in NF;pose proof(w2n_lt hp)as HpL.
unfold Ydo7 in Run;destruct(Ya3 _ _ _ _ Run)as(u&W1&Rest);destruct(Ya3 _ _ _ _ Rest)as(u2&W2&A3).
destruct(header_store s u(strlit "node")node 160(lv "vptr")vp N Vp W1)as(Lu&Gu&S1).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact N).
assert(Vu:Ya u(strlit "vlen")vn)by(unfold Ya;rewrite Lu;exact Vn).
destruct(header_store u u2(strlit "node")node 168(lv "vlen")vn Nu Vu W2)as(Lu2&Gu2&S2).
destruct(YcY _ _ _ _ A3)as(rv&Rv& ->).
assert(Nu2:Ya u2(strlit "node")node)by(unfold Ya;rewrite Lu2;exact Nu).
cbn[eval lv]in Rv;rewrite Nu2 in Rv;injection Rv as<-.
destruct(evaluate_invariants _ _ _ _ W1)as(D1&_&B1&_);destruct(evaluate_invariants _ _ _ _ W2)as(D2&_&B2&_).
intros w Outside;change(memory u2 w=memory s w);rewrite S2,S1.
destruct(decide _)as[->|_];[|destruct(decide _)as[->|_];[|reflexivity]].
all:exfalso;apply Outside;exists node;split;[exact In|];rewrite Kn;cbn[Ydr];rewrite Yq by lia;lia.
Qed.
Theorem YdxG {F}(s t:state 64 F):code s=Yh ->evaluate(Ydo8,s)=(None,t) ->memory t=memory s.
Proof. intros C Run;exact(f_equal(@memory 64 F)(YHK Ydo8 ltac:(vm_compute;reflexivity)s t None C Run)). Qed.
End Qaor.
Module Qaos.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah.
Import alignment.
Import QC6 QzY QWH QjY QaMG QH2 QsA QaMN Qyk QS9 Q1H QaKz QalV QRR Qaf QaLQ Qa7T QaLR Qaw QVf Qfu QaLS QaKQ Qdq Qa7A Qa5 Qala QalK QBS Qae QaKK Q5q QalN QalP Qam2 Qa6G QDV Qlf Qa0L Qfv Qam4 QaFm Qoi Qw0 Qzl QaSl QfD QaU5 QaSh QpC QalX QalW Qal7 QalY QalZ Qalb QaG QaC QfT Qam5 Qam6 Qam3 Qam1 QbJ QjP QA2 Qa0 Qa6I Qa6J Qql Qqo Qab QU Qal8 Qay QIr Qam7 Qou Qac.
Theorem YdxH {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydo6 s ->aligned 3 hp ->Y2W s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=extension_block ->Ya s(strlit "go")(n2w 0) ->evaluate(Ydo6,s)=(None,t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At HAl(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YdmF s(w2n hp)lo live kinds node Paths In ltac:(right;exact Kn))as(seg&sl&K32&K40&KsE).
destruct(memory s(node+n2w 48)%w)as[child]eqn:K48.
pose proof Mem as((Graph&_&_&Edges&_) &_).
assert(Lc:YgI live child)by(destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YHS]in Ed;rewrite K48 in Ed;exact Ed).
assert(Cn:child<>node)by(pose proof(Edges node In)as En;rewrite Kn in En;rewrite K48 in En;exact En).
unfold Ydo6 in Run,At.
destruct(YdV _ _ _ _ _ _ Run)as(v1&u1&A1&R1& ->).
pose proof(Yzj s node 32 seg v1 N K32 A1)as ->.
set(a1:=set_var(strlit "seg")(ValWord seg)s)in*.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ A1 eq_refl))as At1.
assert(N1:Ya a1(strlit "node")node)by(unfold a1;apply Yat;[discriminate|exact N]).
destruct(YdV _ _ _ _ _ _ R1)as(v2&u2&A2&R2& ->).
pose proof(Yzj a1 node 40 sl v2 N1 K40 A2)as ->.
set(a2:=set_var(strlit "sl")(ValWord sl)a1)in*.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ a1 _ A2 eq_refl))as At2.
assert(W2:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->Ya s k w ->Ya a2 k w)by(intros k w X Y W;unfold a2,a1;apply Yat;[congruence|apply Yat;[congruence|exact W]]).
pose proof(YIk _ _ _ _ _ _ _ R2)as Ck.
destruct(Yhf _ _ _ _ _ _ _ R2)as(vs&b&ls&sh&pv&z&u3&Args&Look&Cpl&Rest& ->).
assert(Seg2:Ya a2(strlit "seg")seg)by(unfold a2;apply Yat;[discriminate|apply YaS]).
assert(Sl2:Ya a2(strlit "sl")sl)by apply YaS.
assert(K2:Ya a2(strlit "key")key)by(apply W2;[discriminate..|exact K]).
assert(Lv2:Ya a2(strlit "level")level)by(apply W2;[discriminate..|exact Lv]).
assert(Kl2:Ya a2(strlit "klen")klen)by(apply W2;[discriminate..|exact Kl]).
assert(Lk:lookup_code Yh(strlit "common_prefix_length")vs=Some(b,(ls,sh)))by(rewrite<-C;exact Look).
pose proof(YPF(strlit "common_prefix_length")eq_refl vs b ls sh Lk(set_locals ls(dec_clock a2))z _ C Cpl)as Obs.
assert(Enter:QJ.entry_call a2(strlit "common_prefix_length")[lv "seg";lv "sl";key_at;key_rest]b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite Seg2,Sl2,K2,Lv2,Kl2 in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;change(code a2)with(code s)in Look;rewrite C,Qa6J.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cpl with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")sl/\Ya en(strlit "bl")(klen-level)%w)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb0s en z sl(klen-level)%w pv C(proj1 Al)(proj2 Al)Cpl)as(pl& -> &B1&B2).
rewrite(Ydne klen level Le),w2n_n2w,N.mod_small in B2 by(pose proof(w2n_lt klen);lia).
lazymatch type of Rest with evaluate(_,?st)=_=>set(a3:=st)in*end.
assert(Mem3:memory a3=memory s)by exact(f_equal fst Obs).
assert(G3:globals a3=globals s)by exact(f_equal snd Obs).
destruct(evaluate_invariants _ _ _ _ Cpl)as(D3&_&Be3&_).
assert(W3:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->Ya s k w ->Ya a3 k w).
{ intros k w X Y Z W;unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact(W2 k w X Y W)]. }
assert(Pl3:Ya a3(strlit "pl")pl)by apply YaS.
assert(Sl3:Ya a3(strlit "sl")sl)by(unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Sl2]).
assert(G:eval a3(Cmp asm.Equal(lv "pl")(lv "sl"))=Some(ValWord(if bool_decide(pl=sl)then n2w 1 else n2w 0)))by(cbn[eval lv];rewrite Pl3,Sl3;reflexivity).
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
assert(Pool3:Ymo a3 h hp out sec live kinds)by exact(YdnQ s a3 h hp out sec live kinds Mem3 G3 Pool).
assert(Paths3:YgL a3(w2n hp)lo live kinds)by exact(Ydnc s a3 _ _ _ _ Mem3 D3 Be3 Paths).
assert(Ks3:Yqm a3(w2n hp)lo live kinds key klen)by exact(Ydnd s a3 _ _ _ _ _ _ Mem3 D3 Be3 Ks).
destruct(bool_decide(pl=sl))eqn:Eq.
- rewrite Yr8 in Rest by exact G.
pose proof(YHK Ydo4 ltac:(vm_compute;reflexivity)a3 u3 None(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)Rest)as Same.
intros w _;change(memory u3 w=memory s w);rewrite(f_equal(@memory 64 F)Same:memory u3=memory a3),Mem3;reflexivity.
-
assert(Ne:pl<>sl)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
rewrite YnW in Rest by exact G.
unfold Ydo5 in Rest.
assert(LtS:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[E0|E0];[exfalso;apply Ne;rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),E0;reflexivity|lia]).
pose proof(YIk _ _ _ _ _ _ _ Rest)as Ck2.
destruct(Yhf _ _ _ _ _ _ _ Rest)as(vs2&b2&ls2&sh2&bv&z5&u5&Args2&Look2&Split&Cont& ->).
assert(Enter2:QJ.entry_call a3(strlit "_split_extension")[lv "node";key_at;key_rest;lv "vptr";lv "vlen";lv "pl"]b2 ls2 sh2)by(exists vs2;split;[exact Args2|split;[exact Look2|exact Ck2]]).
pose proof(reached_child _ _ _ _ _ _ AtB(bound_run _ _ _ _ _ _ _ _ _ Enter2))as AtS.
assert(D2:FLOOKUP Yh(strlit "_split_extension")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One);(strlit "pl",One)],(Yi guestFn__split_extension,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args2;rewrite Np,Kp,Lvp,Klp,Vpp,Vnp,Pl3 in Args2;cbn in Args2;rewrite !(proj1 WORD_ADD_0)in Args2;injection Args2 as<-.
unfold lookup_code in Look2;change(code a3)with(code z)in Look2.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C),D2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Split with evaluate(_,?st)=_=>set(c:=st)in*end.
assert(Hc:Ya c(strlit "node")node/\Ya c(strlit "rk")(key+level)%w/\Ya c(strlit "rl")(klen-level)%w/\
Ya c(strlit "vptr")vp/\Ya c(strlit "vlen")vn/\Ya c(strlit "pl")pl).
{ unfold c,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(Hn&Hrk&Hrl&Hvp&Hvn&Hpl).
assert(Pc:Ymo c h hp out sec live kinds)by exact Pool3.
assert(Pac:YgL c(w2n hp)lo live kinds)by exact Paths3.
assert(Ksc:Yqm c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(Ydne klen level Le);rewrite<-(n2w_w2n level)at 1.
change(Yqm a3(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(YdmK a3 _ lo live kinds key klen(w2n level)HpL Ks3 Le). }
assert(LeR:w2n pl<=w2n(klen-level)%w)by(rewrite(Ydne klen level Le),w2n_n2w,N.mod_small by(pose proof(w2n_lt klen);lia);lia).
assert(Lsl:forall key' len',memory c(node+n2w 32)%w=panSem.Word key' ->memory c(node+n2w 40)%w=panSem.Word len' ->w2n pl<w2n len').
{ intros key' len' _ L40;change(memory a3(node+n2w 40)%w=panSem.Word len')in L40;rewrite Mem3,K40 in L40;injection L40 as<-;exact LtS. }
destruct(Ydny start c z5 h hp out sec live kinds node(key+level)%w(klen-level)%w pl vp vn bv lo M B AtS Pc HAl In Kn V
Hn Hrk Hrl Hpl Hvp Hvn Pac Ksc LeR Lsl Split)as(-> & (hp1&more&ks&P1&Rh1&G1&Up1&Old1&Q1) &Dz5&Bz5&Fz5).
assert(Dm5:memaddrs z5=memaddrs s)by(rewrite Dz5;exact D3).
assert(Be5:be z5=be s)by(rewrite Bz5;exact Be3).
assert(Mm5:forall a,w2n a<w2n hp ->memory z5 a=memory s a)by(intros a A0;rewrite Fz5 by exact A0;change(memory a3 a=memory s a);rewrite Mem3;reflexivity).
set(e:=set_var(strlit "br")(ValWord hp)(set_locals(locals a3)z5))in Cont.
assert(We:forall k w,k<>strlit "br" ->Ya a3 k w ->Ya e k w)by(intros k w X W;unfold e;apply Yat;[congruence|exact W]).
assert(Br5:Ya e(strlit "br")hp)by apply YaS.
assert(Pe1:Ymo e h hp1 out sec more ks)by exact P1.
assert(Qe1:YgL e(w2n hp1)lo more ks)by exact Q1.
assert(PlE:Ya e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
assert(GE:exists w0,eval e(Cmp asm.Lower(panLang.Const(n2w 0))(lv "pl"))=Some(ValWord w0))by(eexists;cbn[eval lv];unfold Ya in PlE;rewrite PlE;reflexivity).
destruct(Ydnw e _ _ _ u5 GE Cont)as(gw&Gw&Rb).
pose proof(reached_child _ _ _ _ _ _ AtB(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter2 Split eq_refl eq_refl))as AtC.
pose proof(reached_child _ _ _ _ _ _ AtC(branch_run _ _ _ e _ Gw))as AtW.
destruct(negb(bool_decide(gw=n2w 0))).
+destruct(Yrh _ _ _ _ _ Rb)as(vs3&pc3&ls3&rt3&v3&z6&Args3&Look3&Call3& ->).
assert(Ck3:clock e<>0).
{ intro Z0;unfold Ydo1 in Rb;rewrite evaluate_eqn in Rb;cbn[evaluate_body]in Rb;rewrite Args3,Look3,Z0 in Rb;discriminate Rb. }
assert(Enter3:QJ.entry_call e(strlit "node_new_ext")_ pc3 ls3 rt3)by(exists vs3;split;[exact Args3|split;[exact Look3|exact Ck3]]).
pose proof(reached_child _ _ _ _ _ _ AtW(called_run _ _ _ _ _ _ _ Enter3))as AtX.
assert(D3x:FLOOKUP Yh(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yi guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
assert(Se:Ya e(strlit "seg")seg)by(apply We;[discriminate|exact Segp]).
assert(Pe:Ya e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
cbn[extra.OPT_MMAP eval lv]in Args3;rewrite Se,Pe,Br5 in Args3;injection Args3 as<-.
unfold lookup_code in Look3;change(code e)with(code z5)in Look3.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Split)(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)),D3x in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in*end.
assert(Hx:Ya c3(strlit "nib")seg/\Ya c3(strlit "nlen")pl/\Ya c3(strlit "child")hp).
{ unfold c3,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hx as(X1&X2&X3).
assert(Pc3:Ymo c3 h hp1 out sec more ks)by exact P1.
destruct(YdmB start c3 z6 h hp1 out sec more ks seg pl hp v3 M B AtX Pc3 Rh1 X1 X2 X3 Call3)as(_&_&Old&_).
intros w Small;change(memory z6 w=memory s w);rewrite Old by lia;exact(Mm5 w Small).
+destruct(YcY _ _ _ _ Rb)as(rv&Rv& ->);exact Mm5.
Qed.
End Qaos.
