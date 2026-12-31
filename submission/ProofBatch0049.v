From Candidate Require Import ProofBatch0044 ProofBatch0012 ProofBatch0000 ProofBatch0007 ProofBatch0036 ProofBatch0035 ProofBatch0003 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0026 ProofBatch0028 ProofBatch0039 ProofBatch0005 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0034 ProofBatch0032 ProofBatch0002 ProofBatch0030 ProofBatch0006 ProofBatch0040 ProofBatch0023 ProofBatch0013 ProofBatch0045 ProofBatch0037 ProofBatch0042 ProofBatch0021 ProofBatch0027 ProofBatch0048 ProofBatch0033 ProofBatch0043 ProofBatch0041 ProofBatch0047 ProofBatch0009 ProofBatch0011 ProofBatch0014 ProofBatch0038 ProofBatch0046 ProofBatch0018 ProofBatch0022 ProofBatch0008 ProofBatch0019 ProofBatch0020 ProofBatch0031 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QaR8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QPO QaLT Qa7S QfB QaQ9 QaPd.
Theorem Yca6 {F}(start s t:state 64 F)h hp live kinds nib pl child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YYp s ->Ydo s h hp live kinds ->Yeb s h hp live kinds nib pl ->live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->evaluate(YYp,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YHq s t h hp live kinds r k.
Proof.
intros M B At Pool Buf Valid X Y Z E.
let p:=eval hnf in YYp in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YHq s t h hp live kinds r k).
{ intro R;destruct(Ymd s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exists child,(kinds child);split;[reflexivity|exists hp,live,kinds;split;[exact Pool|split;[exact Valid|auto 6]]] . }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb8n s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
destruct(YcYM start s t h hp live kinds _ _ _ nib pl child ret M B Side Pool Buf(or_intror Valid)X Y Z Tail)as(R&P);exists hp,extension_block;auto.
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
End QaR8.
Module QaR9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QPO QMc QaKS QaMF QaLU QaLT Qc8 QaMH QaR8 QaPd.
Theorem Yca7 {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJ9 s ->Ydo s h hp live kinds ->Yeb s h hp live kinds ek el ->Yeb s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->evaluate(YcJ9,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YHq s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 E.
let p:=eval hnf in YcJ9 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es YYp,s)=(Some(panSem.Return ret),t))in E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(Yhi _ _ _ P)as(oldp& ->);destruct(Yhi _ _ _ Sz)as(oldsz& ->).
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcKg en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(Y8I s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:YcKg en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(Y8I s h hp live kinds rk rl pl Incoming B2)]]]]. }
destruct(YcKj start en z h hp live kinds val M B Enter Pool F1 F2 Run)as(-> &next&more&ks&Post&Live&ChildKind&Grow&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
destruct(Yca6 start after u h next more ks ek pl hp ret M B Site Post(Keep ek pl(YcKn s h hp live kinds ek el pl Old B1))Live X Y Z End)as(r&k&R&nh&final&tags&Pf&Member&Kr&Grow2&Keep2).
exists r,k;split;[exact R|exists nh,final,tags;split;[exact Pf|split;[exact Member|split;[exact Kr|split]]]].
- intros n In;destruct(Grow n In)as(V1&K1);destruct(Grow2 n V1)as(V2&K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End QaR9.
Module QaRA.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qrn QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QPO QMc QaMI Qa6I Qa6H QaMJ QaR9 QaPd.
Theorem Yca8 {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y1v s ->Ydo s h hp live kinds ->Yeb s h hp live kinds ek el ->Yeb s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Y1v,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YHq s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YJ _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPi(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6I.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb0r en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YQU s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&K).
assert(Params:Ya after(strlit "ek")ek/\Ya after(strlit "el")el/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Params as(X&Y&U&V0&Z&P0&L0).
destruct(Yca7 start after u h hp live kinds ek el rk rl pl ptr size ret M B Site(P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 End)as(r&kind&R&nh&more&ks&Pf&In&Kind&Grow&Keep).
exists r,kind;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]]]].
Qed.
End QaRA.
Module QaRB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qaa.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QV0 Q6N Q4t QPO QaM8.
Theorem Yca9 {F}(s t:state 64 F)h hp live kinds node offsets p outcome:Ydo s h hp live kinds ->live node -> (forall off,List.In off offsets ->off+8<=YcX(kinds node) /\(Yua(kinds node) ->off<>32/\off<>40)) ->evaluate(p,s)=(outcome,t) ->globals t=globals s ->holds(Yk8 kinds live)(memory t) ->YvP(YcKT node offsets)(memory s)(memory t) ->Ydo t h hp live kinds/\forall k l,Yeb s h hp live kinds k l ->Yeb t h hp live kinds k l.
Proof.
intros(out&dst&sec&P&O&D&Room&Low&Idx&Above&Sec&Blocks&Graph&Paths&Keys)In Off Run G Post W.
pose proof(w2n_lt hp)as Lim.
assert(InNode:forall a,YcKT node offsets a ->YwJ live kinds a).
{ intros a(i&I& ->);destruct(Off i I)as(Size&Safe);exact(proj1(YcJd live kinds(w2n hp)node i ltac:(lia)Blocks In Size Safe)). }
split.
- destruct(YcKU s t(w2n hp)(w2n h+16)kinds live node offsets p outcome ltac:(lia)Blocks In Off Paths Keys Run W)as(New&High).
exists out,dst,sec;rewrite G;split;[exact P|split;[exact O|split;[exact D|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj New High)))].
rewrite W;[exact Sec|intro Touch;destruct(InNode _ Touch)as(x&Ix&Le&_);specialize(Above x Ix);rewrite Yo in Le by lia;lia].
- intros k l((Slice&Disj) &Lower);split;[split;[|exact Disj]|exact Lower].
destruct Slice as[Zero|Data];[left;exact Zero|right].
apply(YcF5 s t p outcome k l(w2n hp)(YcKT node offsets)Run Data W);intros a Byte Touch;exact(Disj a Byte(InNode a Touch)).
Qed.
End QaRB.
Module QaRC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QaL4 Qvj QaM8 QaRB QaPd QPO.
Theorem YcaA {F}(s t:state 64 F)h hp live kinds n ptr len ret:code s=Yi ->Ydo s h hp live kinds ->live n ->kinds n=leaf_block ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YPr,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\YHq s t h hp live kinds n leaf_block.
Proof.
intros C Pool In K Nd P L E;pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[YcX]in Fit.
destruct(YcIC s t(w2n hp)kinds live n ptr len ret C ltac:(lia)Blocks In K Graph Nd P L E)as(R&G&Post).
destruct(YcID s t n ptr len ret C Nd P L E)as(_&_&Frame).
assert(Offs:forall off,List.In off[48;56] ->off+8<=YcX(kinds n) /\(Q4t.Yua(kinds n) ->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:QaP.YvP(YcKT n[48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(Yca9 s t h hp live kinds n[48;56]YPr _ Pool In Offs E G Post W)as(Pt&Keep).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact In|split;[exact K|auto]]]].
Qed.
End QaRC.
Module QaRD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ Q4t QaLp QPO QaMI QaMJ QBh QaMP Qvj QaRA QaRC QaPd.
Theorem YcaB {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yeb s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YHq s t h hp live kinds r k.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&Paths&High).
pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w)as[ek]eqn:K;destruct(memory s(node+n2w 40)%w)as[el]eqn:L.
assert(Path:Yua(kinds node))by(left;exact Kind).
assert(Old:Yeb s h hp live kinds ek el)by(split;[eapply YcJk;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(Yw2 s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(Yw2 a node 40 el v Na L A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&P&Ln).
change(evaluate(Seq YPr Y1v,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YPr Y1v)en)in Site.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YPr,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-;exists node,leaf_block;exact(YcaA en mid h hp live kinds node ptr size ret C Pool In Kind Nd P Ln Probe).
- destruct(YcL6 en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
destruct(YQU en mid h hp live kinds Mem G D BE)as(PoolAfter&KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Args:Ya mid(strlit "ek")ek/\Ya mid(strlit "el")el/\Ya mid(strlit "rk")rk/\Ya mid(strlit "rl")rl/\Ya mid(strlit "vptr")ptr/\Ya mid(strlit "vlen")size)by(unfold Ya;rewrite Loc;auto 7).
destruct Args as(X1&Y1&X2&Y2&V1&V2).
destruct(Yca8 start mid z h hp live kinds ek el rk rl ptr size ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 Run)as(r&tag&R&nh&more&ks&Pf&Member&Kr&Grow&Keep).
exists r,tag;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]]]].
Qed.
End QaRD.
Module QaRE.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB QjU QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn QaB Qf1.
Import QaX QAd QbJ QyZ QPO QRu Qf1 Qa6F QP6 Qsy QaRD QaPd QaMR.
Lemma YcaC {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size:let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yeb s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->evaluate(call,s)=(None,t) ->exists r tag,Ya t dst r/\YHq s t h hp live kinds r tag.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL E.
destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&L&Run& ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply YAW;exact E]]]. }
unfold args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "node")))with(FLOOKUP(locals s)(strlit "node"))in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd&K&Ln&P&Sz).
destruct(YcaB start en z h hp live kinds node rk rl ptr size v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Run)as(r&tag& -> &Post).
exists r,tag;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Post].
Qed.
Theorem YcaD {F}(start s t:state 64 F)h hp live kinds node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yq5 s ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yeb s h hp live kinds(key+level)%w(len-level)%w ->YkA s key len level ptr size ->evaluate(Yq5,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\YHq s t h hp live kinds r tag/\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yq5 in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym2 _ _ _ _ G)in E;destruct(YvJ _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yw2 s node 0(n2w 1)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya1 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcGN en x(n2w 1)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya1 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YcL8 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yrb _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test))as Call.
assert(Args:YkA u key len level ptr size).
{ unfold YkA,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk&Ul&Ue&Uv&Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
destruct(YcaC start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Choice)as(r&tag&R&nh&more&ks&Pf&Member&KindR&Grow&Bf).
exists r,tag;split;[apply Ycw;[discriminate|exact R]|split].
{ exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]. }
intros k w Kr Kk H;apply Ycw;[congruence|].
destruct(Yqi _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&fin&_&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QaRE.
Module QaRF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaB QaO Qf1.
Import QaX QAd QbJ Qf1 Qa6G QmA QdP QbB QaMR QcG QPO QyZ QaR2 QaQs Q6A QaR7 QaRE QaPE QaMH.
Theorem YcaE {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YYe live kinds slot ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(Ydw,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\path_returned_root t h root/\Ycz t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkA en key len level ptr size)by(unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(Y8I s h hp live kinds key len level Buf Bound)as Suffix.
destruct(YcaD start en z h hp live kinds node key len level ptr size M Base Site Pool Member Kind Nz Nd Suffix Args Choice)as(r&tag&R& (nh&more&ks&Pz&Fresh&_&Grow&_) &Loc).
pose proof(YcWk start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(YcZw z fin h nh more ks hdr slot r C Pz Tz Low(Yca4 _ _ _ _ _ Grow Parent)(or_intror Fresh)Sl R Tail)as(Pf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybf(strlit "go")YT2 eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply Ycw;[discriminate|]);exact Done|split;[repeat(apply Ycw;[discriminate|]);exact(Result _ Rs)|split;[apply Y1U;exists nh,more,ks;exact(conj Pf(or_intror(proj1(Grow root In))))|exact Tf]]].
Qed.
End QaRF.
Module QaRG.
Import QaOG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn Qf1.
Import QaX QAd QaM QbJ QyZ QPO Qgq.
Import QaMJ QaPe QaPf QaR2 QaQs QaQq Qa6G QaFd QaR7.
Definition insertion_parent(live:word 64->Prop)(kinds:word 64->trie_block_kind)(root slot:word 64):=slot=n2w 0 \/(live root/\YYe live kinds slot).
Lemma YcaF live kinds more ks root slot: (forall n,live n ->more n/\ks n=kinds n) ->insertion_parent live kinds root slot ->insertion_parent more ks root slot.
Proof. intros Grow[Z|(In&S)];[left;exact Z|right;split;[exact(proj1(Grow root In))|eapply Yca4;eassumption]]. Qed.
Theorem YcaG(track:bool) {F}(s t:state 64 F)h hp live kinds hdr root slot r:code s=Yi ->Ydo s h hp live kinds ->(Yj2 track)s hdr ->w2n hdr<=w2n h ->insertion_parent live kinds root slot ->live r ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Ya s(strlit "r")r ->evaluate(YT2,s)=(None,t) ->exists pub,live pub/\Ya t(strlit "result")pub/\Ydo t h hp live kinds/\(Yj2 track)t hdr/\ (forall k l,Yeb s h hp live kinds k l ->Yeb t h hp live kinds k l) /\ (memory s slot=panSem.Word r \/slot=n2w 0 ->forall a,memory t a=memory s a) /\ forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next/\Ya t(strlit "node")child.
Proof.
intros C Pool T Low[->|(In&Par)]Live Sl R0 R E.
- destruct(YcZC s t r C Sl R E)as(Res&Mem&Gl&Sel);pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_).
destruct(YQU s t h hp live kinds Mem Gl D BE)as(Pt&Bt).
exists r;split;[exact Live|split;[exact Res|split;[exact(Pt Pool)|split;[apply((Y6A track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Bt|split;[intros;rewrite Mem;reflexivity|exact Sel]]]]]].
- destruct((YcZv track)s t h hp live kinds hdr slot r C Pool T Low Par(or_intror Live)Sl R E)as(Pt&Tt&Buf&Root&Cell&Away&Sel).
exists root;split;[exact In|split;[exact(Root _ R0)|split;[exact Pt|split;[exact Tt|split;[exact Buf|split;[|exact Sel]]]]]].
intros[Before|Zero]a;[destruct(decide(a=slot))as[->|Ne];[congruence|exact(Away _ Ne)]|].
unfold Y4G in*;subst slot;pose proof E as Run;rewrite insertion_tail_shape in Run;destruct(Ya1 _ _ _ _ Run)as(u&Put&Rot).
unfold Y4G in Put;pose proof(branch_guard s _(n2w 0)(n2w 0)Sl)as G;rewrite(Yrb _ _ _ _ G)in Put;rewrite(YMc _ _ _ _ _ R Put)in Rot;rewrite(Ybtn _ _ Rot);reflexivity.
Qed.
Definition YcaH {F} := @YcaG true F.
End QaRG.
Module QaRH.
Import QaOG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ QyZ QPO Qgq.
Import QaMJ QaPe QaPf QaFe QaLW QaLe Qaj QcY Qa6J QaQs.
Theorem YcaI(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node:code s=Yi ->Ydo s h hp live kinds ->(Yj2 track)s hdr ->live node ->kinds node=extension_block ->Ya s(strlit "node")node ->evaluate(Yb0x,s)=(None,t) ->let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ydo t h hp live kinds/\(Yj2 track)t hdr/\(forall k l,Yeb s h hp live kinds k l ->Yeb t h hp live kinds k l) /\ Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\ YfG live child/\YYe live kinds slot/\memory t=memory s/\globals t=globals s.
Proof.
intros C Pool T In Kind N E slot child.
pose proof E as Setup;rewrite(proj1 checked_child_setups)in Setup.
destruct(YcJC false _ s t node slot N(Ybh s _ node(n2w 48)N)Setup)as(S&V).
destruct(Ybtt false _ s t node N Setup)as(Mem&R&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj2(Graph node In))as Ch;rewrite Kind in Ch.
pose proof(Ygj no_reads(@YhD F)Yb0x eq_refl s t None C E)as Obs;pose proof(f_equal snd Obs:globals t=globals s)as Gl.
pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_);destruct(YQU s t h hp live kinds Mem Gl D BE)as(P&Buf).
split;[exact(P Pool)|split;[apply((Y6A track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Buf|split;[exact R|split;[exact(YcJQ s t E)|split;[exact S|split;[exact V|split;[exact Ch|split;[exists node;split;[exact In|left;auto]|exact(conj Mem Gl)]]]]]]]]].
Qed.
Definition YcaJ {F} := @YcaI true F.
End QaRH.
Module QaRI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ QXt Qf1.
Import asm.
Import QaLf QMc QBh QXt QAd QaLg QaPY QaMB QaPd QcG QdA QPO QyZ.
Definition YcaK {F}(start:state 64 F)h hdr:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,reached QG.entry_call start YcJS s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->YfG live child ->Yeb s h hp live kinds seg sl ->Yeb s h hp live kinds rk rl ->Ycz s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(YcJS,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\YHq s t h hp live kinds br branch_block/\Ycz t hdr.
Theorem YcaL {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->YcaK start h hdr ->reached QG.entry_call start YcJR s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->Yeb s h hp live kinds rk rl ->Ycz s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(YcJR,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YHq s t h hp live kinds hp branch_block/\Ycz t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(x&last&Read&_&At1&Run1& ->).
pose proof(Yw2 s node 32 seg x N Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1)as(y&end2&Read2&_&At2&Run2& ->).
pose proof(Yw2 a node 40 sl y Na Size Read2)as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
assert(Nb:Ya b(strlit "node")node)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2)as(z&end3&Read3&_&At3&Run3& ->).
destruct(memory s(node+n2w 48)%w)as[child]eqn:Cell;pose proof(Yw2 b node 48 child z Nb Cell Read3)as ->.
set(c:=set_var(strlit "child")(ValWord child)b)in*.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At3 Run3)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&Shape&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
pose proof(YJ _ _(proj1 M)_ _ At3)as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&H0&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YMy start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(YaGo en u hp val Code H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tu:Ycz u hdr)by(apply(Yqe en u hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(YcKX start en u h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")hp/\Ya after(strlit "child")child/\Ya after(strlit "seg")seg/\Ya after(strlit "sl")sl/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size).
{ unfold after,c,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br&Ch&Se&Sl&K&L&Pf&Pt&Sz).
pose proof(YcXH s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(YfG live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(YfG live child)in Edge.
destruct(YcXP en u h hp live kinds _ branch_block Pool New Keep)as(nh&more&ks&Pu&BrLive&BrKind&Grow&Preserve).
assert(NewChild:YfG more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct(Suffix after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Tail)as(R& (endhp&finlive&finks&Pfin&Mem&Rkind&Grow2&Last) &Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Mem|split;[exact Rkind|split]]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2&K2);destruct(Grow2 n V2)as(V3&K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End QaRI.
Module QaRJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaM QbJ QRu Qf1.
Import QaLd QaPd QaQ8 QaOL QyZ QPO QcG.
Theorem YcaM {F}(start s t:state 64 F)h hp live kinds hdr seg pl br:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJP s ->Ydo s h hp live kinds ->Yeb s h hp live kinds seg pl ->live br ->Ycz s hdr ->w2n hdr<=w2n h ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->evaluate(YcJP,s)=(None,t) ->exists r k,Ya t(strlit "r")r/\YHq s t h hp live kinds r k/\Ycz t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br E.
let p:=eval hnf in YcJP in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no)end.
change(evaluate(If test alloc direct,s)=(None,t))in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s test)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G))as Side.
destruct(negb _)eqn:T in Choice,Side.
- destruct(Yqi _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Enter:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Se,Pl,Br in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")seg/\Ya en(strlit "nlen")pl/\Ya en(strlit "child")br).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N&L&C).
pose proof(YcVN start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(YcYK start en z h hp live kinds seg pl br v M B Enter Pool Buf N L C(or_intror In)Run)as(-> &Pz&Keep).
exists hp,extension_block;split;[reflexivity|split;[apply(YcXP s _ h hp live kinds _ extension_block Pool Pz);exact Keep|exact Tz]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t))in Choice.
rewrite(YMc _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[exists hp,live,kinds;auto 8|exact Tab]].
Qed.
End QaRJ.
Module QaRK.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaB QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaB Qf1.
Import QaX QAd QbJ Qf1.
Import QaLc QaLd.
Import asm.
Import QaLf QaRI QaRJ QaPd QaMH QaPY QPO QcG QyZ.
Theorem YcaN {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size:mapped start ->base_addr start=n2w sourceBase ->YcaK start h hdr ->reached QG.entry_call start YcJL s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->Yeb s h hp live kinds key len ->Ycz s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->evaluate(YcJL,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\YHq s t h hp live kinds r tag/\Ycz t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining E.
let p:=eval hnf in YcJL in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es YcJP,s)=(None,t))in E.
pose proof(YHV _ _ _ _ _ s t E)as Tick.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&fin&Args&Look&Run&Wrap& ->).
assert(Call:QJ.entry_call s(strlit "_split_extension")es pc ls rt)by(exists vs;auto).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(YcJR,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "node")node/\Ya en(strlit "rk")(key+level)%w/\Ya en(strlit "rl")(len-level)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size/\Ya en(strlit "pl")pl).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd&Rk&Rl&Pt&Sz&Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct(YcaL start en z h hp live kinds hdr node(key+level)%w(len-level)%w seg sl pl ptr size v M B Suffix Site Pool In Kind(Y8I s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Run)as(-> & (nh&more&ks&Pz&BrIn&BrK&Grow&Keep) &Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(End:reached QG.entry_call start YcJP after)by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW&PlW&BrW);pose proof(YcXH s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct(YcaM start after fin h nh more ks hdr seg pl hp M B End Pz(Keep _ _(YcKn s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Wrap)as(r&tag&R& (endhp&final&tags&Pfin&Mem&Kr&G2&K2) &Tfin).
exists r,tag;split;[apply Ycw;[discriminate|exact R]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Mem|split;[exact Kr|split]]]|exact Tfin]].
- intros n Hit;destruct(Grow n Hit)as(A1&Eq);destruct(G2 n A1)as(A2&Eq2);split;[exact A2|congruence].
- intros a l Data;exact(K2 _ _(Keep _ _ Data)).
Qed.
End QaRK.
Module QaRL.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Q0a QZO Q5o.
Import Qmp Qc5.
Import Qo9 Qez.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qo4.
Local Abbreviation optional_tail:=(YnA(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
End QaRL.
Module QaRM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qd0.
Theorem YcaO {F}(s t:state 64 F)owner hp src frontier dst stop size stride later name key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n dst ->w2n stop<=w2n hp<=w2n Yy ->record_offset later+8<=72 ->Yao s owner 8 src ->YIs s frontier src size stride ->Ylf size ->w2n src+88<=w2n frontier ->YBE s owner dst stop later ->Ya s(strlit name)key ->evaluate(Yd5 8 name,s)=(None,t) ->YBE t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff Slot Live Width Sh(Field&Dh&Later)Key Mark.
destruct(YlX s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YIs(Yl s)frontier src size stride)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp -> (w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->forall a,YA base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yblh en fin src ks ns ord pos size stride cap next hp key(n2w 1)rv base bytes Me Hp ltac:(lia) (proj2 Bound)ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- right;split;[exact Width|split;[exact Ready|repeat split;intros;lia]].
- unfold YoF,YU;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
destruct Field as(D&WordAt);split.
- split;[rewrite Dom;exact D|]. unfold Yj;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+exact WordAt.
+unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(YPh s t stop stop dst _ _ _ Later(N.le_refl _)Dom).
intros off Small;unfold Yj;apply(Frame dst 88);try lia.
+unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaRM.
Module Qxq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qac Qad Qae Qca QeE QaT Qa0 Qc0 QaN9 QaK Qo4 Qez Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qd9 Qg9 Qc5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qez Qca QaT Qc5 Qft Qae Qad Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgH Qg9 Qh8.
Local Lemma YcaP {F}(s t:state 64 F)owner hp src frontier row name key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp<=w2n Yy ->record_offset row+8<=72 ->YBE s owner src frontier row ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->globals t=globals s/\Yao t owner(record_offset row)src/\ YIs t frontier src(record_key_size row)(record_stride row).
Proof.
intros M G H Floor Before Lim Off(Slot&Bound&Initial)Key Mark.
destruct(YlX s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YAD(Yl s)frontier src(record_key_size row)(record_stride row)YA5)in Initial;rewrite<-Entry in Initial.
destruct Initial as(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
destruct(YbWj en fin src(n2w 1) (record_key_size row)(record_stride row)ks ns ord(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl&Ready).
split;[change(globals(Yl t)=globals(Yl s));rewrite Exit,<-Entry;exact Gl|split].
- destruct Slot as(D&Field);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Mark));exact D|].
unfold Yj in*;rewrite<-Field.
change(memory(Yl t)(owner+n2w(record_offset row))%w=memory(Yl s)(owner+n2w(record_offset row))%w);rewrite Exit,<-Entry.
refine(Yblh en fin src ks ns ord(n2w 0) (record_key_size row)(record_stride row)cap(n2w 1)hp key(n2w 1)rv owner 72 Me Hp ltac:(lia) (proj2 Lim)ltac:(unfold cap;lia)T K V _ Floor ltac:(lia)ltac:(lia)_ Call _ _).
+left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
+unfold YoF,YU;pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_);repeat split;lia.
+unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split.
+change(Yws(Yl t)src ks ns ord(record_key_size row)(record_stride row)cap(n2w 1)(n2w 2)).
rewrite Exit;exact(YbcY fin src ks ns ord(record_key_size row)(record_stride row)cap ltac:(unfold cap;lia)Ready).
+change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in*;repeat split;assumption||lia.
Qed.
Local Lemma YcaQ {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc0.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->exists owner hp src frontier,mapped after/\ 88<=w2n owner/\ w2n owner+72<=w2n src/\ w2n src+88<=w2n frontier/\ w2n hp<=w2n Yy/\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\Yn after hp/\ Yao after owner 8 src/\YIs after frontier src 20 24/\ forall later,List.In later(List.tl tx_rows) ->record_offset later+8<=72 ->exists tab stop,YBE after owner tab stop later/\w2n frontier<=w2n tab/\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start Qc0.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YPm start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yac owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yn mark hp)by(change(Yn(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(YcaP mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(YI _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold Yn;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(YcR1 _ _ _ _ _ later Member More)as(tab&stop&Gap&Dst&Bound).
destruct(YcPo mark after owner hp src frontier tab stop(Build_record_table 8 20 24 32)later "addr" target Map G H Low ltac:(lia)Gap(conj Bound(proj2 Limit))Off Src Dst Key Mark)as(_&Later).
exists tab,stop;auto.
Qed.
End Qxq.
Module QaRN.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Q0a QZO Q5o.
Import Qmp Qc5.
Import Qo9 Qez.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qo4.
Local Abbreviation optional_tail:=(YnA(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
End QaRN.
Module QPP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QaK Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qg9 Qaj Qjj Qd8 Qbb.
Definition YcaR {F}(s:state 64 F)owner tab stop:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\Yao s owner 40 tab/\ YIs s stop tab 52 56.
Lemma YcaS {F}(s t:state 64 F)owner tab stop:Yto s owner tab stop ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->Yj t owner 40=Yj s owner 40 -> (forall off,off<=80 ->Yj t tab off=Yj s tab off) ->Yto t owner tab stop.
Proof.
intros(Ts& (Dom&Field) &Fit&Table)Gl Addr Slot Header;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Addr;exact Dom|exact(eq_trans Slot Field)].
- split;[exact Fit|exact(YPh s t stop stop tab _ _ _ Table(N.le_refl _)Addr Header)].
Qed.
Lemma YcaT {F}(s t:state 64 F)owner tab stop:Yto s owner tab stop ->Yx t=Yx s ->memaddrs t=memaddrs s ->Yto t owner tab stop.
Proof.
intros R Data Dom;injection Data as Mem Gl;apply(YcaS s t _ _ _ R);unfold Yj;intros;congruence.
Qed.
Lemma YcaU {F}(s t:state 64 F)owner tab stop:YcaR s owner tab stop ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YcaR t owner tab stop.
Proof.
intros(Ts& (D&Sl) &ks&ns&ord&half&pos&next&Ready&Bound&Count&Min&Ak&An&Ao&End)Data Dom Endian.
injection Data as Mem Gl;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Dom;exact D|unfold Yj in*;rewrite Mem;exact Sl].
- exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(Yblp s t tab ks ns ord 52 56 7(2*half)pos next Ready(proj2 Bound)Ak eq_refl ltac:(unfold Ylf;lia)Dom Endian);intros;rewrite Mem;reflexivity.
Qed.
Lemma YcaV {F}(s t:state 64 F)owner tab stop buf val:mapped s ->Yto s owner tab stop ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->w2n owner+72<=w2n tab ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return val),t) ->Yto t owner tab stop.
Proof.
intros M R Buf Below Gap E;destruct(YjL s t buf val(proj1 M)Buf ltac:(pose proof(w2n_lt owner);lia)E)as(G&Keep).
pose proof(proj1(proj2(proj2 R)))as Fit.
apply(YcaS s t owner tab stop R);[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))| |].
- unfold Yj;apply Keep;right;rewrite Yo by(pose proof(w2n_lt tab);lia);lia.
- intros off Small;unfold Yj;apply Keep;right;rewrite Yo by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QPP.
Module Qte.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qax Qad Qae QQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QAU QDe Qdc QbB QaD.
Definition YgK:=panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_empty")[]:prog 64.
Definition Yri:=Cmp asm.Equal(loc "a")(Const(n2w 1)):exp 64.
Lemma YwG:Yh guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"] (Seq(If Yri YgK panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Lemma YcaW {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YgK,s)=(None,t) ->forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Lim Run;unfold YgK in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 Map),Fn in Run;destruct(_&&_)%bool in Run;[|discriminate Run].
cbn[list.LENGTH list.MAP list.ZIP]in Run;destruct(clock s=?0)in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?p,?en)]=>destruct(evaluate(p,en))as[[r|]z]eqn:E in Run end;try destruct r;try discriminate Run.
destruct(negb _)in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
lazymatch type of E with evaluate(_,?st)=_=>exact(YX4 st z hp _ Map Hp Lim E)end.
Qed.
Theorem YcaX {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\ lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\ forall a,w2n a<w2n hp ->memory t a=memory z a.
Proof.
intros Map Hp Lim Run;rewrite YwG in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
destruct(YbVl(w2n hp)(strlit "get_account_optional")eq_refl args _ ls _ L(dec_clock s)z _ Map ltac:(exists hp;split;[exact Hp|lia])Get)as(cur&H&Lo&Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaE(If Yri YgK panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yq3 _ _ _ _ Test)as[(flag&_&_&Call)| ->];[|intros;reflexivity].
intros a Old;apply(YcaW b u cur(YI _ _ _ _ Get Map)H Hi Call);lia.
Qed.
End Qte.
Module QiT.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag Qav Qc4 ProtectedGlobal QaN.
Import extra.
Import Parameters.
Import Qj3 Qbo QdV QcR QdF Qbt.
Example nibble_key_checked:List.forallb(entry_ok YaF Ytk)(functions guestAst)=true/\ keeps_key YaF Ytk YFO=true/\ keeps_key YaF Ytk Ybe=true/\ List.forallb(YaG YbiN YHG)(functions guestAst)=true/\ List.forallb(YaG YbiN Qc4.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcaY {F} a b(s u:state 64 F):code s=Yi ->YbiN(Seq a b)=false ->excludes_site YbiN YHG a=true ->reached(Seq a b)s Ybe u ->exists t,evaluate(a,s)=(None,t) /\reached b t Ybe u.
Proof.
intros C Off Clean Path;assert(Mark:YbiN Ybe=true)by reflexivity.
destruct(Ya4 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaS _ _(proj1(proj2(proj2(proj2 nibble_key_checked))))_ _ _ _ C Clean Rest);congruence|eauto].
Qed.
End QiT.
Module QaRO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qfl QWs Qdu Qag Qk5 Qte QaN QJ.
Import extra.
Definition YcaZ:=Eval vm_compute in grow_preparation 18[strlit "get_account"].
Definition Ycaa f:=existsb(fun g=>bool_decide(f=g))YcaZ.
Example account_ts_frame:forallb(Qag.entry_ok(strlit "ts")Ycaa)(functions guestAst)=true/\ keeps_key(strlit "ts")Ycaa(Yh guestFn_get_account)=true/\ keeps_key(strlit "ts")Ycaa(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycab {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args/\ lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ forall owner tab stop,w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Yto z owner tab stop ->Yto t owner tab stop.
Proof.
intros M H Hi Run;destruct(YcaX s t hp ret M H Hi Run)as(args&ls&val&z&A&L&Get&Frame).
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
intros owner tab stop O T(Ts&Slot&Fit&Table).
destruct account_ts_frame as(Closed&Full&Opt).
assert(Dom:memaddrs t=memaddrs z)by(rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj1(evaluate_invariants _ _ _ _ Get));reflexivity).
split.
- rewrite(Yap _ _ Closed(Yh guestFn_get_account,s) (proj1 M)Full _ _ Run).
rewrite(Yap _ _ Closed(Yh guestFn_get_account_optional,set_locals ls(dec_clock s)) (proj1 M)Opt _ _ Get)in Ts;exact Ts.
- split;[split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite Frame;[exact(proj2 Slot)|change(w2n(owner+n2w 40)%w<w2n hp);rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]|split;[exact Fit|]].
apply(YPh z t stop stop tab _ _ _ Table(N.le_refl _)Dom).
intros off Small;unfold Yj;rewrite Frame;[reflexivity|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QaRO.
Module QaRP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX QZ Qa3 Qax Qa6 Qad Qaa Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qkl Qep Qae Qa9y QdA Qad.
Local Opaque evaluate Yi.
Import QPP Qfl Qjj QaT Qaa Qd0 Qmp QU.
Theorem new_environment_heap_prefix {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->exists m,Yn s m/\ret=ValWord m/\ (w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yre _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YML in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYs in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbS1 st z m 200 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Local Definition ctor(env:bool):=(if env then Yh guestFn_te_new else Yh guestFn_msg_new).
Lemma Ycac {F}(s t:state 64 F) (hp owner tab stop:word 64):FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->w2n stop<=w2n hp -> (Yto s owner tab stop \/YcaR s owner tab stop) ->Yto t owner tab stop \/YcaR t owner tab stop.
Proof.
intros G Dom Byte Same O T S Row.
assert(Slot:Yj t owner 40=Yj s owner 40)by(unfold Yj;apply Same;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
destruct Row as[Empty|(Ts& (D&Field) &ks&ns&ord&half&pos&next&Ready&Bound&Count&Min&Ak&An&Ao&End)].
- left;apply(YcaS s t owner tab stop Empty G Dom Slot);intros off Small.
unfold Yj;apply Same;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;split;[rewrite G;exact Ts|split;[split;[rewrite Dom;exact D|exact(eq_trans Slot Field)]|]].
exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(Yblp s t tab ks ns ord 52 56 7(2*half)pos next Ready(proj2 Bound)Ak eq_refl ltac:(unfold Ylf;lia)Dom Byte).
intros seg len a Member(Low&High);pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 52 56(2*half)stop Lay End seg len Member);apply Same;lia.
Qed.
End QaRP.
Module QaRQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qa0M.
Open Scope N_scope.
Import Qa0d Qa0c QlH.
Local Opaque evaluate.
Import Qa2e.
Lemma Ycad {F} bs(s:state 64 F)p i n:Ya s(strlit "p")p ->Ya s YDo i ->Ya s(strlit "n")n ->w2n i+N.of_nat(List.length bs)<=w2n n ->length_bytes s p i bs ->YaUg bs=n2w 0 ->checks s(While(fst zero_parts) (snd zero_parts)) (fun _=>False) (fun v=>v=ValWord(n2w 0)).
Proof.
revert s i;induction bs as[|b rest IH];intros s i P I L Bound Bytes Nonzero r t E;change(fst zero_parts)with(Cmp Lower(Var Local YDo) (Var Local(strlit "n")):exp 64)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;assert(G:eval s(Cmp Lower(Var Local YDo) (Var Local(strlit "n")))=Some(ValWord(if w2n i<? w2n n then n2w 1 else n2w 0)))by(cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- discriminate Nonzero.
- change(w2n i+N.of_nat(Datatypes.S(List.length rest))<=w2n n)in Bound;rewrite Nat2N.inj_succ in Bound.
assert(D:(w2n i<? w2n n)=true)by(apply N.ltb_lt;lia).
rewrite D in E;cbn[ValWord]in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as[Byte Rest];rewrite(YaUh(dec_clock s)p i b P I Byte)in E.
destruct(decide(b=n2w 0))as[Z|NZ].
+set(u:=set_var YDo(ValWord(YaB6 i)) (dec_clock s))in*.
eapply(IH u(YaB6 i));[| | | | | |exact E].
*unfold u,Ya,YDo;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
*unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold u,Ya,YDo;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
*unfold YaB6,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by(pose proof(w2n_lt n);lia);lia.
*eapply(YaB7 s);[reflexivity|reflexivity|reflexivity|exact Rest].
*subst b;exact Nonzero.
+injection E as<- <-;reflexivity.
Qed.
Theorem Ycae {F} (s t:state 64 F)p n bs v:Ya s(strlit "p")p ->Ya s(strlit "n")n ->N.of_nat(List.length bs)<=w2n n ->length_bytes s p(n2w 0)bs ->YaUg bs=n2w 0 ->evaluate(zero_bytes,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 0).
Proof.
intros P L Width Bytes Nonzero E.
assert(H:checks s zero_bytes(fun _=>False) (fun x=>x=ValWord(n2w 0))).
{ apply Ya87;intros i[= <-];apply Ya82.
set(st:=set_var YDo(ValWord(n2w 0))s).
assert(V:Ya st(strlit "p")p/\ Ya st YDo(n2w 0) /\ Ya st(strlit "n")n).
{ unfold st,Ya,YDo;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(P' &I&L');intros r u R;pose proof(Ycad bs st p(n2w 0)n P' I L' Width(YaB7 s st _ _ _ eq_refl eq_refl eq_refl Bytes)Nonzero r u R)as Post.
destruct r as[res|];[destruct res;exact Post|];contradiction. }
exact(H _ _ E).
Qed.
End QaRQ.
Module QaRR.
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
Import QT QN QU QjF QbJ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QdD QcX Qab Qa3.
Lemma Ycaf {F} (s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word(n2w 0) ->evaluate(Yk5,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Msg Zero Run.
pose proof(Ybh s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in Run;cbn[Yk5 prologue Yh guestFn_frame_prologue body evaluate_body]in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayq s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in Run;injection Run as _<-;reflexivity. }
pose proof(YMI s _ _ _ Addr Dom Zero)as Read;unfold QU.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st)in Run;rewrite(evaluate_eqn(Seq x y))in Run end.
cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord(n2w 0:word 64)))in Run.
cbn in Run.
repeat first[rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run|rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run|rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run].
destruct(_<=?_)in Run;injection Run as _<-;reflexivity.
Qed.
End QaRR.
Module QaRS.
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
Import QT QN QU QjF QbJ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ QdD QcX Qab Qa3 QaA2.
Definition Ycag:prog 64:=match Yk5 with Dec _ _ _(Seq(If _ b _)_)=>b|_=>panLang.Skip end.
Definition Ycah {F} (s:state 64 F)addr:=forall(entry last:state 64 F)rv,Yx entry=Yx s ->Ya entry(strlit "addr")addr ->evaluate(Yh guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma Ycai {F} (s t:state 64 F)addr r:mapped s ->Ya s(strlit "ca")addr ->Ycah s addr ->evaluate(Ycag,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn[Ycag Yk5 prologue Yh guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbSb in E.
destruct(_&&_)%bool in E;[|injection E as _<-;reflexivity].
destruct(clock s=?0)in E;[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[out last]eqn:Run in E.
pose proof(YbSa entry last out(proj1 M)Run)as Safe.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;exact Safe].
rewrite(Miss entry last v eq_refl eq_refl Run)in E.
destruct(_&&_)%bool in E;[|injection E as _<-;exact Safe].
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
lazymatch type of E with context[FLOOKUP(locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi"))with(Some(ValWord(n2w 0:word 64)))in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;injection E as _<-;exact Safe.
Qed.
Import QaRR QcY.
Definition Ycaj:prog 64:=match Yk5 with Dec _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Lemma Ycak {F}:@Y3Z F Ycaj.
Proof. apply(Ygj no_reads YhD);reflexivity. Qed.
Lemma Ycal {F} (s t:state 64 F)msg addr r:mapped s ->Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word addr ->Ycah s addr ->evaluate(Yk5,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ exact(Ycaf s t msg r Msg Ca E). }
pose proof(Ybh s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Yk5 prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayq s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as _<-;reflexivity. }
pose proof(YMI s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycaj in E;rewrite(evaluate_eqn(Seq a Ycaj))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Ycag in E end.
destruct(evaluate(Ycag,entry))as[o u]eqn:P in E.
pose proof(Ycai entry u addr o M eq_refl Miss P)as Keep.
destruct o;[injection E as _<-;exact Keep|].
destruct(evaluate(Ycaj,u))as[q v]eqn:Q in E;injection E as _<-;rewrite ?Q.
exact(eq_trans(Ycak u v q(eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M))Q)Keep).
Qed.
End QaRS.
Module Q8N.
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
Import QT QN QU QjF QbJ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ QdD QcX Qab Qa3 QaA2 QaRS Qec QUo.
Definition Ycam:=Cmp Equal(Ykf(strlit "msg")168)(Const(n2w 0)).
Definition Ycan:=match Ycag with DecCall _ _ _ _(If _(Seq a _)_)=>a|_=>Skip end.
Lemma Ycao {F}(s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yj s msg 168=panSem.Word(n2w 1) ->evaluate(Ycan,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Msg Flag E.
change(evaluate(If Ycam(Call(Some(None,None))(strlit "run_precompile")[Var Local(strlit "pi")])Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Ycam)as[[[w]| |]|]eqn:T;try solve[injection E as _<-;reflexivity].
assert(w=n2w 0).
{ unfold Ycam in T;cbn[eval]in T.
destruct(eval s(Ykf(strlit "msg")168))as[[[v]| |]|]eqn:R;try discriminate T.
destruct(YMu s _ _ v R)as(p&P&Read);unfold Ya in P,Msg;rewrite Msg in P;injection P as<-.
rewrite Flag in Read;injection Read as<-;now injection T. }
subst w;cbn in E;rewrite(evaluate_eqn Skip)in E;injection E as _<-;reflexivity.
Qed.
Definition Ycap:=match Ycag with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma Ycaq {F}(s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yj s msg 168=panSem.Word(n2w 1) ->evaluate(Ycap,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Msg Flag E;change(evaluate(If(Cmp NotEqual(Var Local(strlit "pi"))(Const(n2w 0))) (Seq Ycan(Return(Const(n2w 1))))Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G in E;try solve[injection E as _<-;reflexivity].
destruct(negb _)in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ycan,s))as[[exit|]u]eqn:A in E;pose proof(Ycao s u msg _ Msg Flag A)as Kept.
+injection E as _<-;exact Kept.
+rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as _<-;exact Kept.
- rewrite evaluate_eqn in E;injection E as _<-;reflexivity.
Qed.
Import QaRR.
Definition YSG {F}(s:state 64 F)addr:=forall(entry last:state 64 F)rv,Yl entry=Yl s ->Ya entry(strlit "addr")addr ->evaluate(Yh guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma Ycar {F} (s t:state 64 F)addr msg r:mapped s ->Ya s(strlit "ca")addr ->Ya s(strlit "msg")msg ->(YSG s addr \/Yj s msg 168=panSem.Word(n2w 1)) ->evaluate(Ycag,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Ca Msg Flag E;rewrite evaluate_eqn in E;cbn[Ycag Yk5 prologue Yh guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbSb in E.
destruct(_&&_)%bool in E;[|injection E as _<-;reflexivity].
destruct(clock s=?0)in E;[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[out last]eqn:Run in E.
pose proof(YbSa entry last out(proj1 M)Run)as Safe.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;exact Safe].
destruct(_&&_)%bool in E;[|injection E as _<-;exact Safe].
lazymatch type of E with context[evaluate(?b,?st)]=>change b with Ycap in E;set(next:=st)in E end.
destruct(evaluate(Ycap,next))as[q u]eqn:End in E;injection E as _<-.
destruct Flag as[Miss|Flag].
{ pose proof(Miss entry last v eq_refl eq_refl Run)as Value.
unfold next in End;rewrite Value in End;rewrite evaluate_eqn in End;cbn[Ycap Ycag Yk5 prologue Yh guestFn_frame_prologue body evaluate_body eval set_var set_locals locals]in End.
rewrite FLOOKUP_UPDATE in End;cbn in End;rewrite(evaluate_eqn Skip)in End;injection End as _<-;exact Safe. }
refine(eq_trans(Ycaq next u msg q _ _ End)Safe).
- unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
- unfold Yj;change(memory last(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite(f_equal fst Safe:memory last=memory s);exact Flag.
Qed.
Lemma Ycas {F} (s t:state 64 F)msg addr r:mapped s ->Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word addr -> (YSG s addr \/Yj s msg 168=panSem.Word(n2w 1)) ->evaluate(Yk5,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Msg Ca Flag E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ exact(Ycaf s t msg r Msg Ca E). }
pose proof(Ybh s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Yk5 prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayq s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as _<-;reflexivity. }
pose proof(YMI s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycaj in E;rewrite(evaluate_eqn(Seq a Ycaj))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Ycag in E end.
destruct(evaluate(Ycag,entry))as[o u]eqn:P in E.
assert(Bind:Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
pose proof(Ycar entry u addr msg o M eq_refl Bind Flag P)as Keep.
destruct o;[injection E as _<-;exact Keep|].
destruct(evaluate(Ycaj,u))as[q v]eqn:Q in E;injection E as _<-;rewrite ?Q.
exact(eq_trans(Ycak u v q(eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M))Q)Keep).
Qed.
End Q8N.
Module QaRT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU.
Open Scope N_scope.
Import Qa0d Qa0c Qa2e QjF.
Local Opaque evaluate Yi.
Import QaRQ Q8N Qa2f Qab Qa2e Qa0d.
Theorem Ycat {F}(s:state 64 F)addr bs:code s=Yi ->N.of_nat(List.length bs)<=18 ->length_bytes s addr(n2w 0)bs ->YaUg bs=n2w 0 ->YSG s addr.
Proof.
intros C W Bytes Zero entry last rv Eq A Run.
assert(Ce:code entry=Yi)by(change(code(Yl entry)=Yi);rewrite Eq;exact C).
destruct(YRS _ _ _ _ _ _ _ _(or_intror(ex_intro _ rv eq_refl))Run)as(args&pc&ls&sh&ret&u&fin&Args&Lookup&Call&Tail&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Ce,YaUl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(b:=st)in Call end.
assert(B:length_bytes b addr(n2w 0)bs).
{ apply(YaB7 s b);[exact(f_equal(@memory _ _)Eq)|exact(f_equal(@memaddrs _ _)Eq)|exact(f_equal(@be _ _)Eq)|exact Bytes]. }
assert(P:Ya b(strlit "p")addr/\Ya b(strlit "n")(n2w 18)).
{ split;unfold b,Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "p",ValWord addr) |+ (strlit "n",ValWord(n2w 18)));rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ycae b u addr(n2w 18)bs ret(proj1 P)(proj2 P)W B Zero Call)as V;subst ret.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;cbn in Tail.
rewrite evaluate_eqn in Tail;injection Tail as<- _;reflexivity.
Qed.
End QaRT.
Module QaRU.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Open Scope N_scope.
Definition Ycau(hi:word 64):list(word 64):=List.map(fun shift=>n2w((N.shiftr(w2n hi)shift)mod 256))[24;16;8;0].
End QaRU.
Module QaRV.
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
Import Qbb QwB QT QU Qaa Qaz Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhc QVo Qec Qk2 Qab.
Definition Ycav {F}(s t:state 64 F) (dst value:word 64):=forall a,YhU t a=if decide(a=dst)then Some(w2w value)else YhU s a.
Lemma Ycaw {F}(s t:state 64 F)p v off rhs value tail ret:Ya s(strlit "p")p ->Ya s(strlit "v")v ->eval s rhs=Some(ValWord value) ->evaluate(Seq(StoreByte(YaeV(strlit "p")off)rhs)tail,s)=(Some(panSem.Return ret),t) ->exists u,Ya u(strlit "p")p/\Ya u(strlit "v")v/\Ycav s u(p+n2w off)%w value/\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros P V Val E;destruct(YdE _ _ _ _ _(fun a b v R=>Y2U(StoreByte(YaeV(strlit "p")off)rhs)eq_refl a b _ R)E)as(u&W&End).
pose proof(Yb8y _ _ _ _ W)as L.
destruct(YboC s u _ _ _ value(YaeW s _ off p P)Val W)as[At Other].
exists u;split;[unfold Ya;rewrite L;exact P|split;[unfold Ya;rewrite L;exact V|split;[|exact End]]].
intros a;destruct(decide _)as[->|D];auto.
Qed.
Theorem Ycax {F}(s t:state 64 F)p v ret:Ya s(strlit "p")p ->Ya s(strlit "v")v ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->forall a,YhU t a=if decide(a=(p+n2w 3)%w)then Some(w2w v)else if decide(a=(p+n2w 2)%w)then Some(w2w(word_lsr v 8))else if decide(a=(p+n2w 1)%w)then Some(w2w(word_lsr v 16))else if decide(a=(p+n2w 0)%w)then Some(w2w(word_lsr v 24))else YhU s a.
Proof.
intros P0 V0 Run;set(s0:=s)in*.
destruct(Ycaw s0 t p v 0(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 24))) (word_lsr v 24)_ ret P0 V0 ltac:(cbn[eval];rewrite V0;reflexivity)Run)as(s1&P1&V1&B1&Tail1).
destruct(Ycaw s1 t p v 1(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 16))) (word_lsr v 16)_ ret P1 V1 ltac:(cbn[eval];rewrite V1;reflexivity)Tail1)as(s2&P2&V2&B2&Tail2).
destruct(Ycaw s2 t p v 2(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 8))) (word_lsr v 8)_ ret P2 V2 ltac:(cbn[eval];rewrite V2;reflexivity)Tail2)as(s3&P3&V3&B3&Tail3).
destruct(Ycaw s3 t p v 3(Var Local(strlit "v"))v _ ret P3 V3 V3 Tail3)as(s4&P4&V4&B4&Tail4).
rewrite evaluate_eqn in Tail4;cbn[evaluate_body eval]in Tail4;injection Tail4 as _<-;intro a.
change(YhU(empty_locals s4)a)with(YhU s4 a).
rewrite B4,B3,B2,B1;reflexivity.
Qed.
Import QaRU Qa0d Qa0c.
Lemma Ycay(v:word 64)n:n2w((N.shiftr(w2n v)n)mod 256)=w2w(w2w(word_lsr v n):word 8):>word 64.
Proof. unfold w2w;rewrite w2n_n2w,w2n_lsr,N.shiftr_div_pow2;reflexivity. Qed.
Theorem Ycaz {F}(s t:state 64 F)p v ret:w2n p+4<=dimword 64 ->Ya s(strlit "p")p ->Ya s(strlit "v")v ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->length_bytes t p(n2w 0)(Ycau v).
Proof.
intros Fit P V Run;pose proof(Ycax s t p v ret P V Run)as Bytes.
cbn[Ycau List.map length_bytes YaB6].
repeat rewrite word_add_n2w.
assert(D:forall i j,i<4 ->j<4 ->i<>j ->(p+n2w i)%w<>(p+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
repeat split.
- exists(w2w(word_lsr v 24):word 8);split.
+change(YhU t(p+n2w 0)%w=Some(w2w(word_lsr v 24)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply Ycay.
- exists(w2w(word_lsr v 16):word 8);split.
+change(YhU t(p+n2w 1)%w=Some(w2w(word_lsr v 16)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply Ycay.
- exists(w2w(word_lsr v 8):word 8);split.
+change(YhU t(p+n2w 2)%w=Some(w2w(word_lsr v 8)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply Ycay.
- exists(w2w v:word 8);split.
+change(YhU t(p+n2w 3)%w=Some(w2w v));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+unfold w2w;rewrite w2n_n2w;reflexivity.
Qed.
End QaRV.
Module QaRW.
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
Import Qbb QT QU Qaa Qao QN QdA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaRV Qhc Qk2.
Lemma Ycb0 {F} f body(s t:state 64 F)dst rhs tail ret p v:FLOOKUP Yi f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->code s=Yi ->eval s dst=Some(ValWord p) ->eval s rhs=Some(ValWord v) ->evaluate(Seq(Call(Some(None,None))f[dst;rhs])tail,s)=(Some(panSem.Return ret),t) ->exists en z rv,code en=Yi/\Ya en(strlit "p")p/\ Ya en(strlit "v")v/\ (forall a,YhU en a=YhU s a) /\evaluate(body,en)=(Some(panSem.Return rv),z) /\ evaluate(tail,set_locals(locals s)z)=(Some(panSem.Return ret),t).
Proof.
intros Fn C D V E;destruct(Yre _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&Args&L&Call&End).
cbn[extra.OPT_MMAP]in Args;rewrite D,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,z,rv end;repeat split;auto.
Qed.
Lemma Ycb1 {F}(s t:state 64 F)p v rv:Ya s(strlit "p")p ->Ya s(strlit "v")v ->w2n p+4<=dimword 64 ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->forall a,w2n a<w2n p ->YhU t a=YhU s a.
Proof.
intros P V Fit Run a Earlier;rewrite(Ycax s t p v rv P V Run a).
repeat match goal with|- context[decide ?prop]=>let H:=fresh "Same" in destruct(decide prop)as[H|H];[subst a;rewrite Yo in Earlier by lia;lia|]end;reflexivity.
Qed.
Definition Ycb2:exp 64:=Cmp Equal(Op And[Var Local(strlit "p");Const(n2w 7)])(Const(n2w 0)).
Lemma Ycb3 {F}(s:state 64 F)p:Ya s(strlit "p")p ->w2n p mod 8=4 ->eval s Ycb2=Some(ValWord(n2w 0)).
Proof.
intros P Off;cbn[Ycb2 eval extra.OPT_MMAP];rewrite P.
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
change(Some(ValWord(if bool_decide(word_and p(n2w 7)=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 0))).
unfold word_and;change(w2n(n2w 7:word 64))with(N.ones 3);rewrite N.land_ones.
change(w2n p mod 2^3)with(w2n p mod 8);rewrite Off;reflexivity.
Qed.
Theorem Ycb4 {F}(s t:state 64 F)p v ret:code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "v")v ->w2n p mod 8=4 ->w2n p+8<=dimword 64 ->evaluate(Yh guestFn_st_be64,s)=(Some(panSem.Return ret),t) ->forall a,w2n a<w2n p ->YhU t a=YhU s a.
Proof.
intros C P V Off Fit Run a Early;cbv[Yh guestFn_st_be64 body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>change g with Ycb2 in Run end.
rewrite(Ycb3 s p P Off)in Run;cbn iota in Run;rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
destruct(Ycb0 _ _ s t(Var Local(strlit "p")) (panLang.Shift ast.Lsr(Var Local(strlit "v"))(Const(n2w 32)))_ ret p(word_lsr v 32)Yaed C P ltac:(cbn[eval];rewrite V;reflexivity)ltac:(exact Run))as(en&z&rv&Ce&Pe&Ve&Data&B&Tail).
set(u:=set_locals(locals s)z)in Tail.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)Ce).
destruct(Ycb0 _ _ u t _(Var Local(strlit "v"))_ ret(p+n2w 4)%w v Yaed Cu(YaeW u _ 4 p P)V Tail)as(en2&last&rv2&_&P2&V2&Data2&B2&End).
rewrite evaluate_eqn in End;injection End as _<-.
change(YhU last a=YhU s a).
assert(A:w2n(p+n2w 4)%w=w2n p+4)by(rewrite Yo by lia;reflexivity).
rewrite(Ycb1 _ _ _ _ _ P2 V2 ltac:(lia)B2 a ltac:(lia)),Data2.
change(YhU z a=YhU s a);rewrite(Ycb1 _ _ p(word_lsr v 32)rv Pe Ve ltac:(lia)B a Early);apply Data.
Qed.
End QaRW.
Module QaRX.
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
Import Qbb QT QU Qaa Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaRW QaRV Qhc Qk2 QaRU Qa0d Qa0c.
Lemma Ycb5 {F}(s t:state 64 F)p hi: (forall i,i<4 ->YhU t(p+n2w i)%w=YhU s(p+n2w i)%w) ->length_bytes s p(n2w 0)(Ycau hi) ->length_bytes t p(n2w 0)(Ycau hi).
Proof.
intros Keep.
assert(One:forall i b,i<4 ->prefix_byte s(p+n2w i)%w b ->prefix_byte t(p+n2w i)%w b).
{ intros i b Small(w&R& ->);exists w;split;[change(YhU t(p+n2w i)%w=Some w);rewrite Keep by exact Small;exact R|reflexivity]. }
cbn[Ycau List.map length_bytes YaB6];repeat rewrite word_add_n2w.
intros(B0&B1&B2&B3&_);repeat split.
- exact(One 0 _ ltac:(lia)B0).
- exact(One 1 _ ltac:(lia)B1).
- exact(One 2 _ ltac:(lia)B2).
- exact(One 3 _ ltac:(lia)B3).
Qed.
Theorem Ycb6 {F}(s t:state 64 F)p hi mid lo ret:code s=Yi ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->Ya s(strlit "out")p ->Ya s(strlit "hi4")hi ->Ya s(strlit "mid8")mid ->Ya s(strlit "lo8")lo ->evaluate(Yh guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->length_bytes t p(n2w 0)(Ycau hi).
Proof.
intros C Align Fit P H M L Run.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(Ycb0 _ _ s t(Var Local(strlit "out"))(Var Local(strlit "hi4"))_ ret p hi Yaed C P H Run)as(e1&z1&r1&C1&P1&V1&_&R1&T1).
set(u1:=set_locals(locals s)z1)in T1.
assert(Cu1:code u1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R1)C1).
destruct(Ycb0 _ _ u1 t _(Var Local(strlit "mid8"))_ ret(p+n2w 4)%w mid Fn Cu1(YaeW u1 _ 4 p P)M T1)as(e2&z2&r2&C2&P2&V2&D2&R2&T2).
set(u2:=set_locals(locals u1)z2)in T2.
assert(Cu2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R2)C2).
destruct(Ycb0 _ _ u2 t _(Var Local(strlit "lo8"))_ ret(p+n2w 12)%w lo Fn Cu2(YaeW u2 _ 12 p P)L T2)as(e3&z3&r3&C3&P3&V3&D3&R3&T3).
rewrite evaluate_eqn in T3;injection T3 as _<-.
apply(Ycb5 z1);[|exact(Ycaz e1 z1 p hi r1 ltac:(clear -Fit;lia)P1 V1 R1)].
intros i Small;change(YhU z3(p+n2w i)%w=YhU z1(p+n2w i)%w).
assert(A:forall j,j<=12 ->w2n(p+n2w j)%w=w2n p+j)by(intros j J;apply Yo;clear -Fit J;lia).
rewrite(Ycb4 e3 z3 _ lo r3 C3 P3 V3 ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)R3(p+n2w i)%w ltac:(rewrite !A by(clear -Small;lia);clear -Small;lia)),D3.
change(YhU z2(p+n2w i)%w=YhU z1(p+n2w i)%w).
rewrite(Ycb4 e2 z2 _ mid r2 C2 P2 V2 ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)R2(p+n2w i)%w ltac:(rewrite !A by(clear -Small;lia);clear -Small;lia)),D2;reflexivity.
Qed.
End QaRX.
Module QaRY.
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
Import Qbb QT Qaz Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaRU Qa0d Qa0c QaRX.
Definition Ycb7 key(hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma Ycb8 {F}(s:state 64 F)f ps body rt(vs:list(panSem.v 64))pc ls sh:FLOOKUP(code s)f=Some(ps,(body,rt)) ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->pc=body/\ls=FEMPTY|++list.ZIP(list.MAP fst ps,vs).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;auto|discriminate].
Qed.
Theorem Ycb9 {F} (s t:state 64 F)key p hi mid lo:code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->evaluate(Ycb7 key hi mid lo,s)=(None,t) ->length_bytes t p(n2w 0)(Ycau hi).
Proof.
intros C Ptr Align Fit Write;unfold Ycb7 in Write.
destruct(YbM _ _ _ _ _ Write Logic.I)as(vs&b&ls&sh&val&z&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(Yh guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ycb8 s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Ycb6 en z p hi mid lo val C Align Fit eq_refl eq_refl eq_refl eq_refl Call)end.
Qed.
End QaRY.
Module QaRZ.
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
Import Qbb QT QU Qaa Qaz Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhc QaRY.
Lemma YcbA {F}(s t:state 64 F)p ret:code s=Yi ->Ya s(strlit "out")p ->w2n p+20<=dimword 64 ->evaluate(Yh guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->YPV s t(w2n p)20.
Proof.
intros C P Fit Run.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(Yaeb _ _ s t(Var Local(strlit "out"))_ _ ret p(w2n p)20 Yaed C P(fun u z rv _ Pu B=>st_be32_writes u z p rv(w2n p)20 Pu ltac:(lia)ltac:(lia)ltac:(lia)B)Run)as(u&Lu&Cu&Wu&Tail).
assert(Pu:Ya u(strlit "out")p)by(unfold Ya;rewrite Lu;exact P).
assert(A4:w2n(p+n2w 4)%w=w2n p+4)by(apply Yo;lia).
destruct(Yaeb _ _ u t _ _ _ ret(p+n2w 4)%w(w2n p)20 Fn Cu(YaeW u _ 4 p Pu) (fun b z rv Code Pb B=>st_be64_writes b z _ rv(w2n p)20 Code Pb ltac:(lia)ltac:(lia)ltac:(lia)B)Tail)as(v&Lv&Cv&Wv&More).
assert(Pv:Ya v(strlit "out")p)by(unfold Ya;rewrite Lv,Lu;exact P).
assert(A12:w2n(p+n2w 12)%w=w2n p+12)by(apply Yo;lia).
destruct(Yaeb _ _ v t _ _ _ ret(p+n2w 12)%w(w2n p)20 Fn Cv(YaeW v _ 12 p Pv) (fun b z rv Code Pb B=>st_be64_writes b z _ rv(w2n p)20 Code Pb ltac:(lia)ltac:(lia)ltac:(lia)B)More)as(last&_&_&Wlast&End).
exact(Yaec _ _ _ _ _ Wu(Yaec _ _ _ _ _ Wv(Yaec _ _ _ _ _ Wlast(YaeY _ _ _ _ _ _ End)))).
Qed.
Theorem YcbB {F}(s t:state 64 F)key p hi mid lo:code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+20<=dimword 64 ->evaluate(Ycb7 key hi mid lo,s)=(None,t) ->YPV s t(w2n p)20.
Proof.
intros C Ptr Fit W;unfold Ycb7 in W.
destruct(YbM _ _ _ _ _ W Logic.I)as(vs&b&ls&sh&val&z&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(Yh guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ycb8 s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YcbA en z p val C eq_refl Fit Call)end.
Qed.
End QaRZ.
Module QaRa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QN Qad Qax QaN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcm Qtv QaRY.
Lemma YcbC {F}(s t:state 64 F)key size:code s=Yi ->evaluate(Yl8 key size,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;unfold Yl8 in E;rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Bytes:Ya entry(strlit "n")(n2w size))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU entry z _ _ C Bytes B)as(base&At&Room&Lim& -> &Mem&G).
exact Mem.
Qed.
Definition YcbD key off(v:word 64):prog 64:=Call(Some(None,None))(strlit "st_be64")[Op asm.Add[Var Global key;Const(n2w off)];Const v].
Inductive signature_initialization(key:mlstring):prog 64->Prop:= |signature_done:signature_initialization key(panLang.Return(Const(n2w 0))) |signature_store off value tail:off<=24 ->signature_initialization key tail ->signature_initialization key(Seq(YcbD key off value)tail).
Inductive address_initializations:prog 64->Prop:= |final_signature key tail:key<>strlit "heap_ptr" ->signature_initialization key tail ->address_initializations(Seq(Yl8 key 32)tail) |next_address key hi mid lo tail:key<>strlit "heap_ptr" ->address_initializations tail ->address_initializations(Seq(Yl8 key 24)(Seq(Ycb7 key hi mid lo)tail)).
Definition after_address key:prog 64:=match YcRD key with Seq _ tail=>tail|_=>Skip end.
Lemma YcbE key:List.In key YuL ->address_initializations(after_address key).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat first[apply next_address;[discriminate|]|apply final_signature;[discriminate|]|apply signature_store;[apply N.leb_le;reflexivity|]|apply signature_done].
Qed.
End QaRa.
Module QaRb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QT QN Qad QaN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcm Qae QaRY Qhc QaRZ QaRa Qam Qaa.
Lemma YcbF {F} key p plan:signature_initialization key plan ->forall(s t:state 64 F)ret,code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+32<=dimword 64 ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->YPV s t(w2n p)32.
Proof.
intros Shape;induction Shape as[|off value tail Small Steps IH];intros s t ret C Ptr Fit Run.
- exact(YaeY s t _ ret _ _ Run).
- assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
assert(Off:w2n(p+n2w off)%w=w2n p+off)by(apply Yo;lia).
destruct(Yaeb _ _ s t _ _ _ ret(p+n2w off)%w(w2n p)32 Fn C(YdJ s key p off Ptr) (fun en last rv Ce D E=>st_be64_writes en last _ rv(w2n p)32 Ce D ltac:(lia)ltac:(lia)ltac:(lia)E)Run)as(u&_&Cu&B&E).
apply(Yaec _ _ _ _ _ B);apply(IH u t ret Cu);[rewrite(proj1 B);exact Ptr|exact Fit|exact E].
Qed.
Theorem YcbG {F}plan:address_initializations plan ->forall(s t:state 64 F)ret cursor cell,code s=Yi ->Yn s cursor ->w2n cursor<=w2n Yy ->w2n cell+8<=w2n cursor ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros Shape;induction Shape as[key tail Ne Signature|key hi mid lo tail Ne Steps IH];intros s t ret hp cell C Heap Limit Earlier Run.
- destruct(YaE(Yl8 key 32)_ _ _ _ eq_refl Run)as(u&Alloc&End).
destruct(Ytl s u key 32 hp C Heap Limit eq_refl Alloc)as(Room&_&_&G).
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(YcbF key hp tail Signature u t ret(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)Ptr ltac:(pose proof(w2n_lt(Yac hp(n2w 32)));lia)End)as B.
rewrite(proj2 B cell(or_introl Earlier)),(YcbC _ _ _ _ C Alloc);reflexivity.
- destruct(YaE(Yl8 key 24)_ _ _ _ eq_refl Run)as(u&Alloc&T).
destruct(YaE(Ycb7 key hi mid lo)_ _ _ _ eq_refl T)as(z&Fill&End).
destruct(Ytl s u key 24 hp C Heap Limit eq_refl Alloc)as(Room&Upper&_&G).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)as Cu.
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(YcbB u z key hp hi mid lo Cu Ptr ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Fill)as B.
assert(Next:Yn z(Yac hp(n2w 24))).
{ unfold Yn;rewrite(proj1 B),G,!FLOOKUP_UPDATE;repeat match goal with|-context[decide ?D]=>destruct(decide D)end;congruence. }
rewrite(IH z t ret _ cell(eq_trans(evaluate_code_invariant _ _ _ _ Fill)Cu)Next Upper ltac:(lia)End), (proj2 B cell(or_introl Earlier)),(YcbC _ _ _ _ C Alloc);reflexivity.
Qed.
End QaRb.
Module QaRc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qad Qaj Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qfv QaD QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import ProtectedGlobal.
Import Qac QaNU QaCc QwC Qc4 Qcm Qke Qfv QaRY Qab Qtv QaRU Qa2e Qa0d.
Definition YcbH key(hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma YcbI key:List.In key YuL ->exists hi mid lo tail,YcRD key=Seq(YcbH key hi mid lo)tail/\YaUg(Ycau hi)=n2w 0.
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat eexists;reflexivity. Qed.
Theorem YcbJ {F}(start s t:state 64 F)key ret:List.In key YuL ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBu s ->evaluate(YBu,s)=(Some(panSem.Return ret),t) ->exists p hi mid lo tail before after final,YcRD key=Seq(YcbH key hi mid lo)tail/\YaUg(Ycau hi)=n2w 0/\ reached QG.entry_call start(YcRD key)before/\FLOOKUP(globals before)key=Some(ValWord p) /\ evaluate(YcbH key hi mid lo,before)=(None,after) /\ reached QG.entry_call start tail after/\evaluate(tail,after)=(Some(panSem.Return ret),final) /\Yx t=Yx final/\(exists cursor,Yn before cursor/\ w2n p+24<=w2n cursor<=w2n Yy/\aligned 3 p) /\length_bytes after p(n2w 0)(Ycau hi).
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y4C in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRE key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRB _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(Ysm _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCA(YcRC key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(YaE(Yl8 key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytl u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(YcbI key Member)as(hi&mid&lo&tail&Shape&Z).
assert(Before:reached QG.entry_call start(YcRD key)v)by(eapply reached_child;[exact Reach|apply seq_right_run;exact Alloc]).
pose proof Before as Before';rewrite Shape in Tail,Before'.
destruct(YaE(YcbH key hi mid lo)tail v last _ eq_refl Tail)as(after&Write&Remaining).
exists hp,hi,mid,lo,tail,v,after,last;split;[exact Shape|split;[exact Z|split;[exact Before|split;[exact Ptr|split;[exact Write|split]]]]].
- eapply reached_child;[exact Before'|apply seq_right_run;exact Write].
- split;[exact Remaining|split;[exact Frame|]].
split.
+exists(Yac hp(n2w 24));split;[|split;[lia|exact Al]].
unfold Yn;rewrite G,!FLOOKUP_UPDATE;repeat match goal with|-context[decide ?D]=>destruct(decide D)end;congruence.
+apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
exact(Ycb9 v after key hp hi mid lo(proj1 Mv)Ptr Al ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Write).
Qed.
End QaRc.
Module QaRd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QhK QaN QaX Qa3 Qa6 Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE Qba QnV Qh8 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import ProtectedGlobal.
Import QaCc Qc4 Qke Qab Qtv QaRU QaRX Q8N QaRT Qa2e Qa0d QaRZ QaRa QaRb QaRc Qk2 QT2 Qae.
Import byte alignment.
Theorem YcbK {F}(start s t:state 64 F)key ret:List.In key YuL ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBu s ->evaluate(YBu,s)=(Some(panSem.Return ret),t) ->exists p hi,FLOOKUP(globals t)key=Some(ValWord p) /\aligned 3 p/\w2n p+4<=dimword 64/\length_bytes t p(n2w 0)(Ycau hi) /\YaUg(Ycau hi)=n2w 0.
Proof.
intros K M Base Enter Run;destruct(YcbJ start s t key ret K M Base Enter Run)as(p&hi&mid&lo&tail&before&after&fin&Shape&Nonzero&Before&Ptr&Fill&At&End&Frame& (hp&H& (Floor&Limit) &Align) &Bytes).
pose proof(YJ _ _(proj1 M)_ _ Before)as C.
pose proof(YcbB before after key p hi mid lo C Ptr ltac:(pose proof(w2n_lt hp);lia)Fill)as Write.
assert(Cursor:Yn after hp)by(unfold Yn;rewrite(proj1 Write);exact H).
pose proof(YcbE key K)as ShapeTail;unfold after_address in ShapeTail;rewrite Shape in ShapeTail;cbn iota in ShapeTail.
assert(Eval:evaluate(YcRD key,before)=(Some(panSem.Return ret),fin)).
{ rewrite Shape,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Fill;exact End. }
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y4C in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &Stable) &_) &_) &_).
exists p,hi;split.
- rewrite(f_equal snd Frame:globals t=globals fin),(Yap _ _ Closed(_,before)C Stable _ _ Eval);exact Ptr.
- split;[exact Align|split;[pose proof(w2n_lt hp);lia|]].
split;[|exact Nonzero];apply(Ycb5 after t p hi);[|exact Bytes].
intros i I;set(a:=(p+n2w i)%w).
assert(Low:w2n(byte_align a)+8<=w2n hp).
{ unfold byte_align;rewrite w2n_align;change(w2n a/8*8+8<=w2n hp);unfold a;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YcbG tail ShapeTail after fin ret hp(byte_align a) (YJ _ _(proj1 M)_ _ At)Cursor Limit Low End)as Kept.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(Dom:memaddrs t=memaddrs after)by(rewrite Dt,(YbJ _ _ _ _ Enter),(YbJ _ _ _ _ At);reflexivity).
assert(Be:be t=be after)by(rewrite Bt,(QT2.reached_byte_order _ _ _ _ Enter),(QT2.reached_byte_order _ _ _ _ At);reflexivity).
unfold YhU,mem_load_byte;rewrite Dom,Be,(f_equal fst Frame:memory t=memory fin),Kept;reflexivity.
Qed.
Theorem YcbL {F}(s t:state 64 F)p hi:aligned 3 p ->w2n p+4<=dimword 64 ->code t=Yi ->memaddrs t=memaddrs s ->be t=be s ->memory t p=memory s p ->length_bytes s p(n2w 0)(Ycau hi) ->YaUg(Ycau hi)=n2w 0 ->YSG t p.
Proof.
intros Align Fit C Dom Endian Keep Bytes Flag;apply(Ycat t p(Ycau hi)C ltac:(change(4<=18);lia));[|exact Flag].
apply(Ycb5 s t p hi);[|exact Bytes];intros i Small.
assert(A:byte_align(p+n2w i)%w=p).
{ apply word_eq_w2n;unfold byte_align;rewrite w2n_align;change(w2n(p+n2w i)%w/8*8=w2n p).
rewrite Yo by lia;apply aligned_w2n in Align;change(w2n p mod 8=0)in Align;lia. }
unfold YhU,mem_load_byte;rewrite Dom,Endian,A,Keep;reflexivity.
Qed.
End QaRd.
Module QaRe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbo QtD QJ Qaf QT QN QY QaCc Qut QaCd Qav QG Qak Qbl Qab QaI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qr3 Qgj.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Definition YcbM {F}(start last:state 64 F):Prop:=exists before,evaluate(fst(split_sequence 13 Yp4),set_locals FEMPTY(dec_clock start))=(None,before) /\ evaluate(Y7t,before)=(None,last).
Lemma YcbN {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start sys s ->exists u v ret last,reached QG.entry_call start YBu u/\evaluate(YBu,u)=(Some(panSem.Return ret),v) /\ Yl last=Yl v/\reached YD0 last sys s/\code last=Yi/\ YcbM start last.
Proof.
intros C Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L]end.
destruct before_system_fork as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybd1 _ _ 13 Yp4 main sys s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcRV 13 Yp4 main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y7t YD0)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YJ _ _ C _ _ From).
destruct(Ya4 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaS _ _ Closed Y7t _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y7t,x)=(None,_) |- _=>destruct(Ydi x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YBu,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact Frame|split;[exact Rest|split]]].
*exact(YJ _ _ C _ _(reached_child _ _ _ _ _ _ From Edge)).
*exists x;split;[exact Prefix|assumption].
Qed.
Lemma YcbO {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start sys s ->exists u v ret last,reached QG.entry_call start YBu u/\evaluate(YBu,u)=(Some(panSem.Return ret),v) /\ Yl last=Yl v/\reached YD0 last sys s/\code last=Yi.
Proof.
intros Code At.
destruct(YcbN start s Code At)as(u&v&ret&last&Visit&Run&Frame&Path&C&_).
exists u,v,ret,last;exact(conj Visit(conj Run(conj Frame(conj Path C)))).
Qed.
End QaRe.
Module QWB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QdR QaX QZ Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QjL Qdt.
Definition system_fields:=match YbSM with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YNP system_fields.
Import QaJ Qr9 QaNT QbE Qx5 Qai Qac Qby.
Theorem YcbP {F}(start last:state 64 F)msg ptr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YhN last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->Ya last(strlit "target")ptr ->Yj last msg 104=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(YeO _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdG _ _ _ _ _ Steps)as Reach.
pose proof(Yay _ _ _ _ Reach)as Order.
pose proof(YLI start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(YmY _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 YbSY),(proj2 YbSY)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YI _ _ _ _ B Map)as Mu;destruct(YbSC st _ _(proj1 Map)Arena B)as(m& -> &Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:QaNT.target_fact ptr 104 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(YcR8 ptr entry last m Fact Rest)as(_&Ml&R&_&Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exact(Cell eq_refl).
Qed.
End QWB.
Module QaRf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QJ QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY QaX.
Import QaNY Qdt.
Import QaHL Qrd QWB QaM.
Fixpoint record_store_prefix(key:mlstring)(size:N)(steps:nat)(p:prog 64):option(prog 64):=match steps with|O=>Some p|S n=>match p with Seq(Store addr _)b=>match b,Yzh key addr with|Store _ _,_=>None|_,Some off=>if off<? size then record_store_prefix key size n b else None|_,_=>None end|_=>None end end.
Lemma YcbQ {F} key size n p q:record_store_prefix key size n p=Some q ->forall(s last:state 64 F)base rest target,mapped s ->Ya s key base ->w2n base+size<=dimword 64 ->follows_route(List.repeat seq_second n++rest)p s target last ->exists u,reached p s q u/\follows_route rest q u target last/\locals u=locals s/\globals u=globals s/\be u=be s/\ forall a,w2n a<w2n base ->memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p Check s last base rest target M K Fit Path.
- injection Check as<-;exists s;split;[apply reached_root|auto 8].
- destruct p;try discriminate Check;destruct p1;try discriminate Check.
lazymatch type of Check with context[Yzh _ ?addr]=>idtac end||cbn[record_store_prefix]in Check.
lazymatch type of Check with context[Yzh _ ?addr]=>destruct(Yzh key addr)as[off|]eqn:Off end.
all:assert(Ne:forall a v,p2<>Store a v)by(destruct p2;intros;discriminate).
2:destruct p2;discriminate Check.
assert(Red: (if off<? size then record_store_prefix key size n p2 else None)=Some q)by(destruct p2;exact Check||discriminate).
destruct(off<? size)eqn:Sm in Red;[apply N.ltb_lt in Sm|discriminate].
destruct Path as(b&z& [= <-] &Edge&Tail);inversion Edge;subst;[exfalso;eapply Ne;reflexivity|].
lazymatch goal with E:evaluate(Store ?a ?e,s)=(None,z) |- _=>pose proof(Ybl _ _ _ _ E)as(L&G);pose proof(evaluate_invariants _ _ _ _ E)as(_&_&Byte&_);pose proof(record_store key size a e off Off Sm F s z None base)as Keep;destruct(IH _ Red z last base rest target(YI _ _ _ _ E M)ltac:(unfold Ya;rewrite L;exact K)Fit Tail)as(u&Here&End&Loc&Glob&Endian&Mem);exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Here]|];split;[exact End|split;[congruence|split;[congruence|split;[congruence|intros x Low;rewrite(Mem x Low);exact(proj1(Keep x M K Fit Low E))]]]]end.
Qed.
Example system_environment_store_check:record_store_prefix(strlit "te")200 5 YcRg=Some YbSM.
Proof. reflexivity. Qed.
Definition YcbR:=match record_store_prefix(strlit "m")176 12 QWB.system_fields with Some q=>q|None=>Skip end.
Example system_message_store_check:record_store_prefix(strlit "m")176 12 QWB.system_fields=Some YcbR.
Proof. reflexivity. Qed.
End QaRf.
Module QaRg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QjD QdR QaX.
Import QaNZ Qdt.
Definition YcbS:=List.tl YHh.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Example environment_route_to_output:unique_route(binding_tail::YcbS)YNP YcRm YhN.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaRg.
Module QaRh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qca QaT Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdK Qh8 QdG QkC QFU.
Lemma YcbT {F}(s:state 64 F)out sp fp tab ks ns ord pos size stride cap:YdT s tab ks ns ord pos size stride cap ->w2n out+96<=w2n tab ->Ybjl out sp fp ks ns ord stride cap.
Proof.
intros((Lo&Ns&_) &Keys&Nodes&_)Before a Cell.
change(a=(out+n2w 80)%w \/a=(out+n2w 88)%w)in Cell.
destruct Cell as[->| ->];unfold Ywp;rewrite Yo by(pose proof(w2n_lt tab);lia);repeat split;left;lia.
Qed.
Lemma YcbU {F}(s:state 64 F)out sp fp tab stop size stride:Yys s tab stop size stride ->w2n out+96<=w2n tab ->Ybk7 s out sp fp stop tab.
Proof.
intros(_&_&Bounds&ks&ns&ord&half&Lay&Head&Empty&Min&_)Before.
exists ks,ns,ord,(n2w 0),size,stride,(2*half),(n2w 1).
split;[lia|split;[lia|split;[right;lia|split]]].
- exact(YcbT s out sp fp tab ks ns ord(n2w 0)size stride(2*half)Lay Before).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact Lay]]]].
Qed.
End QaRh.
Module QaRi.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QdR QaX QZ Qa3 Qa6 Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM QjL Qdt Qr9.
Import extra.
Import QaRh Qca QdK Qab QbE.
Definition warm_tail:=let fix skip_stores(p:prog 64):prog 64:=match p with Seq(Store _ _)q=>skip_stores q|DecCall _ _ _ _ q=>q|_=>Skip end in skip_stores system_fields.
Definition YcbV:=spine_route YNP warm_tail.
Definition YcbW {F}(last:state 64 F)msg:=exists u tab stop,mapped u/\Ya u(strlit "aa")tab/\sourceBase<=w2n tab/\w2n msg+176<=w2n tab/\Yys u tab stop 20 24/\ Ybk7 u(msg+n2w 48)%w(n2w 0)(n2w 0)stop tab/\follows_route YcbV warm_tail u YhN last.
Definition YcbX {F} ds p:=forall(s last:state 64 F)msg,mapped s ->Ypy s msg ->follows_route ds p s YhN last ->YcbW last msg.
Lemma YcbY {F} e v ds b:Store e v<>b ->@YcbX F ds b -> @YcbX F(seq_second::ds)(Seq(Store e v)b).
Proof.
intros Ne More s last msg M A(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>exact(More _ _ msg(YI _ _ _ _ E M)(Y15 _ _ _(proj2(Ybl _ _ _ _ E))A)Tail)end.
Qed.
Lemma warm_binding {F}:@YcbX F(binding_tail::YcbV)(DecCall(strlit "aa")One(strlit "htab_new")(YHL 20 4)warm_tail).
Proof.
intros s last msg Map(tab&fp&sp&Ptr&Ord&End)(q&u& [= <-] &Edge&Rest).
pose proof(proj1 Ptr)as Hp;destruct Ord as(Low&Hi&_&_&_&Al&_).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),?fin) |- _=>destruct E as(vs&Args&Look&_);cbn[YHL extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 Map),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y4l ent fin tab 20 24 4 _ Map Hp Low Hi Al eq_refl eq_refl eq_refl B)as(-> &stop&New)end;lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,tab,stop;split;[exact(YI _ _ _ _ B Map)|];split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Low|];split;[exact End|split;[exact New|split;[apply YcbU with(size:=20)(stride:=24);[exact New|rewrite Yo by(pose proof(w2n_lt tab);lia);lia]|exact Rest]]]]end end.
Qed.
Theorem YcbZ {F}:@YcbX F system_field_steps system_fields.
Proof. repeat(apply YcbY;[discriminate|]);apply warm_binding. Qed.
Import Q5E Qah Qby QaJ QaNd Qaw Qx5 Qai QaX Qac.
Import SourceSemantics.
Theorem Ycba input ctxt s0 k last msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhN last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->YcbW last msg.
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YeO _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Steps))as Order.
pose proof(YLI start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
rewrite(proj1 YbSY),(proj2 YbSY)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YI _ _ _ _ B Map)as Mu;destruct(YcSN st _ _(proj1 Map)Arena B)as(m& -> &Region&Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in*end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(YmY _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as<-.
exact(YcbZ entry last m Mu Region Rest).
Qed.
Import QuO QaT QaK Qae.
Definition Ycbb:=match warm_tail with Seq _ q=>q|_=>Skip end.
Definition Ycbc:=spine_route YNP Ycbb.
Lemma Ycbd:warm_tail=Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))Ycbb/\YcbV=seq_second::Ycbc.
Proof. split;reflexivity. Qed.
Example warm_publication_route:unique_route YcbV YNP warm_tail YhN.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycbe {F}(last:state 64 F)msg:YcbW last msg ->Ya last(strlit "m")msg ->exists next tab stop,mapped next/\Ya next(strlit "m")msg/\Yao next msg 152 tab/\sourceBase<=w2n tab/\w2n msg+176<=w2n tab/\ Yys next tab stop 20 24/\follows_route Ycbc Ycbb next YhN last.
Proof.
intros(u&tab&stop&M&Aa&Base&Low&Created&Layout&Route)Bound.
assert(Msg:Ya u(strlit "m")msg).
{ unfold Ya in*;rewrite<-(YmY _ _ _ _(strlit "m")u last warm_publication_route ltac:(vm_compute;reflexivity) (proj1 M)Route);exact Bound. }
rewrite(proj1 Ycbd),(proj2 Ycbd)in Route.
destruct Route as(q&next& [= <-] &Edge&Tail);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Store _ _,u)=(None,_) |- _=>rename E into W end.
destruct(Yblr u next _(Var Local(strlit "aa"))_(panSem.Word tab) (Ybh u _ msg(n2w 152)Msg)Aa W)as(Access&Store&Other).
pose proof(proj1(evaluate_invariants _ _ _ _ W))as Dom;destruct Created as(H&Al&Size&Empty).
exists next,tab,stop;split;[exact(YI _ _ _ _ W M)|split;[unfold Ya;rewrite(proj1(Ybl _ _ _ _ W));exact Msg|]]. split;[split;[rewrite Dom;exact Access|exact Store]|split;[exact Base|];split;[exact Low|split;[|exact Tail]]].
split;[unfold Yn;rewrite(proj2(Ybl _ _ _ _ W));exact H|split;[exact Al|split;[exact Size|]]].
apply(YPh u next stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Small;unfold Yj;apply Other;intro Eq;apply(f_equal w2n)in Eq.
rewrite !Yo in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QaRi.
Module QTm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QdR QaX QZ Qa3 Qa6 Qad Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM Qdt.
Import extra.
Import Qca Qab.
Import alignment.
Import QaRi QuO QaT QaK Qae Qhi.
Definition warm_final_fields:=match Ycbb with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route YNP warm_final_fields.
Lemma storage_constructor_shape:Ycbb=DecCall(strlit "ak")One(strlit "htab_new")(YHL 52 4)warm_final_fields/\Ycbc=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.
Definition Ycbf {F}(s:state 64 F)msg tab hp:=mapped s/\Ya s(strlit "m")msg/\Yao s msg 152 tab/\w2n msg+176<=w2n tab/\Yys s tab hp 20 24.
Lemma Ycbg {F}(s t:state 64 F)msg tab old stop:Ycbf s msg tab old ->mapped t ->Ya t(strlit "m")msg ->Yn t stop ->aligned 3 stop ->w2n old<=w2n stop<=w2n Yy ->memaddrs t=memaddrs s -> (forall a,w2n a+8<=w2n old ->(a=(msg+n2w 152)%w \/w2n tab<=w2n a) ->memory t a=memory s a) ->Ycbf t msg tab stop.
Proof.
intros(_&_& (D&Field) &Low&_&_&Room&Empty)M Msg Heap Al Grow Dom Keep.
split;[exact M|split;[exact Msg|split;[split;[rewrite Dom;exact D|unfold Yj in*;rewrite Keep;[exact Field|rewrite Yo by(pose proof(w2n_lt old);lia);lia|auto]]|split;[exact Low|]]]].
split;[exact Heap|split;[exact Al|split;[lia|]]];apply(YPh s t old stop tab _ _ _ Empty ltac:(lia)Dom).
intros off O;unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt old);lia);[lia|right;lia].
Qed.
Lemma Ycbh {F}(s last:state 64 F)msg tab hp:Ycbf s msg tab hp ->sourceBase<=w2n tab ->follows_route Ycbc Ycbb s YhN last ->exists u stop,Ycbf u msg tab stop/\Ya u(strlit "ak")hp/\w2n hp+88<=w2n stop/\follows_route warm_final_steps warm_final_fields u YhN last.
Proof.
intros Own Low Route;pose proof Own as(M&Msg&Field&Before&Heap&Al&Room&Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q&u& [= <-] &Edge&Rest).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>destruct E as(vs&Args&Look&_);cbn[YHL extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y4l ent fin hp 52 56 4 _ M Heap ltac:(lia) (proj2 Room)Al eq_refl eq_refl eq_refl B)as(-> &stop&H&Align&Range&New);lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj(proj1 Range)Rest)]];apply(Ycbg s u msg tab hp stop Own(YI _ _ _ _ B M));[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact H|exact Align|lia|exact(proj1(evaluate_invariants _ _ _ _ B))|intros a Bound _;exact(YbjK ent fin hp _ a M Heap(proj2 Room)Bound B)]end end end.
Qed.
Definition Ycbi:=Seq Skip YhN.
Lemma Ycbj:warm_final_fields=Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))Ycbi/\warm_final_steps=[seq_second;seq_second].
Proof. split;reflexivity. Qed.
Lemma Ycbk {F}(s last:state 64 F)msg tab hp ak:Ycbf s msg tab hp ->Ya s(strlit "ak")ak ->follows_route warm_final_steps warm_final_fields s YhN last ->Ycbf last msg tab hp/\Yao last msg 160 ak.
Proof.
intros Own Ak Route;pose proof Own as(M&Msg&_&Low&H&Al&Room&_).
rewrite(proj1 Ycbj),(proj2 Ycbj)in Route.
destruct Route as(q&u& [= <-] &E&q2&z& [= <-] &Sk&_& <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as<- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(Ybl _ _ _ _ W)as(L&G).
destruct(Yblr s _ _(Var Local(strlit "ak"))_(panSem.Word ak)(Ybh s _ msg(n2w 160)Msg)Ak W)as(Access&Written&Same).
split;[|split;[rewrite(proj1(evaluate_invariants _ _ _ _ W));exact Access|exact Written]].
eapply(Ycbg s _ msg tab hp hp Own(YI _ _ _ _ W M));[unfold Ya;rewrite L;exact Msg|unfold Yn;rewrite G;exact H|exact Al|lia|exact(proj1(evaluate_invariants _ _ _ _ W))|].
intros a Bound Case;apply Same;intro Eq;subst a;destruct Case as[Eq|Above].
- apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
- rewrite Yo in Above by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import SourceSemantics.
End QTm.
Module QaRj.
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
Import QaJ Qav QPU.
Import alignment.
Definition Ycbl(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "m")&&bool_decide(f=strlit "msg_new") |Seq panLang.Skip(DecCall k _ _ _ _)=>bool_decide(k=strlit "empty") |Seq(panLang.Call _ f(Var Local k::_))_=>bool_decide(k=strlit "aa")&&bool_decide(f=strlit "htab_set") |_=>false end.
Example ordinary_writers_exclusion:forallb(YaG Ycbl writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example ordinary_init_exclusion:forallb(YaG Ycbl YjP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycbm {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Ycbl p=true ->reached QG.entry_call s p u ->YgD u.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Ygu YoI)x p u)in Tail end.
destruct(Ya4 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaS Ycbl YjP ordinary_init_exclusion Ygu(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Ygu,?st)=(None,?a) |- _=>pose proof(YyQ st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgD a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YVO YoI a 0)by(apply(Yb2H YoI a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YoI a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcy YoI a 0 C B Rel Ycbl ordinary_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QaRj.
Module QaRk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN Qa4 QaX Qa3 Qax Qa6 Qad Qph Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qkl Qep Qae Qa9y Qph QdA Qad.
Local Opaque evaluate Yi.
Theorem Ycbn {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists te,Yn s te/\ret=ValWord te/\Yn t(Yac te(n2w 176)) /\ (w2n te<=w2n Yy ->w2n te+176<=w2n(Yac te(n2w 176))).
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 176)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yre _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YML in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYs in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbS2 st z _ Ce Clear)as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac m(n2w 176))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yac m(n2w 176))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qbc Qdt QbE QeA Qcz QaRj QaCi QaG7 Qac.
Theorem Ycbo {F}(start s:state 64 F)msg tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yady s ->Ya s(strlit "m")msg ->Yn s tab ->w2n msg+176<=w2n tab.
Proof.
intros M Base At Msg Ht.
destruct(YeO _ _ _ _ _ _ paid_region_route(proj1 M)At)as(en&Site&Steps).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct Steps as(q&bound& [= <-] &Edge&Path).
destruct(YlU _ _ _ _ _ _ _ _ _ _ paid_region_route(proj1 Me)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &B& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
destruct(Ycbn(set_locals ls(dec_clock en))z val(proj1 Me)B)as(m&Ptr& -> &Next&Grow).
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YI _ _ _ _ B Me).
pose proof(YmY _ _ _ _(strlit "m")b s Ybdv(proj2(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Lm.
unfold Ya in Msg;rewrite Lm in Msg;change(Ya b(strlit "m")msg)in Msg.
assert(Mm:Ya b(strlit "m")m)by apply YaT;unfold Ya in Msg,Mm;rewrite Mm in Msg;injection Msg as<-.
destruct(Ycbm start en Y0z M Base eq_refl Site)as(h&H&Lo&Fit&Al).
change(Yn en m)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as ->.
specialize(Grow Fit).
pose proof(Yts _ _ Ybds _ _ b s Ybdv(proj1(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Prefix.
destruct(YfM _ _ _ _ _ Prefix)as(last&Run&Eq);change(evaluate(Ybdu,b)=(None,last))in Run.
assert(Gb:globals last=globals b).
{ apply(proj1(proj2(Ybvt _ installed_message_fields b last m Mb(YaT _ _ _)ltac:(pose proof(w2n_lt(Yac m(n2w 176)));lia)Run))). }
pose proof(f_equal snd Eq)as Gl;change(globals last=globals s)in Gl;unfold Yn in Ht;rewrite<-Gl,Gb in Ht;change(Yn z tab)in Ht;unfold Yn in Ht,Next;rewrite Next in Ht;injection Ht as<-;exact Grow.
Qed.
End QaRk.
Module QaRl.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QJ Qad Qae QaT Qab Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import QWB QaRg.
Lemma Ycbp {F}(s t:state 64 F)te ret:code s=Yi ->Yn s te ->w2n te<=scratchStart ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->w2n te+176<=w2n(Yac te(n2w 176))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 176)val C eq_refl B)as(p&Old&Space&Lim&_)end.
change(Yn s p)in Old;unfold Yn in Old,Hp;rewrite Hp in Old;injection Old as<-.
exact(conj(Space Hi)Lim).
Qed.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Definition Ycbq:=List.skipn 12 QWB.system_field_steps.
End QaRl.
Module Qyj.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import Qhi Qag Qbt QaI.
Definition YA7 f:=negb(existsb(fun n=>bool_decide(f=strlit n))["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";"verify_stateless_new_payload"]).
Example message_transaction_pointer:forallb(Qag.entry_ok(strlit "ts")YA7)(functions guestAst)=true/\ keeps_key(strlit "ts")YA7 Ybe=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reached_byte_order {F} root(start:state 64 F)p s:reached root start p s ->be s=be start.
Proof.
intros R;induction R;[reflexivity|rewrite<-IHR;destruct H;try reflexivity].
all:match goal with E:evaluate(_,?s)=(_,?t) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
End Qyj.
Module QaRm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ QaO Qf1.
Import QaX QAd QbJ QyZ QPO QcG Qgq.
Import QaMJ QaPe QaPf QaRH QaRK QaRI QaMR QaLc Qyj Qba QaPd Qa6J.
Theorem Ycbr {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->YcaK start h hdr ->reached QG.entry_call start Yb0v s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->Yeb s h hp live kinds key len ->Ya s(strlit "node")node ->YkA s key len level ptr size ->Ya s(strlit "go")(n2w 0) ->w2n level<=w2n len ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(Yb0v,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\YHq s t h hp live kinds r tag/\Ycz t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfG live child/\memory t=memory s/\globals t=globals s).
Proof.
intros M B Suffix At Pool In Kind Buf N(K&Len&Lv&P&V)Off Bound Low T E.
destruct(YcJO start s t node key level len M At N K Lv Len Bound E)as(en&fin&seg&sl&pl&Site&Run&_&Mem&Gl&RetMem&RetGl&Keep&Exit&Se&Sl&Pl&Seg&Size&A&Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(YbJ _ _ _ _ Site),(YbJ _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qyj.reached_byte_order _ _ _ _ Site),(Qyj.reached_byte_order _ _ _ _ At);reflexivity).
destruct(YQU s en h hp live kinds Mem Gl D BE)as(Pen&Ben).
assert(Te:Ycz en hdr)by(apply(Yqe s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:Ya en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_);pose proof(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct(YcaJ en fin h hp live kinds hdr node(YJ _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_&_&_&R&On&Ns&Nc&Valid&_&M1&G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(YcaN start en fin h hp live kinds hdr node key len level seg sl pl ptr size M B Suffix Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne(Keep(strlit "key")_ ltac:(repeat split;discriminate)K)(Keep(strlit "level")_ ltac:(repeat split;discriminate)Lv)(Keep(strlit "klen")_ ltac:(repeat split;discriminate)Len) (Keep(strlit "vptr")_ ltac:(repeat split;discriminate)P)(Keep(strlit "vlen")_ ltac:(repeat split;discriminate)V)Se Sl Pl ltac:(rewrite Mem;exact Seg)ltac:(rewrite Mem;exact Size)Bound Short Blen Run)as(r&tag&R& (nh&more&ks&Pf&Hit&Kr&Grow&Buff) &Tf).
destruct(YQU fin t h nh more ks RetMem RetGl D2 B2)as(Pt&Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold Ya;rewrite(Ybf(strlit "go")YcJL eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split]].
+exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]].
+apply(Yqe fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End QaRm.
Module QaRn.
Import QaOG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9 QwY Qaa.
Import Parameters.
Import Qp9 QmQ QaH Qf1.
Import QaX QAd QaM QbJ QyZ QVo Qgq.
Import QaPe QaPf QaLh QaMC QPO QwY QaPT QaLX.
Lemma Ycbs {F}(s:state 64 F)h hp live kinds key len pl name:Yeb s h hp live kinds key len ->w2n pl<w2n len ->Ya s name key ->Ya s(strlit "pl")pl ->exists i,i<16/\eval s(YcJT name)=Some(ValWord(n2w i)).
Proof.
intros Buf Less K L;pose proof(proj2(YcX8 s h hp live kinds key len Buf)_ Less)as Byte;rewrite n2w_w2n in Byte.
destruct(YboF s(key+pl)%w Byte)as(i&Range&V);exists i;split;[exact Range|].
unfold YcJT;rewrite(YcJF _ _(key+pl)%w);[exact V|cbn[eval extra.OPT_MMAP];rewrite K,L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Theorem Ycbt(track:bool) {F}(s t:state 64 F)h hp live kinds hdr br child i idx name:Ydo s h hp live kinds ->live br ->kinds br=branch_block ->YfG live child ->(Yj2 track)s hdr ->w2n hdr<=w2n h ->i<16 ->eval s idx=Some(ValWord(n2w i)) ->Ya s(strlit "br")br ->Ya s name child ->evaluate(Ybbo idx name,s)=(None,t) ->Ydo t h hp live kinds/\(Yj2 track)t hdr/\(forall k l,Yeb s h hp live kinds k l ->Yeb t h hp live kinds k l) /\locals t=locals s.
Proof.
intros P In Kind V T Low Small I Br Ch E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YcKa s t h hp live kinds br i child addr(Var Local name)P In Kind Small V A Ch E)as(Pt&Buf).
destruct(YbS s t addr(Var Local name)(slot_address br i)child A Ch E)as(_&_&Away);destruct(Ybl _ _ _ _ E)as(Loc&Gl).
pose proof P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_);pose proof(proj1 Blocks br In)as Fit;rewrite Kind in Fit;cbn[YcX]in Fit;specialize(Above br In).
split;[exact Pt|split;[apply((Y6A track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Cap;apply Away;intros ->;unfold slot_address in Cap;rewrite Yo in Cap by(pose proof(w2n_lt hp);lia);lia]|exact(conj Buf Loc)]].
Qed.
Definition Ycbu {F} := @Ycbt true F.
End QaRn.
Module QaRo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9 Qaa.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ Qf1.
Import asm.
Import QAd QaLh QEv QaRn QaQ8 QaOL QaMH QaPd QyZ QPO QcG.
Theorem Ycbv {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJV s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->YfG live child ->Yeb s h hp live kinds seg sl ->w2n pl<w2n sl ->w2n hdr<=w2n h ->Ycz s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sal")(sl-pl)%w ->Ya s(strlit "pl")pl ->evaluate(YcJV,s)=(None,t) ->YHq s t h hp live kinds br branch_block/\Ycz t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Run.
let q:=eval hnf in YcJV in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args(Ybbo(YcJT(strlit "seg"))(strlit "ex")),s)=(None,t))in Run.
destruct(YBo _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:Yeb s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(Y8I _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yo by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':Ya en(strlit "nib")(seg+off)%w/\Ya en(strlit "nlen")(sl-off)%w/\Ya en(strlit "child")child).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&C).
pose proof(YcVN start en u h hp live kinds(seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(YcYK start en u h hp live kinds(seg+off)%w(sl-off)%w child val M B Enter Pool Suf N L C Valid Alloc)as(-> &Pu&Bu).
destruct(YcXP en u h hp live kinds _ extension_block Pool Pu Bu)as(nh&more&ks&P2&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "ex")hp/\Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Ex&Seg2&Pl2);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(Ycbs after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i&Small&Idx).
destruct(Ycbu after fin h nh more ks hdr br hp i(YcJT(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf&Tf&Last&_).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End QaRo.
Module QaRp.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qaa.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qf1.
Import asm.
Import QAd QaLh QEv QaRn QaMH QaPd QyZ QPO QcG QaPV QaMB.
Theorem Ycbw {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJW s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Yeb s h hp live kinds rk rl ->w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->Ycz s hdr ->Ya s(strlit "br")br ->Ya s(strlit "idx")(n2w i) ->Ya s(strlit "rk")rk ->Ya s(strlit "kal")(rl-pl)%w ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(YcJW,s)=(None,t) ->YHq s t h hp live kinds br branch_block/\Ycz t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Run.
let q:=eval hnf in YcJW in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(Ybbo(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(YBo _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:Yeb s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(Y8I _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yo by(pose proof(w2n_lt rl);lia);lia).
assert(Args':Ya en(strlit "nib")(rk+off)%w/\Ya en(strlit "nlen")(rl-off)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&P&Len).
destruct(YcXC start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_&_&Tu&_).
destruct(YcKY start en u h hp live kinds(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf N L P Len Alloc)as(-> &Pu&Bu).
destruct(YcXP en u h hp live kinds _ leaf_block Pool Pu Bu)as(nh&more&ks&P2&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "lf")hp/\Ya after(strlit "idx")(n2w i))by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Lf&Id);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(Ycbu after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf&Tf&Last&_).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End QaRp.
Module QaRq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn QaO Qf1.
Import QaX QAd QbJ Qf1.
Import asm.
Import QBh QAd QaLh Q0y QaD QfB QaRp QaRn QaMD QaOI QPO QaPd QcG QyZ.
Theorem Ycbx {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJU s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Yeb s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->Ycz s hdr ->Ya s(strlit "br")br ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(YcJU,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\YHq s t h hp live kinds br branch_block/\Ycz t hdr.
Proof.
intros M B At Pool In Kind Buf Fit Low Tab Br RK RL Pl P V E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(kal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])=Some kal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite RL,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl Body)as(u&Choice&Return)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as Site.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct L as(BrE&Pe&Ve).
assert(BrU:Ya u(strlit "br")br).
{ unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybf(strlit "br")p eq_refl _ _ _ Choice I)end;exact BrE. }
destruct(Ymd u _(Var Local(strlit "br"))br ret BrU Return)as(-> & ->);split;[reflexivity|].
assert(Args:Ya en(strlit "rk")rk/\Ya en(strlit "pl")pl/\Ya en(strlit "kal")(rl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K&PlE&Kal);pose proof(branch_guard en _(rl-pl)%w(n2w 0)Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(Yrb _ _ _ _ G)in Choice.
destruct(YcKc en u h hp live kinds br(strlit "vptr")(strlit "vlen")ptr size Pool In Kind BrE Pe Ve Choice)as(nh&more&ks&Pf&Member&Kbr&_&Grow&Keep).
split;[exists nh,more,ks;auto 7|exact(YcVI en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(Ym2 _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite<-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(YvJ _ _ _ _ _ _ _ _ AtDec Choice)as(iw&last&ReadI&AtSeq&Run& ->).
destruct(Ycbs en h hp live kinds rk rl pl(strlit "rk")Buf Less K PlE)as(i&Small&I);change(eval en(YcJT(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as<-.
destruct(Ya1 _ _ _ _ Run)as(z&Check&Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in*end.
pose proof(YIu _ _ inner z(YJ _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:Ya inner(strlit "br")br/\Ya inner(strlit "idx")(n2w i) /\Ya inner(strlit "rk")rk/\Ya inner(strlit "kal")(rl-pl)%w/\Ya inner(strlit "pl")pl/\Ya inner(strlit "vptr")ptr/\Ya inner(strlit "vlen")size)by(unfold inner,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI&Id&Ki&Ka&PlI&Pi&Vi);exact(Ycbw start inner last h hp live kinds hdr br rk rl pl i ptr size M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Alloc).
Qed.
End QaRq.
Module QaRr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ Qf1.
Import asm.
Import QBh QAd QaLh Q0y QaD QaLj QaRI QaRo QaRq QaRn QaPd QyZ QPO QcG.
Theorem Ycby {F}(start:state 64 F)h hdr:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YcaK start h hdr.
Proof.
intros M B Low s t hp live kinds br child rk rl seg sl pl ptr size ret At Pool Live Kind Valid Old Buf Tab Br Ch Se Sl Rk Rl Pl P V Short Rem E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(sal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])=Some sal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite Sl,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl Body)as(u&Direct&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl Rest)as(z&Wrap&Last)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as DirAt.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_right_run _ _ _ _ Direct))as RestAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_left_run _ _ _))as WrapAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_right_run _ _ _ _ Wrap))as LastAt.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "child")child/\Ya en(strlit "seg")seg/\Ya en(strlit "pl")pl/\Ya en(strlit "sal")(sl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6).
destruct L as(Be&Ce&Seg&PlE&Sal).
assert(First:Ydo u h hp live kinds/\Ycz u hdr/\forall k l,Yeb s h hp live kinds k l ->Yeb u h hp live kinds k l).
{ destruct(YcJZ start en u _ _ _ DirAt Direct)as[(_&Put)|(_&Skip)].
- destruct(Ycbs en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i&Small&Id).
destruct(Ycbu en u h hp live kinds hdr br child i(YcJT(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu&Tu&Keep&_);auto.
- rewrite evaluate_eqn in Skip;injection Skip as<-;auto. }
destruct First as(Pu&Tu&KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in*end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in*end.
assert(Ku:forall k w,framed k direct=true ->Ya en k w ->Ya u k w)by(intros k w Fd H;unfold Ya;rewrite(Ybf k direct Fd _ _ _ Direct I);exact H).
assert(Second:YHq u z h hp live kinds br branch_block/\Ycz z hdr).
{ destruct(YcJZ start u z _ _ _ WrapAt Wrap)as[(Act&Alloc)|(_&Skip)].
- exact(Ycbv start u z h hp live kinds hdr br child seg sl pl M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku(strlit "br")_ eq_refl Be)(Ku(strlit "child")_ eq_refl Ce)(Ku(strlit "seg")_ eq_refl Seg)(Ku(strlit "sal")_ eq_refl Sal)(Ku(strlit "pl")_ eq_refl PlE)Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as<-;split;[exists hp,live,kinds;auto 8|exact Tu]. }
destruct Second as((nh&more&ks&Pz&Bz&Kz&Grow&KeepZ) &Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->Ya s k w ->Ya z k w).
{ intros k w Fd Fw Ne H;unfold Ya;rewrite(Ybf k wrap Fw _ _ _ Wrap I),(Ybf k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(Ycbx start z fin h nh more ks hdr br rk rl pl ptr size ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf))Rem Low Tz(K(strlit "br")_ eq_refl eq_refl ltac:(discriminate)Br)(K(strlit "rk")_ eq_refl eq_refl ltac:(discriminate)Rk)(K(strlit "rl")_ eq_refl eq_refl ltac:(discriminate)Rl)(K(strlit "pl")_ eq_refl eq_refl ltac:(discriminate)Pl)(K(strlit "vptr")_ eq_refl eq_refl ltac:(discriminate)P)(K(strlit "vlen")_ eq_refl eq_refl ltac:(discriminate)V)Last)as(R& (nh2&final&tags&Pf&Bf&Kf&Grow2&KeepF) &Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Bf|split;[exact Kf|split]]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1&X);destruct(Grow2 n H1)as(H2&Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.
End QaRr.
Module QaRs.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB QjU QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ Qgn QaB QFT Qf1.
Import QaX QAd QbJ QyZ Q6A QPO QaMJ Qf1 Qa6F QP6 Qsy QaOv QcG QaMR QFT QaRm QaRr QaR3 QaQs QaLb QaFh QaPd.
Theorem Ycbz {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yq5 s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(Yq5,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\YHq s t h hp live kinds r tag/\Ycz t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in Ydo t h hp live kinds/\Ycz t hdr/\Yeb t h hp live kinds key len/\Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfG live child/\ forall a,YYe live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yq5 in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym2 _ _ _ _ G)in E;destruct(YvJ _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yw2 s node 0(n2w 2)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya1 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 2))by reflexivity.
destruct(YcGN en x(n2w 2)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya1 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y1U;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof(YcWE en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcL8 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 2))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 2)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)Ku)as T2.
rewrite(Ym2 _ _ _ _ T1),(Yrb _ _ _ _ T2)in Choice.
assert(Args:YkA u key len level ptr size)by(unfold YkA,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _(If ?g ?yes(If ?f ?m ?n))_=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes(If f m n)u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
destruct(Ycbr start u z h hp live kinds hdr node key len level ptr size M B(Ycby start h hdr M B Low)Ext Post In Kind(KeepBuf _ _ Buf)Nu Args Off Bound Low Tu Choice)as[(r&tag&R&Done& (nh&more&ks&Pf&Hit&Kr&Grow&Bf) &Tf)|(R&On&Ns&Nc&Valid&Mem&Gl)].
- left;exists r,tag;split;[apply Ycw;[discriminate|exact R]|split;[apply Ycw;[discriminate|exact Done]|split;[exists nh,more,ks;split;[exact Pf|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]|exact Tf]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D&_&BE&_);destruct(YQU u z h hp live kinds Mem Gl D BE)as(Pz&Bz).
assert(Tz:Ycz z hdr)by(apply(Yqe u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
right;cbv zeta;change(memory(YcU s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply Ycw;[discriminate|exact R]|split;[apply Ycw;[discriminate|exact On]|split;[apply Ycw;[discriminate|exact Ns]|split;[apply Ycw;[discriminate|exact Nc]|split;[exact Valid|]]]]]]]].
intros a Hit;destruct(Ybi4 en u node C Ne W)as(_&Away).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(YcJK(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(YcZx _ _ _ Hit))as Out;apply Away;unfold Ybu5 in Out;tauto.
Qed.
End QaRs.
Module QaRt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ QaB QaO Qf1.
Import QaX QAd QbJ Qf1 Qa6F Qa6G QmA QdP QbB QaMR QcG QPO QyZ QaRG QaRs Q6A.
Theorem Ycc0 {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->insertion_parent live kinds root oldslot ->(oldslot=n2w 0 \/memory s oldslot=Word node) ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(Ydw,s)=(None,t) -> (exists r,Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")r/\path_returned_root t h r/\Ycz t hdr) \/ (let next:=(node+n2w 48)%w in let child:=theWord(memory t next)in exists pub,live pub/\Ya t(strlit "result")pub/\ Ydo t h hp live kinds/\Ycz t hdr/\Yeb t h hp live kinds key len/\ Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")next/\Ya t(strlit "node")child/\YfG live child).
Proof.
intros M Base At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkA en key len level ptr size)by(unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(Ycbz start en z h hp live kinds node key len level ptr size hdr M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as Act.
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybf(strlit "slot")Yq5 eq_refl _ _ _ Choice I)|rewrite(Ybf(strlit "result")Yq5 eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybf(strlit "go")YT2 eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r&tag&R&Off& (nh&more&ks&Pz&Hit&Kr&Grow&Bz) &Tz)|(Pz&Tz&Bz&R&On&Ns&Nc&Valid&OldCells)].
- destruct(YcaH z fin h nh more ks hdr root oldslot r C Pz Tz Low(YcaF _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&_).
left;exists pub;split;[repeat(apply Ycw;[discriminate|]);exact(Go _ Off)|split;[repeat(apply Ycw;[discriminate|]);exact Res|split;[apply Y1U;exists nh,more,ks;exact(conj Pf(or_intror Live))|exact Tf]]].
- destruct(YcaH z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&Bf&Mem&Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_&Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf&Cf).
right;cbv zeta;exists pub;change(memory _)with(memory fin);rewrite Same.
split;[exact Live|split;[repeat(apply Ycw;[discriminate|]);exact Res|split;[exact Pf|split;[exact Tf|split;[exact(Bf _ _ Bz)|split;[repeat(apply Ycw;[discriminate|]);exact(Go _ On)|split;[repeat(apply Ycw;[discriminate|]);exact Sf|split;[repeat(apply Ycw;[discriminate|]);exact Cf|exact Valid]]]]]]]].
Qed.
End QaRt.
Module QaRu.
Import QaOG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9 QwY.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ Qf1 QmA QdP QaMR QcG QPO QyZ QwY QaQs Q6A QaR7 QaRF QaR4 QaRt QaMM.
Definition Ycc1 {F}(s:state 64 F)h hdr:=exists r,Ya s(strlit "go")(n2w 0) /\Ya s(strlit "result")r/\path_returned_root s h r/\Ycz s hdr.
Definition Ycc2(track:bool) {F}(s:state 64 F)h hp live kinds hdr key len:=exists root slot child,live root/\Ya s(strlit "result")root/\YYe live kinds slot/\Ya s(strlit "slot")slot/\ YfG live child/\Ya s(strlit "node")child/\memory s slot=Word child/\Ya s(strlit "go")(n2w 1) /\ Ydo s h hp live kinds/\(Yj2 track)s hdr/\Yeb s h hp live kinds key len.
Definition Ycc3 {F} := @Ycc2 true F.
Theorem Ycc4 {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live root ->YfG live node ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YYe live kinds slot ->memory s slot=Word node ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(Ydw,s)=(None,t) ->Ycc1 t h hdr \/Ycc3 t h hp live kinds hdr key len.
Proof.
intros M B Site P Live Child N Sl R Parent Cell Buf Keys Bound Low T E.
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact(Yca5 start s t h hp live kinds hdr root slot key len level ptr size M B Site P Live N Sl R Parent Buf Keys Bound Low T E).
- destruct Child as[Z|In];[contradiction|];pose proof P as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag.
destruct(kinds node)eqn:Kind.
+exfalso;apply(YcKy s t node(YJ _ _(proj1 M)_ _ Site)N Nz E);exact Tag.
+left;exists root;exact(YcaE start s t h hp live kinds hdr root slot node key len level ptr size M B Site P Live In Kind Nz N Sl R Parent Buf Keys Bound Low T E).
+destruct(Ycc0 start s t h hp live kinds hdr root slot node key len level ptr size M B Site P In Kind Nz N Sl R(or_intror(conj Live Parent))(or_intror Cell)Buf Keys Bound Low T E)as[Done|(pub&V&Res&Pf&Tf&Bf&Go&Slot&Nd&Link)].
*left;exact Done.
*right;set(next:=(node+n2w 48)%w)in*;exists pub,next,(theWord(memory t next));split;[exact V|split;[exact Res|split;[exists node;split;[exact In|left;auto]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
+destruct(Yca0 start s t h hp live kinds hdr root slot node key len level ptr size M Site P In Kind Nz N Sl R Parent Cell Buf Keys Bound Low T E)as(Pf&Tf&Bf&Res& [Off|(i&Small&Go&Slot&Nd&Link)]).
*left;exists root;split;[exact Off|split;[exact Res|split;[apply Y1U;exists hp,live,kinds;exact(conj Pf(or_intror Live))|exact Tf]]].
*right;set(next:=slot_address node i)in*;exists root,next,(theWord(memory t next));split;[exact Live|split;[exact Res|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End QaRu.
Module QaRv.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdM QmQ Qiz.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ Qf1 QmA QdP QdM.
Import QaR0 QyZ QaR5 QaRu.
Theorem Ycc5 {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->Yca1 start h hdr lower.
Proof.
intros M B Low s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds root slot node key len level ptr size At Go Res Sl N Cell Pool Table Root Node Parent Buf Keys Bound E Time.
assert(G:eval s Yev=Some(ValWord(n2w 1)))by(cbn[Yev Yv8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydw,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Ydw eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydw(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(Ycc4 start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size M B Site Pool Root Node N Sl Res Parent Cell Buf Keys Bound Low Table Row)as[(r&Off&R&Pr&Tt)|(pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB)].
+assert(Stop:eval u Yev=Some(ValWord(n2w 0)))by(cbn[Yev Yv8 eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While Yev Ydw)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcZs start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydw=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybf name Ydw Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
exact(IH(clock u)ltac:(lia)u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd Link P T Vpub Ch Slot KeyB(conj K(conj L(conj Lv(conj V Size))))Fit E Time).
Qed.
End QaRv.
Module QaRw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcG QaOr QaL0 Q6A QaLs QaS.
Definition Ycc6 {F}(start:state 64 F)h hdr lower:=forall s t old,reached QG.entry_call start Yso s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->old<>n2w 0 ->memory s h=Word old ->YKC s h -> (theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3) ->YaK(w2n hdr)(globals s) ->Ycz s hdr ->evaluate(Yso,s)=(None,t) ->lower<=clock t ->path_replacement t h/\Ycz t hdr.
End QaRw.
Module QaRx.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QPO QaMR QRu Qf1 QdP QaLx QaLw QaR1 QaRw.
Theorem Ycc7 {F}(start:state 64 F)h hdr lower:mapped start ->YcZt start h hdr lower ->Ycc6 start h hdr lower.
Proof.
intros M Body s t node At H Old Nz Cell Own Tag Floor Table E Time;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcK1 s h Own)as(key&len&Pair&hp&out&dst&root&sec&live&kinds&Layout&Data&Upper).
destruct Layout as(Ptr&Hash&Idx&Room&Low&KLow&Above& (Root&Secure) &Blocks&Graph&Valid&Paths&High).
rewrite Cell in Root;injection Root as<-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as V;destruct Tag as[Tag|Tag];rewrite Tag in V;destruct(kinds node);try discriminate V;auto).
assert(Pool:Ydo s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:Yeb s h hp live kinds key len)by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr"))as[p|],(FLOOKUP(locals s)(strlit "vlen"))as[l|];try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn[List.map]in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
destruct(YfC p ltac:(congruence))as(ptr& ->);destruct(YfC l ltac:(congruence))as(size& ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YkA entry key len(n2w 0)ptr size)by(unfold entry,YkA,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(YcZu start entry z h hp live kinds node key len ptr size v hdr lower Body Visit N Pool In Nz Kind Buf Keys Table Run Time)as(r& -> &GraphRoot&Tab).
split;[|exact Tab];eapply(YcJy _ h r);[| |exact GraphRoot];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End QaRx.
Module QaRy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcG QaOr QaMR QyZ Q6A QPO QmA Qiz.
Definition Ycc8 {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds node key len ptr size,reached QG.entry_call start(While Yev Ydw)s ->Ya s(strlit "node")node ->Ya s(strlit "result")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->Ydo s h hp live kinds ->live node ->node<>n2w 0 ->kinds node=extension_block ->Yeb s h hp live kinds key len ->YkA s key len(n2w 0)ptr size ->Ycz s hdr ->evaluate(While Yev Ydw,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "result")r/\path_returned_root t h r/\Ycz t hdr.
End QaRy.
Module QaRz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdM QmQ Qiz.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ Qf1 QmA QdP QdM.
Import QaR0 QyZ QaRv QaRt QaRy.
Theorem Ycc9 {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->Ycc8 start h hdr lower.
Proof.
intros M B Low s t hp live kinds node key len ptr size At N Res Slot Go Pool In Nz Kind Buf Keys Table E Time.
assert(G:eval s Yev=Some(ValWord(n2w 1)))by(cbn[Yev Yv8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydw,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Ydw eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydw(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(Ycc0 start(dec_clock s)u h hp live kinds hdr(n2w 0)(n2w 0)node key len(n2w 0)ptr size M B Site Pool In Kind Nz N Slot Res(or_introl eq_refl)(or_introl eq_refl)Buf Keys(N.le_0_l _)Low Table Row)as[(r&Off&R&Ready&Tab)|(pub&Member&R&P&T&KeyB&On&Sl&Nd&Ch)].
+assert(Stop:eval u Yev=Some(ValWord(n2w 0)))by(cbn[Yev Yv8 eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While Yev Ydw)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcZs start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydw=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybf name Ydw Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
set(slot:=(node+n2w 48)%w)in*;set(child:=theWord(memory u slot))in*.
apply(Ycc5 start h hdr lower M B Low u t hp live kinds pub slot child k l lev v n Next On R Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact Member|exact Ch|exists node;split;[exact In|left;auto]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
Qed.
End QaRz.
Module QaS0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QaKv QaPL Qai QaOt QaPI QaQm QaRz QaRv QaR5 QaRx QaRw.
Theorem YccA {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcWp start h hdr lower.
Proof.
intros M B Low Prior Saved.
assert(Ins:Ycc6 start h hdr lower).
{ apply(Ycc7 start h hdr lower M).
intros s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz[Kind|Kind]Buf Args T Loop Bound.
- exact(Ycc9 start h hdr lower M B Low s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz Kind Buf Args T Loop Bound).
- exact(Yca2 start s t h hp live kinds hdr node key len(n2w 0)ptr size lower M B Low(Ycc5 start h hdr lower M B Low)Hit Go Slot N P T In Kind Nz Buf Args(N.le_0_l _)Loop Bound). }
intros del s t old;destruct del;cbv zeta;intros Hit H N Nz Cell Graph Tag Alloc Tab E Time.
- exact(YcZ8 start s t h old hdr lower M B Prior Saved Hit H N Graph Cell Low Tab E Time).
- apply(Ins s t old Hit H N Nz Cell Graph);tauto.
Qed.
Theorem YccB input ctxt s0 k head t hdr h lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n hdr<=w2n h ->reached QG.entry_call start Ytb head ->YcWC head hdr h ->evaluate(Ytb,head)=(None,t) ->lower<=clock t ->YcWC t hdr h.
Proof.
intros D start Prior Saved Low Hit Inv E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exact(YcWt input ctxt s0 k head t hdr h lower D Prior Saved(YccA start h hdr lower M(Yab _ _ _ D)Low Prior Saved)Low Hit Inv E Time).
Qed.
End QaS0.
Module QaS1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO.
Import lemmas.
Import QdM QmQ.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd Qax QaS QaKv QbJ QaY QfB QaT.
Import SourceSemantics.
Import QfB QaD Qa1.
Local Opaque guestAst Yi evaluate.
Import QyZ Qax QnV Q0y QaOV QaKv Qak Qae Qd6 Qaz Qn3.
Theorem YccC {F}(s t:state 64 F)mark ret:code s=Yi ->Yn s mark ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->Yn t mark.
Proof.
intros C Hp E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&_&Look&Run&Tail& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOe Look)as ->.
destruct(Ymd(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(av&body&ps&sh&h&fin&end_&_&_&New&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&final&_&Phase& ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in*end.
assert(Mk:Ya head(strlit "mark")mark)by(unfold head,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq Ytb index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Ytb,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfQ Ytb eq_refl _ _ _ Loop)as Bad;contradiction. }
assert(Mp:Ya post(strlit "mark")mark)by(unfold Ya;rewrite(Ybf(strlit "mark")Ytb eq_refl head post None Loop Logic.I);exact Mk).
destruct(YaE(Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ post final ret eq_refl Phase)as(after&Root&Rest).
destruct(YaE(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ after final ret eq_refl Rest)as(released&Release&End).
assert(Ma:Ya after(strlit "mark")mark)by(unfold Ya;rewrite(Yh8 _ _ _ _ Root);exact Mp).
assert(Ca:code after=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Root),(evaluate_code_invariant _ _ _ _ Loop);change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact C).
destruct(YbVM after released mark Ca Ma Release)as(_&_&Gr).
destruct(Ymd released final(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
change(Yn released mark);unfold Yn;rewrite Gr,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YccD {F}(s t:state 64 F)args low:code s=Yi ->YaK low(globals s) ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")args,s)=(None,t) ->YaK low(globals t).
Proof.
intros C(mark&Hp&B)E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&_&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->;exists mark;split;[exact(YccC(set_locals ls(dec_clock s))mid mark rv C Hp Body)|exact B].
Qed.
End QaS1.
Module QaS2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdM QmQ.
Import Parameters.
Import QmQ QaP Qui QaS.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd Qui QaS QaKt QaKv QcG QQ QbJ Qaw QfB QaT Qah.
Import SourceSemantics.
Import QfB.
Local Opaque guestAst Yi evaluate.
Import QBh QyZ QnV Q0y QaOV QaKv Qai QMc Qak QaOb QaS0 QaOt QUa QaKt Qui Qd6.
Theorem YccE input ctxt s0 k s t hdr dst lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->YcVo start h hdr en) ->YaK(w2n hdr)(globals s) ->Ycz s hdr ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycz t hdr.
Proof.
intros D start At Prior Saved Fill(mark&Hp&Low&Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOe Look)as ->.
destruct(Ymd(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFR inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcHh start u M B Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:Ycz u hdr).
{ apply(Yqe s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq Ytb index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Ytb,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfQ Ytb eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YcWC head hdr mark).
{ split;[exact(YcJm u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(Head:reached QG.entry_call start Ytb head)by(eapply reached_child;[exact To|apply seq_left_run]).
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(YccB input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph&Tpost&Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
apply(YcVp start post final mark hdr dst mark ret lower M B Low(Fill mark Low)Post Graph Handle);try assumption.
- unfold Ya;rewrite(Ybf(strlit "out")Ytb eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybf(strlit "mark")Ytb eq_refl head post None Loop Logic.I);exact Mark.
Qed.
End QaS2.
Module Qis.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qke Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qae Qad.
Import alignment.
Import QaS QoF Qfm.
Import QhY QaNv QaN Qhp Qec Qac.
Definition YccF(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "txr" /\ f=strlit "alloc")|_=>false end.
Definition YccG:=match prefix_target YccF[]byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition tx_root_allocation:=DecCall(strlit "txr")One(strlit "alloc")[panLang.Const(n2w 32)]YccG.
Definition YccH(p:prog 64):=match p with Seq(panLang.Call _ f[_;_;Var Local k])_=>bool_decide(f=strlit "build_mpt_indexed" /\ k=strlit "txr")|_=>false end.
Example tx_root_steps:prefix_target YccF[]byte_tail=Some tx_root_allocation/\ prefix_target YccH[strlit "txr"]YccG=Some indexed_transactions/\ forallb(YaG YccF writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YccI {F}(s t:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(Ygh,s)=(Some(panSem.Return ret),t) ->exists pre last dst,reached Ygh s indexed_transactions pre/\ evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(strlit "txr")dst/\ w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run;destruct tx_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb8x _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Ygh s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaK(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(YnV Ygh s(w2n hdr) (proj1 M)_ YccF Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaS _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcU0 s entry z Ygh(strlit "txr")YccG 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&_&Room&Limit&Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre&last&Next&Slots&End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qis.
Module QgU.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN QbE Qav QN QT QWH Qbo.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_spine(p:prog 64):bool:=if mark p then match p with Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_spine b|Dec _ _ _ b=>checked_spine b|DecCall _ _ f _ b=>allowed f&&checked_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Lemma YV2 {F} p:checked_spine p=true ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya4 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(YfB _ _ _ _ C Edge)as Cu;cbn[checked_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso;first[pose proof(YaS mark allowed closed _ _ _ _ Cu L Tail);congruence|pose proof(YaS mark allowed closed _ _ _ _ Cu R Tail);congruence].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaS mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaS mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem YccJ {F} p(s u v:state 64 F)goal:checked_spine p=true ->code s=Yi ->mark goal=true ->reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply YbAN;[exact(YV2 p Q s u goal C A Mark)|exact(YV2 p Q s v goal C B Mark)].
Qed.
End Spine.
End QgU.
Module Qh1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qec QhY Qis QgU.
Definition YccK f:=negb(bool_decide(f=strlit "payload_header" \/f=strlit "run_attempt" \/f=strlit "verify_stateless_new_payload" \/f=strlit "main" \/f=strlit "attempt_l1" \/f=strlit "attempt_l2" \/f=strlit "attempt_l3" \/f=strlit "attempt_l4" \/f=strlit "attempt_l5" \/f=strlit "attempt_l6" \/f=strlit "attempt_l7")).
Example header_trie_single_site:forallb(YaG YccH YccK)(functions guestAst)=true/\ checked_spine YccH YccK Ygh=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YccL {F}(s t pre:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(Ygh,s)=(Some(panSem.Return ret),t) ->reached Ygh s indexed_transactions pre ->exists dst,Ya pre(strlit "txr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run At.
destruct(YccI s t hdr ret M H Cap Run)as(p&last&dst&Site&_&Facts).
assert(U:p=pre)by(eapply(YccJ YccH YccK(proj1 header_trie_single_site)Ygh s p pre indexed_transactions(proj2 header_trie_single_site) (proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qh1.
Module QaS3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd Qax QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qae Qgq Qad Qax.
Definition YccM:exp 64:=Op asm.Add[Panop Mul[Var Local(strlit "nwd");panLang.Const(n2w 16)];panLang.Const(n2w 16)].
Definition YccN:=Call(Some(Some(Global,strlit "wd_rlp_slices"),None))(strlit "alloc")[YccM].
Theorem YccO {F}(s t:state 64 F)hp n:code s=Yi ->Yn s hp ->Ya s(strlit "nwd")n ->evaluate(YccN,s)=(None,t) ->let bytes:=((n*n2w 16)+n2w 16)%w in let next:=Yac hp bytes in globals t=(globals s|+ (strlit "heap_ptr",ValWord next)) |+ (strlit "wd_rlp_slices",ValWord hp) /\ locals t=locals s/\memory t=memory s/\w2n next<=w2n Yy/\(w2n hp<=w2n Yy ->w2n hp+w2n bytes<=w2n next).
Proof.
intros C Hp N E;cbn zeta.
assert(A:eval s YccM=Some(ValWord((n*n2w 16)+n2w 16)%w)).
{ unfold YccM;cbn[eval extra.OPT_MMAP];rewrite N;reflexivity. }
unfold YccN in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Bytes:Ya entry(strlit "n")((n*n2w 16)+n2w 16)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU entry z _ _ C Bytes B)as(base&At&Room&Lim& -> &Mem&G).
change(Yn s base)in At;unfold Yn in Hp,At;rewrite Hp in At;injection At as<-.
split;[change((globals z|+ (strlit "wd_rlp_slices",ValWord hp))=(globals s|+ (strlit "heap_ptr",ValWord(Yac hp((n*n2w 16)+n2w 16)%w))) |+ (strlit "wd_rlp_slices",ValWord hp));rewrite G;reflexivity|split;[reflexivity|split;[exact Mem|auto]]].
Qed.
End QaS3.
Module QaS4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaS QcG QQ QbJ QaT.
Import SourceSemantics.
Import QUo QaD.
Local Opaque guestAst Yi evaluate.
Import QBh QyZ QnV Q0y Qae QhB Qgq Qad Qc8 QaS3.
Definition YccP:=match Yxx with Dec _ _ _(Seq _(Dec _ _ _ q))=>q|_=>panLang.Skip end.
Definition YccQ:=match YccP with Seq p _=>p|_=>panLang.Skip end.
Definition YM2:=match YccP with Seq _ q=>q|_=>panLang.Skip end.
Theorem YccR {F}(s t:state 64 F)hdr dst ret:mapped s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")dst ->evaluate(Yxx,s)=(Some(panSem.Return ret),t) ->exists n base next head last,reached Yxx s YccP head/\evaluate(YccP,head)=(Some(panSem.Return ret),last) /\ eval s(Ykf(strlit "pl")56)=Some(ValWord n) /\Ya head(strlit "i")(n2w 0) /\Ya head(strlit "nwd")n/\Ya head(strlit "wr")dst/\ FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\Yn head next/\ w2n hdr<=w2n base/\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next/\w2n next<=w2n Yy/\ memory head=memory s/\(Ycz s hdr ->Ycz head hdr).
Proof.
intros M(base&Hp&Low&Cap)Dest E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&z&Read&_&Site&Body& ->).
destruct(Yhi _ _ _ Read)as(n& ->).
set(en:=set_var(strlit "nwd")(ValWord n)s)in*.
destruct(YaE YccN _ en z ret eq_refl Body)as(u&Alloc&Tail).
assert(N:Ya en(strlit "nwd")n)by reflexivity.
destruct(YccO en u base n(proj1 M)Hp N Alloc)as(Gu&Lu&Mem&Limit&Room).
set(next:=Yac base((n*n2w 16)+n2w 16)%w)in*.
lazymatch type of Tail with evaluate(?p,_)=_=>assert(At:reached Yxx s p u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Alloc])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At Tail)as(i&last& [= <-] &_&Hit&Run& ->).
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
exists n,base,next,head,last;refine(conj Hit(conj Run(conj Read(conj eq_refl(conj _(conj _(conj _(conj _(conj Low(conj(Room Cap) (conj Limit _))))))))))).
- unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N.
- unfold head,en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dest.
- change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(Yn u next);unfold Yn;rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- split;[exact Mem|].
intro T;apply(Yqe s head hdr hdr T(N.le_refl _));[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ _;change(memory u a=memory s a);rewrite Mem;reflexivity].
Qed.
Theorem YccS {F}(s t:state 64 F)hdr dst ret:mapped s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")dst ->evaluate(Yxx,s)=(Some(panSem.Return ret),t) ->exists n base next head last,reached Yxx s YccP head/\evaluate(YccP,head)=(Some(panSem.Return ret),last) /\ eval s(Ykf(strlit "pl")56)=Some(ValWord n) /\Ya head(strlit "i")(n2w 0) /\Ya head(strlit "nwd")n/\Ya head(strlit "wr")dst/\ FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\Yn head next/\ w2n hdr<=w2n base/\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next/\w2n next<=w2n Yy/\ (Ycz s hdr ->Ycz head hdr).
Proof.
intros M Floor D E;destruct(YccR s t hdr dst ret M Floor D E)as(n&base&next&head&last&Hit&Run&Read&I0&Count&W&Slots&Hp&Lo&Size&Cap&_&Tab).
exists n,base,next,head,last;repeat first[assumption|split].
Qed.
End QaS4.
Module QaS5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaS QcG QQ QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qaz QaOZ Qgq.
Lemma YccT {F}(s t:state 64 F)array count out dst hdr:mapped s ->YaK(w2n hdr)(globals s) ->Ycz s hdr ->eval s count=Some(ValWord(n2w 0)) ->eval s out=Some(ValWord dst) ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")[array;count;out],s)=(None,t) ->Ycz t hdr.
Proof.
intros M(mark&Hp&Low&Fit)Tab N O Dlow Dfit E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,O in Args;destruct(eval s array);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Nz:Ya en(strlit "n")(n2w 0))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(D:Ya en(strlit "out")dst)by reflexivity.
destruct(YcVm en mid mark dst rv M Hp Fit Nz D Dfit Body)as(_&Globals&Older).
apply(Yqe en mid hdr hdr Tab(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros;apply Older;lia].
Qed.
End QaS5.
Module Qh4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qgq QaS4.
Definition YccU:=match YccQ with While _ row=>row|_=>panLang.Skip end.
Definition YLi:=match YM2 with Seq _ p=>p|_=>panLang.Skip end.
End Qh4.
Module QaS6.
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
Import QN QT QU Qbb QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh4 QaM QaH QaZ.
Definition YccV:=match YccU with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YccW {F}(s t:state 64 F)base i buf size:FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "e")=Some(panSem.RStruct[ValWord buf;ValWord size]) ->evaluate(YccV,s)=(None,t) ->let slot:=(base+i*n2w 16)%w in locals t=locals s|+ (strlit "i",ValWord(i+n2w 1)%w) /\ globals t=globals s/\ memory t slot=Word buf/\ memory t(slot+n2w 8)%w=Word size/\ forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base I Pair Run;cbn zeta.
destruct(Ya1 _ _ _ _ Run)as(u&A&Rest).
destruct(Ya1 _ _ _ _ Rest)as(v&B&Adv).
destruct(Ybl _ _ _ _ A)as(Lu&Gu).
destruct(Ybl _ _ _ _ B)as(Lv&Gv).
set(slot:=(base+i*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de ?val,s)=_=>assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity);assert(V:eval s val=Some(ValWord buf))by(cbn[eval];rewrite Pair;reflexivity)end.
destruct(YbS _ _ _ _ _ _ D V A)as(_&Wa&Fa).
lazymatch type of B with evaluate(Store ?de ?val,u)=_=>assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Gu,Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity);assert(V':eval u val=Some(ValWord size))by(cbn[eval];rewrite Lu,Pair;reflexivity)end.
destruct(YbS _ _ _ _ _ _ D' V' B)as(_&Wb&Fb).
assert(Ne:slot<>(slot+n2w 8)%w).
{ intro Eq;apply(f_equal(fun x=>(x-slot)%w))in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate. }
destruct(YcZ _ _ _ _ Adv)as(val&Inc& ->).
cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,I in Inc;injection Inc as<-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End QaS6.
Module QaS7.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QQ Qaj.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import Qbw Q7Q QfW.
Theorem YccX {F} (s t:state 64 F)payload tail ret:mapped s ->Ya s(strlit "payload")payload ->evaluate(DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"]tail,s)=(Some(panSem.Return ret),t) ->exists entry fin:state 64 F,evaluate(tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ globals t=globals fin/\ locals entry=locals s|+ (strlit "hl",ValWord(n2w(Ykz payload))) /\mapped entry/\ globals entry=globals s/\memory entry=memory s/\be entry=be s.
Proof.
intros Map Pay E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Measure&Run& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Pay in A;injection A as<-;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn L)as(w& [= <-] &Arg& ->).
assert(Pure:@Y3Z F(Yh guestFn_rlp_list_header_len)).
{ apply(YTs(arithmetic_function 4) (YtP 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals ls(dec_clock s))z _(proj1 Map)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YbGz(set_locals ls(dec_clock s))z payload rv(proj1 Map)Arg Measure)as ->.
pose proof(YI _ _ _ _ Measure Map)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(D&_&BE&_).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]]];auto.
Qed.
End QaS7.
Module QaS8.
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
Import QN QT QU QaD QQ Qbb QfB Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeT QaY QaCu Qd8 Qk1 Qaz QhT QfB.
Definition finish_list_tail:=match Yh guestFn_rlp_finish_list with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Theorem YccY {F}(s t:state 64 F)dst n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "hl")(n2w 1) ->Ya s(strlit "payload")(n2w n) ->n<=48 ->w2n dst+64<dimword 64 ->evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)) /\globals t=globals s/\YdS s t(w2n dst)64.
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaE copy _ _ _ _ eq_refl E)as(u&Copy&R).
destruct(YaE header _ _ _ _ eq_refl R)as(v&Header&End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w 1)%w))by(unfold finish_copy_dst;cbn[eval OPT_MMAP loc];rewrite D,H;reflexivity).
assert(Pos:w2n(dst+n2w 1)%w=w2n dst+1)by(apply Yo;lia).
destruct(QhT.copy_call_range s u finish_copy_dst finish_copy_source(loc "payload")_ n(proj1 M)A P ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as(Lu&W).
assert(Gu:globals u=globals s)by(exact(globals_check_sound _ YBQ copy eq_refl s u _(proj1 M)Copy)).
pose proof(YI _ _ _ _ Copy M)as Mu.
destruct(YbM _ _ _ _ _ Header Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Lu,D,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(Ybfu entry z dst val(proj1 Mu)eq_refl ltac:(lia)Call)as(k&K&_&Gz&Z)end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(1+n)))).
{ cbn[eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64(n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(Ymd _ _ _ _ _ Rv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by(cbn[set_locals dec_clock]in*;lia);apply W;lia]].
Qed.
End QaS8.
Module QaS9.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS8 Qa1 Q7Q.
Theorem YccZ {F}(s t:state 64 F)dst n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_end")(dst+n2w(9+n))%w ->n<=48 ->w2n dst+64<dimword 64 ->evaluate(Yh guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)) /\globals t=globals s/\YdS s t(w2n dst)64.
Proof.
intros M D P Bound Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&V&E& ->).
cbn[eval OPT_MMAP]in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v)in V.
rewrite<-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as<-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s)in E.
assert(Pay:Ya st(strlit "payload")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YccX st z(n2w n)finish_list_tail ret M Pay E)as(entry&fin&Tail&Mem&Gl&L&Me&Ge&We&_).
assert(W:Ykz(n2w n)=1).
{ unfold Ykz;cbn[asm.word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 55:word 64))with 55;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(55<? n)eqn:C;[apply N.ltb_lt in C;lia|reflexivity]. }
rewrite W in L.
assert(Ds:Ya entry(strlit "dst")dst)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:Ya entry(strlit "hl")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:Ya entry(strlit "payload")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(YccY entry fin dst n ret Me Ds H Pn Bound Fit Tail)as(R&G&Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End QaS9.
Module QaSA.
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
Import QN QT QU QaD QQ Qbb QYI QYJ Q3g QfB QD8 Qax QpZ Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycca:=match Yh guestFn_encode_withdrawal_rlp with|DecCall _ _ _ _(Dec _ _ _ rest) =>rest|_=>Skip end.
Definition Yccb:=match Ycca with|DecCall _ _ _[_;v]_=>v|_=>Const(n2w 0)end.
Theorem Yccc {F} (s t:state 64 F)buf ret:mapped s ->Ya s(strlit "buf")buf ->Ya s(strlit "p")(buf+n2w 9)%w ->w2n buf+180<dimword 64 ->evaluate(Ycca,s)=(Some(panSem.Return ret),t) ->exists u fin n,evaluate(YcUl,u)=(Some(panSem.Return ret),fin) /\ mapped u/\ Ya u(strlit "buf")buf/\ 24<=n<=48/\ Ya u(strlit "p")(buf+n2w(9+n))%w/\ globals u=globals s/\ YdS s u(w2n buf+9)n/\ memory t=memory fin/\globals t=globals fin.
Proof.
intros M Buf P Fit E;set(p:=(buf+n2w 9)%w)in*.
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yo;lia).
change(evaluate(DecCall(strlit "w")One(strlit "rlp_encode_word")[loc "p";Yccb] (Seq cursor_advance YcUk),s)=(Some(panSem.Return ret),t))in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Tail& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s Yccb)as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
destruct(Yav4 Yccb s v eq_refl V)as(w& ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(YbDm entry z p w val(proj1 M)eq_refl eq_refl ltac:(lia)Call)as(k&K& -> &G&Mem)end.
destruct(YaE cursor_advance _ _ _ _ eq_refl Tail)as(next&Adv&Rest).
destruct(YbEd _ _ _ _ _ P Adv)as(Pn&Gn&Mn).
assert(Mnxt:mapped next)by(eapply YI;[exact Adv|exact(YI _ _ _ _ Call M)]).
assert(Bn:Ya next(strlit "buf")buf).
{ destruct(YcZ _ _ _ _ Adv)as(v&A& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(Pos':w2n(p+n2w k)%w=w2n p+k)by(apply Yo;lia).
destruct(YcUn next fin _ ret Mnxt Pn ltac:(lia)Rest)as(u&j&Finish&Mu&Bu&J&Pu&Gu&Wu).
exists u,fin,(k+j);split;[exact Finish|split;[exact Mu|split;[unfold Ya in*;rewrite Bu;exact Bn|split;[lia|split]]]].
- unfold p in Pu;rewrite<- !word_add_n2w,!WORD_ADD_ASSOC;exact Pu.
- split;[change(globals z=globals s)in G;congruence|split;[|split;reflexivity]].
intros a H;rewrite Wu by lia;rewrite Mn;apply Mem;lia.
Qed.
End QaSA.
Module QaSB.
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
Import QN QQ Qax Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yccd {F}(s t:state 64 F)key e tail n hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ Yn b(Yac hp(n2w n)) /\w2n hp+n<=w2n(Yac hp(n2w n)) /\w2n(Yac hp(n2w n))<=w2n Yy/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\globals t=globals fin/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w n))).
Proof.
intros M H Fit Small V E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yn;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body(conj eq_refl(conj eq_refl Gl))))).
Qed.
End QaSB.
Module QaSC.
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
Import QN QT QU QQ Qbb Q3g Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSA Q3g QaSB Qa1 Qad Qae.
Definition Ycce:=match Yh guestFn_encode_withdrawal_rlp with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem Yccf {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->exists u fin n,evaluate(YcUl,u)=(Some(panSem.Return ret),fin) /\ mapped u/\ Ya u(strlit "buf")hp/\ 24<=n<=48/\ Ya u(strlit "p")(hp+n2w(9+n))%w/\ Yn u(Yac hp(n2w 64)) /\ w2n hp+64<=w2n(Yac hp(n2w 64)) /\ w2n(Yac hp(n2w 64))<=w2n Yy/\ YdS s u(w2n hp+9)n/\ memory t=memory fin/\globals t=globals fin/\globals u=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 64))).
Proof.
intros M Hp Bound E.
destruct(Yccd s t(strlit "buf") (Const(n2w 64))Ycce 64 hp ret M Hp Bound ltac:(vm_compute;reflexivity)eq_refl E)as(b&out&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb).
assert(Buf:Ya b(strlit "buf")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(Dec(strlit "p")One(Op asm.Add[loc "buf";Const(n2w 9)])Ycca,b)=(Some(panSem.Return ret),out))in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&z&V&Run& ->).
cbn[eval OPT_MMAP]in V;rewrite Buf in V;injection V as<-.
set(entry:=set_var _ _ b)in Run.
assert(Be:Ya entry(strlit "buf")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Pe:Ya entry(strlit "p")(hp+n2w 9)%w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yccc entry z hp ret Mb Be Pe ltac:(change(w2n Yy)with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia)Run)as(u&fin&n&End&Mu&Bu&Nn&Pu&Gu&Frame&Last&Scope).
exists u,fin,n;split;[exact End|split;[exact Mu|split;[exact Bu|split;[exact Nn|split;[exact Pu|split]]]]].
- unfold Yn;rewrite Gu;exact Hb.
- split;[exact Room|split;[exact Limit|split;[intros a H;rewrite Frame by exact H;exact(f_equal(fun m=>m a)Mem)|split;[exact(eq_trans Mt Last)|split;[exact(eq_trans Gt Scope)|exact(eq_trans Gu Gb)]]]]].
Qed.
End QaSC.
Module QaSD.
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
Import QN QT QQ Qbb Qax Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS9 QaSC Qad Qae.
Theorem Yccg {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->exists size,25<=size<=49/\ret=panSem.RStruct[ValWord hp;ValWord(n2w size)] /\ w2n hp+64<=w2n(Yac hp(n2w 64)) /\w2n(Yac hp(n2w 64))<=w2n Yy/\ globals t=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 64))) /\ YdS s t(w2n hp)64.
Proof.
intros M Hp Fit Run.
destruct(Yccf s t hp ret M Hp Fit Run)as(u&fin&n&End&Mu&Buf&Nn&P&Hu&Room&Limit&Frame&Mem&Gt&Gu).
destruct(Ybd _ _ _ _ _ _ _ _ End)as(vs&pc&ls&sh&value&z&last&Args&Look&Compact&Ret& ->).
change(OPT_MMAP(eval u)[loc "buf";loc "p"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Buf,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Compact with evaluate(_,?entry)=_=>destruct(YccZ entry z hp n value Mu eq_refl eq_refl ltac:(lia)ltac:(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Compact)as(-> &G&Out)end.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval OPT_MMAP set_var set_locals locals]in Ret;rewrite !FLOOKUP_UPDATE in Ret;cbn in Ret;rewrite Buf in Ret;injection Ret as<- <-.
exists(1+n);split;[lia|split;[reflexivity|split;[exact Room|split;[exact Limit|split;[exact(eq_trans Gt(eq_trans G Gu))|]]]]].
intros a Outside;rewrite Mem;change(memory z a=memory s a);rewrite Out by exact Outside;apply Frame;lia.
Qed.
End QaSD.
Module QaSE.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh4 QaS6 QaSD Qae Qad Qak QaB.
Theorem Ycch {F}(s t:state 64 F)hp base i:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")i ->evaluate(YccU,s)=(None,t) ->let slot:=(base+i*n2w 16)%w in let next:=Yac hp(n2w 64)in exists size,25<=size<=49/\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\ w2n hp+64<=w2n next/\w2n next<=w2n Yy/\Ya t(strlit "i")(i+n2w 1)%w/\ memory t slot=Word hp/\memory t(slot+n2w 8)%w=Word(n2w size) /\ forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr I E;cbn zeta.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yccg en z hp val M H Cap Call)as(size&B& -> &Room&Limit&G&W)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Gr:FLOOKUP(globals entry)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Ir:Ya entry(strlit "i")i)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
destruct(YccW entry u base i hp(n2w size)Gr Ir eq_refl Body)as(Lu&Gu&Wa&Wb&Keep).
exists size;split;[exact B|split;[exact(eq_trans Gu G)|split;[exact Room|split;[exact Limit|split]]]].
- apply Ycw;[discriminate|unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity].
- split;[exact Wa|split;[exact Wb|intros a Low X Y;exact(eq_trans(Keep a X Y)(W a(or_introl Low)))]].
Qed.
End QaSE.
Module QaSF.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh4 Qae Qad.
Import QaSE.
Definition Ycci(base:word 64)(i:N):=(base+n2w(i*16))%w.
Definition Yccj {F}(s:state 64 F)(base:word 64)(n filled top:N):=forall k,k<filled ->exists buf size,w2n base+n*16<=w2n buf/\ w2n buf+64<=top/\ 25<=size<=49/\ memory s(Ycci base k)=Word buf/\memory s(Ycci base k+n2w 8)%w=Word(n2w size).
Lemma Ycck(base:word 64)n k:k<n ->w2n base+n*16<dimword 64 ->w2n(Ycci base k)=w2n base+k*16/\w2n(Ycci base k+n2w 8)%w=w2n base+k*16+8.
Proof.
intros K Fit;assert(P:w2n(Ycci base k)=w2n base+k*16)by(apply Yo;lia).
split;[exact P|rewrite Yo by lia;lia].
Qed.
Theorem Yccl {F}(s t:state 64 F)hp base j n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n base+n*16<=w2n hp ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->j<n ->Yccj s base n j(w2n hp) ->evaluate(YccU,s)=(None,t) ->let next:=Yac hp(n2w 64)in Yccj t base n(j+1)(w2n next) /\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\ w2n hp+64<=w2n next/\w2n next<=w2n Yy/\Ya t(strlit "i")(n2w(j+1)) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M H Cap Room Ar I Lt Prior Run;cbn zeta.
destruct(Ycch s t hp base(n2w j)M H Cap Ar I Run)as(size&B&G&Grow&Limit&It&Wa&Wb&Keep).
rewrite word_add_n2w in It;rewrite word_mul_n2w in Wa,Wb,Keep.
fold(Ycci base j)in Wa,Wb,Keep.
assert(Fit:w2n base+n*16<dimword 64)by(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Ycck base n j Lt Fit)as(P&Q).
split.
- intros k K;destruct(N.eq_dec k j)as[->|Diff].
+exists hp,size;auto.
+assert(Kj:k<j)by lia;destruct(Prior k Kj)as(buf&len&Lo&Hi&Width&A&D).
destruct(Ycck base n k ltac:(lia)Fit)as(X&Y).
exists buf,len;split;[exact Lo|split;[lia|split;[exact Width|]]].
split;[rewrite Keep;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|rewrite Keep;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[exact G|split;[exact Grow|split;[exact Limit|split;[exact It|]]]].
intros a Low;apply Keep;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End QaSF.
Module QaSG.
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
Import QN QT QU QQ Qbb Qaa QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaOC QaOB QaO9 QaSF Qad Qae.
Definition Yccm {F}(s:state 64 F)(base:word 64)(filled top:N):=forall k,k<filled ->exists buf size,w2n base+80<=w2n buf/\ 1<=w2n size/\w2n buf+w2n size<=top/\ memory s(Ycci base k)=Word buf/\memory s(Ycci base k+n2w 8)%w=Word size.
Theorem Yccn {F}(s t:state 64 F)base hp n:mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->n<5 ->Yn s hp ->w2n hp<=w2n Yy ->w2n base+80<=w2n hp ->Yccm s base n(w2n hp) ->evaluate(YcUv,s)=(None,t) ->exists next count,n<=count<=n+1/\Ya t(strlit "n")(n2w count) /\Yccm t base count(w2n next) /\ Yn t next/\w2n hp<=w2n next<=w2n Yy/\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M Arr Nn Count H Cap Room Prefix Run.
destruct(YcV6 s t base(n2w n)M Arr Nn Run)as(b&v&Mb&Mem&G&Ab&Nb&If&Mt&Gt&Transfer).
destruct(Yq3 _ _ _ _ If)as[(w&_&_&Blob)| ->].
2:{ exists hp,n;split;[lia|split;[exact(Transfer _ Nb)|split;[unfold Yccm;rewrite Mt,Mem;exact Prefix|]]].
split;[unfold Yn;rewrite Gt,G;exact H|split;[lia|rewrite Gt,G,Mt,Mem;auto]]. }
assert(Hb:Yn b hp)by(unfold Yn;rewrite G;exact H).
destruct(YcV3 b v hp base(n2w n)Mb Hb Cap Ab Nb Blob)as(len&next&Size&Limit&Gv&Nv&Wa&Wb&Keep).
rewrite word_add_n2w in Nv;rewrite word_mul_n2w in Wa,Wb,Keep;fold(Ycci base n)in Wa,Wb,Keep.
assert(Fit:w2n base+5*16<dimword 64)by(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Ycck base 5 n Count Fit)as(P&Q).
exists next,(n+1);split;[lia|split;[exact(Transfer _ Nv)|split]].
- intros k K;rewrite Mt;destruct(N.eq_dec k n)as[->|Diff].
+exists hp,(len+n2w 1)%w;assert(S:w2n(len+n2w 1)%w=w2n len+1)by(apply Yo;change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
split;[exact Room|split;[lia|split;[lia|auto]]].
+destruct(Prefix k ltac:(lia))as(ptr&sz&Lo&One&End&A&D).
destruct(Ycck base 5 k ltac:(lia)Fit)as(X&Y).
exists ptr,sz;split;[exact Lo|split;[exact One|split;[lia|]]].
split;[rewrite Keep,Mem;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|rewrite Keep,Mem;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[unfold Yn;rewrite Gt,Gv,FLOOKUP_UPDATE;reflexivity|split;[lia|split]].
+intros key K;rewrite Gt,Gv,FLOOKUP_UPDATE,G;destruct(decide _);congruence||reflexivity.
+intros a L;rewrite Mt,Keep,Mem;[reflexivity|lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End QaSG.
Module QaSH.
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
Import QN QT QU Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QvC QaP QaHm Qk1 QcY.
Definition Ycco:list N:=[0;8;16;24;32;40;48;56].
Definition Yccp(block:bool):=Yh(if block then guestFn_sha256_block else guestFn_sha256_state_init).
Example sha_state_checked block:YbCe(strlit "stp")Ycco(Yccp block)=true/\ Qk1.globals_check no_reads(Yccp block)=true.
Proof. destruct block;vm_compute;auto. Qed.
Example sha_be32_checked:byte_output_check(strlit "p")4(Yh guestFn_st_be32)=true/\ Qk1.globals_check no_reads(Yh guestFn_st_be32)=true.
Proof. vm_compute;auto. Qed.
Lemma Yccq {F} block(s t:state 64 F)ptr ret:code s=Yi ->Ya s(strlit "stp")ptr ->w2n ptr+64<=dimword 64 ->evaluate(Yccp block,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YdS s t(w2n ptr)64.
Proof.
intros C P Fit E;destruct(sha_state_checked block)as(W&G).
split;[exact(Qk1.globals_check_sound no_reads(fun f(H:no_reads f=true)=>False_rect _ ltac:(discriminate))_ G s t _ C E)|].
intros a Sep;assert(Avoid:forall i,In i Ycco ->a<>(ptr+n2w i)%w).
{ intros off Inside Eq;assert(B:off<=56)by(unfold Ycco in Inside;cbn in Inside;intuition lia).
subst a;rewrite Yo in Sep by lia;lia. }
exact(proj2(YbCl _ _ _ W s t _ ptr a P Avoid(or_intror(ex_intro _ _ eq_refl))E)).
Qed.
Lemma Yccr {F}(s t:state 64 F)ptr r:code s=Yi ->Ya s(strlit "p")ptr ->w2n ptr+4<=dimword 64 ->evaluate(Yh guestFn_st_be32,s)=(r,t) ->globals t=globals s/\YdS s t(w2n ptr)4.
Proof.
intros C P Fit E;destruct sha_be32_checked as(W&G);split.
- exact(Qk1.globals_check_sound no_reads(fun f(H:no_reads f=true)=>False_rect _ ltac:(discriminate))_ G s t r C E).
- intros a Sep;exact(proj1(Yc3W _ _ _ W s t ptr r a P Fit Sep E)).
Qed.
End QaSH.
Module QaSI.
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
Import QN QT QU Qbb Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSH Qp5 QJz QaY Qaz QaZ QdM.
Definition Yccs:exp 64:=Cmp asm.NotLower(loc "len")(increment(strlit "i")(n2w 64)).
Definition Ycct:=While Yccs YXg.
Lemma Yccu {F}(s t:state 64 F)src ptr:code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->evaluate(discard "sha256_block"[Var Global(strlit "sha_st");src],s)=(None,t) ->globals t=globals s/\YdS s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite P in Args;destruct(eval s src)as[w|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "sha256_block")=Some([(strlit "stp",One);(strlit "blk",One)],(Yh guestFn_sha256_block,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Yccq true en z ptr val C eq_refl Fit B)end.
Qed.
Lemma Yccv {F}(s:state 64 F)n i:Ya s(strlit "len")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->eval s Yccs=Some(ValWord(if i+64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;unfold Yccs;cbn[eval loc];rewrite(Ybh _ _ _ _ I),N,word_add_n2w.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+64)),(N.leb_spec(i+64)n);try lia;reflexivity.
Qed.
Theorem Yccw {F}(s t:state 64 F)ptr n i:code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->Ya s(strlit "len")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->evaluate(Ycct,s)=(None,t) ->exists j,Ya t(strlit "i")(n2w j) /\j<=n/\n-j<64/\globals t=globals s/\ (forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\YdS s t(w2n ptr)64.
Proof.
remember(n-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i ->C P Fit N I Le Bound E;unfold Ycct in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yccv s n i N I Le Bound)in E.
destruct(N.leb_spec(i+64)n)as[More|Done].
2:{ injection E as<-;exists i;split;[exact I|split;[exact Le|split;[lia|split;[reflexivity|split;[auto|intros a _;reflexivity]]]]]. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YXg,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfQ YXg eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya1 _ _ _ _ Row)as(v&Call&Inc).
destruct(Yccu(dec_clock s)v YGq ptr C P Fit Call)as(G&W).
pose proof(Yh8 _ _ _ _ Call)as L.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(YcZ _ _ _ _ Inc)as(x&Add& ->);rewrite(Ybh _ _ _ _ Iv),word_add_n2w in Add;injection Add as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+64)))v)in*.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k)by(intros k K;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _);congruence||reflexivity).
assert(Iz:Ya next(strlit "i")(n2w(i+64)))by reflexivity.
assert(Pz:FLOOKUP(globals next)(strlit "sha_st")=Some(ValWord ptr))by(change(FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord ptr));rewrite G;exact P).
destruct(IH(n-(i+64))ltac:(lia)next(i+64)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)Pz Fit ltac:(unfold Ya;rewrite Names by discriminate;exact N)Iz More Bound E)as(j&J&B&R&Gt&Keys&Wt).
exists j;split;[exact J|split;[exact B|split;[exact R|split;[exact(eq_trans Gt G)|split]]]].
- intros k K;exact(eq_trans(Keys k K)(Names k K)).
- intros a Sep;exact(eq_trans(Wt a Sep)(W a Sep)).
Qed.
End QaSI.
Module QaSJ.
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
Import QN QT QU Qbb QfB Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSH QaY Qaz QhI QaZ QdM Qa1.
Definition Yccx:=match Yh guestFn_sha256_finish with Dec _ _ _(Seq p _)=>p|_=>Skip end.
Definition Yccy:=match Yccx with While _ p=>p|_=>Skip end.
Lemma Yccz {F}(s t:state 64 F)dest value ptr:code s=Yi ->eval s dest=Some(ValWord ptr) ->w2n ptr+4<=dimword 64 ->evaluate(discard "st_be32"[dest;value],s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdS s t(w2n ptr)4.
Proof.
intros C D Fit Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[dest;value]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value)as[w|]in Args;[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be32,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split;[reflexivity|];lazymatch type of B with evaluate(_,?en)=_=>exact(Yccr en z ptr _ C eq_refl Fit B)end.
Qed.
Lemma Ycd0 {F}(s t:state 64 F)out j:code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "i")(n2w j) ->j<=8 ->w2n out+32<=dimword 64 ->evaluate(Yccx,s)=(None,t) ->globals t=globals s/\YdS s t(w2n out)32.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->j C Out I J Fit Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 8)):exp 64).
change(evaluate(While g Yccy,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run;destruct(negb _)eqn:On;[|injection Run as<-;split;[reflexivity|intros a _;reflexivity]].
assert(Lt:j<8)by(destruct(N.eq_dec j 8)as[->|Ne];[unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as<-;discriminate On|lia]).
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yccy,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ Yccy eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ya1 _ _ _ _ Step)as(u&Call&Inc).
pose proof(Yvc(dec_clock s)(strlit "out")(strlit "i")out(n2w j)4 Out I)as D.
unfold YgW in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(out+n2w(j*4))%w=w2n out+j*4)by(apply Yo;lia).
lazymatch type of Call with evaluate(panLang.Call _ _[?de;?val],_)=_=>destruct(Yccz(dec_clock s)u de val(out+n2w(j*4))%w C D ltac:(lia)Call)as(L&Gu&Frame)end.
destruct(YcZ _ _ _ _ Inc)as(v&Add& ->);cbn[eval OPT_MMAP]in Add;rewrite L,I in Add;injection Add as<-.
set(next:=set_var _ _ u)in*.
assert(Iz:Ya next(strlit "i")(n2w(j+1)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0),word_add_n2w;reflexivity).
assert(Oz:Ya next(strlit "out")out)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Out).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock next<=clock s-1)in Spent.
destruct(IH(clock next)ltac:(lia)next eq_refl(j+1) (eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Oz Iz ltac:(lia)Fit Run)as(Gt&W).
split;[exact(eq_trans Gt Gu)|intros a Sep;rewrite W by exact Sep;apply Frame;lia].
Qed.
Theorem Ycd1 {F}(s t:state 64 F)out ret:code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_sha256_finish,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YdS s t(w2n out)32.
Proof.
intros C Out Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin& [= <-] &Run& ->).
set(head:=set_var _ _ s)in Run.
destruct(Qaz.YdE Yccx _ head fin ret(fun x y v X=>YfQ Yccx eq_refl x y _ X)Run)as(u&Loop&End).
assert(O:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
destruct(Ymd u fin(Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exact(Ycd0 head u out 0 C O eq_refl ltac:(lia)Fit Loop).
Qed.
End QaSJ.
Module QCa.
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
Import QN QT QU QaD Qbb QfB Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSJ QaSI Qhc QgP QaY Qaz.
Definition Ycd2 k:exp 64:=Var Global(strlit k).
Definition Ycd3:exp 64:=Op asm.Sub[Op asm.Add[Ycd2 "sha_pad";loc "total"];Const(n2w 8)].
Definition Ycd4:exp 64:=panLang.Shift ast.Lsl(loc "len")(Const(n2w 3)).
Definition Ycd5 src:=discard "sha256_block"[Ycd2 "sha_st";src].
Definition Ycd6:=If(Cmp asm.Equal(loc "total")(Const(n2w 128))) (Ycd5(Op asm.Add[Ycd2 "sha_pad";Const(n2w 64)]))Skip.
Definition Ycd7:=discard "sha256_finish"[Ycd2 "sha_st";loc "out"].
Definition Ycd8:=Seq(discard "st_be64"[Ycd3;Ycd4]) (Seq(Ycd5(Ycd2 "sha_pad"))(Seq Ycd6(Seq Ycd7(panLang.Return(Const(n2w 0)))))).
Definition outside_bytes(a p:word 64)n:=w2n a+8<=w2n p \/w2n p+n<=w2n a.
Definition Ycd9 a st pad out:=outside_bytes a st 64/\outside_bytes a pad 128/\outside_bytes a out 32.
Definition YK5 {F}(s:state 64 F)(st pad:word 64):=FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "sha_pad")=Some(ValWord pad).
Lemma YcdA {F}(s t:state 64 F)out:code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Ycd7,s)=(None,t) ->globals t=globals s/\YdS s t(w2n out)32.
Proof.
intros C O Fit E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[Ycd2 "sha_st";loc "out"]=Some vs)in Args;cbn[OPT_MMAP eval loc Ycd2]in Args;rewrite O in Args;destruct(FLOOKUP(globals s)(strlit "sha_st"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "sha256_finish")=Some([(strlit "stp",One);(strlit "out",One)],(Yh guestFn_sha256_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Ycd1 en z out val C eq_refl Fit B)end.
Qed.
Lemma YcdB {F}(s t:state 64 F)st pad out total ret:code s=Yi ->YK5 s st pad ->Ya s(strlit "total")(n2w total) ->Ya s(strlit "out")out -> (total=64 \/total=128) ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ycd8,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,Ycd9 a st pad out ->memory t a=memory s a.
Proof.
intros C(St&Pad)Tot O Size StFit PadFit OutFit Run.
assert(D:eval s Ycd3=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold Ycd3;cbn[eval OPT_MMAP loc Ycd2];rewrite Pad,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply Yo;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(Yaeb _ _ _ _ _ _ _ ret _(w2n pad)128 YahB C D(fun en last rv Ce Arg E=>st_be64_writes en last _ rv(w2n pad)128 Ce Arg ltac:(lia)ltac:(lia)ltac:(lia)E)Run)as(u&Lu&Cu& (Gu&Wu) &Rest).
destruct(YaE(Ycd5(Ycd2 "sha_pad"))_ u t ret eq_refl Rest)as(v&First&More).
destruct(Yccu u v _ st Cu ltac:(rewrite Gu;exact St)StFit First)as(Gv&Wv).
destruct(YaE Ycd6 _ v t ret eq_refl More)as(z&Second&Tail).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
assert(Sv:FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord st))by(rewrite Gv,Gu;exact St).
assert(SecondFrame:locals z=locals v/\globals z=globals v/\YdS v z(w2n st)64).
{ destruct(Yq3 _ _ _ _ Second)as[(w&_&_&Call)| ->];[split;[exact(Yh8 _ _ _ _ Call)|exact(Yccu _ _ _ st Cv Sv StFit Call)]|split;[reflexivity|split;[reflexivity|intros a _;reflexivity]]]. }
destruct SecondFrame as(Lz&Gz&Wz).
destruct(YaE Ycd7 _ z t ret eq_refl Tail)as(q&Finish&End).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite Lz,(Yh8 _ _ _ _ First),Lu;exact O).
destruct(YcdA z q out(eq_trans(evaluate_code_invariant _ _ _ _ Second)Cv)Oz OutFit Finish)as(Gq&Wq).
destruct(Ymd q t(Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(globals q=globals s);congruence|intros a(A&B&Fout);change(memory q a=memory s a);rewrite Wq,Wz,Wv,Wu;assumption||reflexivity].
Qed.
End QCa.
Module QaSK.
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
Import QN QT QU QaD QQ Qbb Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QCa QaY QeT Qd8 Qk1 Qph Qec Qa1.
Definition YcdC:=Ycd2 "sha_pad".
Definition YcdD:=If(Cmp asm.NotLower(loc "rem")(Const(n2w 56))) (Assign Local(strlit "total")(Const(n2w 128)))Skip.
Definition YcdE:exp 64:=Op asm.Add[YcdC;loc "rem"].
Definition YcdF:=Seq(discard "memzero"[YcdC;Const(n2w 128)]) (Seq(discard "memcpy"[YcdC;Op asm.Add[loc "p";loc "i"];loc "rem"]) (Seq(StoreByte YcdE(Const(n2w 128))) (Dec(strlit "total")One(Const(n2w 64))(Seq YcdD Ycd8)))).
Theorem YcdG {F}(s t:state 64 F)st pad out n ret:mapped s ->YK5 s st pad ->Ya s(strlit "rem")(n2w n) ->n<64 ->Ya s(strlit "out")out ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(YcdF,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,Ycd9 a st pad out ->memory t a=memory s a.
Proof.
intros M(St&Pad)Rem Small O StFit PadFit OutFit E.
destruct(YaE(discard "memzero" _)_ s t ret eq_refl E)as(u&Zero&R).
destruct(YQd s u YcdC(Const(n2w 128))pad 128(proj1 M)Pad eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Zero)as(Lu&Gu&Wu).
set(copy:=discard "memcpy"[YcdC;Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(YaE copy _ u t ret eq_refl R)as(v&Copy&R2).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact(proj1 M)).
assert(Pu:eval u YcdC=Some(ValWord pad))by(change(FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad));rewrite Gu;exact Pad).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w n)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w n)));rewrite Lu;exact Rem).
pose proof(QeT.copy_call_range u v YcdC(Op asm.Add[loc "p";loc "i"])(loc "rem")pad n Cu Pu Ru ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Wv.
assert(Gv:globals v=globals u)by(exact(Qk1.globals_check_sound _ YBQ copy eq_refl u v _ Cu Copy)).
pose proof(Yh8 _ _ _ _ Copy)as Lv.
destruct(Yb8x _ _ _ _ _ _ R2)as(z&Tag&R3).
assert(TagAddr:eval v YcdE=Some(ValWord(pad+n2w n)%w)).
{ unfold YcdE;cbn[eval OPT_MMAP YcdC Ycd2 loc];rewrite Gv,Gu,Lv,Lu,Pad,Rem;change(Some(ValWord(pad+(n2w n+n2w 0))%w)=Some(ValWord(pad+n2w n)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w n)%w=w2n pad+n)by(apply Yo;lia).
destruct(YFR YcdE(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia)Tag)as(Lz&Gz&Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value&fin& [= <-] &R4& ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(YaE YcdD Ycd8 head fin ret eq_refl R4)as(q&Test&End).
assert(Tested:exists total,(total=64 \/total=128) /\Ya q(strlit "total")(n2w total) /\globals q=globals z/\memory q=memory z/\Ya q(strlit "out")out).
{ destruct(Yq3 _ _ _ _ Test)as[(w&_&_&A)| ->].
- destruct(YcZ _ _ _ _ A)as(x& [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total&Sz&Tq&Gq&Mq&Oq).
assert(Cq:code q=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Tag),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Sq:YK5 q st pad)by(unfold YK5;rewrite Gq,Gz,Gv,Gu;auto).
destruct(YcdB q fin st pad out total ret Cq Sq Tq Oq Sz StFit PadFit OutFit End)as(Gf&Wf).
split;[change(globals fin=globals s);congruence|intros a Sep;change(memory fin a=memory s a);rewrite Wf by exact Sep;rewrite Mq].
destruct Sep as(_&PadSep&_);unfold outside_bytes in PadSep;rewrite Wz,Wv,Wu;lia||reflexivity.
Qed.
End QaSK.
Module QaSL.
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
Import QN QT QU QaD QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSH QaSI QCa QaSK Qp5 QaY Qaz Qa1 QdM QaP.
Definition YcdH:=discard "sha256_state_init"[Ycd2 "sha_st"].
Lemma YcdI {F}(s t:state 64 F)ptr:code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->evaluate(YcdH,s)=(None,t) ->globals t=globals s/\YdS s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[Ycd2 "sha_st"]=Some vs)in Args;cbn[OPT_MMAP eval Ycd2]in Args;rewrite P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sha256_state_init")=Some([(strlit "stp",One)],(Yh guestFn_sha256_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Yccq false en z ptr val C eq_refl Fit B)end.
Qed.
Theorem YcdJ {F}(s t:state 64 F)st pad out n ret:mapped s ->YK5 s st pad ->Ya s(strlit "out")out ->Ya s(strlit "len")(n2w n) ->n+64<dimword 64 ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_sha256,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,Ycd9 a st pad out ->memory t a=memory s a.
Proof.
intros M(St&Pad)O Len Small StFit PadFit OutFit E.
destruct(YaE YcdH _ s t ret eq_refl E)as(u&Init&Rest).
destruct(YcdI s u st(proj1 M)St StFit Init)as(Gu&Wu);pose proof(Yh8 _ _ _ _ Init)as Lu.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qaz.YdE Ycct _ head fin ret(fun x y v X=>YfQ Ycct eq_refl x y _ X)Phase)as(z&Blocks&After).
assert(Mh:mapped head)by(exact(YI _ _ _ _ Init M)).
assert(LenH:Ya head(strlit "len")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Len).
assert(StH:FLOOKUP(globals head)(strlit "sha_st")=Some(ValWord st))by(change(FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st));rewrite Gu;exact St).
destruct(Yccw head z st n 0(proj1 Mh)StH StFit LenH eq_refl ltac:(lia)Small Blocks)as(j&Iz&Le&R&Gz&Keys&Wz).
assert(Nz:Ya z(strlit "len")(n2w n))by(unfold Ya;rewrite Keys by discriminate;exact LenH).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value&last&V&Body& ->).
cbn[eval OPT_MMAP]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;rewrite<-n2w_sub in V by lia;injection V as<-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Gb:YK5 b st pad)by(unfold YK5;change(globals b)with(globals z);rewrite Gz;change(globals head)with(globals u);rewrite Gu;auto).
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact O).
destruct(YcdG b last st pad out(n-j)ret(YI _ _ _ _ Blocks Mh)Gb eq_refl R Ob StFit PadFit OutFit Body)as(Gf&Wf).
split;[exact(eq_trans Gf(eq_trans Gz Gu))|intros a Sep;change(memory last a=memory s a);rewrite Wf by exact Sep].
change(memory z a=memory s a);rewrite Wz by exact(proj1 Sep);exact(Wu a(proj1 Sep)).
Qed.
End QaSL.
Module QCm.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag Qcm Qlq Qad QQ QT QaN QaD Qak Qaz QlJ QfB QaP Qbb.
Local Opaque evaluate Yi.
Import QCa Qan.
Lemma YcdK {F} (s t:state 64 F)hp:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(Yne,s)=(None,t) ->YK5 t hp(Yac hp(n2w 64)).
Proof.
intros C Hp Hi E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
assert(Fn:FLOOKUP Yi(strlit "sha256_init")=Some([],(Yh guestFn_sha256_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e)in*end.
destruct(YaE(Yl8(strlit "sha_st")64)_ entry z rv eq_refl B)as(a&A&E1).
destruct(YaE(Yl8(strlit "sha_pad")128)_ a z rv eq_refl E1)as(b&P&End).
destruct(Ytl entry a _ 64 hp C Hp Hi eq_refl A)as(_&Hi1&_&G).
set(next:=Yac hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ytl a b _ 128 next(eq_trans(evaluate_code_invariant _ _ _ _ A)C)Ha Hi1 eq_refl P)as(_&_&_&G2).
destruct(Ymd b z(panLang.Const(n2w 0))(n2w 0)rv eq_refl End)as(-> & ->).
unfold YK5;cbn[set_locals empty_locals globals];rewrite G2,G,!FLOOKUP_UPDATE;split;reflexivity.
Qed.
Definition YcdL(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "sha256_init")).
Definition YcdM:=Seq YnI YE8.
Example sha_runtime_checks:List.forallb(entry_ok(strlit "sha_st")YcdL)(functions guestAst)=true/\ List.forallb(entry_ok(strlit "sha_pad")YcdL)(functions guestAst)=true/\ keeps_key(strlit "sha_st")YcdL YcdM=true/\keeps_key(strlit "sha_pad")YcdL YcdM=true.
Proof. vm_compute;auto. Qed.
Definition YQQ:word 64:=n2w sourceBase.
Definition YTf:=Yac YQQ(n2w 64).
Example sha_buffers_before_sponge:w2n YQQ+64<=w2n YG/\w2n YTf+128<=w2n YG.
Proof. vm_compute;split;discriminate. Qed.
Theorem YcdN {F}(s a b:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(Ygu,s)=(None,a) ->evaluate(Yne,a)=(None,b) ->forall p u,reached YcdM b p u ->YK5 u YQQ YTf.
Proof.
intros M Base Mem Sha p u Path;pose proof(YI _ _ _ _ Mem M)as Ma;pose proof(YI _ _ _ _ Sha Ma)as Mb.
pose proof(YbKo s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
destruct(YcdK a b YQQ(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as(St&Pad).
destruct sha_runtime_checks as(A&B&C&D).
unfold YK5;rewrite(proj2(Yaj _ _ A YcdM b p u(proj1 Mb)C Path)),(proj2(Yaj _ _ B YcdM b p u(proj1 Mb)D Path));auto.
Qed.
End QCm.
Module QaSM.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSL QCa QCm Qan QaY Qaz.
Import Parameters.
Definition YcdO(floor:word 64)(a:word 64):=w2n YG<=w2n a/\w2n a+8<=w2n floor.
Lemma YcdP {F}(s t:state 64 F)src len dest out floor:mapped s ->YK5 s YQQ YTf -> (forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->globals t=globals s/\forall a,YcdO floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M S Len D Fit E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
cbn[OPT_MMAP]in Args;destruct(eval s src)as[p|]in Args;[|discriminate Args];destruct(eval s len)as[v|]eqn:V in Args;[|discriminate Args];rewrite D in Args;injection Args as<-.
destruct(Len v V)as(n& -> &Bound).
assert(Fn:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_sha256,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YcdJ en z YQQ YTf out n val M S eq_refl eq_refl Bound ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Fit Run)as(G&Frame)end.
split;[exact G|intros a(Above&Before)Apart;apply Frame;unfold Ycd9,outside_bytes;destruct sha_buffers_before_sponge as(A&B);repeat split;[right;lia|right;lia|exact Apart]].
Qed.
Lemma YcdQ {F}(s t:state 64 F)src len dest out floor:mapped s ->YK5 s YQQ YTf -> (forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->w2n floor<=w2n out ->w2n out+32<=dimword 64 ->evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->globals t=globals s/\forall a,YcdO floor a ->memory t a=memory s a.
Proof.
intros M S Len D Low Fit E;destruct(YcdP s t src len dest out floor M S Len D Fit E)as(G&W).
split;[exact G|intros a R;apply W;[exact R|left;unfold YcdO in R;lia]].
Qed.
End QaSM.
Module QaSN.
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
Import QN QT QU QQ Qbb Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSG QaSF QaSM QCa QCm QZ Qc8 QhI QaZ Qad.
Definition request_hash_loop:=match Yh guestFn_compute_requests_hash with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq p _)))=>p|_=>Skip end.
Definition YcdR:=match request_hash_loop with While _ row=>row|_=>Skip end.
Definition YcdS:exp 64:=Op asm.Add[loc "arr";Panop Mul[loc "i";Const(n2w 16)];Const(n2w 8)].
Theorem YcdT {F}(s t:state 64 F)base cat n j:mapped s ->YK5 s YQQ YTf ->Ya s(strlit "arr")base ->Ya s(strlit "cat")cat ->Ya s(strlit "i")(n2w j) ->j<n<=5 ->w2n cat+n*32+8<=w2n Yy ->Yccm s base n(w2n cat) ->evaluate(YcdR,s)=(None,t) ->globals t=globals s/\(forall a,YcdO cat a ->memory t a=memory s a).
Proof.
intros M SG A C I(Lt&Small)Fit Prefix E.
destruct(Ya1 _ _ _ _ E)as(u&Run&Inc).
destruct(Prefix j Lt)as(buf&len&Lo&Nonempty&Bound&_&Ln).
assert(LAddr:eval s YcdS=Some(ValWord(Ycci base j+n2w 8)%w)).
{ unfold YcdS;cbn[eval OPT_MMAP loc];rewrite A,I.
change(Some(ValWord(base+(n2w j*n2w 16+n2w 8))%w)=Some(ValWord(Ycci base j+n2w 8)%w));unfold Ycci;rewrite WORD_ADD_ASSOC,word_mul_n2w;reflexivity. }
assert(Len:forall v,eval s(panLang.Load One YcdS)=Some v ->exists l,v=ValWord(n2w l) /\l+64<dimword 64).
{ intros v V;destruct(Yhi s _ v V)as(w& ->);pose proof(Ym0 _ _ _ _ LAddr V)as Eq;rewrite Ln in Eq;injection Eq as<-.
exists(w2n len);rewrite n2w_w2n;split;[reflexivity|change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia]. }
pose proof(Yvc s(strlit "cat")(strlit "i")cat(n2w j)32 C I)as D;unfold YgW in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(cat+n2w(j*32))%w=w2n cat+j*32)by(apply Yo;change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Run with evaluate(panLang.Call _ _[?src;?le;?de],_)=_=>destruct(YcdQ s u src le de(cat+n2w(j*32))%w cat M SG Len D ltac:(lia)ltac:(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run)as(G&W)end.
destruct(YcZ _ _ _ _ Inc)as(v&V& ->);split;[exact G|exact W].
Qed.
End QaSN.
Module Qf8.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ QaIo.
Import alignment.
Import Parameters SourceSemantics.
Import QaP QyZ Qt1 Qqd.
Definition YmE(h ptr len:word64):=w2n len<=heapEnd/\ ((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n YG<=w2n(byte_align ptr) /\w2n(byte_align ptr)+8<=w2n h).
Definition YTk(k:trie_block_kind):option N:=match k with leaf_block=>Some 48|branch_block=>Some 160|_=>None end.
Definition YcdU kinds(live:word64->Prop) (a:word64):=exists n off,live n/\YTk(kinds n)=Some off/\ (a=(n+n2w off)%w \/a=(n+n2w(off+8))%w).
Definition YR2(h:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=YcdU kinds live;holds:=fun m=>forall n off,live n ->YTk(kinds n)=Some off ->ordinaryDomain(n+n2w off)%w/\ordinaryDomain(n+n2w(off+8))%w/\YmE h(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A&B&V);split;[exact A|split;[exact B|]].
rewrite(W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma YcdV {F}(s:state 64 F)h hp live kinds n:mapped s ->Yjl(w2n hp)live kinds ->w2n h<=w2n hp ->holds(Yk8 kinds live)(memory s) ->holds(YR2 h kinds live)(memory s) ->live n ->kinds n=leaf_block ->YbI8 s hp n.
Proof.
intros M(Room&_)Before Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[YcX]in Room.
destruct(Graph n In)as(Tag&_);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w/\ordinaryDomain(n+n2w 56)%w/\YmE h(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd&Ld&Bound&First);change(w2n len<=heapEnd)in Bound.
destruct(YbKC s ptr len)as(f&Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[intro Pos;exact(N.le_trans _ _ _(proj2(proj2(First Pos)))Before)|exact Bound]]]]]]].
Qed.
End Qf8.
Module Qig.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaS QcG QQ QbJ QaY QaT Qah Qac.
Import SourceSemantics.
Import QUo QaD.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qdk Qaz Qai Qak QaOb QaOZ QaS1 QhY QaS2 QhB Qgq.
Theorem YcdW input ctxt s0 k pre last hdr dst wd ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->YaK(w2n hdr)(globals pre) ->Ycz pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Ya pre(strlit "wr")wd ->lower<=clock last ->exists b,reached indexed_transactions pre Yxx b/\evaluate(Yxx,b)=(Some(panSem.Return ret),last) /\ Ya b(strlit "wr")wd/\YaK(w2n hdr)(globals b) /\ (eval pre(Ykf(strlit "pl")40)=Some(ValWord(n2w 0)) ->Ycz b hdr) /\ (YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->YcVo start h hdr en) ->Ycz b hdr).
Proof.
intros D start At Run Floor Table Dest Low Fit W EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaE(Call(Some(None,None))(strlit "build_mpt_indexed")YcUh)Yxx pre last ret eq_refl Run)as(b&Call&Tail).
assert(Next:reached indexed_transactions pre Yxx b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(Yh8 _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(YccD pre b YcUh(w2n hdr)C Floor Call)|]]]].
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[Ykf(strlit "pl")32;Ykf(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
destruct(eval pre(Ykf(strlit "pl")32))as[arr|]eqn:Array;[|discriminate Args];destruct(eval pre(Ykf(strlit "pl")40))as[count|]eqn:Count;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- intros Zero;injection Zero as Z;subst count.
assert(N:Ya entry(strlit "n")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Floor as(mark&Heap&Before&Limit).
destruct(YcVm entry mid mark dst rv(path_mapped _ _ _ _ M Enter)Heap Limit N O ltac:(pose proof(w2n_lt Yy);lia)Body)as(_&Globals&Older).
apply(Yqe entry mid hdr hdr Table(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ Bound;apply Older;lia].
- intros Prior Saved Fill;exact(YccE input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved Fill Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End Qig.
Module Qit.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qke Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qae Qad.
Import alignment.
Import QaS QoF Qfm.
Import QhY QaNv QaN Qhp Qec Qac QgU Qis Qh1.
Definition YcdX(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "wr" /\ f=strlit "alloc")|_=>false end.
Definition YcdY:=match prefix_target YcdX[]byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition withdrawal_root_allocation:=DecCall(strlit "wr")One(strlit "alloc")[panLang.Const(n2w 32)]YcdY.
Example withdrawal_root_steps:prefix_target YcdX[]byte_tail=Some withdrawal_root_allocation/\ prefix_target YccH[strlit "wr"]YcdY=Some indexed_transactions/\ forallb(YaG YcdX writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcdZ {F}(s t:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(Ygh,s)=(Some(panSem.Return ret),t) ->exists pre last dst,reached Ygh s indexed_transactions pre/\ evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(strlit "wr")dst/\ w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run;destruct withdrawal_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb8x _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Ygh s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaK(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(YnV Ygh s(w2n hdr) (proj1 M)_ YcdX Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaS _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcU0 s entry z Ygh(strlit "wr")YcdY 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&_&Room&Limit&Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre&last&Next&Slots&End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Ycda {F}(s t pre:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(Ygh,s)=(Some(panSem.Return ret),t) ->reached Ygh s indexed_transactions pre ->exists dst,Ya pre(strlit "wr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M Hp Cap E Site.
destruct(YcdZ s t hdr ret M Hp Cap E)as(p&last&dst&At&Tail&Facts).
assert(U:p=pre)by(eapply(YccJ YccH YccK(proj1 header_trie_single_site)Ygh s p pre indexed_transactions(proj2 header_trie_single_site)(proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qit.
Module Qiv.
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
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qec QJ QaN QQ QY Qhe Qbb Qcm QUo QaNt QaNv Qae Qad QaNw QaNx QaNy QcG Qan Qa8 Qdh Qag Qac.
Example header_keeps_block_key:keeps_key(strlit "bs")Ydu Ygh=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycdb {F}(s t:state 64 F)ret hp st pad:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ycz s hp ->Yb5 s st pad YG ->evaluate(Ygh,s)=(Some(panSem.Return ret),t) ->exists pre last,reached Ygh s YQn pre/\evaluate(YQn,pre)=(Some(panSem.Return ret),last) /\ Ya pre(strlit "h")hp/\Ycz pre hp/\(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
Proof.
intros M Hp Upper Table(St&Pad&Bounds)Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs&tab&_&_&_&_&Bound&_);lia).
change(evaluate(Dec(strlit "pl")One(Ykf(strlit "si")0)YcU7,s)=(Some(panSem.Return ret),t))in Run.
destruct(YC4 _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&t1&Read&_&R1&E1).
destruct(YC4 _ _ _ _ _ _ _ _ _ R1 E1)as(raw&t2&_&_&R2&E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YcU0 s entry t2 _(strlit "h")YcTu 248 hp ret M Hp Upper eq_refl R2 E2)as(b&lastb&Rb&Mb&Lb&Memb&Gb&First&Cap1&Eb).
set(oh:=Yac hp(n2w 248))in*.
assert(Hb:Ya b(strlit "h")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64)by(pose proof(w2n_lt oh);lia).
destruct(YcU4 F b lastb ret hp Mb Hb Lo Fit Eb)as(c&lastc&Rc&Mc&Lc&Gc&Memc&Ec).
assert(Hc:Yn c oh)by(unfold Yn;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]YcU8,c)=(Some(panSem.Return ret),lastc))in Ec.
destruct(YcU0 b c lastc _(strlit "oh")YcU8 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)as(d&lastd&Rd&Md&Ld&Memd&Gd&Second&Cap2&Ed).
set(tmp:=Yac oh(n2w 32))in*.
assert(Hd:Yn d tmp)by(unfold Yn;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YcU0 b d lastd _(strlit "tmp") (Seq Yb8t byte_tail)8 tmp ret Md Hd Cap2 eq_refl Rd Ed)as(e&laste&Re&Me&Le&Meme&Ge&Third&Cap3&Ee).
assert(He:Ya e(strlit "h")hp)by(unfold Ya;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb5 e st pad YG)by(unfold Yb5;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(YcU5 e laste ret hp tmp oh st pad YG Me He Te Oe Ke Fit ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Ee)as(pre&last&At&Pay&H&Mem).
assert(Visit:reached Ygh s YQn pre)by(eapply reached_trans;[exact Rb|];eapply reached_trans;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
{ intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity. }
split;[|exact W];apply(Yqe s pre hp hp Table(N.le_refl _)).
- exact(proj2(Yaj _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- exact W.
Qed.
End Qiv.
Module Qio.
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
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QJ QaN QQ QY Qhe Qbb Qad QaS QcG Qa8 Qdh Qag Qac.
Import Qdc.
Import asm.
Import QaNz QaO4 QhD QbJ Qak QcW.
Local Opaque guestAst Yi evaluate.
Definition indexed_transactions:=match YcUG with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition size_guard:exp 64:=Cmp Lower(panLang.Const(n2w 8388608))(Var Local(strlit "bl")).
Definition reject_size:prog 64:=If size_guard(Raise(strlit "BlockErr")(panLang.Const(n2w 7)))panLang.Skip.
Example header_size_call:YcUG=DecCall(strlit "bl")One(strlit "block_rlp_length")[loc "h";loc "pl"](Seq reject_size indexed_transactions).
Proof. reflexivity. Qed.
Lemma size_guard_return {F}(s t:state 64 F)size ret:Ya s(strlit "bl")size ->evaluate(Seq reject_size indexed_transactions,s)=(Some(panSem.Return ret),t) ->w2n size<=8388608/\reached(Seq reject_size indexed_transactions)s indexed_transactions s/\evaluate(indexed_transactions,s)=(Some(panSem.Return ret),t).
Proof.
intros Key E;assert(G:eval s size_guard=Some(ValWord(if 8388608<?w2n size then n2w 1 else n2w 0))).
{ unfold size_guard;cbn[eval];rewrite Key;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(8388608<?w2n size)eqn:High.
- unfold reject_size in E;rewrite(evaluate_eqn(If _ _ _)s)in E;cbn[evaluate_body]in E;rewrite G in E.
change(match evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 7)),s)with|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(indexed_transactions,z)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn(Raise _ _)s)in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));[destruct(_&&_)%bool|];discriminate E.
- assert(R:evaluate(reject_size,s)=(None,s)).
{ unfold reject_size;rewrite(evaluate_eqn(If _ _ _)s);cbn[evaluate_body];rewrite G;change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite R in E;apply N.ltb_ge in High;split;[exact High|split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact R]|exact E]].
Qed.
Theorem Ycdc {F}(s t:state 64 F)hp ret:mapped s ->Ya s(strlit "h")hp ->w2n hp<=w2n Yy ->Ycz s hp ->YaK(w2n hp)(globals s) ->evaluate(YQn,s)=(Some(panSem.Return ret),t) ->exists u fin size,reached YQn s indexed_transactions u/\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\ Ya u(strlit "bl")size/\w2n size<=8388608/\YaK(w2n hp)(globals u) /\Ycz u hp/\(forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
Proof.
intros M H Hi R Credit E.
destruct(YcUN F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Credit E)as(en&end_&Site&Body&Hh& (base&Hp&Floor&Fit) &Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")Ydu YQn=true)by(vm_compute;reflexivity).
assert(Re:Ycz en hp).
{ apply(Yqe s en hp hp R(N.le_refl _));[exact(proj2(Yaj _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(YLm _ _ _ _ _ _ _ _ _ _ Site Body)as(vs&p&ls&rt&v&mid&last&Args&L&In&Call&Post&Tail&Exit).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(YfC v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YcUd st mid base _ Me Hp Fit Call)as(Ptr&Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(K:Ya u(strlit "bl")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap&Step&Run).
exists u,last,size;split;[exact(reached_trans _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
split;[|intros a B;change(memory mid a=memory s a);rewrite(Same a ltac:(lia));exact(Keep a B)].
apply(Yqe en u hp hp Re(N.le_refl _)).
- rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ s _ u(proj1 M)Key Post)),(proj2(Yaj _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End Qio.
Module QUL.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qc8 QaIo QaO QaN QJ.
Definition Ycdd(key:mlstring)(p:prog 64):=match p with|Call(Some(Some(Global,_),None))_ _=>true|_=>framed key p end.
Lemma Ycde {F} k p(s t:state 64 F):Ycdd k p=true ->evaluate(p,s)=(None,t) ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try solve[intros Q E;exact(Ybf k _ Q _ _ _ E Logic.I)].
destruct o as[[[[scope key]|]handler]|];try destruct scope;try destruct handler;try solve[intros Q E;exact(Ybf k _ Q _ _ _ E Logic.I)].
intros _ E;rewrite(Yauj _ _ _ _ _ E);reflexivity.
Qed.
Fixpoint spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=if mark p then true else match p with|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&spine_slot mark key b|Seq a b=>Ycdd key a&&spine_slot mark key b|_=>false end.
Lemma Yym {F} mark target(u:state 64 F)p s key:caller_path mark target u p s ->spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep&Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply Ycde;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
Qed.
End QUL.
Module QaSO.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo QaN QJ QUL Qec.
Definition Ycdf(key:mlstring)(p:prog 64):=match p with StoreByte _ _=>true|_=>Ycdd key p end.
Lemma Ycdg {F} k p(s t:state 64 F):Ycdf k p=true ->evaluate(p,s)=(None,t) ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try exact(Ycde _ _ s t);intros _ E;rewrite(Yb8y _ _ _ _ E);reflexivity.
Qed.
Fixpoint byte_spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=if mark p then true else match p with|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&byte_spine_slot mark key b|Seq a b=>Ycdf key a&&byte_spine_slot mark key b|_=>false end.
Lemma Ycdh {F} mark target(u:state 64 F)p s key:caller_path mark target u p s ->byte_spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[byte_spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep&Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply Ycdg;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
Qed.
End QaSO.
Module QaSP.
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
Import QN QT QQ Qbb Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo Qae Qaj Qw4.
Lemma Ycdi {F}(s t:state 64 F)tail hp ret:mapped s ->Yn s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(strlit "mark",ValWord hp) /\Yx b=Yx s/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\globals t=globals fin.
Proof.
intros M H E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YI _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yn in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|split;reflexivity].
Qed.
End QaSP.
Module QaSQ.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSG QaSF QaSM QCa QCm Qan Qad QaSN QaIo QdM QaO.
Theorem Ycdj {F}(s t:state 64 F)base cat n j:mapped s ->YK5 s YQQ YTf ->Ya s(strlit "arr")base ->Ya s(strlit "cat")cat ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w j) ->j<=n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n cat ->w2n cat+n*32+8<=w2n Yy ->Yccm s base n(w2n cat) ->evaluate(request_hash_loop,s)=(None,t) ->globals t=globals s/\forall a,YcdO cat a ->memory t a=memory s a.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->j M SG Arr Cat Nn I(Le&Small)Low Before Fit Prefix Run.
change(evaluate(While(Yc7o "n")YcdR,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Yc7o "n"))as[[[w]| |]|]eqn:Guard;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;split;[reflexivity|intros a _;reflexivity]].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(Yc7u s "n" j n w Le ltac:(change(2^32)with 4294967296;lia)I Nn Guard Nz)as Less.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YcdR,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ YcdR eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(YcdT(dec_clock s)z base cat n j M SG Arr Cat I ltac:(lia)Fit Prefix Step)as(G&W).
assert(SGz:YK5 z YQQ YTf)by(unfold YK5;rewrite G;exact SG).
assert(Nz':Ya z(strlit "n")(n2w n))by(unfold Ya;rewrite(Ybf(strlit "n")YcdR eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Az:Ya z(strlit "arr")base)by(unfold Ya;rewrite(Ybf(strlit "arr")YcdR eq_refl _ _ _ Step Logic.I);exact Arr).
assert(Cz:Ya z(strlit "cat")cat)by(unfold Ya;rewrite(Ybf(strlit "cat")YcdR eq_refl _ _ _ Step Logic.I);exact Cat).
pose proof(YpR(strlit "i")YcdR 1 eq_refl(dec_clock s)(n2w j)I)as Iz.
rewrite Step in Iz;change(Ya z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
assert(Pz:Yccm z base n(w2n cat)).
{ intros k K;destruct(Prefix k K)as(buf&size&Lo&One&B&A&D).
assert(Safe:w2n base+n*16<dimword 64)by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
destruct(Ycck base n k K Safe)as(P&Q).
exists buf,size;split;[exact Lo|split;[exact One|split;[exact B|]]].
split;rewrite W by(unfold YcdO;lia);assumption. }
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl(j+1)(YI _ _ _ _ Step M)SGz Az Cz Nz' Iz ltac:(lia)Low Before Fit Pz Run)as(Gt&Wt).
split;[exact(eq_trans Gt G)|intros a Region;exact(eq_trans(Wt a Region)(W a Region))].
Qed.
End QaSQ.
Module QaSR.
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSM QCa QCm QaY QaIo QdM QaO Qn3 Qaz.
Definition Ycdk:exp 64:=Panop Mul[loc "n";Const(n2w 32)].
Definition concat_finish:prog 64:=Seq(discard "sha256"[loc "cat";Ycdk;loc "out"]) (Seq(discard "heap_release"[loc "mark"])(panLang.Return(Const(n2w 0)))).
Lemma Ycdl {F}(s:state 64 F)n:Ya s(strlit "n")(n2w n) ->eval s Ycdk=Some(ValWord(n2w(n*32))).
Proof. intro H;unfold Ycdk;cbn[loc eval OPT_MMAP];rewrite H;change(Some(@ValWord 64(n2w n*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Theorem Ycdm {F}(s t:state 64 F)mark n out floor ret:mapped s ->YK5 s YQQ YTf ->n<=5 ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "mark")mark ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->globals t=globals s|+(strlit "heap_ptr",ValWord mark) /\forall a,YcdO floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG Small Nn Mk Dst Fit E;unfold concat_finish in E.
Ltac take_call E u Call Tail:=lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(YdE p _ _ _ _(fun x y v X=>YfQ p eq_refl x y _ X)E)as(u&Call&Tail)end.
take_call E u Sha Tail;take_call Tail z Release End.
assert(Len:forall v,eval s Ycdk=Some v ->exists k,v=ValWord(n2w k) /\k+64<dimword 64).
{ intros v H;rewrite(Ycdl s n Nn)in H;injection H as<-;exists(n*32);split;[reflexivity|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YcdP s u(loc "cat")Ycdk(loc "out")out floor M SG Len Dst Fit Sha)as(G&Frame).
assert(Mu:Ya u(strlit "mark")mark)by(unfold Ya;rewrite(Ybf(strlit "mark")(discard "sha256"[loc "cat";Ycdk;loc "out"])eq_refl _ _ _ Sha Logic.I);exact Mk).
destruct(YbVM u z mark(proj1(YI _ _ _ _ Sha M))Mu Release)as(_&Mem&Gl).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(globals z=globals s|+(strlit "heap_ptr",ValWord mark) /\forall a,YcdO floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory z a=memory s a);rewrite Gl,G,Mem;auto.
Qed.
End QaSR.
Module QaSS.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSG QaSM QCa QCm Qan Qad QaSN QaIo QdM QaO QaSP QaSB QaSQ QaSR Qae Qa1 Qaj Qaz Qbc.
Definition Ycdn:exp 64:=Op asm.Add[Ycdk;Const(n2w 8)].
Definition Ycdo:prog 64:=Dec(strlit "i")One(Const(n2w 0))(Seq request_hash_loop concat_finish).
Theorem Ycdp {F}(s t:state 64 F)base hp n out floor ret:mapped s ->YK5 s YQQ YTf ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n out+32<=dimword 64 ->Yccm s base n(w2n hp) ->evaluate(Yh guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,YcdO floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E.
change(evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[] (DecCall(strlit "cat")One(strlit "alloc")[Ycdn]Ycdo),s)=(Some(panSem.Return ret),t))in E.
destruct(Ycdi _ _ _ _ _ M H E)as(b&fin&Mb&Lb&Data&Alloc&Mt&Gt).
unfold Yx in Data;injection Data as MemB Gb.
Ltac Ycdq name L:=unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[|];first[reflexivity|assumption|congruence|exfalso;congruence].
assert(Nb:Ya b(strlit "n")(n2w n))by(Ycdq "n" Lb).
assert(Sz:eval b Ycdn=Some(ValWord(n2w(n*32+8)))).
{ unfold Ycdn;cbn[eval OPT_MMAP];rewrite(Ycdl b n Nb);change(Some(@ValWord 64(n2w(n*32)+n2w 8)%w)=Some(ValWord(n2w(n*32+8))));rewrite word_add_n2w;reflexivity. }
assert(Hb:Yn b hp)by(unfold Yn;rewrite Gb;exact H).
destruct(Yccd b fin(strlit "cat")Ycdn Ycdo(n*32+8)hp ret Mb Hb Cap ltac:(change(dimword 64)with 18446744073709551616;lia)Sz Alloc)as(c&last&Mc&Lc&MemC&Hc&Room&Limit&Phase&Mf&Gf&Gc).
destruct(returned_decl _ _ _ _ _ _ _ Phase)as(x&endst&V&Run& ->);injection V as<-.
set(head:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
destruct(YdE request_hash_loop concat_finish head endst ret(fun a z v X=>YfQ request_hash_loop eq_refl a z _ X)Run)as(u&Loop&Finish).
Ltac local_c lc lb:=unfold Ya in*;rewrite lc,FLOOKUP_UPDATE;destruct(decide _);[congruence|];rewrite lb,FLOOKUP_UPDATE;destruct(decide _);congruence.
assert(Ac:Ya c(strlit "arr")base)by(local_c Lc Lb).
assert(Nc:Ya c(strlit "n")(n2w n))by(local_c Lc Lb).
assert(Oc:Ya c(strlit "out")out)by(local_c Lc Lb).
assert(Kc:Ya c(strlit "mark")hp)by(local_c Lc Lb).
assert(Cc:Ya c(strlit "cat")hp)by(Ycdq "cat" Lc).
assert(SGc:YK5 head YQQ YTf).
{ change(YK5 c YQQ YTf);unfold YK5;rewrite Gc,Gb;destruct SG as(S1&S2);split;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Pc:Yccm head base n(w2n hp))by(change(Yccm c base n(w2n hp));unfold Yccm;rewrite MemC,MemB;exact Prefix).
Ltac YbLf:=apply Yat;[discriminate|assumption].
destruct(Ycdj head u base hp n 0 Mc SGc ltac:(YbLf)ltac:(YbLf)ltac:(YbLf)ltac:(apply YaT)ltac:(lia)Low Before ltac:(lia)Pc Loop)as(Gu&Wu).
assert(SGu:YK5 u YQQ YTf)by(unfold YK5;rewrite Gu;exact SGc).
Ltac YaPa key loopE:=unfold Ya;rewrite(Ybf(strlit key)request_hash_loop eq_refl _ _ _ loopE Logic.I);apply Yat;[discriminate|assumption].
destruct(Ycdm u endst hp n out floor ret(YI _ _ _ _ Loop Mc)SGu Small ltac:(YaPa "n" Loop)ltac:(YaPa "mark" Loop)ltac:(YaPa "out" Loop)Fit Finish)as(Ge&We).
change(globals fin=globals endst)in Gf;change(memory fin=memory endst)in Mf.
change(globals u=globals c)in Gu.
split.
- rewrite Gt,Gf,Ge,Gu,Gc,Gb,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;symmetry;exact H|reflexivity].
- intros a Reg Apart;rewrite Mt,Mf,We by assumption;rewrite Wu by(unfold YcdO in*;lia);change(memory c a=memory s a);rewrite MemC,MemB;reflexivity.
Qed.
Theorem Ycdr {F}(s t:state 64 F)base hp n out floor ret:mapped s ->YK5 s YQQ YTf ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n floor<=w2n out ->w2n out+32<=dimword 64 ->Yccm s base n(w2n hp) ->evaluate(Yh guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,YcdO floor a ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Dlow Fit Prefix E;destruct(Ycdp s t base hp n out floor ret M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E)as(G&W).
split;[exact G|intros a R;apply W;[exact R|left;unfold YcdO in R;lia]].
Qed.
End QaSS.
Module QaST.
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSG QCa QCm Qan QaY Qad QaIo.
Import list.
Import QaSS QcG Qae Qaz.
Definition header_request_args:list(exp 64):=[RField 0(loc "reqs");RField 1(loc "reqs");loc "rh"].
Theorem Ycds {F}(s t:state 64 F)base hp n dst hdr:mapped s ->YK5 s YQQ YTf ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Yccm s base n(w2n hp) ->Ycz s hdr ->evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\Ycz t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Table E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Before:w2n YG<=w2n base)by(destruct Table as(bs&tab&_&_&A&B&C&_);lia).
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(Ycdr entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)Small Before Room ltac:(lia)Floor Fit Prefix Run)as(G&W).
split;[exact G|apply(Yqe entry z hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a A B;apply W;split;assumption]].
Qed.
End QaST.
Module QaSU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Qaz.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qaa Qf1.
Import Parameters.
Local Opaque Yi.
Import Qk7 QtK.
Local Opaque Yi.
Import ProtectedGlobal.
Import Qqw.
Theorem Ycdt {F}(s t:state 64 F)fr node hp:code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n hp<=w2n fr ->w2n fr+48<=dimword 64 ->evaluate(YbGf,s)=(None,t) ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Fr Node Hp Fit Low End Run.
destruct(Ya1 _ _ _ _ Run)as(x&A&R1).
destruct(Ya1 _ _ _ _ R1)as(y&B&R2).
destruct(Ya1 _ _ _ _ R2)as(u&D&Call).
destruct(header_store s x _ fr 0(panLang.Const(n2w 0)) (n2w 0)Fr eq_refl A)as(Lx&Gx&Mx).
assert(Fx:Ya x(strlit "fr")fr)by(unfold Ya;rewrite Lx;exact Fr).
assert(Nx:Ya x(strlit "node")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8(Var Local(strlit "node"))node Fx Nx B)as(Ly&Gy&My).
assert(Fy:Ya y(strlit "fr")fr)by(unfold Ya;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16(panLang.Const(n2w 0)) (n2w 0)Fy eq_refl D)as(Lu&Gu&Mu).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z&Args&Look&Exec&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lu,Ly,Lx,Fr,Node in Args;injection Args as<-.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ D),(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord fr;ValWord node]=Some(p,(ls,sh)))in Look.
unfold lookup_code in Look;rewrite Cu,YbFZ in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(FE:Ya entry(strlit "fr")fr)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(YbFc entry z hp fr ret Cu HE Fit FE Exec)as Rest.
intros a Small.
assert(Sep:forall off,off<=40 ->a<>(fr+n2w off)%w)by(intros off Bound Eq;subst a;rewrite Yo in Small by lia;lia).
change(memory z a=memory s a);rewrite Rest by(first[left;exact Small|apply Sep;lia]).
change(memory u a=memory s a);rewrite Mu,My,Mx;repeat destruct(decide _);first[reflexivity|exfalso;apply(Sep 0 ltac:(lia));congruence|exfalso;apply(Sep 8 ltac:(lia));congruence|exfalso;apply(Sep 16 ltac:(lia));congruence].
Qed.
End QaSU.
Module QaSV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Qi2 Qaz.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import Qgn.
Import asm.
Import Qam Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal QnC.
Import Qqw.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qas Qoz QaDQ QaS QQ QJ QaSU QBh QqX QzX QdM QaD QfB.
Definition fill_encoding_loop:=match YDL with Seq p _=>p|_=>panLang.Skip end.
Theorem Ycdu {F}(s t:state 64 F)fr node hp ret:code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->evaluate(YbGo,s)=(Some(panSem.Return ret),t) ->exists entry post,reached YbGo s fill_encoding_loop entry/\evaluate(fill_encoding_loop,entry)=(None,post) /\Yk4 entry fr[fr] /\ memory entry(fr+n2w 8)%w=Word node/\(forall a,w2n a+8<=w2n hp ->memory entry a=memory s a) /\memory t=memory post/\(mapped s ->Y7 s ->Y7 entry/\YaK(w2n hp)(globals entry)).
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
destruct(YcY _ _ _ _ _ _ Run)as(x&A&R1).
destruct(YcY _ _ _ _ _ _ R1)as(y&B&R2).
destruct(YcY _ _ _ _ _ _ R2)as(u&D&R3).
lazymatch type of R3 with evaluate(Seq ?p _,_)=_=>destruct(YdE p _ _ _ _(fun a b v R=>YuF p eq_refl a b(Some(panSem.Return v))R)R3)as(z&Call&Rest)end.
assert(Setup:evaluate(YbGf,s)=(None,z)).
{ eapply normal_sequence;[exact A|eapply normal_sequence;[exact B|eapply normal_sequence;[exact D|exact Call]]]. }
destruct(YbGg _ _ _ _ _ C Fr Node Sp Hp Fit Low Room Setup)as(Stack&Child&LocalFr).
lazymatch type of Rest with evaluate(?decl,_)=_=>assert(Site:reached YbGo s decl z)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact A]|apply seq_right_run;exact B]|apply seq_right_run;exact D]|apply seq_right_run;exact Call])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Rest)as(v&last&Read&_&Hit&Body& ->).
change(FLOOKUP(locals z)(strlit "fr")=Some v)in Read;rewrite LocalFr in Read;injection Read as<-.
set(head:=set_var Ybv(ValWord fr)z)in*.
change(evaluate(Seq fill_encoding_loop(Seq(Y4h(strlit "scratch_release")(Var Local(strlit "mark")))(panLang.Return(panLang.Const(n2w 0)))),head)=(Some(panSem.Return ret),last))in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(fill_encoding_loop,head))as[[r|]post]eqn:Walk.
{ injection Body as ->_;pose proof(YfQ fill_encoding_loop eq_refl _ _ _ Walk)as Bad;contradiction. }
destruct(YaE(Y4h(strlit "scratch_release")(Var Local(strlit "mark")))_ post last ret eq_refl Body)as(fin&Release&End).
assert(Cp:code post=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Walk);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Setup);exact C).
destruct(Yb5I _ _ _ post fin scratch_release_decl Cp Release)as(mark&_&_&Mem&_).
destruct(Ymd fin last(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exists head,post;split;[eapply reached_child;[exact Hit|apply seq_left_run]|split;[exact Walk|split;[exact Stack|split;[exact Child|split;[|split;[exact Mem|]]]]]].
- exact(Ycdt s z fr node hp C Fr Node Hp Fit ltac:(change(2952790016<=w2n fr)in Low;change(w2n hp<=2952790016)in Fit;lia)ltac:(pose proof(w2n_lt hp);unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia)Setup).
- intros Map Arena;split;[exact(YbGl s z None Map Arena Setup Logic.I)|].
destruct(Ybi1 YbGf s z hp None(proj2 walk_arenas_checked)Map Hp Fit Setup Logic.I)as(next&Ptr&Limits);exists next;exact(conj Ptr Limits).
Qed.
End QaSV.
Module QaSW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QjM QQ QT QJ.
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
Import ProtectedGlobal QnC.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QqX QaS QQ QY QaSV Qas QMc Qae.
Theorem Ycdv {F}(origin:prog 64)(start s t:state 64 F)node hp ret:mapped s ->Y7 s ->Yn s hp ->Ya s(strlit "node")node ->reached origin start(Yh guestFn__node_rlp_fill)s ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->exists fr head post,reached origin start fill_encoding_loop head/\evaluate(fill_encoding_loop,head)=(None,post) /\ Yk4 head fr[fr] /\memory head(fr+n2w 8)%w=Word node/\ (forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post/\Y7 head/\YaK(w2n hp)(globals head).
Proof.
intros M Arena;pose proof(proj1 M)as C;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&_);intros H Node At E.
unfold Yn in H;rewrite H in Hp;injection Hp as<-.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&p&ls&sh&rv&u&fin& [= <-] &L&_&Mark&_&Site&Tail& ->).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark)as[-> ->].
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&pc&locals0&rt&v&z&fin' & [= <-] &Look&_&Alloc&_&Init&Run& ->).
unfold lookup_code in Look;change(code(set_var _ _ _))with(code s)in Look;rewrite C,YzO in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dom.
lazymatch type of Alloc with evaluate(_,?st)=_=>assert(Az:Y7 z)by(exact(YaBk st z(n2w 48)v Arena C eq_refl Alloc))end.
apply(Yy4(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p0&low&Gp&Gf&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=YqK(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact H. }
destruct(Ycdu entry fin' q node hp ret(eq_trans Cz C)(proj1 Q)(proj2 Q)S H0 Fit ltac:(lia)ltac:(lia)Run)as(head&post&Hit&Walk&Packed&Child&Older&Exit&Layout).
assert(Me:mapped entry)by(split;[exact(eq_trans Cz C)|exact(eq_trans Dom(proj2 M))]).
exists q,head,post;split;[exact(reached_trans _ _ _ _ _ _ Init Hit)|split;[exact Walk|split;[exact Packed|split;[exact Child|split;[|split;[exact Exit|exact(Layout Me Az)]]]]]].
intros a Small;rewrite Older by exact Small;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaSW.
Module QaSX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QoH QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QbB.
Import asm.
Import Qao Qbb QaZ Qa6 Qaa Qf1.
Import Parameters.
Local Opaque Yi.
Import QtK.
Local Opaque Yi.
Import ProtectedGlobal QnC Qa2.
Import Qs0 Qa8L Qa7s Qas.
Import QQ2 QJ Qan Qa8O QaP.
Definition Ycdw floor(a:word 64):=w2n YG<=w2n a/\w2n a+8<=floor.
Theorem Ycdx {F} (s u t:state 64 F)hp fp sp q rest(floor:N):floor<=w2n hp ->code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->Yk4 s sp(q::rest) ->Ya s(strlit "child")(n2w 0) ->evaluate(YsT,s)=(None,u) -> (reached(If Yb6X YNo YU8)u YU8 u ->evaluate(YU8,u)=(None,t) ->forall mid,evaluate(YzY,u)=(None,mid) ->forall p,In p(q::rest) \/Ycdw floor p ->memory mid p=memory u p) ->evaluate(If Yb6X YNo YU8,u)=(None,t) ->exists next after,Yk4 t next after/\YbFi sp next(q::rest)after/\forall a,Ycdw floor a ->memory t a=memory s a.
Proof.
intros Floor C(Hp&Fp&Sp) (_&Fit&Low&Order&High&_)Stack Init Scan Protect Choice.
pose proof(YbI3 s u sp q rest C Stack Scan)as Packed.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)as Cu.
assert(ScanMem:forall a,w2n a+8<=floor ->memory u a=memory s a).
{ destruct Stack as(_&Lsp&Top&Links).
destruct Links as(Base&Nz&Link&Tail).
pose proof(YbFe _ _ _ Tail)as Room.
assert(FitQ:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
intros a Small;apply(YbGc s u q a C Top);[intro Eq;subst a;rewrite Yo in Small by lia;change(2952790016<=w2n sp)in Lsp;change(w2n hp<=2952790016)in Fit;lia|exact Scan]. }
destruct(YbMT _ _ _ _ _ _ _(reached_root _ _)Choice)as[(_&Push)|(Hit&Pop)].
- destruct(YbFa s u YsT _ _ eq_refl Init Scan)as(node&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key K;exact(YbP _ _(YbL _ 4)YsT(scan_preserves_pointer key K)s u None C Scan). }
destruct Packed as(Su&_&Top&Links).
destruct(YbFn u t sp fp hp node(q::rest)Cu Su ltac:(rewrite Keep by(cbn;auto);exact Fp)ltac:(unfold scratchStart in Low;lia)Top Links Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low Push)as(new&Above&Drop&_&New&_&Writes).
exists new,(new::q::rest);split;[exact New|split;[left;exists new;auto|intros a[_ Small];rewrite Writes by(left;lia);exact(ScanMem a Small)]].
- specialize(Protect Hit Pop);exists sp,rest;destruct(YbHx u t sp q rest Cu Packed ltac:(intros mid Done a In;apply(Protect mid Done a);left;exact In)Pop)as(StackT&Move).
split;[exact StackT|split;[exact Move|]].
destruct(Ya1 _ _ _ _ Pop)as(mid&Done&Step);destruct(YcZ _ _ _ _ Step)as(v&_& ->).
intros a Small;change(memory mid a=memory s a);rewrite(Protect mid Done a(or_intror Small));apply ScanMem;exact(proj2 Small).
Qed.
End QaSX.
Module QaSY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QaB Qlx QoH QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import Qgn.
Import asm.
Import Qao Qbb QaZ Qlx Qc8 Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal QnC.
Import Qa8O Qa8L Qas Qa8P QaSX QaS.
Definition Ycdy {F} root(start:state 64 F)floor:=forall u sp q rest,reached root start Y8W u ->Yk4 u sp(q::rest) ->forall popped,reached Y8W u YU8 u ->evaluate(YU8,u)=(None,popped) ->forall mid,evaluate(YzY,u)=(None,mid) ->forall p,In p(q::rest) \/Ycdw floor p ->memory mid p=memory u p.
Theorem Ycdz {F} root(start s t:state 64 F)sp q rest floor:reached root start Yiw s ->code s=Yi ->Y7 s ->Yk4 s sp(q::rest) ->YaK floor(globals s) ->Ycdy root start floor ->evaluate(Yiw,s)=(None,t) ->exists next after,Yk4 t next after/\YbFi sp next(q::rest)after/\forall a,Ycdw floor a ->memory t a=memory s a.
Proof.
intros Here C(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed(heap&Gp&Lower&Cap)Protect Run;rewrite Hp in Gp;injection Gp as<-.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(YdV _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(Yhi _ _ _ Read)as(node& ->).
destruct(YdV _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(Yhi _ _ _ Tag)as(k& ->).
destruct(YdV _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(YdV _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya1 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry Ybv q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,Ybv,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:Yk4 entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
assert(Site:reached root start Y8W mid).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ Scan)].
unfold entry.
lazymatch type of A with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ Here(dec_run(strlit "nd")One _ p s _ Read eq_refl))as H1 end.
lazymatch type of B with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H1(dec_run(strlit "k")One _ p _ _ Tag eq_refl))as H2 end.
lazymatch type of D with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))p _(ValWord(n2w 0))eq_refl eq_refl))as H3 end.
eapply reached_child;[exact H3|apply dec_run;reflexivity]. }
pose proof(YbI3 entry mid sp q rest C Initial Scan)as Mid.
destruct(Ycdx entry mid last hp fp sp q rest floor Lower C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid last)Choice)as(next&after&Final&Move&Older).
exists next,after;split;[repeat(apply YbI6;[discriminate|]);exact Final|exact(conj Move Older)].
Qed.
End QaSY.
Module QaSZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import Qdd QQ QT Qlx QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import Qgn.
Import asm.
Import Qao Qbb Qlx Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal QnC.
Import Qas QaSX QaSY QaSV Qoz QaDQ QdM Qdd QaS.
Import panProps.
Theorem Yce0 {F} root(start s t:state 64 F)floor sp frames:reached root start fill_encoding_loop s ->mapped s ->Y7 s ->YaK floor(globals s) ->Yk4 s sp frames ->Ycdy root start floor ->evaluate(fill_encoding_loop,s)=(None,t) ->forall a,Ycdw floor a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames Same At M Arena Floor Packed Finish E.
change(evaluate(While(Cmp asm.NotEqual(Var Local Ybv)(panLang.Const(n2w 0)))Yiw,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as<-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Row:reached root start Yiw(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption]).
destruct(evaluate(Yiw,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(YfQ Yiw eq_refl _ _ _ Run)as Bad;destruct r;contradiction||discriminate E. }
destruct frames as[|q rest].
{ destruct Packed as(_&_&Top&_);cbn[eval]in G;rewrite Top in G;injection G as<-;contradiction Nz;reflexivity. }
destruct(Ycdz root start(dec_clock s)u sp q rest floor Row(proj1 M)Arena Packed Floor Finish Run)as(next&after&Live&Move&Old).
assert(U:mapped u)by(exact(YI _(dec_clock s)_ _ Run M)).
assert(Au:Y7 u)by(exact(YbGk(dec_clock s)u None M Arena Run Logic.I)).
assert(Fu:YaK floor(globals u))by(exact(Yql _(Ytj floor)_(Ybi0 floor)Yiw(proj1 walk_arenas_checked)(dec_clock s)u None M Floor Run Logic.I)).
assert(Next:reached root start fill_encoding_loop u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|exact Nz|exact Tick|exact Run|left;reflexivity]]).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in*;lia).
intros a Bound;rewrite(IH(clock u)Short u t next after eq_refl Next U Au Fu Live Finish E a Bound);apply Old;exact Bound.
Qed.
End QaSZ.
Module QaSa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qbq Qf1.
Import QaX QAd QaS QcG QQ QbJ QaT.
Import SourceSemantics.
Import Qdd Qbq.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y QaOX.
Import QaDQ Qoz Qke Qdd ProtectedGlobal Qa2.
Definition Yce1 f:=walk_helpers f||bool_decide(f=strlit "scratch_mark" \/f=strlit "scratch_release").
Lemma Yce2:arena_check Yce1(Yh guestFn__node_rlp_fill)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yce3 {F} low:@Yta(YaK low)F Yce1.
Proof.
intros f Checked;unfold Yce1 in Checked;apply Bool.orb_true_iff in Checked;destruct Checked as[Walk|Scratch];[exact(Ybi0 low f Walk)|].
apply bool_decide_spec in Scratch;destruct Scratch as[->| ->];intros vs pc ls rt L s t value M(hp&Hp&B)Run;exists hp;split;[|exact B| |exact B].
- assert(Fn:FLOOKUP Yi(strlit "scratch_mark")=Some([],(Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(YbP _ _(YbL(strlit "heap_ptr")1)(Yh guestFn_scratch_mark)eq_refl(set_locals ls s)t _(proj1 M)Run);exact Hp.
- assert(Fn:FLOOKUP Yi(strlit "scratch_release")=Some([(strlit "m",One)],(Yh guestFn_scratch_release,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(YbP _ _(YbL(strlit "heap_ptr")1)(Yh guestFn_scratch_release)eq_refl(set_locals ls s)t _(proj1 M)Run);exact Hp.
Qed.
Theorem Yce4 {F}(s t:state 64 F)hdr ret:mapped s ->YcVi s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->Ycz t hdr ->YcVi t hdr.
Proof.
intros M(hp&Hp&Low&Fit& (St&Pad&A&P&H&H2) &T)E Tab.
assert(Floor:YaK(w2n hdr)(globals s))by(exists hp;auto).
destruct(Yql _(Ytj _)_(Yce3 _)_ Yce2 s t _ M Floor E Logic.I)as(next&Next&L&Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|split;[|exact Tab]]]].
split;[|split;[|auto]].
- rewrite(YbP _ _(YbL(strlit "keccak_st")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact St.
- rewrite(YbP _ _(YbL(strlit "keccak_pad")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact Pad.
Qed.
End QaSa.
Module QaSb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qan Qcm QaP QeT Qaa.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd Qan QbJ QaT.
Import SourceSemantics.
Import QeT.
Local Opaque guestAst Yi evaluate.
Import QPO QyZ QaDL Qqd QaSX.
Lemma Yce5 {F}(s:state 64 F)live kinds node child:holds(Yk8 kinds live)(memory s) ->live node ->child<>n2w 0 ->Ybhi(memory s)node child ->live child.
Proof.
intros G In Nz[[T C]|(T&i&Bound&C)];destruct(G node In)as(Tag&Edges);rewrite T in Tag;destruct(kinds node);try discriminate Tag.
- cbn[YDD]in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
- specialize(Edges i Bound);unfold YkV in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
Qed.
Theorem Yce6 {F}(s:state 64 F)h hp(hdr:word 64)live kinds node a value:Ydo s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n Yy ->Yb5 s Yc2 Yc1 YG -> (Ycdw(w2n hdr)a \/w2n Yy<=w2n a) ->Ybhj s node(Yi6 a value).
Proof.
intros(o&d&sec&Heap&_&_&Floor&_&_&High&_&Blocks&Graph&_)In Low Fit(St&Pad&Al&Ap&Rs&Rp)Region.
assert(Above:w2n YG<=w2n a)by(destruct Region as[[A B]|A];[exact A|change(2701132496<=w2n a);change(2952790016<=w2n a)in A;lia]).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds&_);specialize(Bounds n Member);specialize(High n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
unfold Ycdw in Region;subst a;rewrite Yo in Region by(pose proof(w2n_lt hp);lia).
destruct Region as[[_ Gap]|Gap];lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;rewrite Heap in P;injection P as<-;intros x Eq;change(x=a)in Eq;subst x;destruct Region as[[_ H]|H];[left;lia|right;exact H].
- intros _ st pad S P;rewrite St in S;injection S as<-;rewrite Pad in P;injection P as<-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold Yn5 in Over;lia.
- intros child C(Nz&_);intro Eq;apply(Away child(Yce5 s live kinds node child Graph In Nz C)24 ltac:(lia));symmetry;exact Eq.
Qed.
End QaSb.
Module QaSc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qan Qcm QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd Qan QQ QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QPO QyZ QaDL QaSX QaSb Qaz QnC Qa8L Qrm.
Lemma Yce7 m low frames:packed_rlp_links m low frames ->forall p,In p frames ->low<=w2n p.
Proof.
revert low;induction frames as[|q rest IH];intros low Links p Inside;[contradiction|].
destruct Links as(Base&_&_&Tail);destruct Inside as[<-|In];[exact Base|pose proof(IH _ Tail p In);lia].
Qed.
Theorem Yce8 {F}(s t:state 64 F)h hp(hdr:word 64)live kinds node sp q rest:mapped s ->Yk4 s sp(q::rest) ->Ya s(strlit "nd")node ->Ydo s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n Yy ->Yb5 s Yc2 Yc1 YG ->YJI s q node ->evaluate(YzY,s)=(None,t) ->forall a,In a(q::rest) \/Ycdw(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M(_&Low&Top&Links)Nd Pool InN Below Fit Scratch Data E a Region.
change(Ya s(strlit "top")q)in Top.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Fr:Ya en(strlit "fr")q)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya en(strlit "node")node)by reflexivity.
assert(P:Ybhj en node(Yi6 a(memory s a))).
{ apply(Yce6 en h hp hdr live kinds node a(memory s a)Pool InN Below Fit Scratch).
destruct Region as[Member|T];[right;pose proof(Yce7 _ _ _ Links a Member);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia|left;exact T]. }
exact(Ybhk en mid node q(Yi6 a(memory s a))rv M Fr N Data P eq_refl Run).
Qed.
End QaSc.
Module QaSd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qas Qf1.
Import QaX QAd QcG QQ QbJ QaT Qac.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QyZ Qae QnV Q0y QaOX.
Import Qke ProtectedGlobal Qa2.
Import QaSW QaSY QaSZ QaSV QaSa QnC Qas.
Theorem Yce9 {F}(start s t:state 64 F)hp node hdr ret:mapped start ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)s ->Y7 s ->Yn s hp ->Ya s(strlit "node")node ->w2n hdr<=w2n hp ->YcVi s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) -> (forall head fr,reached(Yh guestFn__node_rlp_fill)s fill_encoding_loop head ->Yk4 head fr[fr] ->memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->Ycdy fill_encoding_loop head(w2n hdr)) ->YcVi t hdr.
Proof.
intros M At A Hp Node Low Layout Run Finish.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ycdv(Yh guestFn__node_rlp_fill)s s t node hp ret Ms A Hp Node(reached_root _ _)Run)as(fr&head&post&Hit&Walk&Packed&Child&Older&Exit&Arenas& (next&Ptr&Floor&Cap)).
pose proof(Yce0 fill_encoding_loop head head post(w2n hdr)fr[fr] (reached_root _ _) (path_mapped _ _ _ _ Ms Hit)Arenas ltac:(exists next;split;[exact Ptr|lia])Packed(Finish head fr Hit Packed Child Older)Walk)as Keep.
apply(Yce4 s t hdr ret Ms Layout Run);destruct Layout as(base&_&_&_&_&Tab).
apply(Yqe s t hdr hdr Tab(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
- exact(YbP _ _(YbL(strlit "bs")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 Ms)Run).
- intros a Above Below;rewrite Exit,Keep by exact(conj Above Below);apply Older;lia.
Qed.
End QaSd.
Module QaSe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QY QQ QbJ QaT Qac.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QPO QyZ Qae QnV Q0y QaOX.
Import QaOb Qke ProtectedGlobal.
Import QaSV QnC Qa8P QtB QoH Qcj Qai QaSc QaSd Qa8L Qrm.
Definition YceA {F}(start:state 64 F)h(hdr:word 64)lo:=forall s hp live kinds node,reached QG.entry_call start(Yh guestFn__node_rlp_fill)s ->lo<=clock s ->Ydo s h hp live kinds ->live node ->Ya s(strlit "node")node ->memory s(node+n2w 8)%w=Word(n2w 0) ->YcVi s hdr ->forall z rv,evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return rv),z) ->forall head fr,reached(Yh guestFn__node_rlp_fill)s fill_encoding_loop head ->Yk4 head fr[fr] ->memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->forall u sp q rest popped mid,reached fill_encoding_loop head Y8W u ->Yk4 u sp(q::rest) ->reached Y8W u YU8 u ->evaluate(YU8,u)=(None,popped) ->evaluate(YzY,u)=(None,mid) ->exists hp' local_live local_kinds nd,Ydo u h hp' local_live local_kinds/\local_live nd/\Ya u(strlit "nd")nd/\w2n hp'<=w2n Yy/\YJI u q nd.
Theorem YceB {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YceA start h hdr lower ->forall en,lower<=clock en ->YcVo start h hdr en.
Proof.
intros M Base Low Prior Saved Inputs en Time z hp live kinds node rv At Pool In Nd Miss Layout E.
assert(Heap:Yn en hp)by(destruct Pool as(o&d&sec&P&_);exact P).
assert(Floor:w2n hdr<=w2n hp)by(destruct Pool as(o&d&sec&_&_&_&R&_);lia).
apply(Yce9 start en z hp node hdr rv M At(Yma start en(Yh guestFn__node_rlp_fill)lower M Base Prior Saved eq_refl At Time)Heap Nd Floor Layout E).
intros head fr Hit Packed Child Older u sp q rest Site Stack popped Actual Pop mid Run a Region.
destruct(Inputs en hp live kinds node At Time Pool In Nd Miss Layout z rv E head fr Hit Packed Child Older u sp q rest popped mid Site Stack Actual Pop Run)as(next&lv&kd&nd&Pu&Member&N&Fit&Data).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Hit Site))as Global.
exact(Yce8 u mid h next hdr lv kd nd sp q rest(path_mapped _ _ _ _ M Global)Stack N Pu Member Low Fit(YbeF start u Y8W M Base eq_refl Global)Data Run a Region).
Qed.
End QaSe.
Module QaSf.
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh4 Qae Qad QaO.
Import QaSF QaS4 QaIo QcZ QdM.
Lemma YceC {F}(s:state 64 F)j n:j<=n ->n<=2^32 ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->eval s(Yc7o "nwd")=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I Nn;cbn[Yc7o loc eval];rewrite I,Nn;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold Ye6 in*;change(INT_MIN 64)with 9223372036854775808 in*;change(2^32)with 4294967296 in Cap;rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in*by lia.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64))), (N.ltb_spec j n);try reflexivity;lia.
Qed.
Theorem YceD {F}(s t:state 64 F)base hp j n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n base+n*16<=w2n hp ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->n<=2^32 ->Yccj s base n j(w2n hp) ->evaluate(YccQ,s)=(None,t) ->exists top,Yn t top/\w2n hp<=w2n top<=w2n Yy/\Yccj t base n n(w2n top) /\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j M H Cap Room Arr I Nn Le Bound Prefix Run.
change(evaluate(While(Yc7o "nwd")YccU,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YceC s j n Le Bound I Nn)in Run.
destruct(j<?n)eqn:Cmp.
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;injection Run as<-;apply N.ltb_ge in Cmp;assert(j=n)by lia;subst j.
exists hp;split;[exact H|split;[lia|split;[exact Prefix|auto]]]. }
apply N.ltb_lt in Cmp;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YccU,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ YccU eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Yccl(dec_clock s)z hp base j n M H Cap Room Arr I Cmp Prefix Step)as(Pz&G&Grow&Limit&Iz&Older).
set(next:=Yac hp(n2w 64))in*.
assert(Hz:Yn z next)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Nz:Ya z(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybf(strlit "nwd")YccU eq_refl _ _ _ Step Logic.I);exact Nn).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1) (YI _ _ _ _ Step M)Hz Limit ltac:(lia)Az Iz Nz ltac:(lia)Bound Pz Run)as(top&Ht&Limits&Pt&Keys&Low).
exists top;split;[exact Ht|split;[lia|split;[exact Pt|split]]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a Old;exact(eq_trans(Low a Old)(Older a Old)).
Qed.
End QaSf.
Module QaSg.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh4 Qae Qad.
Import QaSE QaSF QaS4 QaIo QdM.
Theorem YceE {F}(s t:state 64 F)base hp j:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n base<=w2n hp ->j<=w2n hp ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->evaluate(YccQ,s)=(None,t) ->exists top,Yn t top/\w2n hp<=w2n top<=w2n Yy/\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j M H Cap Low J Arr I Run.
change(evaluate(While(Yc7o "nwd")YccU,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s(Yc7o "nwd"))as[[[w]| |]|];try discriminate Run.
destruct(negb _);[|injection Run as<-;exists hp;split;[exact H|split;[lia|auto]]].
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YccU,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ YccU eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ycch(dec_clock s)z hp base(n2w j)M H Cap Arr I Step)as(size&Size&G&Grow&Limit&Iz&_&_&Older).
rewrite word_add_n2w in Iz;rewrite word_mul_n2w in Older;fold(Ycci base j)in Older.
assert(Fit:w2n base+(j+1)*16<dimword 64)by(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Ycck base(j+1)j ltac:(lia)Fit)as(A&B).
set(next:=Yac hp(n2w 64))in*.
assert(Hz:Yn z next)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;exact Arr).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1) (YI _ _ _ _ Step M)Hz Limit ltac:(lia)ltac:(lia)Az Iz Run)as(top&Ht&Limits&Keys&Before).
exists top;split;[exact Ht|split;[lia|split]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a Old;rewrite Before by exact Old;apply Older;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End QaSg.
Module QaSh.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qad QaO QaS4 QUo Qac QhB QaS QbJ QcG QJ QdM Qaz QaSg.
Theorem YceF {F}(s t:state 64 F)hdr wd ret:mapped s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->evaluate(Yxx,s)=(Some(panSem.Return ret),t) ->exists base top count u last,reached Yxx s YM2 u/\ evaluate(YM2,u)=(Some(panSem.Return ret),last) /\ eval s(Ykf(strlit "pl")56)=Some(ValWord count) /\ FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\Ya u(strlit "nwd")count/\Ya u(strlit "wr")wd/\ Yn u top/\w2n hdr<=w2n base<=w2n top/\w2n top<=w2n Yy/\ (Ycz s hdr ->Ycz u hdr).
Proof.
intros M Floor D Run.
destruct(YccS s t hdr wd ret M Floor D Run)as(n&base&hp&head&last&Hit&Phase&Val&I&Nn&W&Array&Hp&Low&Room&Cap&Table).
change(evaluate(Seq YccQ YM2,head)=(Some(panSem.Return ret),last))in Phase.
destruct(Qaz.YdE YccQ _ head last ret(fun x y v X=>YfQ YccQ eq_refl x y _ X)Phase)as(u&Loop&Tail).
destruct(YceE head u base hp 0(path_mapped _ _ _ _ M Hit)Hp Cap ltac:(lia)ltac:(lia)Array I Loop)as(top&Ht&TRange&Keys&Older).
exists base,top,n,u,last;split;[eapply reached_child;[exact Hit|apply seq_right_run;exact Loop]|split;[exact Tail|split;[exact Val|split]]].
- rewrite Keys by discriminate;exact Array.
- assert(Nu:Ya u(strlit "nwd")n)by(unfold Ya;rewrite(Ybf(strlit "nwd")YccQ eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Wu:Ya u(strlit "wr")wd)by(unfold Ya;rewrite(Ybf(strlit "wr")YccQ eq_refl _ _ _ Loop Logic.I);exact W).
split;[exact Nu|split;[exact Wu|split;[exact Ht|split;[lia|split;[lia|]]]]].
intro Tab;apply(Yqe head u hdr hdr(Table Tab)(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Loop))|intros a _ H;apply Older;lia].
Qed.
End QaSh.
Module QaSi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QY QaS QcG QQ QbJ Qaw QaT Qah Qac.
Import SourceSemantics.
Import QUo QaD.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qdk Qaz Qai Qak QaS1 QaS2 QhB Qgq QaS5 Qh4 QaSh QaSe.
Theorem YceG input ctxt s0 k s t hdr wd ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yxx s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->evaluate(Yxx,s)=(Some(panSem.Return ret),t) ->exists u last,reached Yxx s YLi u/\evaluate(YLi,u)=(Some(panSem.Return ret),last) /\ YaK(w2n hdr)(globals u) /\(Ycz s hdr -> (eval s(Ykf(strlit "pl")56)=Some(ValWord(n2w 0)) ->Ycz u hdr) /\ (forall lower,lower<=clock t ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall h,w2n hdr<=w2n h ->YceA start h hdr lower) ->Ycz u hdr)).
Proof.
intros D start At Floor W Low Fit E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YceF s t hdr wd ret(path_mapped _ _ _ _ M At)Floor W E)as(base&top&n&b&last&Hit&Phase&Count&Arr&Nn&Wb&Hp&Before&Limit&Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaE(Call(Some(None,None))(strlit "build_mpt_indexed")args)YLi b last ret eq_refl Phase)as(u&Call&Tail).
assert(Next:reached Yxx s YLi u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(Yw5 _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaK(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(YccD b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
intro Tab;specialize(Table Tab);split.
- intro Empty;rewrite Empty in Count;injection Count as<-.
exact(YccT b u(Var Global(strlit "wd_rlp_slices"))(Var Local(strlit "nwd"))(Var Local(strlit "wr"))wd hdr Mb Credit Table Nn Wb Low Fit Call).
- intros lower Cut Prior Saved Fill.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
eapply(YccE input ctxt s0 k entry mid hdr wd lower rv D Enter Prior Saved(fun h L=>YceB start h hdr lower M(Yab _ _ _ D)L Prior Saved(Fill h L))Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QaSi.
Module QaSj.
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad Qae QaSG QdM QaO9.
Theorem YceH {F}(s t:state 64 F)base hp j n:mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->n<=j<=5 ->Yn s hp ->w2n hp<=w2n Yy ->w2n base+80<=w2n hp ->Yccm s base n(w2n hp) ->evaluate(YcUu,s)=(None,t) ->exists top count,count<=5/\Ya t(strlit "arr")base/\Ya t(strlit "n")(n2w count) /\Yn t top/\ w2n hp<=w2n top<=w2n Yy/\Yccm t base count(w2n top) /\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j n;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j n M Arr I Nn B H Cap Room Prefix Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 5)):exp 64).
change(evaluate(While g YcUv,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On.
2:{ injection Run as<-;exists hp,n;split;[lia|split;[exact Arr|split;[exact Nn|split;[exact H|split;[lia|split;[exact Prefix|auto]]]]]]. }
assert(Lt:j<5).
{ destruct(N.eq_dec j 5)as[->|Ne];[|lia].
unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as<-;discriminate On. }
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YcUv,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ YcUv eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Yccn(dec_clock s)z base hp n M Arr Nn ltac:(lia)H Cap Room Prefix Step)as(next&c&Len&Nz&Pz&Hz&Lz&Keys&Older).
pose proof(YpR(strlit "i")YcUv 1(proj2 request_counter_checks)(dec_clock s)(n2w j)I)as Iz.
rewrite Step in Iz;change(Ya z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
pose proof(YpR(strlit "arr")YcUv 0 eq_refl(dec_clock s)base Arr)as Az.
rewrite Step in Az;change(Ya z(strlit "arr")(base+n2w 0)%w)in Az;rewrite(proj1 WORD_ADD_0)in Az.
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1)c(YI _ _ _ _ Step M)Az Iz Nz ltac:(lia)Hz ltac:(lia)ltac:(lia)Pz Run)as(top&count&Bound&At_&Nt&Ht&Range&Pt&Kg&L).
exists top,count;split;[exact Bound|split;[exact At_|split;[exact Nt|split;[exact Ht|split;[lia|split;[exact Pt|split]]]]]].
- intros key K;exact(eq_trans(Kg key K)(Keys key K)).
- intros a Low;exact(eq_trans(L a Low)(Older a Low)).
Qed.
End QaSj.
Module QaSk.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO9 QaSB Qad Qae Qa1 QdM Qaz QaSj QaSG.
Theorem YceI {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_encode_execution_requests,s)=(Some(panSem.Return ret),t) ->exists n top,n<=5/\ret=panSem.RStruct[ValWord hp;ValWord(n2w n)] /\Yn t top/\w2n hp+80<=w2n top<=w2n Yy/\ Yccm t hp n(w2n top) /\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap E.
destruct(Yccd s t(strlit "arr") (Panop Mul[Const(n2w 5);Const(n2w 16)])YcUt 80 hp ret M H Cap ltac:(vm_compute;reflexivity)eq_refl E)as(b&last&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(z&f& [= <-] &Body2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body2)as(z&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qaz.YdE YcUu _ head fin ret(fun x y v X=>YfQ YcUu eq_refl x y _ X)Phase)as(u&Loop&Ret).
assert(N0:Ya head(strlit "n")(n2w 0))by reflexivity.
assert(A0:Ya head(strlit "arr")hp).
{ unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;reflexivity. }
assert(Prefix:Yccm head hp 0(w2n(Yac hp(n2w 80))))by(intros a Lt;lia).
destruct(YceH head u hp(Yac hp(n2w 80))0 0 Mb A0 eq_refl N0 ltac:(lia)Hb Limit Room Prefix Loop)as(top&n&Bound&A&Nu&Hu&Bounds&Pu&Keys&Older).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval OPT_MMAP]in Ret;rewrite A,Nu in Ret;injection Ret as<- <-.
exists n,top;split;[exact Bound|split;[reflexivity|split;[unfold Yn;rewrite Gt;exact Hu|split;[lia|split]]]].
- unfold Yccm;rewrite Mt;exact Pu.
- split.
+intros key K;rewrite Gt;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Keys by exact K;change(FLOOKUP(globals b)key=FLOOKUP(globals s)key);rewrite Gb,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
+intros a Low;rewrite Mt;change(memory u a=memory s a);rewrite Older by exact Low;exact(f_equal(fun m=>m a)Mem).
Qed.
End QaSk.
Module QaSl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaS QcG QQ QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y QMc Qak Qae Qgq Qh4 QaSk QaSG.
Definition after_request_encoding:=match YLi with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YceJ {F}(s t:state 64 F)hdr ret:mapped s ->YaK(w2n hdr)(globals s) ->evaluate(YLi,s)=(Some(panSem.Return ret),t) ->exists base top n u last,reached YLi s after_request_encoding u/\ evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5/\ FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\ Yn u top/\w2n hdr<=w2n base/\w2n base+80<=w2n top<=w2n Yy/\Yccm u base n(w2n top) /\ (forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\ (Ycz s hdr ->Ycz u hdr).
Proof.
intros M(base&Hp&Low&Limit)E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YceI en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros T;apply(Yqe s u hdr hdr T(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Call))|intros a _ B;apply Older;lia].
Qed.
End QaSl.
Module Qh5.
Import QUo QaSO.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qc8 QaIo QaST QhY Qec QaN QgU QJ QaNy Qis Qh1 QZ.
Example header_payload_slot_checked:byte_spine_slot YccH(strlit "pl")YcU7=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YceK {F}(s pre:state 64 F)si pl:mapped s ->Ya s(strlit "si")si ->memory s si=Word pl ->reached Ygh s indexed_transactions pre ->Ya pre(strlit "pl")pl.
Proof.
intros M Si Obj Site;destruct header_trie_single_site as(Closed&Spine).
pose proof(YV2 YccH YccK Closed Ygh Spine s pre indexed_transactions(proj1 M)Site eq_refl)as Path.
change(caller_path YccH indexed_transactions pre(Dec(strlit "pl")One(Ykf(strlit "si")0)YcU7)s)in Path.
inversion Path;subst.
lazymatch goal with Read:eval _ _=Some ?v,Tail:caller_path _ _ _ _ _|- _=>destruct(Yhi _ _ _ Read)as(w& ->);destruct(YMu _ _ _ _ Read)as(x&X&W);unfold Ya in X,Si;rewrite Si in X;injection X as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<-;unfold Ya;rewrite(Ycdh _ _ _ _ _ _ Tail header_payload_slot_checked);reflexivity end.
Qed.
End Qh5.
Module QhG.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo.
Import Parameters SourceSemantics.
Import QdV QaKr QaOD QcG QJ QG Qw2.
Local Opaque guestAst.
Definition YxY {F}(start:state 64 F)(hdr arr:word64):=w2n hdr<=w2n arr \/forall key,FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Theorem YceL input ctxt s0 k row hdr arr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yhf row ->Ycz row hdr ->YxY start hdr arr ->exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr.
Proof.
intros D start M Base At(bs&tab&Bs&_&_&B&T&_) [Before|Before].
- destruct(YcVD input ctxt s0 k row D At)as(key&b&K&G&Low);rewrite Bs in G;injection G as<-.
exists key;split;[exact K|lia].
- destruct(YcHb start row Yhf M Base eq_refl At)as(key&K&G&_).
exists key;split;[exact G|exact(Before key K)].
Qed.
End QhG.
Module QaSm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QqX.
Definition fill_encoding_loop:=match YDL with Seq p _=>p|_=>panLang.Skip end.
End QaSm.
Module QaSn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QqX QaSV QaSm.
End QaSn.
Module QaSo.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import alignment.
Import Parameters SourceSemantics.
Import Qf8 QyZ QaP Qqd QaKJ QaCj Qcm.
Definition indexed_cache_nodes(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=fun a=>exists n,live n/\a=(n+n2w 16)%w;holds:=fun m=>forall n,live n ->aligned 3 n/\ordinaryDomain(n+n2w 16)%w/\w2n(theWord(m(n+n2w 16)%w))<=heapEnd|}.
intros m m' W H n In;destruct(H n In)as(Al&D&Size);split;[exact Al|split;[exact D|rewrite W;[exact Size|exists n;auto]]].
Defined.
Lemma YkH k:32<=YcX k.
Proof. destruct k;cbn[YcX];lia. Qed.
Theorem indexed_branch_input {F}(s:state 64 F)h hp kinds live node:mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->(forall n,live n ->w2n h+16<=w2n n) ->Yjl(w2n hp)live kinds ->holds(Yk8 kinds live)(memory s) ->holds(YR2 h kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->live node ->kinds node=branch_block ->(forall i,i<16 ->YkV(memory s)node i<>node) ->Yb5 s Yc2 Yc1 YG ->YbKD s node hp Yc2 Yc1.
Proof.
intros M Low Cap High(Fit&Apart)Graph Values Cache In K NotSelf(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edges);rewrite K in Tag,Edges;cbn[YDD]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w/\ordinaryDomain(node+n2w 168)%w/\YmE h(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_&_&Length&Value).
assert(Geo:forall c,live c ->32<=YcX(kinds c) /\w2n c+YcX(kinds c)<=w2n hp/\w2n h+16<=w2n c)by(intros c H;auto using YkH).
destruct(Geo node In)as(_&Size&Above);rewrite K in Size;cbn[YcX]in Size.
pose proof(Cache node In)as(Al&_).
apply(YcDM s(fun c=>live c/\c<>node)node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom&VL&VH);split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|left;lia]]].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+intros c(Ic&Ne);destruct(Geo c Ic)as(Min&FitC&Hi);destruct(Cache c Ic)as(_&Dom&Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_&_&VH);left;lia.
+intros c d(Ic&_) (Id&_);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold YbeB;lia].
Qed.
End QaSo.
Module QaSp.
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
Import QN QT QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import alignment.
Import Parameters SourceSemantics.
Import QaSo QyZ QaP Qa8z QaDF Qcm QFQ.
Theorem indexed_extension_input {F}(s:state 64 F)(h hp:word64)kinds live node child:mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->(forall n,live n ->w2n h+16<=w2n n) ->Yjl(w2n hp)live kinds ->holds(Yk8 kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->live node ->kinds node=extension_block ->memory s(node+n2w 48)%w=Word child ->child<>n2w 0 ->child<>node ->Yb5 s Yc2 Yc1 YG ->YbK6 s node hp Yc2 Yc1.
Proof.
intros M Low Cap High(Fit&Apart)Graph Cache In K Ptr Non Ne(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edge);rewrite K in Tag,Edge;cbn[YDD]in Edge;rewrite Ptr in Edge.
assert(Ic:live child)by(destruct Edge as[Z|I];[contradiction|exact I]).
destruct(Cache node In)as(Al&_);destruct(Cache child Ic)as(_&Dom&Len).
assert(T:memory s node=Word(n2w 2))by(destruct(memory s node)as[w];change(w=n2w 2)in Tag;rewrite Tag;reflexivity).
pose proof(Fit node In)as Fn;rewrite K in Fn;cbn[YcX]in Fn.
pose proof(Fit child Ic)as Fc;pose proof(YkH(kinds child))as Min;pose proof(High node In)as N;pose proof(High child Ic)as Ch.
apply(YbhX s node child hp Yc2 Yc1).
- unfold YbhW;split;[exact Cap|split;[exact Fn|split;[lia|split]]].
+destruct(Apart child node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X].
+repeat split;try assumption;lia.
- exact T.
- exact Ptr.
- rewrite(proj2 M);apply Y5l.
+rewrite Yo by(pose proof(w2n_lt hp);lia);change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia.
+rewrite Yo by(pose proof(w2n_lt hp);lia);change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Cap;lia.
+apply aligned_iff;rewrite Yo by(pose proof(w2n_lt hp);lia);apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+48)mod 8=0);lia.
- exact Dom.
- exact Len.
Qed.
End QaSp.
