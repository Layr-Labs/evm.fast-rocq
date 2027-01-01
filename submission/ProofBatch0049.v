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
Module QaR4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz QQc QaLP Qa7S QfL QaQ5 QaPZ.
Theorem YcaU {F}(start s t:state 64 F)h hp live kinds nib pl child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YYA s ->Ydq s h hp live kinds ->Yek s h hp live kinds nib pl ->live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->evaluate(YYA,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YHB s t h hp live kinds r k.
Proof.
intros M B At Pool Buf Valid X Y Z E.
let p:=eval hnf in YYA in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YHB s t h hp live kinds r k).
{ intro R;destruct(Yml s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exists child,(kinds child);split;[reflexivity|exists hp,live,kinds;split;[exact Pool|split;[exact Valid|auto 6]]] . }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb9K s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
destruct(YcYk start s t h hp live kinds _ _ _ nib pl child ret M B Side Pool Buf(or_intror Valid)X Y Z Tail)as(R&P);exists hp,extension_block;auto.
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
End QaR4.
Module QaR5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz QQc QJP QaKO QaMB QaLQ QaLP Qdb QaMD QaR4 QaPZ.
Theorem YcaV {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJX s ->Ydq s h hp live kinds ->Yek s h hp live kinds ek el ->Yek s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->evaluate(YcJX,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YHB s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 E.
let p:=eval hnf in YcJX in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es YYA,s)=(Some(panSem.Return ret),t))in E.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(Yg4 _ _ _ P)as(oldp& ->);destruct(Yg4 _ _ _ Sz)as(oldsz& ->).
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcL4 en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(Y87 s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:YcL4 en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(Y87 s h hp live kinds rk rl pl Incoming B2)]]]]. }
destruct(YcL7 start en z h hp live kinds val M B Enter Pool F1 F2 Run)as(-> &next&more&ks&Post&Live&ChildKind&Grow&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
destruct(YcaU start after u h next more ks ek pl hp ret M B Site Post(Keep ek pl(YcLB s h hp live kinds ek el pl Old B1))Live X Y Z End)as(r&k&R&nh&final&tags&Pf&Member&Kr&Grow2&Keep2).
exists r,k;split;[exact R|exists nh,final,tags;split;[exact Pf|split;[exact Member|split;[exact Kr|split]]]].
- intros n In;destruct(Grow n In)as(V1&K1);destruct(Grow2 n V1)as(V2&K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End QaR5.
Module QaR6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qsd Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz QQc QJP QaME Qa6I Qa6H QaMF QaR5 QaPZ.
Theorem YcaW {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y1T s ->Ydq s h hp live kinds ->Yek s h hp live kinds ek el ->Yek s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Y1T,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YHB s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL E.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YJ _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPI(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6I.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb1N en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YRe s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&K).
assert(Params:Ya after(strlit "ek")ek/\Ya after(strlit "el")el/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Params as(X&Y&U&V0&Z&P0&L0).
destruct(YcaV start after u h hp live kinds ek el rk rl pl ptr size ret M B Site(P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 End)as(r&kind&R&nh&more&ks&Pf&In&Kind&Grow&Keep).
exists r,kind;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]]]].
Qed.
End QaR6.
Module QaR7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP Qaa.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz QWl Q66 Q4V QQc QaM4.
Theorem YcaX {F}(s t:state 64 F)h hp live kinds node offsets p outcome:Ydq s h hp live kinds ->live node -> (forall off,List.In off offsets ->off+8<=YcY(kinds node) /\(Yuj(kinds node) ->off<>32/\off<>40)) ->evaluate(p,s)=(outcome,t) ->globals t=globals s ->holds(Ylb kinds live)(memory t) ->YvZ(YcKr node offsets)(memory s)(memory t) ->Ydq t h hp live kinds/\forall k l,Yek s h hp live kinds k l ->Yek t h hp live kinds k l.
Proof.
intros(out&dst&sec&P&O&D&Room&Low&Idx&Above&Sec&Blocks&Graph&Paths&Keys)In Off Run G Post W.
pose proof(w2n_lt hp)as Lim.
assert(InNode:forall a,YcKr node offsets a ->YwV live kinds a).
{ intros a(i&I& ->);destruct(Off i I)as(Size&Safe);exact(proj1(YcK1 live kinds(w2n hp)node i ltac:(lia)Blocks In Size Safe)). }
split.
- destruct(YcKs s t(w2n hp)(w2n h+16)kinds live node offsets p outcome ltac:(lia)Blocks In Off Paths Keys Run W)as(New&High).
exists out,dst,sec;rewrite G;split;[exact P|split;[exact O|split;[exact D|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj New High)))].
rewrite W;[exact Sec|intro Touch;destruct(InNode _ Touch)as(x&Ix&Le&_);specialize(Above x Ix);rewrite Yo in Le by lia;lia].
- intros k l((Slice&Disj) &Lower);split;[split;[|exact Disj]|exact Lower].
destruct Slice as[Zero|Data];[left;exact Zero|right].
apply(YcFU s t p outcome k l(w2n hp)(YcKr node offsets)Run Data W);intros a Byte Touch;exact(Disj a Byte(InNode a Touch)).
Qed.
End QaR7.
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
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz QaL0 QvG QaM4 QaR7 QaPZ QQc.
Theorem YcaY {F}(s t:state 64 F)h hp live kinds n ptr len ret:code s=Yi ->Ydq s h hp live kinds ->live n ->kinds n=leaf_block ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YPO,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\YHB s t h hp live kinds n leaf_block.
Proof.
intros C Pool In K Nd P L E;pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[YcY]in Fit.
destruct(YcIb s t(w2n hp)kinds live n ptr len ret C ltac:(lia)Blocks In K Graph Nd P L E)as(R&G&Post).
destruct(YcIc s t n ptr len ret C Nd P L E)as(_&_&Frame).
assert(Offs:forall off,List.In off[48;56] ->off+8<=YcY(kinds n) /\(Q4V.Yuj(kinds n) ->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:QaP.YvZ(YcKr n[48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(YcaX s t h hp live kinds n[48;56]YPO _ Pool In Offs E G Post W)as(Pt&Keep).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact In|split;[exact K|auto]]]].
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
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz Q4V QaLl QQc QaME QaMF QBA QaML QvG QaR6 QaR8 QaPZ.
Theorem YcaZ {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->Ydq s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yek s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YHB s t h hp live kinds r k.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&Paths&High).
pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w)as[ek]eqn:K;destruct(memory s(node+n2w 40)%w)as[el]eqn:L.
assert(Path:Yuj(kinds node))by(left;exact Kind).
assert(Old:Yek s h hp live kinds ek el)by(split;[eapply YcK8;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(Yxc s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(Yxc a node 40 el v Na L A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&P&Ln).
change(evaluate(Seq YPO Y1T,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YPO Y1T)en)in Site.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YPO,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-;exists node,leaf_block;exact(YcaY en mid h hp live kinds node ptr size ret C Pool In Kind Nd P Ln Probe).
- destruct(YcLU en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
destruct(YRe en mid h hp live kinds Mem G D BE)as(PoolAfter&KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Args:Ya mid(strlit "ek")ek/\Ya mid(strlit "el")el/\Ya mid(strlit "rk")rk/\Ya mid(strlit "rl")rl/\Ya mid(strlit "vptr")ptr/\Ya mid(strlit "vlen")size)by(unfold Ya;rewrite Loc;auto 7).
destruct Args as(X1&Y1&X2&Y2&V1&V2).
destruct(YcaW start mid z h hp live kinds ek el rk rl ptr size ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 Run)as(r&tag&R&nh&more&ks&Pf&Member&Kr&Grow&Keep).
exists r,tag;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]]]].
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
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB Qkd QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QgE QaB Qgb.
Import QaX QAn QbL Qzz QQc QRE Qgb Qa6F QQr Qtj QaR9 QaPZ QaMN.
Lemma Ycaa {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size:let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Ydq s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yek s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->evaluate(call,s)=(None,t) ->exists r tag,Ya t dst r/\YHB s t h hp live kinds r tag.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL E.
destruct(Yqm _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&L&Run& ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply YA6;exact E]]]. }
unfold args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "node")))with(FLOOKUP(locals s)(strlit "node"))in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd&K&Ln&P&Sz).
destruct(YcaZ start en z h hp live kinds node rk rl ptr size v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Run)as(r&tag& -> &Post).
exists r,tag;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Post].
Qed.
Theorem Ycab {F}(start s t:state 64 F)h hp live kinds node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yrb s ->Ydq s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yek s h hp live kinds(key+level)%w(len-level)%w ->YkE s key len level ptr size ->evaluate(Yrb,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\YHB s t h hp live kinds r tag/\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yrb in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym8 _ _ _ _ G)in E;destruct(YvS _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yxc s node 0(n2w 1)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya2 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcGm en x(n2w 1)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya2 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YcLW en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yri _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test))as Call.
assert(Args:YkE u key len level ptr size).
{ unfold YkE,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk&Ul&Ue&Uv&Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
destruct(Ycaa start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Choice)as(r&tag&R&nh&more&ks&Pf&Member&KindR&Grow&Bf).
exists r,tag;split;[apply Ycy;[discriminate|exact R]|split].
{ exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]. }
intros k w Kr Kk H;apply Ycy;[congruence|].
destruct(Yqm _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&fin&_&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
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
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB Qkd QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaB QaO Qgb.
Import QaX QAn QbL Qgb Qa6G QmT QdL QbB QaMN QcH QQc Qzz QaQy QaQo Q6T QaR3 QaRA QaPA QaMD.
Theorem Ycac {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydz s ->Ydq s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YYp live kinds slot ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcB s hdr ->evaluate(Ydz,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\path_returned_root t h root/\YcB t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvS _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya2 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya2 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkE en key len level ptr size)by(unfold en,YkE,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(Y87 s h hp live kinds key len level Buf Bound)as Suffix.
destruct(Ycab start en z h hp live kinds node key len level ptr size M Base Site Pool Member Kind Nz Nd Suffix Args Choice)as(r&tag&R& (nh&more&ks&Pz&Fresh&_&Grow&_) &Loc).
pose proof(YcX8 start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(YcaK z fin h nh more ks hdr slot r C Pz Tz Low(YcaS _ _ _ _ _ Grow Parent)(or_intror Fresh)Sl R Tail)as(Pf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybf(strlit "go")YUi eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply Ycy;[discriminate|]);exact Done|split;[repeat(apply Ycy;[discriminate|]);exact(Result _ Rs)|split;[apply Y2i;exists nh,more,ks;exact(conj Pf(or_intror(proj1(Grow root In))))|exact Tf]]].
Qed.
End QaRB.
Module QaRC.
Import QaOC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QgE Qgb.
Import QaX QAn QaN QbL Qzz QQc Qgv.
Import QaMF QaPa QaPb QaQy QaQo QaQm Qa6G QaFe QaR3.
Definition insertion_parent(live:word 64->Prop)(kinds:word 64->trie_block_kind)(root slot:word 64):=slot=n2w 0 \/(live root/\YYp live kinds slot).
Lemma Ycad live kinds more ks root slot: (forall n,live n ->more n/\ks n=kinds n) ->insertion_parent live kinds root slot ->insertion_parent more ks root slot.
Proof. intros Grow[Z|(In&S)];[left;exact Z|right;split;[exact(proj1(Grow root In))|eapply YcaS;eassumption]]. Qed.
Theorem Ycae(track:bool) {F}(s t:state 64 F)h hp live kinds hdr root slot r:code s=Yi ->Ydq s h hp live kinds ->(Yj9 track)s hdr ->w2n hdr<=w2n h ->insertion_parent live kinds root slot ->live r ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Ya s(strlit "r")r ->evaluate(YUi,s)=(None,t) ->exists pub,live pub/\Ya t(strlit "result")pub/\Ydq t h hp live kinds/\(Yj9 track)t hdr/\ (forall k l,Yek s h hp live kinds k l ->Yek t h hp live kinds k l) /\ (memory s slot=panSem.Word r \/slot=n2w 0 ->forall a,memory t a=memory s a) /\ forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next/\Ya t(strlit "node")child.
Proof.
intros C Pool T Low[->|(In&Par)]Live Sl R0 R E.
- destruct(YcZa s t r C Sl R E)as(Res&Mem&Gl&Sel);pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_).
destruct(YRe s t h hp live kinds Mem Gl D BE)as(Pt&Bt).
exists r;split;[exact Live|split;[exact Res|split;[exact(Pt Pool)|split;[apply((Y6X track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Bt|split;[intros;rewrite Mem;reflexivity|exact Sel]]]]]].
- destruct((YcaJ track)s t h hp live kinds hdr slot r C Pool T Low Par(or_intror Live)Sl R E)as(Pt&Tt&Buf&Root&Cell&Away&Sel).
exists root;split;[exact In|split;[exact(Root _ R0)|split;[exact Pt|split;[exact Tt|split;[exact Buf|split;[|exact Sel]]]]]].
intros[Before|Zero]a;[destruct(decide(a=slot))as[->|Ne];[congruence|exact(Away _ Ne)]|].
unfold Y43 in*;subst slot;pose proof E as Run;rewrite insertion_tail_shape in Run;destruct(Ya2 _ _ _ _ Run)as(u&Put&Rot).
unfold Y43 in Put;pose proof(branch_guard s _(n2w 0)(n2w 0)Sl)as G;rewrite(Yri _ _ _ _ G)in Put;rewrite(YMo _ _ _ _ _ R Put)in Rot;rewrite(YbuF _ _ Rot);reflexivity.
Qed.
Definition Ycaf {F} := @Ycae true F.
End QaRC.
Module QaRD.
Import QaOC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj Qgb.
Import QaX QAn QbL Qzz QQc Qgv.
Import QaMF QaPa QaPb QaFf QaLS QaLa Qaj QcZ Qa6J QaQo.
Theorem Ycag(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node:code s=Yi ->Ydq s h hp live kinds ->(Yj9 track)s hdr ->live node ->kinds node=extension_block ->Ya s(strlit "node")node ->evaluate(Yb1T,s)=(None,t) ->let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ydq t h hp live kinds/\(Yj9 track)t hdr/\(forall k l,Yek s h hp live kinds k l ->Yek t h hp live kinds k l) /\ Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\ YfI live child/\YYp live kinds slot/\memory t=memory s/\globals t=globals s.
Proof.
intros C Pool T In Kind N E slot child.
pose proof E as Setup;rewrite(proj1 checked_child_setups)in Setup.
destruct(YcJa false _ s t node slot N(Ybg s _ node(n2w 48)N)Setup)as(S&V).
destruct(YbuL false _ s t node N Setup)as(Mem&R&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj2(Graph node In))as Ch;rewrite Kind in Ch.
pose proof(Ygp no_reads(@YhH F)Yb1T eq_refl s t None C E)as Obs;pose proof(f_equal snd Obs:globals t=globals s)as Gl.
pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_);destruct(YRe s t h hp live kinds Mem Gl D BE)as(P&Buf).
split;[exact(P Pool)|split;[apply((Y6X track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Buf|split;[exact R|split;[exact(YcJo s t E)|split;[exact S|split;[exact V|split;[exact Ch|split;[exists node;split;[exact In|left;auto]|exact(conj Mem Gl)]]]]]]]]].
Qed.
Definition Ycah {F} := @Ycag true F.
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
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj Qgb.
Import QaX QAn QbL QX0 Qgb.
Import asm.
Import QaLb QJP QBA QX0 QAn QaLc QaPU QaM7 QaPZ QcH QdF QQc Qzz.
Definition Ycai {F}(start:state 64 F)h hdr:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,reached QG.entry_call start YcJq s ->Ydq s h hp live kinds ->live br ->kinds br=branch_block ->YfI live child ->Yek s h hp live kinds seg sl ->Yek s h hp live kinds rk rl ->YcB s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(YcJq,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\YHB s t h hp live kinds br branch_block/\YcB t hdr.
Theorem Ycaj {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->Ycai start h hdr ->reached QG.entry_call start YcJp s ->Ydq s h hp live kinds ->live node ->kinds node=extension_block ->Yek s h hp live kinds rk rl ->YcB s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(YcJp,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YHB s t h hp live kinds hp branch_block/\YcB t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(x&last&Read&_&At1&Run1& ->).
pose proof(Yxc s node 32 seg x N Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1)as(y&end2&Read2&_&At2&Run2& ->).
pose proof(Yxc a node 40 sl y Na Size Read2)as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
assert(Nb:Ya b(strlit "node")node)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2)as(z&end3&Read3&_&At3&Run3& ->).
destruct(memory s(node+n2w 48)%w)as[child]eqn:Cell;pose proof(Yxc b node 48 child z Nb Cell Read3)as ->.
set(c:=set_var(strlit "child")(ValWord child)b)in*.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ At3 Run3)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&Shape&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
pose proof(YJ _ _(proj1 M)_ _ At3)as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&H0&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YMN start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(YaGn en u hp val Code H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tu:YcB u hdr)by(apply(Yqi en u hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(YcKv start en u h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")hp/\Ya after(strlit "child")child/\Ya after(strlit "seg")seg/\Ya after(strlit "sl")sl/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size).
{ unfold after,c,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br&Ch&Se&Sl&K&L&Pf&Pt&Sz).
pose proof(YcXf s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(YfI live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(YfI live child)in Edge.
destruct(YcXn en u h hp live kinds _ branch_block Pool New Keep)as(nh&more&ks&Pu&BrLive&BrKind&Grow&Preserve).
assert(NewChild:YfI more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct(Suffix after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Tail)as(R& (endhp&finlive&finks&Pfin&Mem&Rkind&Grow2&Last) &Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Mem|split;[exact Rkind|split]]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2&K2);destruct(Grow2 n V2)as(V3&K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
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
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QaN QbL QRE Qgb.
Import QaLZ QaPZ QaQ4 QaOH Qzz QQc QcH.
Theorem Ycak {F}(start s t:state 64 F)h hp live kinds hdr seg pl br:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJn s ->Ydq s h hp live kinds ->Yek s h hp live kinds seg pl ->live br ->YcB s hdr ->w2n hdr<=w2n h ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->evaluate(YcJn,s)=(None,t) ->exists r k,Ya t(strlit "r")r/\YHB s t h hp live kinds r k/\YcB t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br E.
let p:=eval hnf in YcJn in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no)end.
change(evaluate(If test alloc direct,s)=(None,t))in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s test)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G))as Side.
destruct(negb _)eqn:T in Choice,Side.
- destruct(Yqm _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Enter:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YA6;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Se,Pl,Br in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")seg/\Ya en(strlit "nlen")pl/\Ya en(strlit "child")br).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N&L&C).
pose proof(YcVl start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(YcYi start en z h hp live kinds seg pl br v M B Enter Pool Buf N L C(or_intror In)Run)as(-> &Pz&Keep).
exists hp,extension_block;split;[reflexivity|split;[apply(YcXn s _ h hp live kinds _ extension_block Pool Pz);exact Keep|exact Tz]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t))in Choice.
rewrite(YMo _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[exists hp,live,kinds;auto 8|exact Tab]].
Qed.
End QaRF.
Module QaRG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaB QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaB Qgb.
Import QaX QAn QbL Qgb.
Import QaLY QaLZ.
Import asm.
Import QaLb QaRE QaRF QaPZ QaMD QaPU QQc QcH Qzz.
Theorem Ycal {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size:mapped start ->base_addr start=n2w sourceBase ->Ycai start h hdr ->reached QG.entry_call start YcJj s ->Ydq s h hp live kinds ->live node ->kinds node=extension_block ->Yek s h hp live kinds key len ->YcB s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->evaluate(YcJj,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\YHB s t h hp live kinds r tag/\YcB t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining E.
let p:=eval hnf in YcJj in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es YcJn,s)=(None,t))in E.
pose proof(YH1 _ _ _ _ _ s t E)as Tick.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&fin&Args&Look&Run&Wrap& ->).
assert(Call:QJ.entry_call s(strlit "_split_extension")es pc ls rt)by(exists vs;auto).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(YcJp,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "node")node/\Ya en(strlit "rk")(key+level)%w/\Ya en(strlit "rl")(len-level)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size/\Ya en(strlit "pl")pl).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd&Rk&Rl&Pt&Sz&Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct(Ycaj start en z h hp live kinds hdr node(key+level)%w(len-level)%w seg sl pl ptr size v M B Suffix Site Pool In Kind(Y87 s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Run)as(-> & (nh&more&ks&Pz&BrIn&BrK&Grow&Keep) &Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(End:reached QG.entry_call start YcJn after)by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW&PlW&BrW);pose proof(YcXf s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct(Ycak start after fin h nh more ks hdr seg pl hp M B End Pz(Keep _ _(YcLB s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Wrap)as(r&tag&R& (endhp&final&tags&Pfin&Mem&Kr&G2&K2) &Tfin).
exists r,tag;split;[apply Ycy;[discriminate|exact R]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Mem|split;[exact Kr|split]]]|exact Tfin]].
- intros n Hit;destruct(Grow n Hit)as(A1&Eq);destruct(G2 n A1)as(A2&Eq2);split;[exact A2|congruence].
- intros a l Data;exact(K2 _ _(Keep _ _ Data)).
Qed.
End QaRG.
Module QaRH.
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
Import QnE Qd6 Qpc QjC QZG QZg Q5q.
Import QmQ Qc8.
Import QpS QeF.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QpL.
Local Abbreviation optional_tail:=(YnI(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
End QaRH.
Module QaRI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhr Qd4.
Theorem Ycam {F}(s t:state 64 F)owner hp src frontier dst stop size stride later name key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n dst ->w2n stop<=w2n hp<=w2n Yy ->record_offset later+8<=72 ->Yao s owner 8 src ->YIB s frontier src size stride ->Ylj size ->w2n src+88<=w2n frontier ->YBP s owner dst stop later ->Ya s(strlit name)key ->evaluate(Yec 8 name,s)=(None,t) ->YBP t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff Slot Live Width Sh(Field&Dh&Later)Key Mark.
destruct(Yl4 s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YIB(Yj s)frontier src size stride)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Hp:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp -> (w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->forall a,YC base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(YbmB en fin src ks ns ord pos size stride cap next hp key(n2w 1)rv base bytes Me Hp ltac:(lia) (proj2 Bound)ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- right;split;[exact Width|split;[exact Ready|repeat split;intros;lia]].
- unfold YoM,YU;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
destruct Field as(D&WordAt);split.
- split;[rewrite Dom;exact D|]. unfold Yl;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+exact WordAt.
+unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(YPH s t stop stop dst _ _ _ Later(N.le_refl _)Dom).
intros off Small;unfold Yl;apply(Frame dst 88);try lia.
+unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaRI.
Module QxE.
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
Import QG QN QT QJ QQ Qac Qad Qae Qce QeK QaT Qa0 Qc4 QaN5 QaL QpL QeF Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qhr Qc8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QeF Qce QaT Qc8 Qfu Qae Qad Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgQ Qhr Qh7.
Local Lemma Ycan {F}(s t:state 64 F)owner hp src frontier row name key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp<=w2n Yy ->record_offset row+8<=72 ->YBP s owner src frontier row ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->globals t=globals s/\Yao t owner(record_offset row)src/\ YIB t frontier src(record_key_size row)(record_stride row).
Proof.
intros M G H Floor Before Lim Off(Slot&Bound&Initial)Key Mark.
destruct(Yl4 s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YAM(Yj s)frontier src(record_key_size row)(record_stride row)YBh)in Initial;rewrite<-Entry in Initial.
destruct Initial as(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Hp:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(YbXD en fin src(n2w 1) (record_key_size row)(record_stride row)ks ns ord(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl&Ready).
split;[change(globals(Yj t)=globals(Yj s));rewrite Exit,<-Entry;exact Gl|split].
- destruct Slot as(D&Field);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Mark));exact D|].
unfold Yl in*;rewrite<-Field.
change(memory(Yj t)(owner+n2w(record_offset row))%w=memory(Yj s)(owner+n2w(record_offset row))%w);rewrite Exit,<-Entry.
refine(YbmB en fin src ks ns ord(n2w 0) (record_key_size row)(record_stride row)cap(n2w 1)hp key(n2w 1)rv owner 72 Me Hp ltac:(lia) (proj2 Lim)ltac:(unfold cap;lia)T K V _ Floor ltac:(lia)ltac:(lia)_ Call _ _).
+left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
+unfold YoM,YU;pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_);repeat split;lia.
+unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split.
+change(YwF(Yj t)src ks ns ord(record_key_size row)(record_stride row)cap(n2w 1)(n2w 2)).
rewrite Exit;exact(Ybd2 fin src ks ns ord(record_key_size row)(record_stride row)cap ltac:(unfold cap;lia)Ready).
+change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in*;repeat split;assumption||lia.
Qed.
Local Lemma Ycao {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->exists owner hp src frontier,mapped after/\ 88<=w2n owner/\ w2n owner+72<=w2n src/\ w2n src+88<=w2n frontier/\ w2n hp<=w2n Yy/\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\Yn after hp/\ Yao after owner 8 src/\YIB after frontier src 20 24/\ forall later,List.In later(List.tl tx_rows) ->record_offset later+8<=72 ->exists tab stop,YBP after owner tab stop later/\w2n frontier<=w2n tab/\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YPK start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yj mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite E;exact Mm).
destruct(Ycan mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(YI _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold Yn;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(YcRP _ _ _ _ _ later Member More)as(tab&stop&Gap&Dst&Bound).
destruct(YcQC mark after owner hp src frontier tab stop(Build_record_table 8 20 24 32)later "addr" target Map G H Low ltac:(lia)Gap(conj Bound(proj2 Limit))Off Src Dst Key Mark)as(_&Later).
exists tab,stop;auto.
Qed.
End QxE.
Module QaRJ.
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
Import QnE Qd6 Qpc QjC QZG QZg Q5q.
Import QmQ Qc8.
Import QpS QeF.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QpL.
Local Abbreviation optional_tail:=(YnI(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
End QaRJ.
Module QPV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QaL Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhr Qh7 Qd4 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qhr Qaj QjC Qec Qbb.
Definition Ycap {F}(s:state 64 F)owner tab stop:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\Yao s owner 40 tab/\ YIB s stop tab 52 56.
Lemma Ycaq {F}(s t:state 64 F)owner tab stop:Ytu s owner tab stop ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->Yl t owner 40=Yl s owner 40 -> (forall off,off<=80 ->Yl t tab off=Yl s tab off) ->Ytu t owner tab stop.
Proof.
intros(Ts& (Dom&Field) &Fit&Table)Gl Addr Slot Header;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Addr;exact Dom|exact(eq_trans Slot Field)].
- split;[exact Fit|exact(YPH s t stop stop tab _ _ _ Table(N.le_refl _)Addr Header)].
Qed.
Lemma Ycar {F}(s t:state 64 F)owner tab stop:Ytu s owner tab stop ->Yx t=Yx s ->memaddrs t=memaddrs s ->Ytu t owner tab stop.
Proof.
intros R Data Dom;injection Data as Mem Gl;apply(Ycaq s t _ _ _ R);unfold Yl;intros;congruence.
Qed.
Lemma Ycas {F}(s t:state 64 F)owner tab stop:Ycap s owner tab stop ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ycap t owner tab stop.
Proof.
intros(Ts& (D&Sl) &ks&ns&ord&half&pos&next&Ready&Bound&Count&Min&Ak&An&Ao&End)Data Dom Endian.
injection Data as Mem Gl;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Dom;exact D|unfold Yl in*;rewrite Mem;exact Sl].
- exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(YbmJ s t tab ks ns ord 52 56 7(2*half)pos next Ready(proj2 Bound)Ak eq_refl ltac:(unfold Ylj;lia)Dom Endian);intros;rewrite Mem;reflexivity.
Qed.
Lemma Ycat {F}(s t:state 64 F)owner tab stop buf val:mapped s ->Ytu s owner tab stop ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->w2n owner+72<=w2n tab ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return val),t) ->Ytu t owner tab stop.
Proof.
intros M R Buf Below Gap E;destruct(YjT s t buf val(proj1 M)Buf ltac:(pose proof(w2n_lt owner);lia)E)as(G&Keep).
pose proof(proj1(proj2(proj2 R)))as Fit.
apply(Ycaq s t owner tab stop R);[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))| |].
- unfold Yl;apply Keep;right;rewrite Yo by(pose proof(w2n_lt tab);lia);lia.
- intros off Small;unfold Yl;apply Keep;right;rewrite Yo by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QPV.
Module QtL.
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
Import QBg QC3 Qdc QbB QaD.
Definition YgN:=panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_empty")[]:prog 64.
Definition Yro:=Cmp asm.Equal(loc "a")(Const(n2w 1)):exp 64.
Lemma YwS:Yh guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"] (Seq(If Yro YgN panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Lemma Ycau {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YgN,s)=(None,t) ->forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Lim Run;unfold YgN in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 Map),Fn in Run;destruct(_&&_)%bool in Run;[|discriminate Run].
cbn[list.LENGTH list.MAP list.ZIP]in Run;destruct(clock s=?0)in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?p,?en)]=>destruct(evaluate(p,en))as[[r|]z]eqn:E in Run end;try destruct r;try discriminate Run.
destruct(negb _)in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
lazymatch type of E with evaluate(_,?st)=_=>exact(YYf st z hp _ Map Hp Lim E)end.
Qed.
Theorem Ycav {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\ lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\ forall a,w2n a<w2n hp ->memory t a=memory z a.
Proof.
intros Map Hp Lim Run;rewrite YwS in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
destruct(YbWF(w2n hp)(strlit "get_account_optional")eq_refl args _ ls _ L(dec_clock s)z _ Map ltac:(exists hp;split;[exact Hp|lia])Get)as(cur&H&Lo&Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaE(If Yro YgN panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yq9 _ _ _ _ Test)as[(flag&_&_&Call)| ->];[|intros;reflexivity].
intros a Old;apply(Ycau b u cur(YI _ _ _ _ Get Map)H Hi Call);lia.
Qed.
End QtL.
Module Qjb.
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
Import QJ Qag Qav Qc7 ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qks Qbp Qd1 QcY QdR Qbv.
Example nibble_key_checked:List.forallb(entry_ok YaG Ytq)(functions guestAst)=true/\ keeps_key YaG Ytq YF3=true/\ keeps_key YaG Ytq Ybe=true/\ List.forallb(YaF Ybir YHP)(functions guestAst)=true/\ List.forallb(YaF Ybir Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycaw {F} a b(s u:state 64 F):code s=Yi ->Ybir(Seq a b)=false ->excludes_site Ybir YHP a=true ->reached(Seq a b)s Ybe u ->exists t,evaluate(a,s)=(None,t) /\reached b t Ybe u.
Proof.
intros C Off Clean Path;assert(Mark:Ybir Ybe=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1(proj2(proj2(proj2 nibble_key_checked))))_ _ _ _ C Clean Rest);congruence|eauto].
Qed.
End Qjb.
Module QaRK.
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
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qfq QWM Qdu Qag Qlo QtL QaM QJ.
Import extra.
Definition Ycax:=Eval vm_compute in grow_preparation 18[strlit "get_account"].
Definition Ycay f:=existsb(fun g=>bool_decide(f=g))Ycax.
Example account_ts_frame:forallb(Qag.entry_ok(strlit "ts")Ycay)(functions guestAst)=true/\ keeps_key(strlit "ts")Ycay(Yh guestFn_get_account)=true/\ keeps_key(strlit "ts")Ycay(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycaz {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args/\ lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ forall owner tab stop,w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Ytu z owner tab stop ->Ytu t owner tab stop.
Proof.
intros M H Hi Run;destruct(Ycav s t hp ret M H Hi Run)as(args&ls&val&z&A&L&Get&Frame).
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
intros owner tab stop O T(Ts&Slot&Fit&Table).
destruct account_ts_frame as(Closed&Full&Opt).
assert(Dom:memaddrs t=memaddrs z)by(rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj1(evaluate_invariants _ _ _ _ Get));reflexivity).
split.
- rewrite(Yap _ _ Closed(Yh guestFn_get_account,s) (proj1 M)Full _ _ Run).
rewrite(Yap _ _ Closed(Yh guestFn_get_account_optional,set_locals ls(dec_clock s)) (proj1 M)Opt _ _ Get)in Ts;exact Ts.
- split;[split;[rewrite Dom;exact(proj1 Slot)|unfold Yl;rewrite Frame;[exact(proj2 Slot)|change(w2n(owner+n2w 40)%w<w2n hp);rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]|split;[exact Fit|]].
apply(YPH z t stop stop tab _ _ _ Table(N.le_refl _)Dom).
intros off Small;unfold Yl;rewrite Frame;[reflexivity|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QaRK.
Module QaRL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX QZ Qa3 Qax Qa6 Qad Qaa Qbb QbL.
Import Parameters.
Import lemmas.
Import QkB Qet Qae Qa9y QdF Qad.
Local Opaque evaluate Yi.
Import QPV Qfq QjC QaT Qaa Qd4 QmQ QU.
Theorem new_environment_heap_prefix {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->exists m,Yn s m/\ret=ValWord m/\ (w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdX st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yrk _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(YuE _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YM2 in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYE in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbSV st z m 200 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Local Definition ctor(env:bool):=(if env then Yh guestFn_te_new else Yh guestFn_msg_new).
Lemma Ycb0 {F}(s t:state 64 F) (hp owner tab stop:word 64):FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->w2n stop<=w2n hp -> (Ytu s owner tab stop \/Ycap s owner tab stop) ->Ytu t owner tab stop \/Ycap t owner tab stop.
Proof.
intros G Dom Byte Same O T S Row.
assert(Slot:Yl t owner 40=Yl s owner 40)by(unfold Yl;apply Same;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
destruct Row as[Empty|(Ts& (D&Field) &ks&ns&ord&half&pos&next&Ready&Bound&Count&Min&Ak&An&Ao&End)].
- left;apply(Ycaq s t owner tab stop Empty G Dom Slot);intros off Small.
unfold Yl;apply Same;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;split;[rewrite G;exact Ts|split;[split;[rewrite Dom;exact D|exact(eq_trans Slot Field)]|]].
exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(YbmJ s t tab ks ns ord 52 56 7(2*half)pos next Ready(proj2 Bound)Ak eq_refl ltac:(unfold Ylj;lia)Dom Byte).
intros seg len a Member(Low&High);pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 52 56(2*half)stop Lay End seg len Member);apply Same;lia.
Qed.
End QaRL.
Module QaRM.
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
Import Qa0d Qa0c QlO.
Local Opaque evaluate.
Import Qa2e.
Lemma Ycb1 {F} bs(s:state 64 F)p i n:Ya s(strlit "p")p ->Ya s YDu i ->Ya s(strlit "n")n ->w2n i+N.of_nat(List.length bs)<=w2n n ->length_bytes s p i bs ->YaUg bs=n2w 0 ->checks s(While(fst zero_parts) (snd zero_parts)) (fun _=>False) (fun v=>v=ValWord(n2w 0)).
Proof.
revert s i;induction bs as[|b rest IH];intros s i P I L Bound Bytes Nonzero r t E;change(fst zero_parts)with(Cmp Lower(Var Local YDu) (Var Local(strlit "n")):exp 64)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;assert(G:eval s(Cmp Lower(Var Local YDu) (Var Local(strlit "n")))=Some(ValWord(if w2n i<? w2n n then n2w 1 else n2w 0)))by(cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- discriminate Nonzero.
- change(w2n i+N.of_nat(Datatypes.S(List.length rest))<=w2n n)in Bound;rewrite Nat2N.inj_succ in Bound.
assert(D:(w2n i<? w2n n)=true)by(apply N.ltb_lt;lia).
rewrite D in E;cbn[ValWord]in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as[Byte Rest];rewrite(YaUh(dec_clock s)p i b P I Byte)in E.
destruct(decide(b=n2w 0))as[Z|NZ].
+set(u:=set_var YDu(ValWord(YaB5 i)) (dec_clock s))in*.
eapply(IH u(YaB5 i));[| | | | | |exact E].
*unfold u,Ya,YDu;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
*unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold u,Ya,YDu;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
*unfold YaB5,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by(pose proof(w2n_lt n);lia);lia.
*eapply(YaB6 s);[reflexivity|reflexivity|reflexivity|exact Rest].
*subst b;exact Nonzero.
+injection E as<- <-;reflexivity.
Qed.
Theorem Ycb2 {F} (s t:state 64 F)p n bs v:Ya s(strlit "p")p ->Ya s(strlit "n")n ->N.of_nat(List.length bs)<=w2n n ->length_bytes s p(n2w 0)bs ->YaUg bs=n2w 0 ->evaluate(zero_bytes,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 0).
Proof.
intros P L Width Bytes Nonzero E.
assert(H:checks s zero_bytes(fun _=>False) (fun x=>x=ValWord(n2w 0))).
{ apply Ya86;intros i[= <-];apply Ya81.
set(st:=set_var YDu(ValWord(n2w 0))s).
assert(V:Ya st(strlit "p")p/\ Ya st YDu(n2w 0) /\ Ya st(strlit "n")n).
{ unfold st,Ya,YDu;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(P' &I&L');intros r u R;pose proof(Ycb1 bs st p(n2w 0)n P' I L' Width(YaB6 s st _ _ _ eq_refl eq_refl eq_refl Bytes)Nonzero r u R)as Post.
destruct r as[res|];[destruct res;exact Post|];contradiction. }
exact(H _ _ E).
Qed.
End QaRM.
Module QaRN.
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
Import QT QN QU Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QdC QcR Qab Qa3.
Lemma Ycb3 {F} (s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yl s msg 104=panSem.Word(n2w 0) ->evaluate(Yk8,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Msg Zero Run.
pose proof(Ybg s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in Run;cbn[Yk8 prologue Yh guestFn_frame_prologue body evaluate_body]in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(YazM s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in Run;injection Run as _<-;reflexivity. }
pose proof(YMY s _ _ _ Addr Dom Zero)as Read;unfold QU.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st)in Run;rewrite(evaluate_eqn(Seq x y))in Run end.
cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord(n2w 0:word 64)))in Run.
cbn in Run.
repeat first[rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run|rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run|rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run].
destruct(_<=?_)in Run;injection Run as _<-;reflexivity.
Qed.
End QaRN.
Module QaRO.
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
Import QT QN QU Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ QdC QcR Qab Qa3 QaA2.
Definition Ycb4:prog 64:=match Yk8 with Dec _ _ _(Seq(If _ b _)_)=>b|_=>panLang.Skip end.
Definition Ycb5 {F} (s:state 64 F)addr:=forall(entry last:state 64 F)rv,Yx entry=Yx s ->Ya entry(strlit "addr")addr ->evaluate(Yh guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma Ycb6 {F} (s t:state 64 F)addr r:mapped s ->Ya s(strlit "ca")addr ->Ycb5 s addr ->evaluate(Ycb4,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn[Ycb4 Yk8 prologue Yh guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbT5 in E.
destruct(_&&_)%bool in E;[|injection E as _<-;reflexivity].
destruct(clock s=?0)in E;[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[out last]eqn:Run in E.
pose proof(YbT4 entry last out(proj1 M)Run)as Safe.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;exact Safe].
rewrite(Miss entry last v eq_refl eq_refl Run)in E.
destruct(_&&_)%bool in E;[|injection E as _<-;exact Safe].
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
lazymatch type of E with context[FLOOKUP(locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi"))with(Some(ValWord(n2w 0:word 64)))in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;injection E as _<-;exact Safe.
Qed.
Import QaRN QcZ.
Definition Ycb7:prog 64:=match Yk8 with Dec _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Lemma Ycb8 {F}:@Y4o F Ycb7.
Proof. apply(Ygp no_reads YhH);reflexivity. Qed.
Lemma Ycb9 {F} (s t:state 64 F)msg addr r:mapped s ->Ya s(strlit "msg")msg ->Yl s msg 104=panSem.Word addr ->Ycb5 s addr ->evaluate(Yk8,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ exact(Ycb3 s t msg r Msg Ca E). }
pose proof(Ybg s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Yk8 prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(YazM s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as _<-;reflexivity. }
pose proof(YMY s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycb7 in E;rewrite(evaluate_eqn(Seq a Ycb7))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Ycb4 in E end.
destruct(evaluate(Ycb4,entry))as[o u]eqn:P in E.
pose proof(Ycb6 entry u addr o M eq_refl Miss P)as Keep.
destruct o;[injection E as _<-;exact Keep|].
destruct(evaluate(Ycb7,u))as[q v]eqn:Q in E;injection E as _<-;rewrite ?Q.
exact(eq_trans(Ycb8 u v q(eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M))Q)Keep).
Qed.
End QaRO.
Module Q8Q.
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
Import QT QN QU Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ QdC QcR Qab Qa3 QaA2 QaRO Qef QUA.
Definition YcbA:=Cmp Equal(Yj8(strlit "msg")168)(Const(n2w 0)).
Definition YcbB:=match Ycb4 with DecCall _ _ _ _(If _(Seq a _)_)=>a|_=>Skip end.
Lemma YcbC {F}(s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yl s msg 168=panSem.Word(n2w 1) ->evaluate(YcbB,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Msg Flag E.
change(evaluate(If YcbA(Call(Some(None,None))(strlit "run_precompile")[Var Local(strlit "pi")])Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YcbA)as[[[w]| |]|]eqn:T;try solve[injection E as _<-;reflexivity].
assert(w=n2w 0).
{ unfold YcbA in T;cbn[eval]in T.
destruct(eval s(Yj8(strlit "msg")168))as[[[v]| |]|]eqn:R;try discriminate T.
destruct(YMK s _ _ v R)as(p&P&Read);unfold Ya in P,Msg;rewrite Msg in P;injection P as<-.
rewrite Flag in Read;injection Read as<-;now injection T. }
subst w;cbn in E;rewrite(evaluate_eqn Skip)in E;injection E as _<-;reflexivity.
Qed.
Definition YcbD:=match Ycb4 with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma YcbE {F}(s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yl s msg 168=panSem.Word(n2w 1) ->evaluate(YcbD,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Msg Flag E;change(evaluate(If(Cmp NotEqual(Var Local(strlit "pi"))(Const(n2w 0))) (Seq YcbB(Return(Const(n2w 1))))Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G in E;try solve[injection E as _<-;reflexivity].
destruct(negb _)in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YcbB,s))as[[exit|]u]eqn:A in E;pose proof(YcbC s u msg _ Msg Flag A)as Kept.
+injection E as _<-;exact Kept.
+rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as _<-;exact Kept.
- rewrite evaluate_eqn in E;injection E as _<-;reflexivity.
Qed.
Import QaRN.
Definition YSX {F}(s:state 64 F)addr:=forall(entry last:state 64 F)rv,Yj entry=Yj s ->Ya entry(strlit "addr")addr ->evaluate(Yh guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma YcbF {F} (s t:state 64 F)addr msg r:mapped s ->Ya s(strlit "ca")addr ->Ya s(strlit "msg")msg ->(YSX s addr \/Yl s msg 168=panSem.Word(n2w 1)) ->evaluate(Ycb4,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Ca Msg Flag E;rewrite evaluate_eqn in E;cbn[Ycb4 Yk8 prologue Yh guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbT5 in E.
destruct(_&&_)%bool in E;[|injection E as _<-;reflexivity].
destruct(clock s=?0)in E;[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[out last]eqn:Run in E.
pose proof(YbT4 entry last out(proj1 M)Run)as Safe.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;exact Safe].
destruct(_&&_)%bool in E;[|injection E as _<-;exact Safe].
lazymatch type of E with context[evaluate(?b,?st)]=>change b with YcbD in E;set(next:=st)in E end.
destruct(evaluate(YcbD,next))as[q u]eqn:End in E;injection E as _<-.
destruct Flag as[Miss|Flag].
{ pose proof(Miss entry last v eq_refl eq_refl Run)as Value.
unfold next in End;rewrite Value in End;rewrite evaluate_eqn in End;cbn[YcbD Ycb4 Yk8 prologue Yh guestFn_frame_prologue body evaluate_body eval set_var set_locals locals]in End.
rewrite FLOOKUP_UPDATE in End;cbn in End;rewrite(evaluate_eqn Skip)in End;injection End as _<-;exact Safe. }
refine(eq_trans(YcbE next u msg q _ _ End)Safe).
- unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
- unfold Yl;change(memory last(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite(f_equal fst Safe:memory last=memory s);exact Flag.
Qed.
Lemma YcbG {F} (s t:state 64 F)msg addr r:mapped s ->Ya s(strlit "msg")msg ->Yl s msg 104=panSem.Word addr -> (YSX s addr \/Yl s msg 168=panSem.Word(n2w 1)) ->evaluate(Yk8,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Msg Ca Flag E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ exact(Ycb3 s t msg r Msg Ca E). }
pose proof(Ybg s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Yk8 prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(YazM s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as _<-;reflexivity. }
pose proof(YMY s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycb7 in E;rewrite(evaluate_eqn(Seq a Ycb7))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Ycb4 in E end.
destruct(evaluate(Ycb4,entry))as[o u]eqn:P in E.
assert(Bind:Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
pose proof(YcbF entry u addr msg o M eq_refl Bind Flag P)as Keep.
destruct o;[injection E as _<-;exact Keep|].
destruct(evaluate(Ycb7,u))as[q v]eqn:Q in E;injection E as _<-;rewrite ?Q.
exact(eq_trans(Ycb8 u v q(eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M))Q)Keep).
Qed.
End Q8Q.
Module QaRP.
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
Import Qa0d Qa0c Qa2e Qj4.
Local Opaque evaluate Yi.
Import QaRM Q8Q Qa2f Qab Qa2e Qa0d.
Theorem YcbH {F}(s:state 64 F)addr bs:code s=Yi ->N.of_nat(List.length bs)<=18 ->length_bytes s addr(n2w 0)bs ->YaUg bs=n2w 0 ->YSX s addr.
Proof.
intros C W Bytes Zero entry last rv Eq A Run.
assert(Ce:code entry=Yi)by(change(code(Yj entry)=Yi);rewrite Eq;exact C).
destruct(YSc _ _ _ _ _ _ _ _(or_intror(ex_intro _ rv eq_refl))Run)as(args&pc&ls&sh&ret&u&fin&Args&Lookup&Call&Tail&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Ce,YaUl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(b:=st)in Call end.
assert(B:length_bytes b addr(n2w 0)bs).
{ apply(YaB6 s b);[exact(f_equal(@memory _ _)Eq)|exact(f_equal(@memaddrs _ _)Eq)|exact(f_equal(@be _ _)Eq)|exact Bytes]. }
assert(P:Ya b(strlit "p")addr/\Ya b(strlit "n")(n2w 18)).
{ split;unfold b,Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "p",ValWord addr) |+ (strlit "n",ValWord(n2w 18)));rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ycb2 b u addr(n2w 18)bs ret(proj1 P)(proj2 P)W B Zero Call)as V;subst ret.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;cbn in Tail.
rewrite evaluate_eqn in Tail;injection Tail as<- _;reflexivity.
Qed.
End QaRP.
Module QaRQ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Open Scope N_scope.
Definition YcbI(hi:word 64):list(word 64):=List.map(fun shift=>n2w((N.shiftr(w2n hi)shift)mod 256))[24;16;8;0].
End QaRQ.
Module QaRR.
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
Import Qbb QwU QT QU Qaa QaA Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhm QVn Qef Qli Qab.
Definition YcbJ {F}(s t:state 64 F) (dst value:word 64):=forall a,Yh4 t a=if decide(a=dst)then Some(w2w value)else Yh4 s a.
Lemma YcbK {F}(s t:state 64 F)p v off rhs value tail ret:Ya s(strlit "p")p ->Ya s(strlit "v")v ->eval s rhs=Some(ValWord value) ->evaluate(Seq(StoreByte(Yaf1(strlit "p")off)rhs)tail,s)=(Some(panSem.Return ret),t) ->exists u,Ya u(strlit "p")p/\Ya u(strlit "v")v/\YcbJ s u(p+n2w off)%w value/\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros P V Val E;destruct(YdA _ _ _ _ _(fun a b v R=>Y3h(StoreByte(Yaf1(strlit "p")off)rhs)eq_refl a b _ R)E)as(u&W&End).
pose proof(Yb9V _ _ _ _ W)as L.
destruct(Yboe s u _ _ _ value(Yaf2 s _ off p P)Val W)as[At Other].
exists u;split;[unfold Ya;rewrite L;exact P|split;[unfold Ya;rewrite L;exact V|split;[|exact End]]].
intros a;destruct(decide _)as[->|D];auto.
Qed.
Theorem YcbL {F}(s t:state 64 F)p v ret:Ya s(strlit "p")p ->Ya s(strlit "v")v ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->forall a,Yh4 t a=if decide(a=(p+n2w 3)%w)then Some(w2w v)else if decide(a=(p+n2w 2)%w)then Some(w2w(word_lsr v 8))else if decide(a=(p+n2w 1)%w)then Some(w2w(word_lsr v 16))else if decide(a=(p+n2w 0)%w)then Some(w2w(word_lsr v 24))else Yh4 s a.
Proof.
intros P0 V0 Run;set(s0:=s)in*.
destruct(YcbK s0 t p v 0(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 24))) (word_lsr v 24)_ ret P0 V0 ltac:(cbn[eval];rewrite V0;reflexivity)Run)as(s1&P1&V1&B1&Tail1).
destruct(YcbK s1 t p v 1(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 16))) (word_lsr v 16)_ ret P1 V1 ltac:(cbn[eval];rewrite V1;reflexivity)Tail1)as(s2&P2&V2&B2&Tail2).
destruct(YcbK s2 t p v 2(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 8))) (word_lsr v 8)_ ret P2 V2 ltac:(cbn[eval];rewrite V2;reflexivity)Tail2)as(s3&P3&V3&B3&Tail3).
destruct(YcbK s3 t p v 3(Var Local(strlit "v"))v _ ret P3 V3 V3 Tail3)as(s4&P4&V4&B4&Tail4).
rewrite evaluate_eqn in Tail4;cbn[evaluate_body eval]in Tail4;injection Tail4 as _<-;intro a.
change(Yh4(empty_locals s4)a)with(Yh4 s4 a).
rewrite B4,B3,B2,B1;reflexivity.
Qed.
Import QaRQ Qa0d Qa0c.
Lemma YcbM(v:word 64)n:n2w((N.shiftr(w2n v)n)mod 256)=w2w(w2w(word_lsr v n):word 8):>word 64.
Proof. unfold w2w;rewrite w2n_n2w,w2n_lsr,N.shiftr_div_pow2;reflexivity. Qed.
Theorem YcbN {F}(s t:state 64 F)p v ret:w2n p+4<=dimword 64 ->Ya s(strlit "p")p ->Ya s(strlit "v")v ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->length_bytes t p(n2w 0)(YcbI v).
Proof.
intros Fit P V Run;pose proof(YcbL s t p v ret P V Run)as Bytes.
cbn[YcbI List.map length_bytes YaB5].
repeat rewrite word_add_n2w.
assert(D:forall i j,i<4 ->j<4 ->i<>j ->(p+n2w i)%w<>(p+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
repeat split.
- exists(w2w(word_lsr v 24):word 8);split.
+change(Yh4 t(p+n2w 0)%w=Some(w2w(word_lsr v 24)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply YcbM.
- exists(w2w(word_lsr v 16):word 8);split.
+change(Yh4 t(p+n2w 1)%w=Some(w2w(word_lsr v 16)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply YcbM.
- exists(w2w(word_lsr v 8):word 8);split.
+change(Yh4 t(p+n2w 2)%w=Some(w2w(word_lsr v 8)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply YcbM.
- exists(w2w v:word 8);split.
+change(Yh4 t(p+n2w 3)%w=Some(w2w v));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+unfold w2w;rewrite w2n_n2w;reflexivity.
Qed.
End QaRR.
Module QaRS.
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
Import Qbb QT QU Qaa Qao QN QdF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaRR Qhm Qli.
Lemma YcbO {F} f body(s t:state 64 F)dst rhs tail ret p v:FLOOKUP Yi f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->code s=Yi ->eval s dst=Some(ValWord p) ->eval s rhs=Some(ValWord v) ->evaluate(Seq(Call(Some(None,None))f[dst;rhs])tail,s)=(Some(panSem.Return ret),t) ->exists en z rv,code en=Yi/\Ya en(strlit "p")p/\ Ya en(strlit "v")v/\ (forall a,Yh4 en a=Yh4 s a) /\evaluate(body,en)=(Some(panSem.Return rv),z) /\ evaluate(tail,set_locals(locals s)z)=(Some(panSem.Return ret),t).
Proof.
intros Fn C D V E;destruct(Yrk _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&Args&L&Call&End).
cbn[extra.OPT_MMAP]in Args;rewrite D,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,z,rv end;repeat split;auto.
Qed.
Lemma YcbP {F}(s t:state 64 F)p v rv:Ya s(strlit "p")p ->Ya s(strlit "v")v ->w2n p+4<=dimword 64 ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->forall a,w2n a<w2n p ->Yh4 t a=Yh4 s a.
Proof.
intros P V Fit Run a Earlier;rewrite(YcbL s t p v rv P V Run a).
repeat match goal with|- context[decide ?prop]=>let H:=fresh "Same" in destruct(decide prop)as[H|H];[subst a;rewrite Yo in Earlier by lia;lia|]end;reflexivity.
Qed.
Definition YcbQ:exp 64:=Cmp Equal(Op And[Var Local(strlit "p");Const(n2w 7)])(Const(n2w 0)).
Lemma YcbR {F}(s:state 64 F)p:Ya s(strlit "p")p ->w2n p mod 8=4 ->eval s YcbQ=Some(ValWord(n2w 0)).
Proof.
intros P Off;cbn[YcbQ eval extra.OPT_MMAP];rewrite P.
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
change(Some(ValWord(if bool_decide(word_and p(n2w 7)=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 0))).
unfold word_and;change(w2n(n2w 7:word 64))with(N.ones 3);rewrite N.land_ones.
change(w2n p mod 2^3)with(w2n p mod 8);rewrite Off;reflexivity.
Qed.
Theorem YcbS {F}(s t:state 64 F)p v ret:code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "v")v ->w2n p mod 8=4 ->w2n p+8<=dimword 64 ->evaluate(Yh guestFn_st_be64,s)=(Some(panSem.Return ret),t) ->forall a,w2n a<w2n p ->Yh4 t a=Yh4 s a.
Proof.
intros C P V Off Fit Run a Early;cbv[Yh guestFn_st_be64 body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>change g with YcbQ in Run end.
rewrite(YcbR s p P Off)in Run;cbn iota in Run;rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
destruct(YcbO _ _ s t(Var Local(strlit "p")) (panLang.Shift ast.Lsr(Var Local(strlit "v"))(Const(n2w 32)))_ ret p(word_lsr v 32)Yaf9 C P ltac:(cbn[eval];rewrite V;reflexivity)ltac:(exact Run))as(en&z&rv&Ce&Pe&Ve&Data&B&Tail).
set(u:=set_locals(locals s)z)in Tail.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)Ce).
destruct(YcbO _ _ u t _(Var Local(strlit "v"))_ ret(p+n2w 4)%w v Yaf9 Cu(Yaf2 u _ 4 p P)V Tail)as(en2&last&rv2&_&P2&V2&Data2&B2&End).
rewrite evaluate_eqn in End;injection End as _<-.
change(Yh4 last a=Yh4 s a).
assert(A:w2n(p+n2w 4)%w=w2n p+4)by(rewrite Yo by lia;reflexivity).
rewrite(YcbP _ _ _ _ _ P2 V2 ltac:(lia)B2 a ltac:(lia)),Data2.
change(Yh4 z a=Yh4 s a);rewrite(YcbP _ _ p(word_lsr v 32)rv Pe Ve ltac:(lia)B a Early);apply Data.
Qed.
End QaRS.
Module QaRT.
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
Import QaRS QaRR Qhm Qli QaRQ Qa0d Qa0c.
Lemma YcbT {F}(s t:state 64 F)p hi: (forall i,i<4 ->Yh4 t(p+n2w i)%w=Yh4 s(p+n2w i)%w) ->length_bytes s p(n2w 0)(YcbI hi) ->length_bytes t p(n2w 0)(YcbI hi).
Proof.
intros Keep.
assert(One:forall i b,i<4 ->prefix_byte s(p+n2w i)%w b ->prefix_byte t(p+n2w i)%w b).
{ intros i b Small(w&R& ->);exists w;split;[change(Yh4 t(p+n2w i)%w=Some w);rewrite Keep by exact Small;exact R|reflexivity]. }
cbn[YcbI List.map length_bytes YaB5];repeat rewrite word_add_n2w.
intros(B0&B1&B2&B3&_);repeat split.
- exact(One 0 _ ltac:(lia)B0).
- exact(One 1 _ ltac:(lia)B1).
- exact(One 2 _ ltac:(lia)B2).
- exact(One 3 _ ltac:(lia)B3).
Qed.
Theorem YcbU {F}(s t:state 64 F)p hi mid lo ret:code s=Yi ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->Ya s(strlit "out")p ->Ya s(strlit "hi4")hi ->Ya s(strlit "mid8")mid ->Ya s(strlit "lo8")lo ->evaluate(Yh guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->length_bytes t p(n2w 0)(YcbI hi).
Proof.
intros C Align Fit P H M L Run.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(YcbO _ _ s t(Var Local(strlit "out"))(Var Local(strlit "hi4"))_ ret p hi Yaf9 C P H Run)as(e1&z1&r1&C1&P1&V1&_&R1&T1).
set(u1:=set_locals(locals s)z1)in T1.
assert(Cu1:code u1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R1)C1).
destruct(YcbO _ _ u1 t _(Var Local(strlit "mid8"))_ ret(p+n2w 4)%w mid Fn Cu1(Yaf2 u1 _ 4 p P)M T1)as(e2&z2&r2&C2&P2&V2&D2&R2&T2).
set(u2:=set_locals(locals u1)z2)in T2.
assert(Cu2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R2)C2).
destruct(YcbO _ _ u2 t _(Var Local(strlit "lo8"))_ ret(p+n2w 12)%w lo Fn Cu2(Yaf2 u2 _ 12 p P)L T2)as(e3&z3&r3&C3&P3&V3&D3&R3&T3).
rewrite evaluate_eqn in T3;injection T3 as _<-.
apply(YcbT z1);[|exact(YcbN e1 z1 p hi r1 ltac:(clear -Fit;lia)P1 V1 R1)].
intros i Small;change(Yh4 z3(p+n2w i)%w=Yh4 z1(p+n2w i)%w).
assert(A:forall j,j<=12 ->w2n(p+n2w j)%w=w2n p+j)by(intros j J;apply Yo;clear -Fit J;lia).
rewrite(YcbS e3 z3 _ lo r3 C3 P3 V3 ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)R3(p+n2w i)%w ltac:(rewrite !A by(clear -Small;lia);clear -Small;lia)),D3.
change(Yh4 z2(p+n2w i)%w=Yh4 z1(p+n2w i)%w).
rewrite(YcbS e2 z2 _ mid r2 C2 P2 V2 ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)R2(p+n2w i)%w ltac:(rewrite !A by(clear -Small;lia);clear -Small;lia)),D2;reflexivity.
Qed.
End QaRT.
Module QaRU.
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
Import Qbb QT QaA Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaRQ Qa0d Qa0c QaRT.
Definition YcbV key(hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma YcbW {F}(s:state 64 F)f ps body rt(vs:list(panSem.v 64))pc ls sh:FLOOKUP(code s)f=Some(ps,(body,rt)) ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->pc=body/\ls=FEMPTY|++list.ZIP(list.MAP fst ps,vs).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;auto|discriminate].
Qed.
Theorem YcbX {F} (s t:state 64 F)key p hi mid lo:code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->evaluate(YcbV key hi mid lo,s)=(None,t) ->length_bytes t p(n2w 0)(YcbI hi).
Proof.
intros C Ptr Align Fit Write;unfold YcbV in Write.
destruct(YbM _ _ _ _ _ Write Logic.I)as(vs&b&ls&sh&val&z&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(Yh guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(YcbW s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YcbU en z p hi mid lo val C Align Fit eq_refl eq_refl eq_refl eq_refl Call)end.
Qed.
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
Import Qbb QT QU Qaa QaA Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhm QaRU.
Lemma YcbY {F}(s t:state 64 F)p ret:code s=Yi ->Ya s(strlit "out")p ->w2n p+20<=dimword 64 ->evaluate(Yh guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->YQf s t(w2n p)20.
Proof.
intros C P Fit Run.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(Yaf7 _ _ s t(Var Local(strlit "out"))_ _ ret p(w2n p)20 Yaf9 C P(fun u z rv _ Pu B=>st_be32_writes u z p rv(w2n p)20 Pu ltac:(lia)ltac:(lia)ltac:(lia)B)Run)as(u&Lu&Cu&Wu&Tail).
assert(Pu:Ya u(strlit "out")p)by(unfold Ya;rewrite Lu;exact P).
assert(A4:w2n(p+n2w 4)%w=w2n p+4)by(apply Yo;lia).
destruct(Yaf7 _ _ u t _ _ _ ret(p+n2w 4)%w(w2n p)20 Fn Cu(Yaf2 u _ 4 p Pu) (fun b z rv Code Pb B=>st_be64_writes b z _ rv(w2n p)20 Code Pb ltac:(lia)ltac:(lia)ltac:(lia)B)Tail)as(v&Lv&Cv&Wv&More).
assert(Pv:Ya v(strlit "out")p)by(unfold Ya;rewrite Lv,Lu;exact P).
assert(A12:w2n(p+n2w 12)%w=w2n p+12)by(apply Yo;lia).
destruct(Yaf7 _ _ v t _ _ _ ret(p+n2w 12)%w(w2n p)20 Fn Cv(Yaf2 v _ 12 p Pv) (fun b z rv Code Pb B=>st_be64_writes b z _ rv(w2n p)20 Code Pb ltac:(lia)ltac:(lia)ltac:(lia)B)More)as(last&_&_&Wlast&End).
exact(Yaf8 _ _ _ _ _ Wu(Yaf8 _ _ _ _ _ Wv(Yaf8 _ _ _ _ _ Wlast(Yaf4 _ _ _ _ _ _ End)))).
Qed.
Theorem YcbZ {F}(s t:state 64 F)key p hi mid lo:code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+20<=dimword 64 ->evaluate(YcbV key hi mid lo,s)=(None,t) ->YQf s t(w2n p)20.
Proof.
intros C Ptr Fit W;unfold YcbV in W.
destruct(YbM _ _ _ _ _ W Logic.I)as(vs&b&ls&sh&val&z&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(Yh guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(YcbW s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YcbY en z p val C eq_refl Fit Call)end.
Qed.
End QaRV.
Module QaRW.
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
Import QT QU QN Qad Qax QaM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcr QtR QaRU.
Lemma Ycba {F}(s t:state 64 F)key size:code s=Yi ->evaluate(Ymg key size,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;unfold Ymg in E;rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Bytes:Ya entry(strlit "n")(n2w size))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdX entry z _ _ C Bytes B)as(base&At&Room&Lim& -> &Mem&G).
exact Mem.
Qed.
Definition Ycbb key off(v:word 64):prog 64:=Call(Some(None,None))(strlit "st_be64")[Op asm.Add[Var Global key;Const(n2w off)];Const v].
Inductive signature_initialization(key:mlstring):prog 64->Prop:= |signature_done:signature_initialization key(panLang.Return(Const(n2w 0))) |signature_store off value tail:off<=24 ->signature_initialization key tail ->signature_initialization key(Seq(Ycbb key off value)tail).
Inductive address_initializations:prog 64->Prop:= |final_signature key tail:key<>strlit "heap_ptr" ->signature_initialization key tail ->address_initializations(Seq(Ymg key 32)tail) |next_address key hi mid lo tail:key<>strlit "heap_ptr" ->address_initializations tail ->address_initializations(Seq(Ymg key 24)(Seq(YcbV key hi mid lo)tail)).
Definition after_address key:prog 64:=match YcRb key with Seq _ tail=>tail|_=>Skip end.
Lemma Ycbc key:List.In key YuR ->address_initializations(after_address key).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat first[apply next_address;[discriminate|]|apply final_signature;[discriminate|]|apply signature_store;[apply N.leb_le;reflexivity|]|apply signature_done].
Qed.
End QaRW.
Module QaRX.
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
Import QaD QT QN Qad QaM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcr Qae QaRU Qhm QaRV QaRW Qam Qaa.
Lemma Ycbd {F} key p plan:signature_initialization key plan ->forall(s t:state 64 F)ret,code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+32<=dimword 64 ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->YQf s t(w2n p)32.
Proof.
intros Shape;induction Shape as[|off value tail Small Steps IH];intros s t ret C Ptr Fit Run.
- exact(Yaf4 s t _ ret _ _ Run).
- assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
assert(Off:w2n(p+n2w off)%w=w2n p+off)by(apply Yo;lia).
destruct(Yaf7 _ _ s t _ _ _ ret(p+n2w off)%w(w2n p)32 Fn C(YdJ s key p off Ptr) (fun en last rv Ce D E=>st_be64_writes en last _ rv(w2n p)32 Ce D ltac:(lia)ltac:(lia)ltac:(lia)E)Run)as(u&_&Cu&B&E).
apply(Yaf8 _ _ _ _ _ B);apply(IH u t ret Cu);[rewrite(proj1 B);exact Ptr|exact Fit|exact E].
Qed.
Theorem Ycbe {F}plan:address_initializations plan ->forall(s t:state 64 F)ret cursor cell,code s=Yi ->Yn s cursor ->w2n cursor<=w2n Yy ->w2n cell+8<=w2n cursor ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros Shape;induction Shape as[key tail Ne Signature|key hi mid lo tail Ne Steps IH];intros s t ret hp cell C Heap Limit Earlier Run.
- destruct(YaE(Ymg key 32)_ _ _ _ eq_refl Run)as(u&Alloc&End).
destruct(Ytr s u key 32 hp C Heap Limit eq_refl Alloc)as(Room&_&_&G).
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(Ycbd key hp tail Signature u t ret(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)Ptr ltac:(pose proof(w2n_lt(Yab hp(n2w 32)));lia)End)as B.
rewrite(proj2 B cell(or_introl Earlier)),(Ycba _ _ _ _ C Alloc);reflexivity.
- destruct(YaE(Ymg key 24)_ _ _ _ eq_refl Run)as(u&Alloc&T).
destruct(YaE(YcbV key hi mid lo)_ _ _ _ eq_refl T)as(z&Fill&End).
destruct(Ytr s u key 24 hp C Heap Limit eq_refl Alloc)as(Room&Upper&_&G).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)as Cu.
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(YcbZ u z key hp hi mid lo Cu Ptr ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Fill)as B.
assert(Next:Yn z(Yab hp(n2w 24))).
{ unfold Yn;rewrite(proj1 B),G,!FLOOKUP_UPDATE;repeat match goal with|-context[decide ?D]=>destruct(decide D)end;congruence. }
rewrite(IH z t ret _ cell(eq_trans(evaluate_code_invariant _ _ _ _ Fill)Cu)Next Upper ltac:(lia)End), (proj2 B cell(or_introl Earlier)),(Ycba _ _ _ _ C Alloc);reflexivity.
Qed.
End QaRX.
Module QaRY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhS QaM QaX Qa3 Qa6 Qad Qaj Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QfB QaD Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import ProtectedGlobal.
Import Qac QaNQ QaCe Qw4 Qc7 Qcr QkC QfB QaRU Qab QtR QaRQ Qa2e Qa0d.
Definition Ycbf key(hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma Ycbg key:List.In key YuR ->exists hi mid lo tail,YcRb key=Seq(Ycbf key hi mid lo)tail/\YaUg(YcbI hi)=n2w 0.
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat eexists;reflexivity. Qed.
Theorem Ycbh {F}(start s t:state 64 F)key ret:List.In key YuR ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBF s ->evaluate(YBF,s)=(Some(panSem.Return ret),t) ->exists p hi mid lo tail before after final,YcRb key=Seq(Ycbf key hi mid lo)tail/\YaUg(YcbI hi)=n2w 0/\ reached QG.entry_call start(YcRb key)before/\FLOOKUP(globals before)key=Some(ValWord p) /\ evaluate(Ycbf key hi mid lo,before)=(None,after) /\ reached QG.entry_call start tail after/\evaluate(tail,after)=(Some(panSem.Return ret),final) /\Yx t=Yx final/\(exists cursor,Yn before cursor/\ w2n p+24<=w2n cursor<=w2n Yy/\aligned 3 p) /\length_bytes after p(n2w 0)(YcbI hi).
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRc key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRZ _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(Ysl _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCI(YcRa key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(YaE(Ymg key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytr u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(Ycbg key Member)as(hi&mid&lo&tail&Shape&Z).
assert(Before:reached QG.entry_call start(YcRb key)v)by(eapply reached_child;[exact Reach|apply seq_right_run;exact Alloc]).
pose proof Before as Before';rewrite Shape in Tail,Before'.
destruct(YaE(Ycbf key hi mid lo)tail v last _ eq_refl Tail)as(after&Write&Remaining).
exists hp,hi,mid,lo,tail,v,after,last;split;[exact Shape|split;[exact Z|split;[exact Before|split;[exact Ptr|split;[exact Write|split]]]]].
- eapply reached_child;[exact Before'|apply seq_right_run;exact Write].
- split;[exact Remaining|split;[exact Frame|]].
split.
+exists(Yab hp(n2w 24));split;[|split;[lia|exact Al]].
unfold Yn;rewrite G,!FLOOKUP_UPDATE;repeat match goal with|-context[decide ?D]=>destruct(decide D)end;congruence.
+apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
exact(YcbX v after key hp hi mid lo(proj1 Mv)Ptr Al ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Write).
Qed.
End QaRY.
Module QaRZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QhS QaM QaX Qa3 Qa6 Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qba Qoa Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import ProtectedGlobal.
Import QaCe Qc7 QkC Qab QtR QaRQ QaRT Q8Q QaRP Qa2e Qa0d QaRV QaRW QaRX QaRY Qli QTX Qae.
Import byte alignment.
Theorem Ycbi {F}(start s t:state 64 F)key ret:List.In key YuR ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBF s ->evaluate(YBF,s)=(Some(panSem.Return ret),t) ->exists p hi,FLOOKUP(globals t)key=Some(ValWord p) /\aligned 3 p/\w2n p+4<=dimword 64/\length_bytes t p(n2w 0)(YcbI hi) /\YaUg(YcbI hi)=n2w 0.
Proof.
intros K M Base Enter Run;destruct(Ycbh start s t key ret K M Base Enter Run)as(p&hi&mid&lo&tail&before&after&fin&Shape&Nonzero&Before&Ptr&Fill&At&End&Frame& (hp&H& (Floor&Limit) &Align) &Bytes).
pose proof(YJ _ _(proj1 M)_ _ Before)as C.
pose proof(YcbZ before after key p hi mid lo C Ptr ltac:(pose proof(w2n_lt hp);lia)Fill)as Write.
assert(Cursor:Yn after hp)by(unfold Yn;rewrite(proj1 Write);exact H).
pose proof(Ycbc key K)as ShapeTail;unfold after_address in ShapeTail;rewrite Shape in ShapeTail;cbn iota in ShapeTail.
assert(Eval:evaluate(YcRb key,before)=(Some(panSem.Return ret),fin)).
{ rewrite Shape,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Fill;exact End. }
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &Stable) &_) &_) &_).
exists p,hi;split.
- rewrite(f_equal snd Frame:globals t=globals fin),(Yap _ _ Closed(_,before)C Stable _ _ Eval);exact Ptr.
- split;[exact Align|split;[pose proof(w2n_lt hp);lia|]].
split;[|exact Nonzero];apply(YcbT after t p hi);[|exact Bytes].
intros i I;set(a:=(p+n2w i)%w).
assert(Low:w2n(byte_align a)+8<=w2n hp).
{ unfold byte_align;rewrite w2n_align;change(w2n a/8*8+8<=w2n hp);unfold a;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Ycbe tail ShapeTail after fin ret hp(byte_align a) (YJ _ _(proj1 M)_ _ At)Cursor Limit Low End)as Kept.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(Dom:memaddrs t=memaddrs after)by(rewrite Dt,(YbJ _ _ _ _ Enter),(YbJ _ _ _ _ At);reflexivity).
assert(Be:be t=be after)by(rewrite Bt,(QTX.reached_byte_order _ _ _ _ Enter),(QTX.reached_byte_order _ _ _ _ At);reflexivity).
unfold Yh4,mem_load_byte;rewrite Dom,Be,(f_equal fst Frame:memory t=memory fin),Kept;reflexivity.
Qed.
Theorem Ycbj {F}(s t:state 64 F)p hi:aligned 3 p ->w2n p+4<=dimword 64 ->code t=Yi ->memaddrs t=memaddrs s ->be t=be s ->memory t p=memory s p ->length_bytes s p(n2w 0)(YcbI hi) ->YaUg(YcbI hi)=n2w 0 ->YSX t p.
Proof.
intros Align Fit C Dom Endian Keep Bytes Flag;apply(YcbH t p(YcbI hi)C ltac:(change(4<=18);lia));[|exact Flag].
apply(YcbT s t p hi);[|exact Bytes];intros i Small.
assert(A:byte_align(p+n2w i)%w=p).
{ apply word_eq_w2n;unfold byte_align;rewrite w2n_align;change(w2n(p+n2w i)%w/8*8=w2n p).
rewrite Yo by lia;apply aligned_w2n in Align;change(w2n p mod 8=0)in Align;lia. }
unfold Yh4,mem_load_byte;rewrite Dom,Endian,A,Keep;reflexivity.
Qed.
End QaRZ.
Module QaRa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbp Qt1 QJ Qaf QT QN QY QaCe QuP QaCf Qav QG Qak Qbk Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal QsJ Qgy.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Definition Ycbk {F}(start last:state 64 F):Prop:=exists before,evaluate(fst(split_sequence 13 Yqd),set_locals FEMPTY(dec_clock start))=(None,before) /\ evaluate(Y7S,before)=(None,last).
Lemma Ycbl {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start sys s ->exists u v ret last,reached QG.entry_call start YBF u/\evaluate(YBF,u)=(Some(panSem.Return ret),v) /\ Yj last=Yj v/\reached YD8 last sys s/\code last=Yi/\ Ycbk start last.
Proof.
intros C Path;destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L]end.
destruct before_system_fork as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(YbdV _ _ 13 Yqd main sys s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcRt 13 Yqd main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y7S YD8)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YJ _ _ C _ _ From).
destruct(Ya5 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _ Closed Y7S _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y7S,x)=(None,_) |- _=>destruct(Ydi x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YBF,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact Frame|split;[exact Rest|split]]].
*exact(YJ _ _ C _ _(reached_child _ _ _ _ _ _ From Edge)).
*exists x;split;[exact Prefix|assumption].
Qed.
Lemma Ycbm {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start sys s ->exists u v ret last,reached QG.entry_call start YBF u/\evaluate(YBF,u)=(Some(panSem.Return ret),v) /\ Yj last=Yj v/\reached YD8 last sys s/\code last=Yi.
Proof.
intros Code At.
destruct(Ycbl start s Code At)as(u&v&ret&last&Visit&Run&Frame&Path&C&_).
exists u,v,ret,last;exact(conj Visit(conj Run(conj Frame(conj Path C)))).
Qed.
End QaRa.
Module QWy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QdV QaX QZ Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QjV Qdy.
Definition system_fields:=match YbSq with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YN6 system_fields.
Import QaJ QsD QaNP QbH Qyf Qai Qac Qbx.
Theorem Ycbn {F}(start last:state 64 F)msg ptr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YhS last ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->Ya last(strlit "target")ptr ->Yl last msg 104=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(YeW _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdH _ _ _ _ _ Steps)as Reach.
pose proof(Yay _ _ _ _ Reach)as Order.
pose proof(YLY start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Ym5 _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 YbT2),(proj2 YbT2)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YI _ _ _ _ B Map)as Mu;destruct(YbSg st _ _(proj1 Map)Arena B)as(m& -> &Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:QaNP.target_fact ptr 104 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(YcRW ptr entry last m Fact Rest)as(_&Ml&R&_&Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exact(Cell eq_refl).
Qed.
End QWy.
Module QaRb.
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
Import QaNU Qdy.
Import QaHH QrL QWy QaN.
Fixpoint record_store_prefix(key:mlstring)(size:N)(steps:nat)(p:prog 64):option(prog 64):=match steps with|O=>Some p|S n=>match p with Seq(Store addr _)b=>match b,Yzz key addr with|Store _ _,_=>None|_,Some off=>if off<? size then record_store_prefix key size n b else None|_,_=>None end|_=>None end end.
Lemma Ycbo {F} key size n p q:record_store_prefix key size n p=Some q ->forall(s last:state 64 F)base rest target,mapped s ->Ya s key base ->w2n base+size<=dimword 64 ->follows_route(List.repeat seq_second n++rest)p s target last ->exists u,reached p s q u/\follows_route rest q u target last/\locals u=locals s/\globals u=globals s/\be u=be s/\ forall a,w2n a<w2n base ->memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p Check s last base rest target M K Fit Path.
- injection Check as<-;exists s;split;[apply reached_root|auto 8].
- destruct p;try discriminate Check;destruct p1;try discriminate Check.
lazymatch type of Check with context[Yzz _ ?addr]=>idtac end||cbn[record_store_prefix]in Check.
lazymatch type of Check with context[Yzz _ ?addr]=>destruct(Yzz key addr)as[off|]eqn:Off end.
all:assert(Ne:forall a v,p2<>Store a v)by(destruct p2;intros;discriminate).
2:destruct p2;discriminate Check.
assert(Red: (if off<? size then record_store_prefix key size n p2 else None)=Some q)by(destruct p2;exact Check||discriminate).
destruct(off<? size)eqn:Sm in Red;[apply N.ltb_lt in Sm|discriminate].
destruct Path as(b&z& [= <-] &Edge&Tail);inversion Edge;subst;[exfalso;eapply Ne;reflexivity|].
lazymatch goal with E:evaluate(Store ?a ?e,s)=(None,z) |- _=>pose proof(Ybm _ _ _ _ E)as(L&G);pose proof(evaluate_invariants _ _ _ _ E)as(_&_&Byte&_);pose proof(record_store key size a e off Off Sm F s z None base)as Keep;destruct(IH _ Red z last base rest target(YI _ _ _ _ E M)ltac:(unfold Ya;rewrite L;exact K)Fit Tail)as(u&Here&End&Loc&Glob&Endian&Mem);exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Here]|];split;[exact End|split;[congruence|split;[congruence|split;[congruence|intros x Low;rewrite(Mem x Low);exact(proj1(Keep x M K Fit Low E))]]]]end.
Qed.
Example system_environment_store_check:record_store_prefix(strlit "te")200 5 YcS4=Some YbSq.
Proof. reflexivity. Qed.
Definition Ycbp:=match record_store_prefix(strlit "m")176 12 QWy.system_fields with Some q=>q|None=>Skip end.
Example system_message_store_check:record_store_prefix(strlit "m")176 12 QWy.system_fields=Some Ycbp.
Proof. reflexivity. Qed.
End QaRb.
Module QaRc.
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
Import QjY QdV QaX.
Import QaNV Qdy.
Definition Ycbq:=List.tl YHt.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Example environment_route_to_output:unique_route(binding_tail::Ycbq)YN6 YcSA YhS.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaRc.
Module QaRd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qce QaT Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdT Qh7 QdN QkM QGk.
Lemma Ycbr {F}(s:state 64 F)out sp fp tab ks ns ord pos size stride cap:YdQ s tab ks ns ord pos size stride cap ->w2n out+96<=w2n tab ->YbkF out sp fp ks ns ord stride cap.
Proof.
intros((Lo&Ns&_) &Keys&Nodes&_)Before a Cell.
change(a=(out+n2w 80)%w \/a=(out+n2w 88)%w)in Cell.
destruct Cell as[->| ->];unfold YwA;rewrite Yo by(pose proof(w2n_lt tab);lia);repeat split;left;lia.
Qed.
Lemma Ycbs {F}(s:state 64 F)out sp fp tab stop size stride:YyG s tab stop size stride ->w2n out+96<=w2n tab ->Ybkb s out sp fp stop tab.
Proof.
intros(_&_&Bounds&ks&ns&ord&half&Lay&Head&Empty&Min&_)Before.
exists ks,ns,ord,(n2w 0),size,stride,(2*half),(n2w 1).
split;[lia|split;[lia|split;[right;lia|split]]].
- exact(Ycbr s out sp fp tab ks ns ord(n2w 0)size stride(2*half)Lay Before).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact Lay]]]].
Qed.
End QaRd.
Module QaRe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QdV QaX QZ Qa3 Qa6 Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaN QjV Qdy QsD.
Import extra.
Import QaRd Qce QdT Qab QbH.
Definition warm_tail:=let fix skip_stores(p:prog 64):prog 64:=match p with Seq(Store _ _)q=>skip_stores q|DecCall _ _ _ _ q=>q|_=>Skip end in skip_stores system_fields.
Definition Ycbt:=spine_route YN6 warm_tail.
Definition Ycbu {F}(last:state 64 F)msg:=exists u tab stop,mapped u/\Ya u(strlit "aa")tab/\sourceBase<=w2n tab/\w2n msg+176<=w2n tab/\YyG u tab stop 20 24/\ Ybkb u(msg+n2w 48)%w(n2w 0)(n2w 0)stop tab/\follows_route Ycbt warm_tail u YhS last.
Definition Ycbv {F} ds p:=forall(s last:state 64 F)msg,mapped s ->YpK s msg ->follows_route ds p s YhS last ->Ycbu last msg.
Lemma Ycbw {F} e v ds b:Store e v<>b ->@Ycbv F ds b -> @Ycbv F(seq_second::ds)(Seq(Store e v)b).
Proof.
intros Ne More s last msg M A(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>exact(More _ _ msg(YI _ _ _ _ E M)(Y2s _ _ _(proj2(Ybm _ _ _ _ E))A)Tail)end.
Qed.
Lemma warm_binding {F}:@Ycbv F(binding_tail::Ycbt)(DecCall(strlit "aa")One(strlit "htab_new")(YHS 20 4)warm_tail).
Proof.
intros s last msg Map(tab&fp&sp&Ptr&Ord&End)(q&u& [= <-] &Edge&Rest).
pose proof(proj1 Ptr)as Hp;destruct Ord as(Low&Hi&_&_&_&Al&_).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),?fin) |- _=>destruct E as(vs&Args&Look&_);cbn[YHS extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 Map),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y4J ent fin tab 20 24 4 _ Map Hp Low Hi Al eq_refl eq_refl eq_refl B)as(-> &stop&New)end;lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,tab,stop;split;[exact(YI _ _ _ _ B Map)|];split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Low|];split;[exact End|split;[exact New|split;[apply Ycbs with(size:=20)(stride:=24);[exact New|rewrite Yo by(pose proof(w2n_lt tab);lia);lia]|exact Rest]]]]end end.
Qed.
Theorem Ycbx {F}:@Ycbv F system_field_steps system_fields.
Proof. repeat(apply Ycbw;[discriminate|]);apply warm_binding. Qed.
Import Q5K Qah Qbx QaJ QaNZ Qaw Qyf Qai QaX Qac.
Import SourceSemantics.
Theorem Ycby input ctxt s0 k last msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhS last ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->Ycbu last msg.
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YeW _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(Yay _ _ _ _(YdH _ _ _ _ _ Steps))as Order.
pose proof(YLY start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
rewrite(proj1 YbT2),(proj2 YbT2)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YI _ _ _ _ B Map)as Mu;destruct(YcSl st _ _(proj1 Map)Arena B)as(m& -> &Region&Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in*end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(Ym5 _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as<-.
exact(Ycbx entry last m Mu Region Rest).
Qed.
Import QuS QaT QaL Qae.
Definition Ycbz:=match warm_tail with Seq _ q=>q|_=>Skip end.
Definition Ycc0:=spine_route YN6 Ycbz.
Lemma Ycc1:warm_tail=Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))Ycbz/\Ycbt=seq_second::Ycc0.
Proof. split;reflexivity. Qed.
Example warm_publication_route:unique_route Ycbt YN6 warm_tail YhS.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycc2 {F}(last:state 64 F)msg:Ycbu last msg ->Ya last(strlit "m")msg ->exists next tab stop,mapped next/\Ya next(strlit "m")msg/\Yao next msg 152 tab/\sourceBase<=w2n tab/\w2n msg+176<=w2n tab/\ YyG next tab stop 20 24/\follows_route Ycc0 Ycbz next YhS last.
Proof.
intros(u&tab&stop&M&Aa&Base&Low&Created&Layout&Route)Bound.
assert(Msg:Ya u(strlit "m")msg).
{ unfold Ya in*;rewrite<-(Ym5 _ _ _ _(strlit "m")u last warm_publication_route ltac:(vm_compute;reflexivity) (proj1 M)Route);exact Bound. }
rewrite(proj1 Ycc1),(proj2 Ycc1)in Route.
destruct Route as(q&next& [= <-] &Edge&Tail);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Store _ _,u)=(None,_) |- _=>rename E into W end.
destruct(YbmL u next _(Var Local(strlit "aa"))_(panSem.Word tab) (Ybg u _ msg(n2w 152)Msg)Aa W)as(Access&Store&Other).
pose proof(proj1(evaluate_invariants _ _ _ _ W))as Dom;destruct Created as(H&Al&Size&Empty).
exists next,tab,stop;split;[exact(YI _ _ _ _ W M)|split;[unfold Ya;rewrite(proj1(Ybm _ _ _ _ W));exact Msg|]]. split;[split;[rewrite Dom;exact Access|exact Store]|split;[exact Base|];split;[exact Low|split;[|exact Tail]]].
split;[unfold Yn;rewrite(proj2(Ybm _ _ _ _ W));exact H|split;[exact Al|split;[exact Size|]]].
apply(YPH u next stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Small;unfold Yl;apply Other;intro Eq;apply(f_equal w2n)in Eq.
rewrite !Yo in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QaRe.
Module QTv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QdV QaX QZ Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaN Qdy.
Import extra.
Import Qce Qab.
Import alignment.
Import QaRe QuS QaT QaL Qae Qhl.
Definition warm_final_fields:=match Ycbz with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route YN6 warm_final_fields.
Lemma storage_constructor_shape:Ycbz=DecCall(strlit "ak")One(strlit "htab_new")(YHS 52 4)warm_final_fields/\Ycc0=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.
Definition Ycc3 {F}(s:state 64 F)msg tab hp:=mapped s/\Ya s(strlit "m")msg/\Yao s msg 152 tab/\w2n msg+176<=w2n tab/\YyG s tab hp 20 24.
Lemma Ycc4 {F}(s t:state 64 F)msg tab old stop:Ycc3 s msg tab old ->mapped t ->Ya t(strlit "m")msg ->Yn t stop ->aligned 3 stop ->w2n old<=w2n stop<=w2n Yy ->memaddrs t=memaddrs s -> (forall a,w2n a+8<=w2n old ->(a=(msg+n2w 152)%w \/w2n tab<=w2n a) ->memory t a=memory s a) ->Ycc3 t msg tab stop.
Proof.
intros(_&_& (D&Field) &Low&_&_&Room&Empty)M Msg Heap Al Grow Dom Keep.
split;[exact M|split;[exact Msg|split;[split;[rewrite Dom;exact D|unfold Yl in*;rewrite Keep;[exact Field|rewrite Yo by(pose proof(w2n_lt old);lia);lia|auto]]|split;[exact Low|]]]].
split;[exact Heap|split;[exact Al|split;[lia|]]];apply(YPH s t old stop tab _ _ _ Empty ltac:(lia)Dom).
intros off O;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt old);lia);[lia|right;lia].
Qed.
Lemma Ycc5 {F}(s last:state 64 F)msg tab hp:Ycc3 s msg tab hp ->sourceBase<=w2n tab ->follows_route Ycc0 Ycbz s YhS last ->exists u stop,Ycc3 u msg tab stop/\Ya u(strlit "ak")hp/\w2n hp+88<=w2n stop/\follows_route warm_final_steps warm_final_fields u YhS last.
Proof.
intros Own Low Route;pose proof Own as(M&Msg&Field&Before&Heap&Al&Room&Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q&u& [= <-] &Edge&Rest).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>destruct E as(vs&Args&Look&_);cbn[YHS extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y4J ent fin hp 52 56 4 _ M Heap ltac:(lia) (proj2 Room)Al eq_refl eq_refl eq_refl B)as(-> &stop&H&Align&Range&New);lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj(proj1 Range)Rest)]];apply(Ycc4 s u msg tab hp stop Own(YI _ _ _ _ B M));[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact H|exact Align|lia|exact(proj1(evaluate_invariants _ _ _ _ B))|intros a Bound _;exact(Ybjo ent fin hp _ a M Heap(proj2 Room)Bound B)]end end end.
Qed.
Definition Ycc6:=Seq Skip YhS.
Lemma Ycc7:warm_final_fields=Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))Ycc6/\warm_final_steps=[seq_second;seq_second].
Proof. split;reflexivity. Qed.
Lemma Ycc8 {F}(s last:state 64 F)msg tab hp ak:Ycc3 s msg tab hp ->Ya s(strlit "ak")ak ->follows_route warm_final_steps warm_final_fields s YhS last ->Ycc3 last msg tab hp/\Yao last msg 160 ak.
Proof.
intros Own Ak Route;pose proof Own as(M&Msg&_&Low&H&Al&Room&_).
rewrite(proj1 Ycc7),(proj2 Ycc7)in Route.
destruct Route as(q&u& [= <-] &E&q2&z& [= <-] &Sk&_& <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as<- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(Ybm _ _ _ _ W)as(L&G).
destruct(YbmL s _ _(Var Local(strlit "ak"))_(panSem.Word ak)(Ybg s _ msg(n2w 160)Msg)Ak W)as(Access&Written&Same).
split;[|split;[rewrite(proj1(evaluate_invariants _ _ _ _ W));exact Access|exact Written]].
eapply(Ycc4 s _ msg tab hp hp Own(YI _ _ _ _ W M));[unfold Ya;rewrite L;exact Msg|unfold Yn;rewrite G;exact H|exact Al|lia|exact(proj1(evaluate_invariants _ _ _ _ W))|].
intros a Bound Case;apply Same;intro Eq;subst a;destruct Case as[Eq|Above].
- apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
- rewrite Yo in Above by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import SourceSemantics.
End QTv.
Module QaRf.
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
Import QaM QvB Qav Qbp QlJ QG QcT QkC QaJ Qcj Qg0 QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qcj.
Import Parameters.
Import QaJ Qav QPZ.
Import alignment.
Definition Ycc9(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "m")&&bool_decide(f=strlit "msg_new") |Seq panLang.Skip(DecCall k _ _ _ _)=>bool_decide(k=strlit "empty") |Seq(panLang.Call _ f(Var Local k::_))_=>bool_decide(k=strlit "aa")&&bool_decide(f=strlit "htab_set") |_=>false end.
Example ordinary_writers_exclusion:forallb(YaF Ycc9 writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example ordinary_init_exclusion:forallb(YaF Ycc9 YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YccA {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Ycc9 p=true ->reached QG.entry_call s p u ->YgH u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgB YoO)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU Ycc9 YjX ordinary_init_exclusion YgB(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgB,?st)=(None,?a) |- _=>pose proof(Yy6 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgH a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YV5 YoO a 0)by(apply(Yb2o YoO a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLX YoO a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(YbdS YoO a 0 C B Rel Ycc9 ordinary_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QaRf.
Module QaRg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM Qa5 QaX Qa3 Qax Qa6 Qad QpZ Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QkB Qet Qae Qa9y QpZ QdF Qad.
Local Opaque evaluate Yi.
Theorem YccB {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists te,Yn s te/\ret=ValWord te/\Yn t(Yab te(n2w 176)) /\ (w2n te<=w2n Yy ->w2n te+176<=w2n(Yab te(n2w 176))).
Proof.
intros C E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdX st u(n2w 176)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yrk _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(YuE _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YM2 in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYE in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbSW st z _ Ce Clear)as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab m(n2w 176))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yab m(n2w 176))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qbe Qdy QbH QeE Qcx QaRf QaCk QaG4 Qac.
Theorem YccC {F}(start s:state 64 F)msg tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaeU s ->Ya s(strlit "m")msg ->Yn s tab ->w2n msg+176<=w2n tab.
Proof.
intros M Base At Msg Ht.
destruct(YeW _ _ _ _ _ _ paid_region_route(proj1 M)At)as(en&Site&Steps).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct Steps as(q&bound& [= <-] &Edge&Path).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ paid_region_route(proj1 Me)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &B& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
destruct(YccB(set_locals ls(dec_clock en))z val(proj1 Me)B)as(m&Ptr& -> &Next&Grow).
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YI _ _ _ _ B Me).
pose proof(Ym5 _ _ _ _(strlit "m")b s YbeP(proj2(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Lm.
unfold Ya in Msg;rewrite Lm in Msg;change(Ya b(strlit "m")msg)in Msg.
assert(Mm:Ya b(strlit "m")m)by apply YaT;unfold Ya in Msg,Mm;rewrite Mm in Msg;injection Msg as<-.
destruct(YccA start en Y0T M Base eq_refl Site)as(h&H&Lo&Fit&Al).
change(Yn en m)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as ->.
specialize(Grow Fit).
pose proof(YtA _ _ YbeM _ _ b s YbeP(proj1(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Prefix.
destruct(YfM _ _ _ _ _ Prefix)as(last&Run&Eq);change(evaluate(YbeO,b)=(None,last))in Run.
assert(Gb:globals last=globals b).
{ apply(proj1(proj2(YbwL _ installed_message_fields b last m Mb(YaT _ _ _)ltac:(pose proof(w2n_lt(Yab m(n2w 176)));lia)Run))). }
pose proof(f_equal snd Eq)as Gl;change(globals last=globals s)in Gl;unfold Yn in Ht;rewrite<-Gl,Gb in Ht;change(Yn z tab)in Ht;unfold Yn in Ht,Next;rewrite Next in Ht;injection Ht as<-;exact Grow.
Qed.
End QaRg.
Module QaRh.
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
Import QWy QaRc.
Lemma YccD {F}(s t:state 64 F)te ret:code s=Yi ->Yn s te ->w2n te<=scratchStart ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->w2n te+176<=w2n(Yab te(n2w 176))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdX st u(n2w 176)val C eq_refl B)as(p&Old&Space&Lim&_)end.
change(Yn s p)in Old;unfold Yn in Old,Hp;rewrite Hp in Old;injection Old as<-.
exact(conj(Space Hi)Lim).
Qed.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Definition YccE:=List.skipn 12 QWy.system_field_steps.
End QaRh.
Module Qyo.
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
Import Qhl Qag Qbv QaH.
Definition YBj f:=negb(existsb(fun n=>bool_decide(f=strlit n))["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";"verify_stateless_new_payload"]).
Example message_transaction_pointer:forallb(Qag.entry_ok(strlit "ts")YBj)(functions guestAst)=true/\ keeps_key(strlit "ts")YBj Ybe=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reached_byte_order {F} root(start:state 64 F)p s:reached root start p s ->be s=be start.
Proof.
intros R;induction R;[reflexivity|rewrite<-IHR;destruct H;try reflexivity].
all:match goal with E:evaluate(_,?s)=(_,?t) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
End Qyo.
Module QaRi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj QaO Qgb.
Import QaX QAn QbL Qzz QQc QcH Qgv.
Import QaMF QaPa QaPb QaRD QaRG QaRE QaMN QaLY Qyo Qba QaPZ Qa6J.
Theorem YccF {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->Ycai start h hdr ->reached QG.entry_call start Yb1R s ->Ydq s h hp live kinds ->live node ->kinds node=extension_block ->Yek s h hp live kinds key len ->Ya s(strlit "node")node ->YkE s key len level ptr size ->Ya s(strlit "go")(n2w 0) ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcB s hdr ->evaluate(Yb1R,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\YHB s t h hp live kinds r tag/\YcB t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfI live child/\memory t=memory s/\globals t=globals s).
Proof.
intros M B Suffix At Pool In Kind Buf N(K&Len&Lv&P&V)Off Bound Low T E.
destruct(YcJm start s t node key level len M At N K Lv Len Bound E)as(en&fin&seg&sl&pl&Site&Run&_&Mem&Gl&RetMem&RetGl&Keep&Exit&Se&Sl&Pl&Seg&Size&A&Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(YbJ _ _ _ _ Site),(YbJ _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qyo.reached_byte_order _ _ _ _ Site),(Qyo.reached_byte_order _ _ _ _ At);reflexivity).
destruct(YRe s en h hp live kinds Mem Gl D BE)as(Pen&Ben).
assert(Te:YcB en hdr)by(apply(Yqi s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:Ya en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_);pose proof(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct(Ycah en fin h hp live kinds hdr node(YJ _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_&_&_&R&On&Ns&Nc&Valid&_&M1&G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(Ycal start en fin h hp live kinds hdr node key len level seg sl pl ptr size M B Suffix Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne(Keep(strlit "key")_ ltac:(repeat split;discriminate)K)(Keep(strlit "level")_ ltac:(repeat split;discriminate)Lv)(Keep(strlit "klen")_ ltac:(repeat split;discriminate)Len) (Keep(strlit "vptr")_ ltac:(repeat split;discriminate)P)(Keep(strlit "vlen")_ ltac:(repeat split;discriminate)V)Se Sl Pl ltac:(rewrite Mem;exact Seg)ltac:(rewrite Mem;exact Size)Bound Short Blen Run)as(r&tag&R& (nh&more&ks&Pf&Hit&Kr&Grow&Buff) &Tf).
destruct(YRe fin t h nh more ks RetMem RetGl D2 B2)as(Pt&Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold Ya;rewrite(Ybf(strlit "go")YcJj eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split]].
+exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]].
+apply(Yqi fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End QaRi.
Module QaRj.
Import QaOC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW Qxs Qaa.
Import Parameters.
Import QqW Qnj QaI Qgb.
Import QaX QAn QaN QbL Qzz QVn Qgv.
Import QaPa QaPb QaLd QaM8 QQc Qxs QaPP QaLT.
Lemma YccG {F}(s:state 64 F)h hp live kinds key len pl name:Yek s h hp live kinds key len ->w2n pl<w2n len ->Ya s name key ->Ya s(strlit "pl")pl ->exists i,i<16/\eval s(YcJr name)=Some(ValWord(n2w i)).
Proof.
intros Buf Less K L;pose proof(proj2(YcXW s h hp live kinds key len Buf)_ Less)as Byte;rewrite n2w_w2n in Byte.
destruct(Yboh s(key+pl)%w Byte)as(i&Range&V);exists i;split;[exact Range|].
unfold YcJr;rewrite(YcJd _ _(key+pl)%w);[exact V|cbn[eval extra.OPT_MMAP];rewrite K,L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Theorem YccH(track:bool) {F}(s t:state 64 F)h hp live kinds hdr br child i idx name:Ydq s h hp live kinds ->live br ->kinds br=branch_block ->YfI live child ->(Yj9 track)s hdr ->w2n hdr<=w2n h ->i<16 ->eval s idx=Some(ValWord(n2w i)) ->Ya s(strlit "br")br ->Ya s name child ->evaluate(YbcI idx name,s)=(None,t) ->Ydq t h hp live kinds/\(Yj9 track)t hdr/\(forall k l,Yek s h hp live kinds k l ->Yek t h hp live kinds k l) /\locals t=locals s.
Proof.
intros P In Kind V T Low Small I Br Ch E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YcKy s t h hp live kinds br i child addr(Var Local name)P In Kind Small V A Ch E)as(Pt&Buf).
destruct(YbQ s t addr(Var Local name)(slot_address br i)child A Ch E)as(_&_&Away);destruct(Ybm _ _ _ _ E)as(Loc&Gl).
pose proof P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_);pose proof(proj1 Blocks br In)as Fit;rewrite Kind in Fit;cbn[YcY]in Fit;specialize(Above br In).
split;[exact Pt|split;[apply((Y6X track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Cap;apply Away;intros ->;unfold slot_address in Cap;rewrite Yo in Cap by(pose proof(w2n_lt hp);lia);lia]|exact(conj Buf Loc)]].
Qed.
Definition YccI {F} := @YccH true F.
End QaRj.
Module QaRk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW Qaa.
Import Parameters.
Import QqW Qnj Qgb.
Import QaX QAn QbL Qgb.
Import asm.
Import QAn QaLd QER QaRj QaQ4 QaOH QaMD QaPZ Qzz QQc QcH.
Theorem YccJ {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJt s ->Ydq s h hp live kinds ->live br ->kinds br=branch_block ->YfI live child ->Yek s h hp live kinds seg sl ->w2n pl<w2n sl ->w2n hdr<=w2n h ->YcB s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sal")(sl-pl)%w ->Ya s(strlit "pl")pl ->evaluate(YcJt,s)=(None,t) ->YHB s t h hp live kinds br branch_block/\YcB t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Run.
let q:=eval hnf in YcJt in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args(YbcI(YcJr(strlit "seg"))(strlit "ex")),s)=(None,t))in Run.
destruct(YBz _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:Yek s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(Y87 _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yo by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':Ya en(strlit "nib")(seg+off)%w/\Ya en(strlit "nlen")(sl-off)%w/\Ya en(strlit "child")child).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&C).
pose proof(YcVl start en u h hp live kinds(seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(YcYi start en u h hp live kinds(seg+off)%w(sl-off)%w child val M B Enter Pool Suf N L C Valid Alloc)as(-> &Pu&Bu).
destruct(YcXn en u h hp live kinds _ extension_block Pool Pu Bu)as(nh&more&ks&P2&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "ex")hp/\Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Ex&Seg2&Pl2);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(YccG after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i&Small&Idx).
destruct(YccI after fin h nh more ks hdr br hp i(YcJr(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf&Tf&Last&_).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End QaRk.
Module QaRl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP Qaa.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qgb.
Import asm.
Import QAn QaLd QER QaRj QaMD QaPZ Qzz QQc QcH QaPR QaM7.
Theorem YccK {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJu s ->Ydq s h hp live kinds ->live br ->kinds br=branch_block ->Yek s h hp live kinds rk rl ->w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->YcB s hdr ->Ya s(strlit "br")br ->Ya s(strlit "idx")(n2w i) ->Ya s(strlit "rk")rk ->Ya s(strlit "kal")(rl-pl)%w ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(YcJu,s)=(None,t) ->YHB s t h hp live kinds br branch_block/\YcB t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Run.
let q:=eval hnf in YcJu in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(YbcI(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(YBz _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:Yek s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(Y87 _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yo by(pose proof(w2n_lt rl);lia);lia).
assert(Args':Ya en(strlit "nib")(rk+off)%w/\Ya en(strlit "nlen")(rl-off)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&P&Len).
destruct(YcXa start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_&_&Tu&_).
destruct(YcKw start en u h hp live kinds(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf N L P Len Alloc)as(-> &Pu&Bu).
destruct(YcXn en u h hp live kinds _ leaf_block Pool Pu Bu)as(nh&more&ks&P2&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "lf")hp/\Ya after(strlit "idx")(n2w i))by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Lf&Id);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(YccI after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf&Tf&Last&_).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End QaRl.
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
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO Qkd QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QgE QaO Qgb.
Import QaX QAn QbL Qgb.
Import asm.
Import QBA QAn QaLd Q1e QaD QfL QaRl QaRj QaM9 QaOE QQc QaPZ QcH Qzz.
Theorem YccL {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJs s ->Ydq s h hp live kinds ->live br ->kinds br=branch_block ->Yek s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->YcB s hdr ->Ya s(strlit "br")br ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(YcJs,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\YHB s t h hp live kinds br branch_block/\YcB t hdr.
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
destruct(Yml u _(Var Local(strlit "br"))br ret BrU Return)as(-> & ->);split;[reflexivity|].
assert(Args:Ya en(strlit "rk")rk/\Ya en(strlit "pl")pl/\Ya en(strlit "kal")(rl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K&PlE&Kal);pose proof(branch_guard en _(rl-pl)%w(n2w 0)Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(Yri _ _ _ _ G)in Choice.
destruct(YcL0 en u h hp live kinds br(strlit "vptr")(strlit "vlen")ptr size Pool In Kind BrE Pe Ve Choice)as(nh&more&ks&Pf&Member&Kbr&_&Grow&Keep).
split;[exists nh,more,ks;auto 7|exact(YcVg en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(Ym8 _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite<-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(YvS _ _ _ _ _ _ _ _ AtDec Choice)as(iw&last&ReadI&AtSeq&Run& ->).
destruct(YccG en h hp live kinds rk rl pl(strlit "rk")Buf Less K PlE)as(i&Small&I);change(eval en(YcJr(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as<-.
destruct(Ya2 _ _ _ _ Run)as(z&Check&Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in*end.
pose proof(YID _ _ inner z(YJ _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:Ya inner(strlit "br")br/\Ya inner(strlit "idx")(n2w i) /\Ya inner(strlit "rk")rk/\Ya inner(strlit "kal")(rl-pl)%w/\Ya inner(strlit "pl")pl/\Ya inner(strlit "vptr")ptr/\Ya inner(strlit "vlen")size)by(unfold inner,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI&Id&Ki&Ka&PlI&Pi&Vi);exact(YccK start inner last h hp live kinds hdr br rk rl pl i ptr size M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Alloc).
Qed.
End QaRm.
Module QaRn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QbL Qgb.
Import asm.
Import QBA QAn QaLd Q1e QaD QaLf QaRE QaRk QaRm QaRj QaPZ Qzz QQc QcH.
Theorem YccM {F}(start:state 64 F)h hdr:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->Ycai start h hdr.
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
assert(First:Ydq u h hp live kinds/\YcB u hdr/\forall k l,Yek s h hp live kinds k l ->Yek u h hp live kinds k l).
{ destruct(YcJx start en u _ _ _ DirAt Direct)as[(_&Put)|(_&Skip)].
- destruct(YccG en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i&Small&Id).
destruct(YccI en u h hp live kinds hdr br child i(YcJr(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu&Tu&Keep&_);auto.
- rewrite evaluate_eqn in Skip;injection Skip as<-;auto. }
destruct First as(Pu&Tu&KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in*end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in*end.
assert(Ku:forall k w,framed k direct=true ->Ya en k w ->Ya u k w)by(intros k w Fd H;unfold Ya;rewrite(Ybf k direct Fd _ _ _ Direct I);exact H).
assert(Second:YHB u z h hp live kinds br branch_block/\YcB z hdr).
{ destruct(YcJx start u z _ _ _ WrapAt Wrap)as[(Act&Alloc)|(_&Skip)].
- exact(YccJ start u z h hp live kinds hdr br child seg sl pl M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku(strlit "br")_ eq_refl Be)(Ku(strlit "child")_ eq_refl Ce)(Ku(strlit "seg")_ eq_refl Seg)(Ku(strlit "sal")_ eq_refl Sal)(Ku(strlit "pl")_ eq_refl PlE)Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as<-;split;[exists hp,live,kinds;auto 8|exact Tu]. }
destruct Second as((nh&more&ks&Pz&Bz&Kz&Grow&KeepZ) &Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->Ya s k w ->Ya z k w).
{ intros k w Fd Fw Ne H;unfold Ya;rewrite(Ybf k wrap Fw _ _ _ Wrap I),(Ybf k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YccL start z fin h nh more ks hdr br rk rl pl ptr size ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf))Rem Low Tz(K(strlit "br")_ eq_refl eq_refl ltac:(discriminate)Br)(K(strlit "rk")_ eq_refl eq_refl ltac:(discriminate)Rk)(K(strlit "rl")_ eq_refl eq_refl ltac:(discriminate)Rl)(K(strlit "pl")_ eq_refl eq_refl ltac:(discriminate)Pl)(K(strlit "vptr")_ eq_refl eq_refl ltac:(discriminate)P)(K(strlit "vlen")_ eq_refl eq_refl ltac:(discriminate)V)Last)as(R& (nh2&final&tags&Pf&Bf&Kf&Grow2&KeepF) &Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Bf|split;[exact Kf|split]]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1&X);destruct(Grow2 n H1)as(H2&Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.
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
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB Qkd QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj QgE QaB QGo Qgb.
Import QaX QAn QbL Qzz Q6T QQc QaMF Qgb Qa6F QQr Qtj QaOr QcH QaMN QGo QaRi QaRn QaQz QaQo QaLX QaFi QaPZ.
Theorem YccN {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yrb s ->Ydq s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->YcB s hdr ->evaluate(Yrb,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\YHB s t h hp live kinds r tag/\YcB t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in Ydq t h hp live kinds/\YcB t hdr/\Yek t h hp live kinds key len/\Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfI live child/\ forall a,YYp live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yrb in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym8 _ _ _ _ G)in E;destruct(YvS _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yxc s node 0(n2w 2)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya2 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 2))by reflexivity.
destruct(YcGm en x(n2w 2)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya2 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y2i;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof(YcWc en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcLW en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 2))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 2)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)Ku)as T2.
rewrite(Ym8 _ _ _ _ T1),(Yri _ _ _ _ T2)in Choice.
assert(Args:YkE u key len level ptr size)by(unfold YkE,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _(If ?g ?yes(If ?f ?m ?n))_=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes(If f m n)u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
destruct(YccF start u z h hp live kinds hdr node key len level ptr size M B(YccM start h hdr M B Low)Ext Post In Kind(KeepBuf _ _ Buf)Nu Args Off Bound Low Tu Choice)as[(r&tag&R&Done& (nh&more&ks&Pf&Hit&Kr&Grow&Bf) &Tf)|(R&On&Ns&Nc&Valid&Mem&Gl)].
- left;exists r,tag;split;[apply Ycy;[discriminate|exact R]|split;[apply Ycy;[discriminate|exact Done]|split;[exists nh,more,ks;split;[exact Pf|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]|exact Tf]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D&_&BE&_);destruct(YRe u z h hp live kinds Mem Gl D BE)as(Pz&Bz).
assert(Tz:YcB z hdr)by(apply(Yqi u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
right;cbv zeta;change(memory(YcU s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply Ycy;[discriminate|exact R]|split;[apply Ycy;[discriminate|exact On]|split;[apply Ycy;[discriminate|exact Ns]|split;[apply Ycy;[discriminate|exact Nc]|split;[exact Valid|]]]]]]]].
intros a Hit;destruct(YbiY en u node C Ne W)as(_&Away).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(YcJi(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(YcaL _ _ _ Hit))as Out;apply Away;unfold YbuX in Out;tauto.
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
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB Qkd QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj QaB QaO Qgb.
Import QaX QAn QbL Qgb Qa6F Qa6G QmT QdL QbB QaMN QcH QQc Qzz QaRC QaRo Q6T.
Theorem YccO {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydz s ->Ydq s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->insertion_parent live kinds root oldslot ->(oldslot=n2w 0 \/memory s oldslot=Word node) ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcB s hdr ->evaluate(Ydz,s)=(None,t) -> (exists r,Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")r/\path_returned_root t h r/\YcB t hdr) \/ (let next:=(node+n2w 48)%w in let child:=theWord(memory t next)in exists pub,live pub/\Ya t(strlit "result")pub/\ Ydq t h hp live kinds/\YcB t hdr/\Yek t h hp live kinds key len/\ Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")next/\Ya t(strlit "node")child/\YfI live child).
Proof.
intros M Base At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvS _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya2 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya2 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkE en key len level ptr size)by(unfold en,YkE,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(YccN start en z h hp live kinds node key len level ptr size hdr M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as Act.
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybf(strlit "slot")Yrb eq_refl _ _ _ Choice I)|rewrite(Ybf(strlit "result")Yrb eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybf(strlit "go")YUi eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r&tag&R&Off& (nh&more&ks&Pz&Hit&Kr&Grow&Bz) &Tz)|(Pz&Tz&Bz&R&On&Ns&Nc&Valid&OldCells)].
- destruct(Ycaf z fin h nh more ks hdr root oldslot r C Pz Tz Low(Ycad _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&_).
left;exists pub;split;[repeat(apply Ycy;[discriminate|]);exact(Go _ Off)|split;[repeat(apply Ycy;[discriminate|]);exact Res|split;[apply Y2i;exists nh,more,ks;exact(conj Pf(or_intror Live))|exact Tf]]].
- destruct(Ycaf z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&Bf&Mem&Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_&Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf&Cf).
right;cbv zeta;exists pub;change(memory _)with(memory fin);rewrite Same.
split;[exact Live|split;[repeat(apply Ycy;[discriminate|]);exact Res|split;[exact Pf|split;[exact Tf|split;[exact(Bf _ _ Bz)|split;[repeat(apply Ycy;[discriminate|]);exact(Go _ On)|split;[repeat(apply Ycy;[discriminate|]);exact Sf|split;[repeat(apply Ycy;[discriminate|]);exact Cf|exact Valid]]]]]]]].
Qed.
End QaRp.
Module QaRq.
Import QaOC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW Qxs.
Import Parameters.
Import QqW Qnj Qgb.
Import QaX QAn QbL Qgb QmT QdL QaMN QcH QQc Qzz Qxs QaQo Q6T QaR3 QaRB QaR0 QaRp QaMI.
Definition YccP {F}(s:state 64 F)h hdr:=exists r,Ya s(strlit "go")(n2w 0) /\Ya s(strlit "result")r/\path_returned_root s h r/\YcB s hdr.
Definition YccQ(track:bool) {F}(s:state 64 F)h hp live kinds hdr key len:=exists root slot child,live root/\Ya s(strlit "result")root/\YYp live kinds slot/\Ya s(strlit "slot")slot/\ YfI live child/\Ya s(strlit "node")child/\memory s slot=Word child/\Ya s(strlit "go")(n2w 1) /\ Ydq s h hp live kinds/\(Yj9 track)s hdr/\Yek s h hp live kinds key len.
Definition YccR {F} := @YccQ true F.
Theorem YccS {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydz s ->Ydq s h hp live kinds ->live root ->YfI live node ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YYp live kinds slot ->memory s slot=Word node ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcB s hdr ->evaluate(Ydz,s)=(None,t) ->YccP t h hdr \/YccR t h hp live kinds hdr key len.
Proof.
intros M B Site P Live Child N Sl R Parent Cell Buf Keys Bound Low T E.
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact(YcaT start s t h hp live kinds hdr root slot key len level ptr size M B Site P Live N Sl R Parent Buf Keys Bound Low T E).
- destruct Child as[Z|In];[contradiction|];pose proof P as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag.
destruct(kinds node)eqn:Kind.
+exfalso;apply(YcLM s t node(YJ _ _(proj1 M)_ _ Site)N Nz E);exact Tag.
+left;exists root;exact(Ycac start s t h hp live kinds hdr root slot node key len level ptr size M B Site P Live In Kind Nz N Sl R Parent Buf Keys Bound Low T E).
+destruct(YccO start s t h hp live kinds hdr root slot node key len level ptr size M B Site P In Kind Nz N Sl R(or_intror(conj Live Parent))(or_intror Cell)Buf Keys Bound Low T E)as[Done|(pub&V&Res&Pf&Tf&Bf&Go&Slot&Nd&Link)].
*left;exact Done.
*right;set(next:=(node+n2w 48)%w)in*;exists pub,next,(theWord(memory t next));split;[exact V|split;[exact Res|split;[exists node;split;[exact In|left;auto]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
+destruct(YcaO start s t h hp live kinds hdr root slot node key len level ptr size M Site P In Kind Nz N Sl R Parent Cell Buf Keys Bound Low T E)as(Pf&Tf&Bf&Res& [Off|(i&Small&Go&Slot&Nd&Link)]).
*left;exists root;split;[exact Off|split;[exact Res|split;[apply Y2i;exists hp,live,kinds;exact(conj Pf(or_intror Live))|exact Tf]]].
*right;set(next:=slot_address node i)in*;exists root,next,(theWord(memory t next));split;[exact Live|split;[exact Res|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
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
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdO Qnj QiN.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QbL Qgb QmT QdL QdO.
Import QaQw Qzz QaR1 QaRq.
Theorem YccT {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YcaP start h hdr lower.
Proof.
intros M B Low s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds root slot node key len level ptr size At Go Res Sl N Cell Pool Table Root Node Parent Buf Keys Bound E Time.
assert(G:eval s YeD=Some(ValWord(n2w 1)))by(cbn[YeD YvF eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydz,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfF Ydz eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydz(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YccS start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size M B Site Pool Root Node N Sl Res Parent Cell Buf Keys Bound Low Table Row)as[(r&Off&R&Pr&Tt)|(pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB)].
+assert(Stop:eval u YeD=Some(ValWord(n2w 0)))by(cbn[YeD YvF eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While YeD Ydz)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcaG start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydz=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybf name Ydz Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
exact(IH(clock u)ltac:(lia)u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd Link P T Vpub Ch Slot KeyB(conj K(conj L(conj Lv(conj V Size))))Fit E Time).
Qed.
End QaRr.
Module QaRs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcH QaOn QaKw Q6T QaLo QaS.
Definition YccU {F}(start:state 64 F)h hdr lower:=forall s t old,reached QG.entry_call start Ysw s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->old<>n2w 0 ->memory s h=Word old ->YKP s h -> (theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3) ->YaK(w2n hdr)(globals s) ->YcB s hdr ->evaluate(Ysw,s)=(None,t) ->lower<=clock t ->path_replacement t h/\YcB t hdr.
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
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz QQc QaMN QRE Qgb QdL QaLt QaLs QaQx QaRs.
Theorem YccV {F}(start:state 64 F)h hdr lower:mapped start ->YcaH start h hdr lower ->YccU start h hdr lower.
Proof.
intros M Body s t node At H Old Nz Cell Own Tag Floor Table E Time;destruct(Yqm _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YA6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcKP s h Own)as(key&len&Pair&hp&out&dst&root&sec&live&kinds&Layout&Data&Upper).
destruct Layout as(Ptr&Hash&Idx&Room&Low&KLow&Above& (Root&Secure) &Blocks&Graph&Valid&Paths&High).
rewrite Cell in Root;injection Root as<-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as V;destruct Tag as[Tag|Tag];rewrite Tag in V;destruct(kinds node);try discriminate V;auto).
assert(Pool:Ydq s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:Yek s h hp live kinds key len)by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr"))as[p|],(FLOOKUP(locals s)(strlit "vlen"))as[l|];try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn[List.map]in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
destruct(YfD p ltac:(congruence))as(ptr& ->);destruct(YfD l ltac:(congruence))as(size& ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YkE entry key len(n2w 0)ptr size)by(unfold entry,YkE,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(YcaI start entry z h hp live kinds node key len ptr size v hdr lower Body Visit N Pool In Nz Kind Buf Keys Table Run Time)as(r& -> &GraphRoot&Tab).
split;[|exact Tab];eapply(YcKM _ h r);[| |exact GraphRoot];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End QaRt.
Module QaRu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcH QaOn QaMN Qzz Q6T QQc QmT QiN.
Definition YccW {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds node key len ptr size,reached QG.entry_call start(While YeD Ydz)s ->Ya s(strlit "node")node ->Ya s(strlit "result")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->Ydq s h hp live kinds ->live node ->node<>n2w 0 ->kinds node=extension_block ->Yek s h hp live kinds key len ->YkE s key len(n2w 0)ptr size ->YcB s hdr ->evaluate(While YeD Ydz,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "result")r/\path_returned_root t h r/\YcB t hdr.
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
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdO Qnj QiN.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QbL Qgb QmT QdL QdO.
Import QaQw Qzz QaRr QaRp QaRu.
Theorem YccX {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YccW start h hdr lower.
Proof.
intros M B Low s t hp live kinds node key len ptr size At N Res Slot Go Pool In Nz Kind Buf Keys Table E Time.
assert(G:eval s YeD=Some(ValWord(n2w 1)))by(cbn[YeD YvF eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydz,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfF Ydz eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydz(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YccO start(dec_clock s)u h hp live kinds hdr(n2w 0)(n2w 0)node key len(n2w 0)ptr size M B Site Pool In Kind Nz N Slot Res(or_introl eq_refl)(or_introl eq_refl)Buf Keys(N.le_0_l _)Low Table Row)as[(r&Off&R&Ready&Tab)|(pub&Member&R&P&T&KeyB&On&Sl&Nd&Ch)].
+assert(Stop:eval u YeD=Some(ValWord(n2w 0)))by(cbn[YeD YvF eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While YeD Ydz)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcaG start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydz=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybf name Ydz Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
set(slot:=(node+n2w 48)%w)in*;set(child:=theWord(memory u slot))in*.
apply(YccT start h hdr lower M B Low u t hp live kinds pub slot child k l lev v n Next On R Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact Member|exact Ch|exists node;split;[exact In|left;auto]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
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
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QaKr QaPH Qai QaOp QaPE QaQi QaRv QaRr QaR1 QaRt QaRs.
Theorem YccY {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcXD start h hdr lower.
Proof.
intros M B Low Prior Saved.
assert(Ins:YccU start h hdr lower).
{ apply(YccV start h hdr lower M).
intros s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz[Kind|Kind]Buf Args T Loop Bound.
- exact(YccX start h hdr lower M B Low s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz Kind Buf Args T Loop Bound).
- exact(YcaQ start s t h hp live kinds hdr node key len(n2w 0)ptr size lower M B Low(YccT start h hdr lower M B Low)Hit Go Slot N P T In Kind Nz Buf Args(N.le_0_l _)Loop Bound). }
intros del s t old;destruct del;cbv zeta;intros Hit H N Nz Cell Graph Tag Alloc Tab E Time.
- exact(YcZW start s t h old hdr lower M B Prior Saved Hit H N Graph Cell Low Tab E Time).
- apply(Ins s t old Hit H N Nz Cell Graph);tauto.
Qed.
Theorem YccZ input ctxt s0 k head t hdr h lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n hdr<=w2n h ->reached QG.entry_call start Ytl head ->YcWa head hdr h ->evaluate(Ytl,head)=(None,t) ->lower<=clock t ->YcWa t hdr h.
Proof.
intros D start Prior Saved Low Hit Inv E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exact(YcXH input ctxt s0 k head t hdr h lower D Prior Saved(YccY start h hdr lower M(Yac _ _ _ D)Low Prior Saved)Low Hit Inv E Time).
Qed.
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
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO.
Import lemmas.
Import QdO Qnj.
Import Parameters.
Import Qnj QaP QaS.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn Qax QaS QaKr QbL QaY QfL QaT.
Import SourceSemantics.
Import QfL QaD Qa1.
Local Opaque guestAst Yi evaluate.
Import Qzz Qax Qoa Q1e QaOR QaKr Qak Qae Qeb QaA Qom.
Theorem Ycca {F}(s t:state 64 F)mark ret:code s=Yi ->Yn s mark ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->Yn t mark.
Proof.
intros C Hp E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&_&Look&Run&Tail& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOx Look)as ->.
destruct(Yml(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(av&body&ps&sh&h&fin&end_&_&_&New&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&final&_&Phase& ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in*end.
assert(Mk:Ya head(strlit "mark")mark)by(unfold head,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq Ytl index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Ytl,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfF Ytl eq_refl _ _ _ Loop)as Bad;contradiction. }
assert(Mp:Ya post(strlit "mark")mark)by(unfold Ya;rewrite(Ybf(strlit "mark")Ytl eq_refl head post None Loop Logic.I);exact Mk).
destruct(YaE(Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ post final ret eq_refl Phase)as(after&Root&Rest).
destruct(YaE(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ after final ret eq_refl Rest)as(released&Release&End).
assert(Ma:Ya after(strlit "mark")mark)by(unfold Ya;rewrite(Yig _ _ _ _ Root);exact Mp).
assert(Ca:code after=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Root),(evaluate_code_invariant _ _ _ _ Loop);change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact C).
destruct(YbVq after released mark Ca Ma Release)as(_&_&Gr).
destruct(Yml released final(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
change(Yn released mark);unfold Yn;rewrite Gr,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yccb {F}(s t:state 64 F)args low:code s=Yi ->YaK low(globals s) ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")args,s)=(None,t) ->YaK low(globals t).
Proof.
intros C(mark&Hp&B)E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&_&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->;exists mark;split;[exact(Ycca(set_locals ls(dec_clock s))mid mark rv C Hp Body)|exact B].
Qed.
End QaRx.
Module QaRy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdO Qnj.
Import Parameters.
Import Qnj QaP QuI QaS.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QuI QaS QaKp QaKr QcH QQ QbL Qaw QfL QaT Qah.
Import SourceSemantics.
Import QfL.
Local Opaque guestAst Yi evaluate.
Import QBA Qzz Qoa Q1e QaOR QaKr Qai QJP Qak QaOX QaRw QaOp QUt QaKp QuI Qeb.
Theorem Yccc input ctxt s0 k s t hdr dst lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->YcWC start h hdr en) ->YaK(w2n hdr)(globals s) ->YcB s hdr ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcB t hdr.
Proof.
intros D start At Prior Saved Fill(mark&Hp&Low&Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOx Look)as ->.
destruct(Yml(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFq inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcI6 start u M B Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:YcB u hdr).
{ apply(Yqi s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq Ytl index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Ytl,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfF Ytl eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YcWa head hdr mark).
{ split;[exact(YcKA u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(Head:reached QG.entry_call start Ytl head)by(eapply reached_child;[exact To|apply seq_left_run]).
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(YccZ input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph&Tpost&Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
apply(YcWD start post final mark hdr dst mark ret lower M B Low(Fill mark Low)Post Graph Handle);try assumption.
- unfold Ya;rewrite(Ybf(strlit "out")Ytl eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybf(strlit "mark")Ytl eq_refl head post None Loop Logic.I);exact Mark.
Qed.
End QaRy.
Module QiE.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav QkC Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qae Qad.
Import alignment.
Import QaS Qpa Qfj.
Import Qib QaNr QaM QhB Qef Qac.
Definition Yccd(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "txr" /\ f=strlit "alloc")|_=>false end.
Definition Ycce:=match prefix_target Yccd[]byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition tx_root_allocation:=DecCall(strlit "txr")One(strlit "alloc")[panLang.Const(n2w 32)]Ycce.
Definition Yccf(p:prog 64):=match p with Seq(panLang.Call _ f[_;_;Var Local k])_=>bool_decide(f=strlit "build_mpt_indexed" /\ k=strlit "txr")|_=>false end.
Example tx_root_steps:prefix_target Yccd[]byte_tail=Some tx_root_allocation/\ prefix_target Yccf[strlit "txr"]Ycce=Some indexed_transactions/\ forallb(YaF Yccd writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yccg {F}(s t:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(Ygo,s)=(Some(panSem.Return ret),t) ->exists pre last dst,reached Ygo s indexed_transactions pre/\ evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(strlit "txr")dst/\ w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run;destruct tx_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb9U _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Ygo s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaK(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(YnQ Ygo s(w2n hdr) (proj1 M)_ Yccd Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaU _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcUO s entry z Ygo(strlit "txr")Ycce 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&_&Room&Limit&Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre&last&Next&Slots&End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
End QiE.
Module Qhf.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbH Qav QN QT QWD Qbp.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_spine(p:prog 64):bool:=if mark p then match p with Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_spine b|Dec _ _ _ b=>checked_spine b|DecCall _ _ f _ b=>allowed f&&checked_spine b|_=>false end.
Hypothesis closed:forallb(YaF mark allowed)(functions guestAst)=true.
Lemma YWj {F} p:checked_spine p=true ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(YfB _ _ _ _ C Edge)as Cu;cbn[checked_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso;first[pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence|pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem Ycch {F} p(s u v:state 64 F)goal:checked_spine p=true ->code s=Yi ->mark goal=true ->reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply YbAt;[exact(YWj p Q s u goal C A Mark)|exact(YWj p Q s v goal C B Mark)].
Qed.
End Spine.
End Qhf.
Module Qie.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qef Qib QiE Qhf.
Definition Ycci f:=negb(bool_decide(f=strlit "payload_header" \/f=strlit "run_attempt" \/f=strlit "verify_stateless_new_payload" \/f=strlit "main" \/f=strlit "attempt_l1" \/f=strlit "attempt_l2" \/f=strlit "attempt_l3" \/f=strlit "attempt_l4" \/f=strlit "attempt_l5" \/f=strlit "attempt_l6" \/f=strlit "attempt_l7")).
Example header_trie_single_site:forallb(YaF Yccf Ycci)(functions guestAst)=true/\ checked_spine Yccf Ycci Ygo=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yccj {F}(s t pre:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(Ygo,s)=(Some(panSem.Return ret),t) ->reached Ygo s indexed_transactions pre ->exists dst,Ya pre(strlit "txr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run At.
destruct(Yccg s t hdr ret M H Cap Run)as(p&last&dst&Site&_&Facts).
assert(U:p=pre)by(eapply(Ycch Yccf Ycci(proj1 header_trie_single_site)Ygo s p pre indexed_transactions(proj2 header_trie_single_site) (proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qie.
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
Import QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn Qax QbL QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e Qae Qgv Qad Qax.
Definition Ycck:exp 64:=Op asm.Add[Panop Mul[Var Local(strlit "nwd");panLang.Const(n2w 16)];panLang.Const(n2w 16)].
Definition Yccl:=Call(Some(Some(Global,strlit "wd_rlp_slices"),None))(strlit "alloc")[Ycck].
Theorem Yccm {F}(s t:state 64 F)hp n:code s=Yi ->Yn s hp ->Ya s(strlit "nwd")n ->evaluate(Yccl,s)=(None,t) ->let bytes:=((n*n2w 16)+n2w 16)%w in let next:=Yab hp bytes in globals t=(globals s|+ (strlit "heap_ptr",ValWord next)) |+ (strlit "wd_rlp_slices",ValWord hp) /\ locals t=locals s/\memory t=memory s/\w2n next<=w2n Yy/\(w2n hp<=w2n Yy ->w2n hp+w2n bytes<=w2n next).
Proof.
intros C Hp N E;cbn zeta.
assert(A:eval s Ycck=Some(ValWord((n*n2w 16)+n2w 16)%w)).
{ unfold Ycck;cbn[eval extra.OPT_MMAP];rewrite N;reflexivity. }
unfold Yccl in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Bytes:Ya entry(strlit "n")((n*n2w 16)+n2w 16)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdX entry z _ _ C Bytes B)as(base&At&Room&Lim& -> &Mem&G).
change(Yn s base)in At;unfold Yn in Hp,At;rewrite Hp in At;injection At as<-.
split;[change((globals z|+ (strlit "wd_rlp_slices",ValWord hp))=(globals s|+ (strlit "heap_ptr",ValWord(Yab hp((n*n2w 16)+n2w 16)%w))) |+ (strlit "wd_rlp_slices",ValWord hp));rewrite G;reflexivity|split;[reflexivity|split;[exact Mem|auto]]].
Qed.
End QaRz.
Module QaS0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QaS.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QaS QcH QQ QbL QaT.
Import SourceSemantics.
Import QUA QaD.
Local Opaque guestAst Yi evaluate.
Import QBA Qzz Qoa Q1e Qae QhL Qgv Qad Qdb QaRz.
Definition Yccn:=match YxK with Dec _ _ _(Seq _(Dec _ _ _ q))=>q|_=>panLang.Skip end.
Definition Ycco:=match Yccn with Seq p _=>p|_=>panLang.Skip end.
Definition YNj:=match Yccn with Seq _ q=>q|_=>panLang.Skip end.
Theorem Yccp {F}(s t:state 64 F)hdr dst ret:mapped s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")dst ->evaluate(YxK,s)=(Some(panSem.Return ret),t) ->exists n base next head last,reached YxK s Yccn head/\evaluate(Yccn,head)=(Some(panSem.Return ret),last) /\ eval s(Yj8(strlit "pl")56)=Some(ValWord n) /\Ya head(strlit "i")(n2w 0) /\Ya head(strlit "nwd")n/\Ya head(strlit "wr")dst/\ FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\Yn head next/\ w2n hdr<=w2n base/\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next/\w2n next<=w2n Yy/\ memory head=memory s/\(YcB s hdr ->YcB head hdr).
Proof.
intros M(base&Hp&Low&Cap)Dest E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&z&Read&_&Site&Body& ->).
destruct(Yg4 _ _ _ Read)as(n& ->).
set(en:=set_var(strlit "nwd")(ValWord n)s)in*.
destruct(YaE Yccl _ en z ret eq_refl Body)as(u&Alloc&Tail).
assert(N:Ya en(strlit "nwd")n)by reflexivity.
destruct(Yccm en u base n(proj1 M)Hp N Alloc)as(Gu&Lu&Mem&Limit&Room).
set(next:=Yab base((n*n2w 16)+n2w 16)%w)in*.
lazymatch type of Tail with evaluate(?p,_)=_=>assert(At:reached YxK s p u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Alloc])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At Tail)as(i&last& [= <-] &_&Hit&Run& ->).
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
exists n,base,next,head,last;refine(conj Hit(conj Run(conj Read(conj eq_refl(conj _(conj _(conj _(conj _(conj Low(conj(Room Cap) (conj Limit _))))))))))).
- unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N.
- unfold head,en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dest.
- change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(Yn u next);unfold Yn;rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- split;[exact Mem|].
intro T;apply(Yqi s head hdr hdr T(N.le_refl _));[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ _;change(memory u a=memory s a);rewrite Mem;reflexivity].
Qed.
Theorem Yccq {F}(s t:state 64 F)hdr dst ret:mapped s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")dst ->evaluate(YxK,s)=(Some(panSem.Return ret),t) ->exists n base next head last,reached YxK s Yccn head/\evaluate(Yccn,head)=(Some(panSem.Return ret),last) /\ eval s(Yj8(strlit "pl")56)=Some(ValWord n) /\Ya head(strlit "i")(n2w 0) /\Ya head(strlit "nwd")n/\Ya head(strlit "wr")dst/\ FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\Yn head next/\ w2n hdr<=w2n base/\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next/\w2n next<=w2n Yy/\ (YcB s hdr ->YcB head hdr).
Proof.
intros M Floor D E;destruct(Yccp s t hdr dst ret M Floor D E)as(n&base&next&head&last&Hit&Run&Read&I0&Count&W&Slots&Hp&Lo&Size&Cap&_&Tab).
exists n,base,next,head,last;repeat first[assumption|split].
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
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QaS.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QaS QcH QQ QbL QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e QaA QaOV Qgv.
Lemma Yccr {F}(s t:state 64 F)array count out dst hdr:mapped s ->YaK(w2n hdr)(globals s) ->YcB s hdr ->eval s count=Some(ValWord(n2w 0)) ->eval s out=Some(ValWord dst) ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")[array;count;out],s)=(None,t) ->YcB t hdr.
Proof.
intros M(mark&Hp&Low&Fit)Tab N O Dlow Dfit E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,O in Args;destruct(eval s array);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Nz:Ya en(strlit "n")(n2w 0))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(D:Ya en(strlit "out")dst)by reflexivity.
destruct(YcWA en mid mark dst rv M Hp Fit Nz D Dfit Body)as(_&Globals&Older).
apply(Yqi en mid hdr hdr Tab(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros;apply Older;lia].
Qed.
End QaS1.
Module Qii.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e Qgv QaS0.
Definition Yccs:=match Ycco with While _ row=>row|_=>panLang.Skip end.
Definition YLA:=match YNj with Seq _ p=>p|_=>panLang.Skip end.
End Qii.
Module QaS2.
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
Import Qii QaN QaI QaZ.
Definition Ycct:=match Yccs with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem Yccu {F}(s t:state 64 F)base i buf size:FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "e")=Some(panSem.RStruct[ValWord buf;ValWord size]) ->evaluate(Ycct,s)=(None,t) ->let slot:=(base+i*n2w 16)%w in locals t=locals s|+ (strlit "i",ValWord(i+n2w 1)%w) /\ globals t=globals s/\ memory t slot=Word buf/\ memory t(slot+n2w 8)%w=Word size/\ forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base I Pair Run;cbn zeta.
destruct(Ya2 _ _ _ _ Run)as(u&A&Rest).
destruct(Ya2 _ _ _ _ Rest)as(v&B&Adv).
destruct(Ybm _ _ _ _ A)as(Lu&Gu).
destruct(Ybm _ _ _ _ B)as(Lv&Gv).
set(slot:=(base+i*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de ?val,s)=_=>assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity);assert(V:eval s val=Some(ValWord buf))by(cbn[eval];rewrite Pair;reflexivity)end.
destruct(YbQ _ _ _ _ _ _ D V A)as(_&Wa&Fa).
lazymatch type of B with evaluate(Store ?de ?val,u)=_=>assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Gu,Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity);assert(V':eval u val=Some(ValWord size))by(cbn[eval];rewrite Lu,Pair;reflexivity)end.
destruct(YbQ _ _ _ _ _ _ D' V' B)as(_&Wb&Fb).
assert(Ne:slot<>(slot+n2w 8)%w).
{ intro Eq;apply(f_equal(fun x=>(x-slot)%w))in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate. }
destruct(YcZ _ _ _ _ Adv)as(val&Inc& ->).
cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,I in Inc;injection Inc as<-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End QaS2.
Module QaS3.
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
Import QU QaM Qdc QJ.
Local Opaque evaluate Yi.
Import QQ Qaj.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Q7T.
Local Opaque YkD.
Import alignment.
Import Qbw Q7T QfI.
Theorem Yccv {F} (s t:state 64 F)payload tail ret:mapped s ->Ya s(strlit "payload")payload ->evaluate(DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"]tail,s)=(Some(panSem.Return ret),t) ->exists entry fin:state 64 F,evaluate(tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ globals t=globals fin/\ locals entry=locals s|+ (strlit "hl",ValWord(n2w(YkD payload))) /\mapped entry/\ globals entry=globals s/\memory entry=memory s/\be entry=be s.
Proof.
intros Map Pay E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Measure&Run& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Pay in A;injection A as<-;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn L)as(w& [= <-] &Arg& ->).
assert(Pure:@Y4o F(Yh guestFn_rlp_list_header_len)).
{ apply(YTL(arithmetic_function 4) (YtZ 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals ls(dec_clock s))z _(proj1 Map)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YbHU(set_locals ls(dec_clock s))z payload rv(proj1 Map)Arg Measure)as ->.
pose proof(YI _ _ _ _ Measure Map)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(D&_&BE&_).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]]];auto.
Qed.
End QaS3.
Module QaS4.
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
Import QN QT QU QaD QQ Qbb QfL Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeZ QaY QaCw Qec Qlp QaA Qh4 QfL.
Definition finish_list_tail:=match Yh guestFn_rlp_finish_list with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Theorem Yccw {F}(s t:state 64 F)dst n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "hl")(n2w 1) ->Ya s(strlit "payload")(n2w n) ->n<=48 ->w2n dst+64<dimword 64 ->evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)) /\globals t=globals s/\YdV s t(w2n dst)64.
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaE copy _ _ _ _ eq_refl E)as(u&Copy&R).
destruct(YaE header _ _ _ _ eq_refl R)as(v&Header&End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w 1)%w))by(unfold finish_copy_dst;cbn[eval OPT_MMAP loc];rewrite D,H;reflexivity).
assert(Pos:w2n(dst+n2w 1)%w=w2n dst+1)by(apply Yo;lia).
destruct(Qh4.copy_call_range s u finish_copy_dst finish_copy_source(loc "payload")_ n(proj1 M)A P ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as(Lu&W).
assert(Gu:globals u=globals s)by(exact(globals_check_sound _ YB0 copy eq_refl s u _(proj1 M)Copy)).
pose proof(YI _ _ _ _ Copy M)as Mu.
destruct(YbM _ _ _ _ _ Header Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Lu,D,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(YbgO entry z dst val(proj1 Mu)eq_refl ltac:(lia)Call)as(k&K&_&Gz&Z)end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(1+n)))).
{ cbn[eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64(n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(Yml _ _ _ _ _ Rv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by(cbn[set_locals dec_clock]in*;lia);apply W;lia]].
Qed.
End QaS4.
Module QaS5.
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
Import QaS3 QaS4 Qa1 Q7T.
Theorem Yccx {F}(s t:state 64 F)dst n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_end")(dst+n2w(9+n))%w ->n<=48 ->w2n dst+64<dimword 64 ->evaluate(Yh guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)) /\globals t=globals s/\YdV s t(w2n dst)64.
Proof.
intros M D P Bound Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&V&E& ->).
cbn[eval OPT_MMAP]in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v)in V.
rewrite<-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as<-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s)in E.
assert(Pay:Ya st(strlit "payload")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yccv st z(n2w n)finish_list_tail ret M Pay E)as(entry&fin&Tail&Mem&Gl&L&Me&Ge&We&_).
assert(W:YkD(n2w n)=1).
{ unfold YkD;cbn[asm.word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 55:word 64))with 55;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(55<? n)eqn:C;[apply N.ltb_lt in C;lia|reflexivity]. }
rewrite W in L.
assert(Ds:Ya entry(strlit "dst")dst)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:Ya entry(strlit "hl")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:Ya entry(strlit "payload")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(Yccw entry fin dst n ret Me Ds H Pn Bound Fit Tail)as(R&G&Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End QaS5.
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
Import QN QT QU QaD QQ Qbb QZq QZr Q3V QfL QEs Qax QqM Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yccy:=match Yh guestFn_encode_withdrawal_rlp with|DecCall _ _ _ _(Dec _ _ _ rest) =>rest|_=>Skip end.
Definition Yccz:=match Yccy with|DecCall _ _ _[_;v]_=>v|_=>Const(n2w 0)end.
Theorem Ycd0 {F} (s t:state 64 F)buf ret:mapped s ->Ya s(strlit "buf")buf ->Ya s(strlit "p")(buf+n2w 9)%w ->w2n buf+180<dimword 64 ->evaluate(Yccy,s)=(Some(panSem.Return ret),t) ->exists u fin n,evaluate(YcV9,u)=(Some(panSem.Return ret),fin) /\ mapped u/\ Ya u(strlit "buf")buf/\ 24<=n<=48/\ Ya u(strlit "p")(buf+n2w(9+n))%w/\ globals u=globals s/\ YdV s u(w2n buf+9)n/\ memory t=memory fin/\globals t=globals fin.
Proof.
intros M Buf P Fit E;set(p:=(buf+n2w 9)%w)in*.
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yo;lia).
change(evaluate(DecCall(strlit "w")One(strlit "rlp_encode_word")[loc "p";Yccz] (Seq cursor_advance YcV8),s)=(Some(panSem.Return ret),t))in E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Tail& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s Yccz)as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
destruct(Yava Yccz s v eq_refl V)as(w& ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YZe,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(YbEI entry z p w val(proj1 M)eq_refl eq_refl ltac:(lia)Call)as(k&K& -> &G&Mem)end.
destruct(YaE cursor_advance _ _ _ _ eq_refl Tail)as(next&Adv&Rest).
destruct(YbF9 _ _ _ _ _ P Adv)as(Pn&Gn&Mn).
assert(Mnxt:mapped next)by(eapply YI;[exact Adv|exact(YI _ _ _ _ Call M)]).
assert(Bn:Ya next(strlit "buf")buf).
{ destruct(YcZ _ _ _ _ Adv)as(v&A& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(Pos':w2n(p+n2w k)%w=w2n p+k)by(apply Yo;lia).
destruct(YcVB next fin _ ret Mnxt Pn ltac:(lia)Rest)as(u&j&Finish&Mu&Bu&J&Pu&Gu&Wu).
exists u,fin,(k+j);split;[exact Finish|split;[exact Mu|split;[unfold Ya in*;rewrite Bu;exact Bn|split;[lia|split]]]].
- unfold p in Pu;rewrite<- !word_add_n2w,!WORD_ADD_ASSOC;exact Pu.
- split;[change(globals z=globals s)in G;congruence|split;[|split;reflexivity]].
intros a H;rewrite Wu by lia;rewrite Mn;apply Mem;lia.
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
Import QN QQ Qax Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ycd1 {F}(s t:state 64 F)key e tail n hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ Yn b(Yab hp(n2w n)) /\w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yy/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\globals t=globals fin/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w n))).
Proof.
intros M H Fit Small V E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdX en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yn;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body(conj eq_refl(conj eq_refl Gl))))).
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
Import QN QT QU QQ Qbb Q3V Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS6 Q3V QaS7 Qa1 Qad Qae.
Definition Ycd2:=match Yh guestFn_encode_withdrawal_rlp with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem Ycd3 {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->exists u fin n,evaluate(YcV9,u)=(Some(panSem.Return ret),fin) /\ mapped u/\ Ya u(strlit "buf")hp/\ 24<=n<=48/\ Ya u(strlit "p")(hp+n2w(9+n))%w/\ Yn u(Yab hp(n2w 64)) /\ w2n hp+64<=w2n(Yab hp(n2w 64)) /\ w2n(Yab hp(n2w 64))<=w2n Yy/\ YdV s u(w2n hp+9)n/\ memory t=memory fin/\globals t=globals fin/\globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 64))).
Proof.
intros M Hp Bound E.
destruct(Ycd1 s t(strlit "buf") (Const(n2w 64))Ycd2 64 hp ret M Hp Bound ltac:(vm_compute;reflexivity)eq_refl E)as(b&out&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb).
assert(Buf:Ya b(strlit "buf")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(Dec(strlit "p")One(Op asm.Add[loc "buf";Const(n2w 9)])Yccy,b)=(Some(panSem.Return ret),out))in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&z&V&Run& ->).
cbn[eval OPT_MMAP]in V;rewrite Buf in V;injection V as<-.
set(entry:=set_var _ _ b)in Run.
assert(Be:Ya entry(strlit "buf")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Pe:Ya entry(strlit "p")(hp+n2w 9)%w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ycd0 entry z hp ret Mb Be Pe ltac:(change(w2n Yy)with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia)Run)as(u&fin&n&End&Mu&Bu&Nn&Pu&Gu&Frame&Last&Scope).
exists u,fin,n;split;[exact End|split;[exact Mu|split;[exact Bu|split;[exact Nn|split;[exact Pu|split]]]]].
- unfold Yn;rewrite Gu;exact Hb.
- split;[exact Room|split;[exact Limit|split;[intros a H;rewrite Frame by exact H;exact(f_equal(fun m=>m a)Mem)|split;[exact(eq_trans Mt Last)|split;[exact(eq_trans Gt Scope)|exact(eq_trans Gu Gb)]]]]].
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
Import QN QT QQ Qbb Qax Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS5 QaS8 Qad Qae.
Theorem Ycd4 {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->exists size,25<=size<=49/\ret=panSem.RStruct[ValWord hp;ValWord(n2w size)] /\ w2n hp+64<=w2n(Yab hp(n2w 64)) /\w2n(Yab hp(n2w 64))<=w2n Yy/\ globals t=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 64))) /\ YdV s t(w2n hp)64.
Proof.
intros M Hp Fit Run.
destruct(Ycd3 s t hp ret M Hp Fit Run)as(u&fin&n&End&Mu&Buf&Nn&P&Hu&Room&Limit&Frame&Mem&Gt&Gu).
destruct(Ybc _ _ _ _ _ _ _ _ End)as(vs&pc&ls&sh&value&z&last&Args&Look&Compact&Ret& ->).
change(OPT_MMAP(eval u)[loc "buf";loc "p"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Buf,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Compact with evaluate(_,?entry)=_=>destruct(Yccx entry z hp n value Mu eq_refl eq_refl ltac:(lia)ltac:(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Compact)as(-> &G&Out)end.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval OPT_MMAP set_var set_locals locals]in Ret;rewrite !FLOOKUP_UPDATE in Ret;cbn in Ret;rewrite Buf in Ret;injection Ret as<- <-.
exists(1+n);split;[lia|split;[reflexivity|split;[exact Room|split;[exact Limit|split;[exact(eq_trans Gt(eq_trans G Gu))|]]]]].
intros a Outside;rewrite Mem;change(memory z a=memory s a);rewrite Out by exact Outside;apply Frame;lia.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qii QaS2 QaS9 Qae Qad Qak QaB.
Theorem Ycd5 {F}(s t:state 64 F)hp base i:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")i ->evaluate(Yccs,s)=(None,t) ->let slot:=(base+i*n2w 16)%w in let next:=Yab hp(n2w 64)in exists size,25<=size<=49/\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\ w2n hp+64<=w2n next/\w2n next<=w2n Yy/\Ya t(strlit "i")(i+n2w 1)%w/\ memory t slot=Word hp/\memory t(slot+n2w 8)%w=Word(n2w size) /\ forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr I E;cbn zeta.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ycd4 en z hp val M H Cap Call)as(size&B& -> &Room&Limit&G&W)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Gr:FLOOKUP(globals entry)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Ir:Ya entry(strlit "i")i)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
destruct(Yccu entry u base i hp(n2w size)Gr Ir eq_refl Body)as(Lu&Gu&Wa&Wb&Keep).
exists size;split;[exact B|split;[exact(eq_trans Gu G)|split;[exact Room|split;[exact Limit|split]]]].
- apply Ycy;[discriminate|unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity].
- split;[exact Wa|split;[exact Wb|intros a Low X Y;exact(eq_trans(Keep a X Y)(W a(or_introl Low)))]].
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qii Qae Qad.
Import QaSA.
Definition Ycd6(base:word 64)(i:N):=(base+n2w(i*16))%w.
Definition Ycd7 {F}(s:state 64 F)(base:word 64)(n filled top:N):=forall k,k<filled ->exists buf size,w2n base+n*16<=w2n buf/\ w2n buf+64<=top/\ 25<=size<=49/\ memory s(Ycd6 base k)=Word buf/\memory s(Ycd6 base k+n2w 8)%w=Word(n2w size).
Lemma Ycd8(base:word 64)n k:k<n ->w2n base+n*16<dimword 64 ->w2n(Ycd6 base k)=w2n base+k*16/\w2n(Ycd6 base k+n2w 8)%w=w2n base+k*16+8.
Proof.
intros K Fit;assert(P:w2n(Ycd6 base k)=w2n base+k*16)by(apply Yo;lia).
split;[exact P|rewrite Yo by lia;lia].
Qed.
Theorem Ycd9 {F}(s t:state 64 F)hp base j n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n base+n*16<=w2n hp ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->j<n ->Ycd7 s base n j(w2n hp) ->evaluate(Yccs,s)=(None,t) ->let next:=Yab hp(n2w 64)in Ycd7 t base n(j+1)(w2n next) /\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\ w2n hp+64<=w2n next/\w2n next<=w2n Yy/\Ya t(strlit "i")(n2w(j+1)) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M H Cap Room Ar I Lt Prior Run;cbn zeta.
destruct(Ycd5 s t hp base(n2w j)M H Cap Ar I Run)as(size&B&G&Grow&Limit&It&Wa&Wb&Keep).
rewrite word_add_n2w in It;rewrite word_mul_n2w in Wa,Wb,Keep.
fold(Ycd6 base j)in Wa,Wb,Keep.
assert(Fit:w2n base+n*16<dimword 64)by(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Ycd8 base n j Lt Fit)as(P&Q).
split.
- intros k K;destruct(N.eq_dec k j)as[->|Diff].
+exists hp,size;auto.
+assert(Kj:k<j)by lia;destruct(Prior k Kj)as(buf&len&Lo&Hi&Width&A&D).
destruct(Ycd8 base n k ltac:(lia)Fit)as(X&Y).
exists buf,len;split;[exact Lo|split;[lia|split;[exact Width|]]].
split;[rewrite Keep;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|rewrite Keep;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[exact G|split;[exact Grow|split;[exact Limit|split;[exact It|]]]].
intros a Low;apply Keep;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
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
Import QN QT QU QQ Qbb Qaa QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO8 QaO7 QaO5 QaSB Qad Qae.
Definition YcdA {F}(s:state 64 F)(base:word 64)(filled top:N):=forall k,k<filled ->exists buf size,w2n base+80<=w2n buf/\ 1<=w2n size/\w2n buf+w2n size<=top/\ memory s(Ycd6 base k)=Word buf/\memory s(Ycd6 base k+n2w 8)%w=Word size.
Theorem YcdB {F}(s t:state 64 F)base hp n:mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->n<5 ->Yn s hp ->w2n hp<=w2n Yy ->w2n base+80<=w2n hp ->YcdA s base n(w2n hp) ->evaluate(YcVJ,s)=(None,t) ->exists next count,n<=count<=n+1/\Ya t(strlit "n")(n2w count) /\YcdA t base count(w2n next) /\ Yn t next/\w2n hp<=w2n next<=w2n Yy/\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M Arr Nn Count H Cap Room Prefix Run.
destruct(YcVU s t base(n2w n)M Arr Nn Run)as(b&v&Mb&Mem&G&Ab&Nb&If&Mt&Gt&Transfer).
destruct(Yq9 _ _ _ _ If)as[(w&_&_&Blob)| ->].
2:{ exists hp,n;split;[lia|split;[exact(Transfer _ Nb)|split;[unfold YcdA;rewrite Mt,Mem;exact Prefix|]]].
split;[unfold Yn;rewrite Gt,G;exact H|split;[lia|rewrite Gt,G,Mt,Mem;auto]]. }
assert(Hb:Yn b hp)by(unfold Yn;rewrite G;exact H).
destruct(YcVR b v hp base(n2w n)Mb Hb Cap Ab Nb Blob)as(len&next&Size&Limit&Gv&Nv&Wa&Wb&Keep).
rewrite word_add_n2w in Nv;rewrite word_mul_n2w in Wa,Wb,Keep;fold(Ycd6 base n)in Wa,Wb,Keep.
assert(Fit:w2n base+5*16<dimword 64)by(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Ycd8 base 5 n Count Fit)as(P&Q).
exists next,(n+1);split;[lia|split;[exact(Transfer _ Nv)|split]].
- intros k K;rewrite Mt;destruct(N.eq_dec k n)as[->|Diff].
+exists hp,(len+n2w 1)%w;assert(S:w2n(len+n2w 1)%w=w2n len+1)by(apply Yo;change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
split;[exact Room|split;[lia|split;[lia|auto]]].
+destruct(Prefix k ltac:(lia))as(ptr&sz&Lo&One&End&A&D).
destruct(Ycd8 base 5 k ltac:(lia)Fit)as(X&Y).
exists ptr,sz;split;[exact Lo|split;[exact One|split;[lia|]]].
split;[rewrite Keep,Mem;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|rewrite Keep,Mem;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[unfold Yn;rewrite Gt,Gv,FLOOKUP_UPDATE;reflexivity|split;[lia|split]].
+intros key K;rewrite Gt,Gv,FLOOKUP_UPDATE,G;destruct(decide _);congruence||reflexivity.
+intros a L;rewrite Mt,Keep,Mem;[reflexivity|lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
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
Import QN QT QU Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qv9 QaP QaHi Qlp QcZ.
Definition YcdC:list N:=[0;8;16;24;32;40;48;56].
Definition YcdD(block:bool):=Yh(if block then guestFn_sha256_block else guestFn_sha256_state_init).
Example sha_state_checked block:YbDA(strlit "stp")YcdC(YcdD block)=true/\ Qlp.globals_check no_reads(YcdD block)=true.
Proof. destruct block;vm_compute;auto. Qed.
Example sha_be32_checked:byte_output_check(strlit "p")4(Yh guestFn_st_be32)=true/\ Qlp.globals_check no_reads(Yh guestFn_st_be32)=true.
Proof. vm_compute;auto. Qed.
Lemma YcdE {F} block(s t:state 64 F)ptr ret:code s=Yi ->Ya s(strlit "stp")ptr ->w2n ptr+64<=dimword 64 ->evaluate(YcdD block,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YdV s t(w2n ptr)64.
Proof.
intros C P Fit E;destruct(sha_state_checked block)as(W&G).
split;[exact(Qlp.globals_check_sound no_reads(fun f(H:no_reads f=true)=>False_rect _ ltac:(discriminate))_ G s t _ C E)|].
intros a Sep;assert(Avoid:forall i,In i YcdC ->a<>(ptr+n2w i)%w).
{ intros off Inside Eq;assert(B:off<=56)by(unfold YcdC in Inside;cbn in Inside;intuition lia).
subst a;rewrite Yo in Sep by lia;lia. }
exact(proj2(YbDH _ _ _ W s t _ ptr a P Avoid(or_intror(ex_intro _ _ eq_refl))E)).
Qed.
Lemma YcdF {F}(s t:state 64 F)ptr r:code s=Yi ->Ya s(strlit "p")ptr ->w2n ptr+4<=dimword 64 ->evaluate(Yh guestFn_st_be32,s)=(r,t) ->globals t=globals s/\YdV s t(w2n ptr)4.
Proof.
intros C P Fit E;destruct sha_be32_checked as(W&G);split.
- exact(Qlp.globals_check_sound no_reads(fun f(H:no_reads f=true)=>False_rect _ ltac:(discriminate))_ G s t r C E).
- intros a Sep;exact(proj1(Yc3w _ _ _ W s t ptr r a P Fit Sep E)).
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
Import QN QT QU Qbb Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSD Qqo QJH QaY QaA QaZ QdO.
Definition YcdG:exp 64:=Cmp asm.NotLower(loc "len")(increment(strlit "i")(n2w 64)).
Definition YcdH:=While YcdG YXw.
Lemma YcdI {F}(s t:state 64 F)src ptr:code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->evaluate(discard "sha256_block"[Var Global(strlit "sha_st");src],s)=(None,t) ->globals t=globals s/\YdV s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite P in Args;destruct(eval s src)as[w|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "sha256_block")=Some([(strlit "stp",One);(strlit "blk",One)],(Yh guestFn_sha256_block,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(YcdE true en z ptr val C eq_refl Fit B)end.
Qed.
Lemma YcdJ {F}(s:state 64 F)n i:Ya s(strlit "len")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->eval s YcdG=Some(ValWord(if i+64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;unfold YcdG;cbn[eval loc];rewrite(Ybg _ _ _ _ I),N,word_add_n2w.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+64)),(N.leb_spec(i+64)n);try lia;reflexivity.
Qed.
Theorem YcdK {F}(s t:state 64 F)ptr n i:code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->Ya s(strlit "len")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->evaluate(YcdH,s)=(None,t) ->exists j,Ya t(strlit "i")(n2w j) /\j<=n/\n-j<64/\globals t=globals s/\ (forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\YdV s t(w2n ptr)64.
Proof.
remember(n-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i ->C P Fit N I Le Bound E;unfold YcdH in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YcdJ s n i N I Le Bound)in E.
destruct(N.leb_spec(i+64)n)as[More|Done].
2:{ injection E as<-;exists i;split;[exact I|split;[exact Le|split;[lia|split;[reflexivity|split;[auto|intros a _;reflexivity]]]]]. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YXw,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfF YXw eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya2 _ _ _ _ Row)as(v&Call&Inc).
destruct(YcdI(dec_clock s)v YGI ptr C P Fit Call)as(G&W).
pose proof(Yig _ _ _ _ Call)as L.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(YcZ _ _ _ _ Inc)as(x&Add& ->);rewrite(Ybg _ _ _ _ Iv),word_add_n2w in Add;injection Add as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+64)))v)in*.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k)by(intros k K;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _);congruence||reflexivity).
assert(Iz:Ya next(strlit "i")(n2w(i+64)))by reflexivity.
assert(Pz:FLOOKUP(globals next)(strlit "sha_st")=Some(ValWord ptr))by(change(FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord ptr));rewrite G;exact P).
destruct(IH(n-(i+64))ltac:(lia)next(i+64)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)Pz Fit ltac:(unfold Ya;rewrite Names by discriminate;exact N)Iz More Bound E)as(j&J&B&R&Gt&Keys&Wt).
exists j;split;[exact J|split;[exact B|split;[exact R|split;[exact(eq_trans Gt G)|split]]]].
- intros k K;exact(eq_trans(Keys k K)(Names k K)).
- intros a Sep;exact(eq_trans(Wt a Sep)(W a Sep)).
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
Import QN QT QU Qbb QfL Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSD QaY QaA QhC QaZ QdO Qa1.
Definition YcdL:=match Yh guestFn_sha256_finish with Dec _ _ _(Seq p _)=>p|_=>Skip end.
Definition YcdM:=match YcdL with While _ p=>p|_=>Skip end.
Lemma YcdN {F}(s t:state 64 F)dest value ptr:code s=Yi ->eval s dest=Some(ValWord ptr) ->w2n ptr+4<=dimword 64 ->evaluate(discard "st_be32"[dest;value],s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdV s t(w2n ptr)4.
Proof.
intros C D Fit Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[dest;value]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value)as[w|]in Args;[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be32,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split;[reflexivity|];lazymatch type of B with evaluate(_,?en)=_=>exact(YcdF en z ptr _ C eq_refl Fit B)end.
Qed.
Lemma YcdO {F}(s t:state 64 F)out j:code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "i")(n2w j) ->j<=8 ->w2n out+32<=dimword 64 ->evaluate(YcdL,s)=(None,t) ->globals t=globals s/\YdV s t(w2n out)32.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->j C Out I J Fit Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 8)):exp 64).
change(evaluate(While g YcdM,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run;destruct(negb _)eqn:On;[|injection Run as<-;split;[reflexivity|intros a _;reflexivity]].
assert(Lt:j<8)by(destruct(N.eq_dec j 8)as[->|Ne];[unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as<-;discriminate On|lia]).
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YcdM,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfF YcdM eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ya2 _ _ _ _ Step)as(u&Call&Inc).
pose proof(YuZ(dec_clock s)(strlit "out")(strlit "i")out(n2w j)4 Out I)as D.
unfold YgU in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(out+n2w(j*4))%w=w2n out+j*4)by(apply Yo;lia).
lazymatch type of Call with evaluate(panLang.Call _ _[?de;?val],_)=_=>destruct(YcdN(dec_clock s)u de val(out+n2w(j*4))%w C D ltac:(lia)Call)as(L&Gu&Frame)end.
destruct(YcZ _ _ _ _ Inc)as(v&Add& ->);cbn[eval OPT_MMAP]in Add;rewrite L,I in Add;injection Add as<-.
set(next:=set_var _ _ u)in*.
assert(Iz:Ya next(strlit "i")(n2w(j+1)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0),word_add_n2w;reflexivity).
assert(Oz:Ya next(strlit "out")out)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Out).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock next<=clock s-1)in Spent.
destruct(IH(clock next)ltac:(lia)next eq_refl(j+1) (eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Oz Iz ltac:(lia)Fit Run)as(Gt&W).
split;[exact(eq_trans Gt Gu)|intros a Sep;rewrite W by exact Sep;apply Frame;lia].
Qed.
Theorem YcdP {F}(s t:state 64 F)out ret:code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_sha256_finish,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YdV s t(w2n out)32.
Proof.
intros C Out Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin& [= <-] &Run& ->).
set(head:=set_var _ _ s)in Run.
destruct(QaA.YdA YcdL _ head fin ret(fun x y v X=>YfF YcdL eq_refl x y _ X)Run)as(u&Loop&End).
assert(O:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
destruct(Yml u fin(Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exact(YcdO head u out 0 C O eq_refl ltac:(lia)Fit Loop).
Qed.
End QaSF.
Module QCq.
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
Import QN QT QU QaD Qbb QfL Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSF QaSE Qhm QgS QaY QaA.
Definition YcdQ k:exp 64:=Var Global(strlit k).
Definition YcdR:exp 64:=Op asm.Sub[Op asm.Add[YcdQ "sha_pad";loc "total"];Const(n2w 8)].
Definition YcdS:exp 64:=panLang.Shift ast.Lsl(loc "len")(Const(n2w 3)).
Definition YcdT src:=discard "sha256_block"[YcdQ "sha_st";src].
Definition YcdU:=If(Cmp asm.Equal(loc "total")(Const(n2w 128))) (YcdT(Op asm.Add[YcdQ "sha_pad";Const(n2w 64)]))Skip.
Definition YcdV:=discard "sha256_finish"[YcdQ "sha_st";loc "out"].
Definition YcdW:=Seq(discard "st_be64"[YcdR;YcdS]) (Seq(YcdT(YcdQ "sha_pad"))(Seq YcdU(Seq YcdV(panLang.Return(Const(n2w 0)))))).
Definition outside_bytes(a p:word 64)n:=w2n a+8<=w2n p \/w2n p+n<=w2n a.
Definition YcdX a st pad out:=outside_bytes a st 64/\outside_bytes a pad 128/\outside_bytes a out 32.
Definition YLm {F}(s:state 64 F)(st pad:word 64):=FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "sha_pad")=Some(ValWord pad).
Lemma YcdY {F}(s t:state 64 F)out:code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(YcdV,s)=(None,t) ->globals t=globals s/\YdV s t(w2n out)32.
Proof.
intros C O Fit E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[YcdQ "sha_st";loc "out"]=Some vs)in Args;cbn[OPT_MMAP eval loc YcdQ]in Args;rewrite O in Args;destruct(FLOOKUP(globals s)(strlit "sha_st"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "sha256_finish")=Some([(strlit "stp",One);(strlit "out",One)],(Yh guestFn_sha256_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(YcdP en z out val C eq_refl Fit B)end.
Qed.
Lemma YcdZ {F}(s t:state 64 F)st pad out total ret:code s=Yi ->YLm s st pad ->Ya s(strlit "total")(n2w total) ->Ya s(strlit "out")out -> (total=64 \/total=128) ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(YcdW,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,YcdX a st pad out ->memory t a=memory s a.
Proof.
intros C(St&Pad)Tot O Size StFit PadFit OutFit Run.
assert(D:eval s YcdR=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold YcdR;cbn[eval OPT_MMAP loc YcdQ];rewrite Pad,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply Yo;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(Yaf7 _ _ _ _ _ _ _ ret _(w2n pad)128 Yahh C D(fun en last rv Ce Arg E=>st_be64_writes en last _ rv(w2n pad)128 Ce Arg ltac:(lia)ltac:(lia)ltac:(lia)E)Run)as(u&Lu&Cu& (Gu&Wu) &Rest).
destruct(YaE(YcdT(YcdQ "sha_pad"))_ u t ret eq_refl Rest)as(v&First&More).
destruct(YcdI u v _ st Cu ltac:(rewrite Gu;exact St)StFit First)as(Gv&Wv).
destruct(YaE YcdU _ v t ret eq_refl More)as(z&Second&Tail).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
assert(Sv:FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord st))by(rewrite Gv,Gu;exact St).
assert(SecondFrame:locals z=locals v/\globals z=globals v/\YdV v z(w2n st)64).
{ destruct(Yq9 _ _ _ _ Second)as[(w&_&_&Call)| ->];[split;[exact(Yig _ _ _ _ Call)|exact(YcdI _ _ _ st Cv Sv StFit Call)]|split;[reflexivity|split;[reflexivity|intros a _;reflexivity]]]. }
destruct SecondFrame as(Lz&Gz&Wz).
destruct(YaE YcdV _ z t ret eq_refl Tail)as(q&Finish&End).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite Lz,(Yig _ _ _ _ First),Lu;exact O).
destruct(YcdY z q out(eq_trans(evaluate_code_invariant _ _ _ _ Second)Cv)Oz OutFit Finish)as(Gq&Wq).
destruct(Yml q t(Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(globals q=globals s);congruence|intros a(A&B&Fout);change(memory q a=memory s a);rewrite Wq,Wz,Wv,Wu;assumption||reflexivity].
Qed.
End QCq.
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
Import QN QT QU QaD QQ Qbb Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QCq QaY QeZ Qec Qlp QpZ Qef Qa1.
Definition Ycda:=YcdQ "sha_pad".
Definition Ycdb:=If(Cmp asm.NotLower(loc "rem")(Const(n2w 56))) (Assign Local(strlit "total")(Const(n2w 128)))Skip.
Definition Ycdc:exp 64:=Op asm.Add[Ycda;loc "rem"].
Definition Ycdd:=Seq(discard "memzero"[Ycda;Const(n2w 128)]) (Seq(discard "memcpy"[Ycda;Op asm.Add[loc "p";loc "i"];loc "rem"]) (Seq(StoreByte Ycdc(Const(n2w 128))) (Dec(strlit "total")One(Const(n2w 64))(Seq Ycdb YcdW)))).
Theorem Ycde {F}(s t:state 64 F)st pad out n ret:mapped s ->YLm s st pad ->Ya s(strlit "rem")(n2w n) ->n<64 ->Ya s(strlit "out")out ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ycdd,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,YcdX a st pad out ->memory t a=memory s a.
Proof.
intros M(St&Pad)Rem Small O StFit PadFit OutFit E.
destruct(YaE(discard "memzero" _)_ s t ret eq_refl E)as(u&Zero&R).
destruct(YQv s u Ycda(Const(n2w 128))pad 128(proj1 M)Pad eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Zero)as(Lu&Gu&Wu).
set(copy:=discard "memcpy"[Ycda;Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(YaE copy _ u t ret eq_refl R)as(v&Copy&R2).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact(proj1 M)).
assert(Pu:eval u Ycda=Some(ValWord pad))by(change(FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad));rewrite Gu;exact Pad).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w n)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w n)));rewrite Lu;exact Rem).
pose proof(QeZ.copy_call_range u v Ycda(Op asm.Add[loc "p";loc "i"])(loc "rem")pad n Cu Pu Ru ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Wv.
assert(Gv:globals v=globals u)by(exact(Qlp.globals_check_sound _ YB0 copy eq_refl u v _ Cu Copy)).
pose proof(Yig _ _ _ _ Copy)as Lv.
destruct(Yb9U _ _ _ _ _ _ R2)as(z&Tag&R3).
assert(TagAddr:eval v Ycdc=Some(ValWord(pad+n2w n)%w)).
{ unfold Ycdc;cbn[eval OPT_MMAP Ycda YcdQ loc];rewrite Gv,Gu,Lv,Lu,Pad,Rem;change(Some(ValWord(pad+(n2w n+n2w 0))%w)=Some(ValWord(pad+n2w n)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w n)%w=w2n pad+n)by(apply Yo;lia).
destruct(YF5 Ycdc(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia)Tag)as(Lz&Gz&Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value&fin& [= <-] &R4& ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(YaE Ycdb YcdW head fin ret eq_refl R4)as(q&Test&End).
assert(Tested:exists total,(total=64 \/total=128) /\Ya q(strlit "total")(n2w total) /\globals q=globals z/\memory q=memory z/\Ya q(strlit "out")out).
{ destruct(Yq9 _ _ _ _ Test)as[(w&_&_&A)| ->].
- destruct(YcZ _ _ _ _ A)as(x& [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total&Sz&Tq&Gq&Mq&Oq).
assert(Cq:code q=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Tag),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Sq:YLm q st pad)by(unfold YLm;rewrite Gq,Gz,Gv,Gu;auto).
destruct(YcdZ q fin st pad out total ret Cq Sq Tq Oq Sz StFit PadFit OutFit End)as(Gf&Wf).
split;[change(globals fin=globals s);congruence|intros a Sep;change(memory fin a=memory s a);rewrite Wf by exact Sep;rewrite Mq].
destruct Sep as(_&PadSep&_);unfold outside_bytes in PadSep;rewrite Wz,Wv,Wu;lia||reflexivity.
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
Import QN QT QU QaD QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSD QaSE QCq QaSG Qqo QaY QaA Qa1 QdO QaP.
Definition Ycdf:=discard "sha256_state_init"[YcdQ "sha_st"].
Lemma Ycdg {F}(s t:state 64 F)ptr:code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->evaluate(Ycdf,s)=(None,t) ->globals t=globals s/\YdV s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[YcdQ "sha_st"]=Some vs)in Args;cbn[OPT_MMAP eval YcdQ]in Args;rewrite P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sha256_state_init")=Some([(strlit "stp",One)],(Yh guestFn_sha256_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(YcdE false en z ptr val C eq_refl Fit B)end.
Qed.
Theorem Ycdh {F}(s t:state 64 F)st pad out n ret:mapped s ->YLm s st pad ->Ya s(strlit "out")out ->Ya s(strlit "len")(n2w n) ->n+64<dimword 64 ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_sha256,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,YcdX a st pad out ->memory t a=memory s a.
Proof.
intros M(St&Pad)O Len Small StFit PadFit OutFit E.
destruct(YaE Ycdf _ s t ret eq_refl E)as(u&Init&Rest).
destruct(Ycdg s u st(proj1 M)St StFit Init)as(Gu&Wu);pose proof(Yig _ _ _ _ Init)as Lu.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(QaA.YdA YcdH _ head fin ret(fun x y v X=>YfF YcdH eq_refl x y _ X)Phase)as(z&Blocks&After).
assert(Mh:mapped head)by(exact(YI _ _ _ _ Init M)).
assert(LenH:Ya head(strlit "len")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Len).
assert(StH:FLOOKUP(globals head)(strlit "sha_st")=Some(ValWord st))by(change(FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st));rewrite Gu;exact St).
destruct(YcdK head z st n 0(proj1 Mh)StH StFit LenH eq_refl ltac:(lia)Small Blocks)as(j&Iz&Le&R&Gz&Keys&Wz).
assert(Nz:Ya z(strlit "len")(n2w n))by(unfold Ya;rewrite Keys by discriminate;exact LenH).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value&last&V&Body& ->).
cbn[eval OPT_MMAP]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;rewrite<-n2w_sub in V by lia;injection V as<-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Gb:YLm b st pad)by(unfold YLm;change(globals b)with(globals z);rewrite Gz;change(globals head)with(globals u);rewrite Gu;auto).
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact O).
destruct(Ycde b last st pad out(n-j)ret(YI _ _ _ _ Blocks Mh)Gb eq_refl R Ob StFit PadFit OutFit Body)as(Gf&Wf).
split;[exact(eq_trans Gf(eq_trans Gz Gu))|intros a Sep;change(memory last a=memory s a);rewrite Wf by exact Sep].
change(memory z a=memory s a);rewrite Wz by exact(proj1 Sep);exact(Wu a(proj1 Sep)).
Qed.
End QaSH.
Module QCB.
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
Import Qag Qcr QlJ Qad QQ QT QaM QaD Qak QaA QlY QfL QaP Qbb.
Local Opaque evaluate Yi.
Import QCq Qan.
Lemma Ycdi {F} (s t:state 64 F)hp:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(Ynl,s)=(None,t) ->YLm t hp(Yab hp(n2w 64)).
Proof.
intros C Hp Hi E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
assert(Fn:FLOOKUP Yi(strlit "sha256_init")=Some([],(Yh guestFn_sha256_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e)in*end.
destruct(YaE(Ymg(strlit "sha_st")64)_ entry z rv eq_refl B)as(a&A&E1).
destruct(YaE(Ymg(strlit "sha_pad")128)_ a z rv eq_refl E1)as(b&P&End).
destruct(Ytr entry a _ 64 hp C Hp Hi eq_refl A)as(_&Hi1&_&G).
set(next:=Yab hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ytr a b _ 128 next(eq_trans(evaluate_code_invariant _ _ _ _ A)C)Ha Hi1 eq_refl P)as(_&_&_&G2).
destruct(Yml b z(panLang.Const(n2w 0))(n2w 0)rv eq_refl End)as(-> & ->).
unfold YLm;cbn[set_locals empty_locals globals];rewrite G2,G,!FLOOKUP_UPDATE;split;reflexivity.
Qed.
Definition Ycdj(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "sha256_init")).
Definition Ycdk:=Seq YnR YFj.
Example sha_runtime_checks:List.forallb(entry_ok(strlit "sha_st")Ycdj)(functions guestAst)=true/\ List.forallb(entry_ok(strlit "sha_pad")Ycdj)(functions guestAst)=true/\ keeps_key(strlit "sha_st")Ycdj Ycdk=true/\keeps_key(strlit "sha_pad")Ycdj Ycdk=true.
Proof. vm_compute;auto. Qed.
Definition YRa:word 64:=n2w sourceBase.
Definition YTy:=Yab YRa(n2w 64).
Example sha_buffers_before_sponge:w2n YRa+64<=w2n YG/\w2n YTy+128<=w2n YG.
Proof. vm_compute;split;discriminate. Qed.
Theorem Ycdl {F}(s a b:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(YgB,s)=(None,a) ->evaluate(Ynl,a)=(None,b) ->forall p u,reached Ycdk b p u ->YLm u YRa YTy.
Proof.
intros M Base Mem Sha p u Path;pose proof(YI _ _ _ _ Mem M)as Ma;pose proof(YI _ _ _ _ Sha Ma)as Mb.
pose proof(YbLI s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
destruct(Ycdi a b YRa(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as(St&Pad).
destruct sha_runtime_checks as(A&B&C&D).
unfold YLm;rewrite(proj2(Yai _ _ A Ycdk b p u(proj1 Mb)C Path)),(proj2(Yai _ _ B Ycdk b p u(proj1 Mb)D Path));auto.
Qed.
End QCB.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSH QCq QCB Qan QaY QaA.
Import Parameters.
Definition Ycdm(floor:word 64)(a:word 64):=w2n YG<=w2n a/\w2n a+8<=w2n floor.
Lemma Ycdn {F}(s t:state 64 F)src len dest out floor:mapped s ->YLm s YRa YTy -> (forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->globals t=globals s/\forall a,Ycdm floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M S Len D Fit E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
cbn[OPT_MMAP]in Args;destruct(eval s src)as[p|]in Args;[|discriminate Args];destruct(eval s len)as[v|]eqn:V in Args;[|discriminate Args];rewrite D in Args;injection Args as<-.
destruct(Len v V)as(n& -> &Bound).
assert(Fn:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_sha256,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Ycdh en z YRa YTy out n val M S eq_refl eq_refl Bound ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Fit Run)as(G&Frame)end.
split;[exact G|intros a(Above&Before)Apart;apply Frame;unfold YcdX,outside_bytes;destruct sha_buffers_before_sponge as(A&B);repeat split;[right;lia|right;lia|exact Apart]].
Qed.
Lemma Ycdo {F}(s t:state 64 F)src len dest out floor:mapped s ->YLm s YRa YTy -> (forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->w2n floor<=w2n out ->w2n out+32<=dimword 64 ->evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->globals t=globals s/\forall a,Ycdm floor a ->memory t a=memory s a.
Proof.
intros M S Len D Low Fit E;destruct(Ycdn s t src len dest out floor M S Len D Fit E)as(G&W).
split;[exact G|intros a R;apply W;[exact R|left;unfold Ycdm in R;lia]].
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
Import QN QT QU QQ Qbb Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSC QaSB QaSI QCq QCB QZ Qdb QhC QaZ Qad.
Definition request_hash_loop:=match Yh guestFn_compute_requests_hash with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq p _)))=>p|_=>Skip end.
Definition Ycdp:=match request_hash_loop with While _ row=>row|_=>Skip end.
Definition Ycdq:exp 64:=Op asm.Add[loc "arr";Panop Mul[loc "i";Const(n2w 16)];Const(n2w 8)].
Theorem Ycdr {F}(s t:state 64 F)base cat n j:mapped s ->YLm s YRa YTy ->Ya s(strlit "arr")base ->Ya s(strlit "cat")cat ->Ya s(strlit "i")(n2w j) ->j<n<=5 ->w2n cat+n*32+8<=w2n Yy ->YcdA s base n(w2n cat) ->evaluate(Ycdp,s)=(None,t) ->globals t=globals s/\(forall a,Ycdm cat a ->memory t a=memory s a).
Proof.
intros M SG A C I(Lt&Small)Fit Prefix E.
destruct(Ya2 _ _ _ _ E)as(u&Run&Inc).
destruct(Prefix j Lt)as(buf&len&Lo&Nonempty&Bound&_&Ln).
assert(LAddr:eval s Ycdq=Some(ValWord(Ycd6 base j+n2w 8)%w)).
{ unfold Ycdq;cbn[eval OPT_MMAP loc];rewrite A,I.
change(Some(ValWord(base+(n2w j*n2w 16+n2w 8))%w)=Some(ValWord(Ycd6 base j+n2w 8)%w));unfold Ycd6;rewrite WORD_ADD_ASSOC,word_mul_n2w;reflexivity. }
assert(Len:forall v,eval s(panLang.Load One Ycdq)=Some v ->exists l,v=ValWord(n2w l) /\l+64<dimword 64).
{ intros v V;destruct(Yg4 s _ v V)as(w& ->);pose proof(YmF _ _ _ _ LAddr V)as Eq;rewrite Ln in Eq;injection Eq as<-.
exists(w2n len);rewrite n2w_w2n;split;[reflexivity|change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia]. }
pose proof(YuZ s(strlit "cat")(strlit "i")cat(n2w j)32 C I)as D;unfold YgU in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(cat+n2w(j*32))%w=w2n cat+j*32)by(apply Yo;change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Run with evaluate(panLang.Call _ _[?src;?le;?de],_)=_=>destruct(Ycdo s u src le de(cat+n2w(j*32))%w cat M SG Len D ltac:(lia)ltac:(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run)as(G&W)end.
destruct(YcZ _ _ _ _ Inc)as(v&V& ->);split;[exact G|exact W].
Qed.
End QaSJ.
Module Qgh.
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
Import Qan QaZ QaIk.
Import alignment.
Import Parameters SourceSemantics.
Import QaP Qzz Qup QqZ.
Definition YmM(h ptr len:word64):=w2n len<=heapEnd/\ ((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n YG<=w2n(byte_align ptr) /\w2n(byte_align ptr)+8<=w2n h).
Definition YTC(k:trie_block_kind):option N:=match k with leaf_block=>Some 48|branch_block=>Some 160|_=>None end.
Definition Ycds kinds(live:word64->Prop) (a:word64):=exists n off,live n/\YTC(kinds n)=Some off/\ (a=(n+n2w off)%w \/a=(n+n2w(off+8))%w).
Definition YSm(h:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=Ycds kinds live;holds:=fun m=>forall n off,live n ->YTC(kinds n)=Some off ->ordinaryDomain(n+n2w off)%w/\ordinaryDomain(n+n2w(off+8))%w/\YmM h(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A&B&V);split;[exact A|split;[exact B|]].
rewrite(W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma Ycdt {F}(s:state 64 F)h hp live kinds n:mapped s ->Yjr(w2n hp)live kinds ->w2n h<=w2n hp ->holds(Ylb kinds live)(memory s) ->holds(YSm h kinds live)(memory s) ->live n ->kinds n=leaf_block ->YbId s hp n.
Proof.
intros M(Room&_)Before Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[YcY]in Room.
destruct(Graph n In)as(Tag&_);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w/\ordinaryDomain(n+n2w 56)%w/\YmM h(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd&Ld&Bound&First);change(w2n len<=heapEnd)in Bound.
destruct(YbKg s ptr len)as(f&Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[intro Pos;exact(N.le_trans _ _ _(proj2(proj2(First Pos)))Before)|exact Bound]]]]]]].
Qed.
End Qgh.
Module Qir.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QaS.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QaS QcH QQ QbL QaY QaT Qah Qac.
Import SourceSemantics.
Import QUA QaD.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e Qdm QaA Qai Qak QaOX QaOV QaRx Qib QaRy QhL Qgv.
Theorem Ycdu input ctxt s0 k pre last hdr dst wd ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->YaK(w2n hdr)(globals pre) ->YcB pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Ya pre(strlit "wr")wd ->lower<=clock last ->exists b,reached indexed_transactions pre YxK b/\evaluate(YxK,b)=(Some(panSem.Return ret),last) /\ Ya b(strlit "wr")wd/\YaK(w2n hdr)(globals b) /\ (eval pre(Yj8(strlit "pl")40)=Some(ValWord(n2w 0)) ->YcB b hdr) /\ (YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->YcWC start h hdr en) ->YcB b hdr).
Proof.
intros D start At Run Floor Table Dest Low Fit W EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaE(Call(Some(None,None))(strlit "build_mpt_indexed")YcV5)YxK pre last ret eq_refl Run)as(b&Call&Tail).
assert(Next:reached indexed_transactions pre YxK b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(Yig _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(Yccb pre b YcV5(w2n hdr)C Floor Call)|]]]].
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkA _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[Yj8(strlit "pl")32;Yj8(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
destruct(eval pre(Yj8(strlit "pl")32))as[arr|]eqn:Array;[|discriminate Args];destruct(eval pre(Yj8(strlit "pl")40))as[count|]eqn:Count;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- intros Zero;injection Zero as Z;subst count.
assert(N:Ya entry(strlit "n")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Floor as(mark&Heap&Before&Limit).
destruct(YcWA entry mid mark dst rv(path_mapped _ _ _ _ M Enter)Heap Limit N O ltac:(pose proof(w2n_lt Yy);lia)Body)as(_&Globals&Older).
apply(Yqi entry mid hdr hdr Table(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ Bound;apply Older;lia].
- intros Prior Saved Fill;exact(Yccc input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved Fill Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End Qir.
Module QiG.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav QkC Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qae Qad.
Import alignment.
Import QaS Qpa Qfj.
Import Qib QaNr QaM QhB Qef Qac Qhf QiE Qie.
Definition Ycdv(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "wr" /\ f=strlit "alloc")|_=>false end.
Definition Ycdw:=match prefix_target Ycdv[]byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition withdrawal_root_allocation:=DecCall(strlit "wr")One(strlit "alloc")[panLang.Const(n2w 32)]Ycdw.
Example withdrawal_root_steps:prefix_target Ycdv[]byte_tail=Some withdrawal_root_allocation/\ prefix_target Yccf[strlit "wr"]Ycdw=Some indexed_transactions/\ forallb(YaF Ycdv writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycdx {F}(s t:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(Ygo,s)=(Some(panSem.Return ret),t) ->exists pre last dst,reached Ygo s indexed_transactions pre/\ evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(strlit "wr")dst/\ w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run;destruct withdrawal_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb9U _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Ygo s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaK(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(YnQ Ygo s(w2n hdr) (proj1 M)_ Ycdv Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaU _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcUO s entry z Ygo(strlit "wr")Ycdw 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&_&Room&Limit&Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre&last&Next&Slots&End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Ycdy {F}(s t pre:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(Ygo,s)=(Some(panSem.Return ret),t) ->reached Ygo s indexed_transactions pre ->exists dst,Ya pre(strlit "wr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M Hp Cap E Site.
destruct(Ycdx s t hdr ret M Hp Cap E)as(p&last&dst&At&Tail&Facts).
assert(U:p=pre)by(eapply(Ycch Yccf Ycci(proj1 header_trie_single_site)Ygo s p pre indexed_transactions(proj2 header_trie_single_site)(proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End QiG.
Module QiJ.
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
Import Qef QJ QaM QQ QY Qhq Qbb Qcr QUA QaNp QaNr Qae Qad QaNs QaNt QaNu QcH Qan Qa7 Qdh Qag Qac.
Example header_keeps_block_key:keeps_key(strlit "bs")Ydx Ygo=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycdz {F}(s t:state 64 F)ret hp st pad:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YcB s hp ->Yb6 s st pad YG ->evaluate(Ygo,s)=(Some(panSem.Return ret),t) ->exists pre last,reached Ygo s YQI pre/\evaluate(YQI,pre)=(Some(panSem.Return ret),last) /\ Ya pre(strlit "h")hp/\YcB pre hp/\(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
Proof.
intros M Hp Upper Table(St&Pad&Bounds)Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs&tab&_&_&_&_&Bound&_);lia).
change(evaluate(Dec(strlit "pl")One(Yj8(strlit "si")0)YcUV,s)=(Some(panSem.Return ret),t))in Run.
destruct(YC9 _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&t1&Read&_&R1&E1).
destruct(YC9 _ _ _ _ _ _ _ _ _ R1 E1)as(raw&t2&_&_&R2&E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YcUO s entry t2 _(strlit "h")YcUI 248 hp ret M Hp Upper eq_refl R2 E2)as(b&lastb&Rb&Mb&Lb&Memb&Gb&First&Cap1&Eb).
set(oh:=Yab hp(n2w 248))in*.
assert(Hb:Ya b(strlit "h")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64)by(pose proof(w2n_lt oh);lia).
destruct(YcUS F b lastb ret hp Mb Hb Lo Fit Eb)as(c&lastc&Rc&Mc&Lc&Gc&Memc&Ec).
assert(Hc:Yn c oh)by(unfold Yn;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]YcUW,c)=(Some(panSem.Return ret),lastc))in Ec.
destruct(YcUO b c lastc _(strlit "oh")YcUW 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)as(d&lastd&Rd&Md&Ld&Memd&Gd&Second&Cap2&Ed).
set(tmp:=Yab oh(n2w 32))in*.
assert(Hd:Yn d tmp)by(unfold Yn;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YcUO b d lastd _(strlit "tmp") (Seq Yb9Q byte_tail)8 tmp ret Md Hd Cap2 eq_refl Rd Ed)as(e&laste&Re&Me&Le&Meme&Ge&Third&Cap3&Ee).
assert(He:Ya e(strlit "h")hp)by(unfold Ya;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb6 e st pad YG)by(unfold Yb6;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(YcUT e laste ret hp tmp oh st pad YG Me He Te Oe Ke Fit ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Ee)as(pre&last&At&Pay&H&Mem).
assert(Visit:reached Ygo s YQI pre)by(eapply reached_trans;[exact Rb|];eapply reached_trans;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
{ intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity. }
split;[|exact W];apply(Yqi s pre hp hp Table(N.le_refl _)).
- exact(proj2(Yai _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- exact W.
Qed.
End QiJ.
Module QiB.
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
Import QJ QaM QQ QY Qhq Qbb Qad QaS QcH Qa7 Qdh Qag Qac.
Import Qdc.
Import asm.
Import QaNv QaO0 QhJ QbL Qak QcU.
Local Opaque guestAst Yi evaluate.
Definition indexed_transactions:=match YcUe with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition size_guard:exp 64:=Cmp Lower(panLang.Const(n2w 8388608))(Var Local(strlit "bl")).
Definition reject_size:prog 64:=If size_guard(Raise(strlit "BlockErr")(panLang.Const(n2w 7)))panLang.Skip.
Example header_size_call:YcUe=DecCall(strlit "bl")One(strlit "block_rlp_length")[loc "h";loc "pl"](Seq reject_size indexed_transactions).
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
Theorem Yce0 {F}(s t:state 64 F)hp ret:mapped s ->Ya s(strlit "h")hp ->w2n hp<=w2n Yy ->YcB s hp ->YaK(w2n hp)(globals s) ->evaluate(YQI,s)=(Some(panSem.Return ret),t) ->exists u fin size,reached YQI s indexed_transactions u/\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\ Ya u(strlit "bl")size/\w2n size<=8388608/\YaK(w2n hp)(globals u) /\YcB u hp/\(forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
Proof.
intros M H Hi R Credit E.
destruct(YcUl F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Credit E)as(en&end_&Site&Body&Hh& (base&Hp&Floor&Fit) &Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")Ydx YQI=true)by(vm_compute;reflexivity).
assert(Re:YcB en hp).
{ apply(Yqi s en hp hp R(N.le_refl _));[exact(proj2(Yai _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(YLE _ _ _ _ _ _ _ _ _ _ Site Body)as(vs&p&ls&rt&v&mid&last&Args&L&In&Call&Post&Tail&Exit).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(YfD v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YcV1 st mid base _ Me Hp Fit Call)as(Ptr&Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(K:Ya u(strlit "bl")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap&Step&Run).
exists u,last,size;split;[exact(reached_trans _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
split;[|intros a B;change(memory mid a=memory s a);rewrite(Same a ltac:(lia));exact(Keep a B)].
apply(Yqi en u hp hp Re(N.le_refl _)).
- rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ s _ u(proj1 M)Key Post)),(proj2(Yai _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End QiB.
Module QU6.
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
Import Qdb QaIk QaO QaM QJ.
Definition Yce1(key:mlstring)(p:prog 64):=match p with|Call(Some(Some(Global,_),None))_ _=>true|_=>framed key p end.
Lemma Yce2 {F} k p(s t:state 64 F):Yce1 k p=true ->evaluate(p,s)=(None,t) ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try solve[intros Q E;exact(Ybf k _ Q _ _ _ E Logic.I)].
destruct o as[[[[scope key]|]handler]|];try destruct scope;try destruct handler;try solve[intros Q E;exact(Ybf k _ Q _ _ _ E Logic.I)].
intros _ E;rewrite(YavF _ _ _ _ _ E);reflexivity.
Qed.
Fixpoint spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=if mark p then true else match p with|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&spine_slot mark key b|Seq a b=>Yce1 key a&&spine_slot mark key b|_=>false end.
Lemma Yyy {F} mark target(u:state 64 F)p s key:caller_path mark target u p s ->spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep&Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply Yce2;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
Qed.
End QU6.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIk QaM QJ QU6 Qef.
Definition Yce3(key:mlstring)(p:prog 64):=match p with StoreByte _ _=>true|_=>Yce1 key p end.
Lemma Yce4 {F} k p(s t:state 64 F):Yce3 k p=true ->evaluate(p,s)=(None,t) ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try exact(Yce2 _ _ s t);intros _ E;rewrite(Yb9V _ _ _ _ E);reflexivity.
Qed.
Fixpoint byte_spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=if mark p then true else match p with|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&byte_spine_slot mark key b|Seq a b=>Yce3 key a&&byte_spine_slot mark key b|_=>false end.
Lemma Yce5 {F} mark target(u:state 64 F)p s key:caller_path mark target u p s ->byte_spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[byte_spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep&Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply Yce4;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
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
Import QN QT QQ Qbb Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIk Qae Qaj QwZ.
Lemma Yce6 {F}(s t:state 64 F)tail hp ret:mapped s ->Yn s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(strlit "mark",ValWord hp) /\Yx b=Yx s/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\globals t=globals fin.
Proof.
intros M H E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YI _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yn in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|split;reflexivity].
Qed.
End QaSL.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSC QaSB QaSI QCq QCB Qan Qad QaSJ QaIk QdO QaO.
Theorem Yce7 {F}(s t:state 64 F)base cat n j:mapped s ->YLm s YRa YTy ->Ya s(strlit "arr")base ->Ya s(strlit "cat")cat ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w j) ->j<=n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n cat ->w2n cat+n*32+8<=w2n Yy ->YcdA s base n(w2n cat) ->evaluate(request_hash_loop,s)=(None,t) ->globals t=globals s/\forall a,Ycdm cat a ->memory t a=memory s a.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->j M SG Arr Cat Nn I(Le&Small)Low Before Fit Prefix Run.
change(evaluate(While(Yc8E "n")Ycdp,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Yc8E "n"))as[[[w]| |]|]eqn:Guard;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;split;[reflexivity|intros a _;reflexivity]].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(Yc8K s "n" j n w Le ltac:(change(2^32)with 4294967296;lia)I Nn Guard Nz)as Less.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ycdp,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfF Ycdp eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ycdr(dec_clock s)z base cat n j M SG Arr Cat I ltac:(lia)Fit Prefix Step)as(G&W).
assert(SGz:YLm z YRa YTy)by(unfold YLm;rewrite G;exact SG).
assert(Nz':Ya z(strlit "n")(n2w n))by(unfold Ya;rewrite(Ybf(strlit "n")Ycdp eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Az:Ya z(strlit "arr")base)by(unfold Ya;rewrite(Ybf(strlit "arr")Ycdp eq_refl _ _ _ Step Logic.I);exact Arr).
assert(Cz:Ya z(strlit "cat")cat)by(unfold Ya;rewrite(Ybf(strlit "cat")Ycdp eq_refl _ _ _ Step Logic.I);exact Cat).
pose proof(Yp1(strlit "i")Ycdp 1 eq_refl(dec_clock s)(n2w j)I)as Iz.
rewrite Step in Iz;change(Ya z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
assert(Pz:YcdA z base n(w2n cat)).
{ intros k K;destruct(Prefix k K)as(buf&size&Lo&One&B&A&D).
assert(Safe:w2n base+n*16<dimword 64)by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
destruct(Ycd8 base n k K Safe)as(P&Q).
exists buf,size;split;[exact Lo|split;[exact One|split;[exact B|]]].
split;rewrite W by(unfold Ycdm;lia);assumption. }
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl(j+1)(YI _ _ _ _ Step M)SGz Az Cz Nz' Iz ltac:(lia)Low Before Fit Pz Run)as(Gt&Wt).
split;[exact(eq_trans Gt G)|intros a Region;exact(eq_trans(Wt a Region)(W a Region))].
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSI QCq QCB QaY QaIk QdO QaO Qom QaA.
Definition Yce8:exp 64:=Panop Mul[loc "n";Const(n2w 32)].
Definition concat_finish:prog 64:=Seq(discard "sha256"[loc "cat";Yce8;loc "out"]) (Seq(discard "heap_release"[loc "mark"])(panLang.Return(Const(n2w 0)))).
Lemma Yce9 {F}(s:state 64 F)n:Ya s(strlit "n")(n2w n) ->eval s Yce8=Some(ValWord(n2w(n*32))).
Proof. intro H;unfold Yce8;cbn[loc eval OPT_MMAP];rewrite H;change(Some(@ValWord 64(n2w n*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Theorem YceA {F}(s t:state 64 F)mark n out floor ret:mapped s ->YLm s YRa YTy ->n<=5 ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "mark")mark ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->globals t=globals s|+(strlit "heap_ptr",ValWord mark) /\forall a,Ycdm floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG Small Nn Mk Dst Fit E;unfold concat_finish in E.
Ltac take_call E u Call Tail:=lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(YdA p _ _ _ _(fun x y v X=>YfF p eq_refl x y _ X)E)as(u&Call&Tail)end.
take_call E u Sha Tail;take_call Tail z Release End.
assert(Len:forall v,eval s Yce8=Some v ->exists k,v=ValWord(n2w k) /\k+64<dimword 64).
{ intros v H;rewrite(Yce9 s n Nn)in H;injection H as<-;exists(n*32);split;[reflexivity|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ycdn s u(loc "cat")Yce8(loc "out")out floor M SG Len Dst Fit Sha)as(G&Frame).
assert(Mu:Ya u(strlit "mark")mark)by(unfold Ya;rewrite(Ybf(strlit "mark")(discard "sha256"[loc "cat";Yce8;loc "out"])eq_refl _ _ _ Sha Logic.I);exact Mk).
destruct(YbVq u z mark(proj1(YI _ _ _ _ Sha M))Mu Release)as(_&Mem&Gl).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(globals z=globals s|+(strlit "heap_ptr",ValWord mark) /\forall a,Ycdm floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory z a=memory s a);rewrite Gl,G,Mem;auto.
Qed.
End QaSN.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSC QaSI QCq QCB Qan Qad QaSJ QaIk QdO QaO QaSL QaS7 QaSM QaSN Qae Qa1 Qaj QaA Qbe.
Definition YceB:exp 64:=Op asm.Add[Yce8;Const(n2w 8)].
Definition YceC:prog 64:=Dec(strlit "i")One(Const(n2w 0))(Seq request_hash_loop concat_finish).
Theorem YceD {F}(s t:state 64 F)base hp n out floor ret:mapped s ->YLm s YRa YTy ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n out+32<=dimword 64 ->YcdA s base n(w2n hp) ->evaluate(Yh guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,Ycdm floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E.
change(evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[] (DecCall(strlit "cat")One(strlit "alloc")[YceB]YceC),s)=(Some(panSem.Return ret),t))in E.
destruct(Yce6 _ _ _ _ _ M H E)as(b&fin&Mb&Lb&Data&Alloc&Mt&Gt).
unfold Yx in Data;injection Data as MemB Gb.
Ltac YceE name L:=unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[|];first[reflexivity|assumption|congruence|exfalso;congruence].
assert(Nb:Ya b(strlit "n")(n2w n))by(YceE "n" Lb).
assert(Sz:eval b YceB=Some(ValWord(n2w(n*32+8)))).
{ unfold YceB;cbn[eval OPT_MMAP];rewrite(Yce9 b n Nb);change(Some(@ValWord 64(n2w(n*32)+n2w 8)%w)=Some(ValWord(n2w(n*32+8))));rewrite word_add_n2w;reflexivity. }
assert(Hb:Yn b hp)by(unfold Yn;rewrite Gb;exact H).
destruct(Ycd1 b fin(strlit "cat")YceB YceC(n*32+8)hp ret Mb Hb Cap ltac:(change(dimword 64)with 18446744073709551616;lia)Sz Alloc)as(c&last&Mc&Lc&MemC&Hc&Room&Limit&Phase&Mf&Gf&Gc).
destruct(returned_decl _ _ _ _ _ _ _ Phase)as(x&endst&V&Run& ->);injection V as<-.
set(head:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
destruct(YdA request_hash_loop concat_finish head endst ret(fun a z v X=>YfF request_hash_loop eq_refl a z _ X)Run)as(u&Loop&Finish).
Ltac local_c lc lb:=unfold Ya in*;rewrite lc,FLOOKUP_UPDATE;destruct(decide _);[congruence|];rewrite lb,FLOOKUP_UPDATE;destruct(decide _);congruence.
assert(Ac:Ya c(strlit "arr")base)by(local_c Lc Lb).
assert(Nc:Ya c(strlit "n")(n2w n))by(local_c Lc Lb).
assert(Oc:Ya c(strlit "out")out)by(local_c Lc Lb).
assert(Kc:Ya c(strlit "mark")hp)by(local_c Lc Lb).
assert(Cc:Ya c(strlit "cat")hp)by(YceE "cat" Lc).
assert(SGc:YLm head YRa YTy).
{ change(YLm c YRa YTy);unfold YLm;rewrite Gc,Gb;destruct SG as(S1&S2);split;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Pc:YcdA head base n(w2n hp))by(change(YcdA c base n(w2n hp));unfold YcdA;rewrite MemC,MemB;exact Prefix).
Ltac YbM9:=apply Yat;[discriminate|assumption].
destruct(Yce7 head u base hp n 0 Mc SGc ltac:(YbM9)ltac:(YbM9)ltac:(YbM9)ltac:(apply YaT)ltac:(lia)Low Before ltac:(lia)Pc Loop)as(Gu&Wu).
assert(SGu:YLm u YRa YTy)by(unfold YLm;rewrite Gu;exact SGc).
Ltac YaPb key loopE:=unfold Ya;rewrite(Ybf(strlit key)request_hash_loop eq_refl _ _ _ loopE Logic.I);apply Yat;[discriminate|assumption].
destruct(YceA u endst hp n out floor ret(YI _ _ _ _ Loop Mc)SGu Small ltac:(YaPb "n" Loop)ltac:(YaPb "mark" Loop)ltac:(YaPb "out" Loop)Fit Finish)as(Ge&We).
change(globals fin=globals endst)in Gf;change(memory fin=memory endst)in Mf.
change(globals u=globals c)in Gu.
split.
- rewrite Gt,Gf,Ge,Gu,Gc,Gb,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;symmetry;exact H|reflexivity].
- intros a Reg Apart;rewrite Mt,Mf,We by assumption;rewrite Wu by(unfold Ycdm in*;lia);change(memory c a=memory s a);rewrite MemC,MemB;reflexivity.
Qed.
Theorem YceF {F}(s t:state 64 F)base hp n out floor ret:mapped s ->YLm s YRa YTy ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n floor<=w2n out ->w2n out+32<=dimword 64 ->YcdA s base n(w2n hp) ->evaluate(Yh guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,Ycdm floor a ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Dlow Fit Prefix E;destruct(YceD s t base hp n out floor ret M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E)as(G&W).
split;[exact G|intros a R;apply W;[exact R|left;unfold Ycdm in R;lia]].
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSC QCq QCB Qan QaY Qad QaIk.
Import list.
Import QaSO QcH Qae QaA.
Definition header_request_args:list(exp 64):=[RField 0(loc "reqs");RField 1(loc "reqs");loc "rh"].
Theorem YceG {F}(s t:state 64 F)base hp n dst hdr:mapped s ->YLm s YRa YTy ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcdA s base n(w2n hp) ->YcB s hdr ->evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\YcB t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Table E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Before:w2n YG<=w2n base)by(destruct Table as(bs&tab&_&_&A&B&C&_);lia).
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(YceF entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)Small Before Room ltac:(lia)Floor Fit Prefix Run)as(G&W).
split;[exact G|apply(Yqi entry z hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a A B;apply W;split;assumption]].
Qed.
End QaSP.
Module QaSQ.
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
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qaa Qgb.
Import Parameters.
Local Opaque Yi.
Import Qlv Qt4.
Local Opaque Yi.
Import ProtectedGlobal.
Import Qq9.
Theorem YceH {F}(s t:state 64 F)fr node hp:code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n hp<=w2n fr ->w2n fr+48<=dimword 64 ->evaluate(YbHA,s)=(None,t) ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Fr Node Hp Fit Low End Run.
destruct(Ya2 _ _ _ _ Run)as(x&A&R1).
destruct(Ya2 _ _ _ _ R1)as(y&B&R2).
destruct(Ya2 _ _ _ _ R2)as(u&D&Call).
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
unfold lookup_code in Look;rewrite Cu,YbG5 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(FE:Ya entry(strlit "fr")fr)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(YbG8 entry z hp fr ret Cu HE Fit FE Exec)as Rest.
intros a Small.
assert(Sep:forall off,off<=40 ->a<>(fr+n2w off)%w)by(intros off Bound Eq;subst a;rewrite Yo in Small by lia;lia).
change(memory z a=memory s a);rewrite Rest by(first[left;exact Small|apply Sep;lia]).
change(memory u a=memory s a);rewrite Mu,My,Mx;repeat destruct(decide _);first[reflexivity|exfalso;apply(Sep 0 ltac:(lia));congruence|exfalso;apply(Sep 8 ltac:(lia));congruence|exfalso;apply(Sep 16 ltac:(lia));congruence].
Qed.
End QaSQ.
Module QaSR.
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
Import Qi4 QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgE.
Import asm.
Import Qam Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal QnU.
Import Qq9.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qar Qo4 QaDS QaS QQ QJ QaSQ QBA QrC QAr QdO QaD QfL.
Definition fill_encoding_loop:=match YDU with Seq p _=>p|_=>panLang.Skip end.
Theorem YceI {F}(s t:state 64 F)fr node hp ret:code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->evaluate(YbHJ,s)=(Some(panSem.Return ret),t) ->exists entry post,reached YbHJ s fill_encoding_loop entry/\evaluate(fill_encoding_loop,entry)=(None,post) /\Ykm entry fr[fr] /\ memory entry(fr+n2w 8)%w=Word node/\(forall a,w2n a+8<=w2n hp ->memory entry a=memory s a) /\memory t=memory post/\(mapped s ->YZ s ->YZ entry/\YaK(w2n hp)(globals entry)).
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
destruct(YcV _ _ _ _ _ _ Run)as(x&A&R1).
destruct(YcV _ _ _ _ _ _ R1)as(y&B&R2).
destruct(YcV _ _ _ _ _ _ R2)as(u&D&R3).
lazymatch type of R3 with evaluate(Seq ?p _,_)=_=>destruct(YdA p _ _ _ _(fun a b v R=>Ytb p eq_refl a b(Some(panSem.Return v))R)R3)as(z&Call&Rest)end.
assert(Setup:evaluate(YbHA,s)=(None,z)).
{ eapply normal_sequence;[exact A|eapply normal_sequence;[exact B|eapply normal_sequence;[exact D|exact Call]]]. }
destruct(YbHB _ _ _ _ _ C Fr Node Sp Hp Fit Low Room Setup)as(Stack&Child&LocalFr).
lazymatch type of Rest with evaluate(?decl,_)=_=>assert(Site:reached YbHJ s decl z)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact A]|apply seq_right_run;exact B]|apply seq_right_run;exact D]|apply seq_right_run;exact Call])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Rest)as(v&last&Read&_&Hit&Body& ->).
change(FLOOKUP(locals z)(strlit "fr")=Some v)in Read;rewrite LocalFr in Read;injection Read as<-.
set(head:=set_var Ybx(ValWord fr)z)in*.
change(evaluate(Seq fill_encoding_loop(Seq(Y4E(strlit "scratch_release")(Var Local(strlit "mark")))(panLang.Return(panLang.Const(n2w 0)))),head)=(Some(panSem.Return ret),last))in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(fill_encoding_loop,head))as[[r|]post]eqn:Walk.
{ injection Body as ->_;pose proof(YfF fill_encoding_loop eq_refl _ _ _ Walk)as Bad;contradiction. }
destruct(YaE(Y4E(strlit "scratch_release")(Var Local(strlit "mark")))_ post last ret eq_refl Body)as(fin&Release&End).
assert(Cp:code post=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Walk);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Setup);exact C).
destruct(Yb5p _ _ _ post fin scratch_release_decl Cp Release)as(mark&_&_&Mem&_).
destruct(Yml fin last(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exists head,post;split;[eapply reached_child;[exact Hit|apply seq_left_run]|split;[exact Walk|split;[exact Stack|split;[exact Child|split;[|split;[exact Mem|]]]]]].
- exact(YceH s z fr node hp C Fr Node Hp Fit ltac:(change(2952790016<=w2n fr)in Low;change(w2n hp<=2952790016)in Fit;lia)ltac:(pose proof(w2n_lt hp);unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia)Setup).
- intros Map Arena;split;[exact(YbHG s z None Map Arena Setup Logic.I)|].
destruct(YbiV YbHA s z hp None(proj2 walk_arenas_checked)Map Hp Fit Setup Logic.I)as(next&Ptr&Limits);exists next;exact(conj Ptr Limits).
Qed.
End QaSR.
Module QaSS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import Qkb QQ QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal QnU.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QrC QaS QQ QY QaSR Qar QJP Qae.
Theorem YceJ {F}(origin:prog 64)(start s t:state 64 F)node hp ret:mapped s ->YZ s ->Yn s hp ->Ya s(strlit "node")node ->reached origin start(Yh guestFn__node_rlp_fill)s ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->exists fr head post,reached origin start fill_encoding_loop head/\evaluate(fill_encoding_loop,head)=(None,post) /\ Ykm head fr[fr] /\memory head(fr+n2w 8)%w=Word node/\ (forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post/\YZ head/\YaK(w2n hp)(globals head).
Proof.
intros M Arena;pose proof(proj1 M)as C;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&_);intros H Node At E.
unfold Yn in H;rewrite H in Hp;injection Hp as<-.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ At E)as(vs&p&ls&sh&rv&u&fin& [= <-] &L&_&Mark&_&Site&Tail& ->).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark)as[-> ->].
destruct(YrJ _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&pc&locals0&rt&v&z&fin' & [= <-] &Look&_&Alloc&_&Init&Run& ->).
unfold lookup_code in Look;change(code(set_var _ _ _))with(code s)in Look;rewrite C,Yz5 in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dom.
lazymatch type of Alloc with evaluate(_,?st)=_=>assert(Az:YZ z)by(exact(YaBj st z(n2w 48)v Arena C eq_refl Alloc))end.
apply(Yzm(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p0&low&Gp&Gf&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=YqL(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact H. }
destruct(YceI entry fin' q node hp ret(eq_trans Cz C)(proj1 Q)(proj2 Q)S H0 Fit ltac:(lia)ltac:(lia)Run)as(head&post&Hit&Walk&Packed&Child&Older&Exit&Layout).
assert(Me:mapped entry)by(split;[exact(eq_trans Cz C)|exact(eq_trans Dom(proj2 M))]).
exists q,head,post;split;[exact(reached_trans _ _ _ _ _ _ Init Hit)|split;[exact Walk|split;[exact Packed|split;[exact Child|split;[|split;[exact Exit|exact(Layout Me Az)]]]]]].
intros a Small;rewrite Older by exact Small;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaSS.
Module QaST.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT Qph QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QbB.
Import asm.
Import Qao Qbb QaZ Qa6 Qaa Qgb.
Import Parameters.
Local Opaque Yi.
Import Qt4.
Local Opaque Yi.
Import ProtectedGlobal QnU Qa2.
Import Qtt Qa8L Qa7s Qar.
Import QRc QJ Qan Qa8O QaP.
Definition YceK floor(a:word 64):=w2n YG<=w2n a/\w2n a+8<=floor.
Theorem YceL {F} (s u t:state 64 F)hp fp sp q rest(floor:N):floor<=w2n hp ->code s=Yi ->YaI s hp fp sp ->YbA hp fp sp ->Ykm s sp(q::rest) ->Ya s(strlit "child")(n2w 0) ->evaluate(Yrf,s)=(None,u) -> (reached(If Yb74 YKR YVq)u YVq u ->evaluate(YVq,u)=(None,t) ->forall mid,evaluate(YyK,u)=(None,mid) ->forall p,In p(q::rest) \/YceK floor p ->memory mid p=memory u p) ->evaluate(If Yb74 YKR YVq,u)=(None,t) ->exists next after,Ykm t next after/\YbGE sp next(q::rest)after/\forall a,YceK floor a ->memory t a=memory s a.
Proof.
intros Floor C(Hp&Fp&Sp) (_&Fit&Low&Order&High&_)Stack Init Scan Protect Choice.
pose proof(YbIY s u sp q rest C Stack Scan)as Packed.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)as Cu.
assert(ScanMem:forall a,w2n a+8<=floor ->memory u a=memory s a).
{ destruct Stack as(_&Lsp&Top&Links).
destruct Links as(Base&Nz&Link&Tail).
pose proof(YbGA _ _ _ Tail)as Room.
assert(FitQ:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
intros a Small;apply(YbH7 s u q a C Top);[intro Eq;subst a;rewrite Yo in Small by lia;change(2952790016<=w2n sp)in Lsp;change(w2n hp<=2952790016)in Fit;lia|exact Scan]. }
destruct(YbMx _ _ _ _ _ _ _(reached_root _ _)Choice)as[(_&Push)|(Hit&Pop)].
- destruct(YbG6 s u Yrf _ _ eq_refl Init Scan)as(node&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key K;exact(YbN _ _(YbK _ 4)Yrf(scan_preserves_pointer key K)s u None C Scan). }
destruct Packed as(Su&_&Top&Links).
destruct(YbGJ u t sp fp hp node(q::rest)Cu Su ltac:(rewrite Keep by(cbn;auto);exact Fp)ltac:(unfold scratchStart in Low;lia)Top Links Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low Push)as(new&Above&Drop&_&New&_&Writes).
exists new,(new::q::rest);split;[exact New|split;[left;exists new;auto|intros a[_ Small];rewrite Writes by(left;lia);exact(ScanMem a Small)]].
- specialize(Protect Hit Pop);exists sp,rest;destruct(YbIS u t sp q rest Cu Packed ltac:(intros mid Done a In;apply(Protect mid Done a);left;exact In)Pop)as(StackT&Move).
split;[exact StackT|split;[exact Move|]].
destruct(Ya2 _ _ _ _ Pop)as(mid&Done&Step);destruct(YcZ _ _ _ _ Step)as(v&_& ->).
intros a Small;change(memory mid a=memory s a);rewrite(Protect mid Done a(or_intror Small));apply ScanMem;exact(proj2 Small).
Qed.
End QaST.
Module QaSU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QaB QlK Qph QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgE.
Import asm.
Import Qao Qbb QaZ QlK Qdb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal QnU.
Import Qa8O Qa8L Qar Qa8P QaST QaS.
Definition YceM {F} root(start:state 64 F)floor:=forall u sp q rest,reached root start YXM u ->Ykm u sp(q::rest) ->forall popped,reached YXM u YVq u ->evaluate(YVq,u)=(None,popped) ->forall mid,evaluate(YyK,u)=(None,mid) ->forall p,In p(q::rest) \/YceK floor p ->memory mid p=memory u p.
Theorem YceN {F} root(start s t:state 64 F)sp q rest floor:reached root start YhA s ->code s=Yi ->YZ s ->Ykm s sp(q::rest) ->YaK floor(globals s) ->YceM root start floor ->evaluate(YhA,s)=(None,t) ->exists next after,Ykm t next after/\YbGE sp next(q::rest)after/\forall a,YceK floor a ->memory t a=memory s a.
Proof.
intros Here C(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed(heap&Gp&Lower&Cap)Protect Run;rewrite Hp in Gp;injection Gp as<-.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(YdW _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(Yg4 _ _ _ Read)as(node& ->).
destruct(YdW _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(Yg4 _ _ _ Tag)as(k& ->).
destruct(YdW _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(YdW _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya2 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry Ybx q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,Ybx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:Ykm entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
assert(Site:reached root start YXM mid).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ Scan)].
unfold entry.
lazymatch type of A with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ Here(dec_run(strlit "nd")One _ p s _ Read eq_refl))as H1 end.
lazymatch type of B with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H1(dec_run(strlit "k")One _ p _ _ Tag eq_refl))as H2 end.
lazymatch type of D with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))p _(ValWord(n2w 0))eq_refl eq_refl))as H3 end.
eapply reached_child;[exact H3|apply dec_run;reflexivity]. }
pose proof(YbIY entry mid sp q rest C Initial Scan)as Mid.
destruct(YceL entry mid last hp fp sp q rest floor Lower C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid last)Choice)as(next&after&Final&Move&Older).
exists next,after;split;[repeat(apply YbIb;[discriminate|]);exact Final|exact(conj Move Older)].
Qed.
End QaSU.
Module QaSV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import Qda QQ QT QlK QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgE.
Import asm.
Import Qao Qbb QlK Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal QnU.
Import Qar QaST QaSU QaSR Qo4 QaDS QdO Qda QaS.
Import panProps.
Theorem YceO {F} root(start s t:state 64 F)floor sp frames:reached root start fill_encoding_loop s ->mapped s ->YZ s ->YaK floor(globals s) ->Ykm s sp frames ->YceM root start floor ->evaluate(fill_encoding_loop,s)=(None,t) ->forall a,YceK floor a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames Same At M Arena Floor Packed Finish E.
change(evaluate(While(Cmp asm.NotEqual(Var Local Ybx)(panLang.Const(n2w 0)))YhA,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as<-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Row:reached root start YhA(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption]).
destruct(evaluate(YhA,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(YfF YhA eq_refl _ _ _ Run)as Bad;destruct r;contradiction||discriminate E. }
destruct frames as[|q rest].
{ destruct Packed as(_&_&Top&_);cbn[eval]in G;rewrite Top in G;injection G as<-;contradiction Nz;reflexivity. }
destruct(YceN root start(dec_clock s)u sp q rest floor Row(proj1 M)Arena Packed Floor Finish Run)as(next&after&Live&Move&Old).
assert(U:mapped u)by(exact(YI _(dec_clock s)_ _ Run M)).
assert(Au:YZ u)by(exact(YbHF(dec_clock s)u None M Arena Run Logic.I)).
assert(Fu:YaK floor(globals u))by(exact(Yps _(YsV floor)_(YbiU floor)YhA(proj1 walk_arenas_checked)(dec_clock s)u None M Floor Run Logic.I)).
assert(Next:reached root start fill_encoding_loop u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|exact Nz|exact Tick|exact Run|left;reflexivity]]).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in*;lia).
intros a Bound;rewrite(IH(clock u)Short u t next after eq_refl Next U Au Fu Live Finish E a Bound);apply Old;exact Bound.
Qed.
End QaSV.
Module QaSW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QaS.
Import Parameters.
Import Qnj Qbr Qgb.
Import QaX QAn QaS QcH QQ QbL QaT.
Import SourceSemantics.
Import Qda Qbr.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e QaOT.
Import QaDS Qo4 QkC Qda ProtectedGlobal Qa2.
Definition YceP f:=walk_helpers f||bool_decide(f=strlit "scratch_mark" \/f=strlit "scratch_release").
Lemma YceQ:arena_check YceP(Yh guestFn__node_rlp_fill)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YceR {F} low:@YsZ(YaK low)F YceP.
Proof.
intros f Checked;unfold YceP in Checked;apply Bool.orb_true_iff in Checked;destruct Checked as[Walk|Scratch];[exact(YbiU low f Walk)|].
apply bool_decide_spec in Scratch;destruct Scratch as[->| ->];intros vs pc ls rt L s t value M(hp&Hp&B)Run;exists hp;split;[|exact B| |exact B].
- assert(Fn:FLOOKUP Yi(strlit "scratch_mark")=Some([],(Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(YbN _ _(YbK(strlit "heap_ptr")1)(Yh guestFn_scratch_mark)eq_refl(set_locals ls s)t _(proj1 M)Run);exact Hp.
- assert(Fn:FLOOKUP Yi(strlit "scratch_release")=Some([(strlit "m",One)],(Yh guestFn_scratch_release,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(YbN _ _(YbK(strlit "heap_ptr")1)(Yh guestFn_scratch_release)eq_refl(set_locals ls s)t _(proj1 M)Run);exact Hp.
Qed.
Theorem YceS {F}(s t:state 64 F)hdr ret:mapped s ->YcW6 s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->YcB t hdr ->YcW6 t hdr.
Proof.
intros M(hp&Hp&Low&Fit& (St&Pad&A&P&H&H2) &T)E Tab.
assert(Floor:YaK(w2n hdr)(globals s))by(exists hp;auto).
destruct(Yps _(YsV _)_(YceR _)_ YceQ s t _ M Floor E Logic.I)as(next&Next&L&Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|split;[|exact Tab]]]].
split;[|split;[|auto]].
- rewrite(YbN _ _(YbK(strlit "keccak_st")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact St.
- rewrite(YbN _ _(YbK(strlit "keccak_pad")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact Pad.
Qed.
End QaSW.
Module QaSX.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qan Qcr QaP QeZ Qaa.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn Qan QbL QaT.
Import SourceSemantics.
Import QeZ.
Local Opaque guestAst Yi evaluate.
Import QQc Qzz QaDN QqZ QaST.
Lemma YceT {F}(s:state 64 F)live kinds node child:holds(Ylb kinds live)(memory s) ->live node ->child<>n2w 0 ->YbiC(memory s)node child ->live child.
Proof.
intros G In Nz[[T C]|(T&i&Bound&C)];destruct(G node In)as(Tag&Edges);rewrite T in Tag;destruct(kinds node);try discriminate Tag.
- cbn[YDL]in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
- specialize(Edges i Bound);unfold YkY in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
Qed.
Theorem YceU {F}(s:state 64 F)h hp(hdr:word 64)live kinds node a value:Ydq s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n Yy ->Yb6 s Yc1 Yc0 YG -> (YceK(w2n hdr)a \/w2n Yy<=w2n a) ->YbiD s node(Yja a value).
Proof.
intros(o&d&sec&Heap&_&_&Floor&_&_&High&_&Blocks&Graph&_)In Low Fit(St&Pad&Al&Ap&Rs&Rp)Region.
assert(Above:w2n YG<=w2n a)by(destruct Region as[[A B]|A];[exact A|change(2701132496<=w2n a);change(2952790016<=w2n a)in A;lia]).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds&_);specialize(Bounds n Member);specialize(High n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
unfold YceK in Region;subst a;rewrite Yo in Region by(pose proof(w2n_lt hp);lia).
destruct Region as[[_ Gap]|Gap];lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;rewrite Heap in P;injection P as<-;intros x Eq;change(x=a)in Eq;subst x;destruct Region as[[_ H]|H];[left;lia|right;exact H].
- intros _ st pad S P;rewrite St in S;injection S as<-;rewrite Pad in P;injection P as<-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold YnO in Over;lia.
- intros child C(Nz&_);intro Eq;apply(Away child(YceT s live kinds node child Graph In Nz C)24 ltac:(lia));symmetry;exact Eq.
Qed.
End QaSX.
Module QaSY.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qan Qcr QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn Qan QQ QbL QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QQc Qzz QaDN QaST QaSX QaA QnU Qa8L Qr9.
Lemma YceV m low frames:packed_rlp_links m low frames ->forall p,In p frames ->low<=w2n p.
Proof.
revert low;induction frames as[|q rest IH];intros low Links p Inside;[contradiction|].
destruct Links as(Base&_&_&Tail);destruct Inside as[<-|In];[exact Base|pose proof(IH _ Tail p In);lia].
Qed.
Theorem YceW {F}(s t:state 64 F)h hp(hdr:word 64)live kinds node sp q rest:mapped s ->Ykm s sp(q::rest) ->Ya s(strlit "nd")node ->Ydq s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n Yy ->Yb6 s Yc1 Yc0 YG ->YJT s q node ->evaluate(YyK,s)=(None,t) ->forall a,In a(q::rest) \/YceK(w2n hdr)a ->memory t a=memory s a.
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
assert(P:YbiD en node(Yja a(memory s a))).
{ apply(YceU en h hp hdr live kinds node a(memory s a)Pool InN Below Fit Scratch).
destruct Region as[Member|T];[right;pose proof(YceV _ _ _ Links a Member);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia|left;exact T]. }
exact(YbiE en mid node q(Yja a(memory s a))rv M Fr N Data P eq_refl Run).
Qed.
End QaSY.
Module QaSZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qar Qgb.
Import QaX QAn QcH QQ QbL QaT Qac.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qzz Qae Qoa Q1e QaOT.
Import QkC ProtectedGlobal Qa2.
Import QaSS QaSU QaSV QaSR QaSW QnU Qar.
Theorem YceX {F}(start s t:state 64 F)hp node hdr ret:mapped start ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)s ->YZ s ->Yn s hp ->Ya s(strlit "node")node ->w2n hdr<=w2n hp ->YcW6 s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) -> (forall head fr,reached(Yh guestFn__node_rlp_fill)s fill_encoding_loop head ->Ykm head fr[fr] ->memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->YceM fill_encoding_loop head(w2n hdr)) ->YcW6 t hdr.
Proof.
intros M At A Hp Node Low Layout Run Finish.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YceJ(Yh guestFn__node_rlp_fill)s s t node hp ret Ms A Hp Node(reached_root _ _)Run)as(fr&head&post&Hit&Walk&Packed&Child&Older&Exit&Arenas& (next&Ptr&Floor&Cap)).
pose proof(YceO fill_encoding_loop head head post(w2n hdr)fr[fr] (reached_root _ _) (path_mapped _ _ _ _ Ms Hit)Arenas ltac:(exists next;split;[exact Ptr|lia])Packed(Finish head fr Hit Packed Child Older)Walk)as Keep.
apply(YceS s t hdr ret Ms Layout Run);destruct Layout as(base&_&_&_&_&Tab).
apply(Yqi s t hdr hdr Tab(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
- exact(YbN _ _(YbK(strlit "bs")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 Ms)Run).
- intros a Above Below;rewrite Exit,Keep by exact(conj Above Below);apply Older;lia.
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
Import QG QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QY QQ QbL QaT Qac.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QQc Qzz Qae Qoa Q1e QaOT.
Import QaOX QkC ProtectedGlobal.
Import QaSR QnU Qa8P QtW Qph Qci Qai QaSY QaSZ Qa8L Qr9.
Definition YceY {F}(start:state 64 F)h(hdr:word 64)lo:=forall s hp live kinds node,reached QG.entry_call start(Yh guestFn__node_rlp_fill)s ->lo<=clock s ->Ydq s h hp live kinds ->live node ->Ya s(strlit "node")node ->memory s(node+n2w 8)%w=Word(n2w 0) ->YcW6 s hdr ->forall z rv,evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return rv),z) ->forall head fr,reached(Yh guestFn__node_rlp_fill)s fill_encoding_loop head ->Ykm head fr[fr] ->memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->forall u sp q rest popped mid,reached fill_encoding_loop head YXM u ->Ykm u sp(q::rest) ->reached YXM u YVq u ->evaluate(YVq,u)=(None,popped) ->evaluate(YyK,u)=(None,mid) ->exists hp' local_live local_kinds nd,Ydq u h hp' local_live local_kinds/\local_live nd/\Ya u(strlit "nd")nd/\w2n hp'<=w2n Yy/\YJT u q nd.
Theorem YceZ {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YceY start h hdr lower ->forall en,lower<=clock en ->YcWC start h hdr en.
Proof.
intros M Base Low Prior Saved Inputs en Time z hp live kinds node rv At Pool In Nd Miss Layout E.
assert(Heap:Yn en hp)by(destruct Pool as(o&d&sec&P&_);exact P).
assert(Floor:w2n hdr<=w2n hp)by(destruct Pool as(o&d&sec&_&_&_&R&_);lia).
apply(YceX start en z hp node hdr rv M At(Ymi start en(Yh guestFn__node_rlp_fill)lower M Base Prior Saved eq_refl At Time)Heap Nd Floor Layout E).
intros head fr Hit Packed Child Older u sp q rest Site Stack popped Actual Pop mid Run a Region.
destruct(Inputs en hp live kinds node At Time Pool In Nd Miss Layout z rv E head fr Hit Packed Child Older u sp q rest popped mid Site Stack Actual Pop Run)as(next&lv&kd&nd&Pu&Member&N&Fit&Data).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Hit Site))as Global.
exact(YceW u mid h next hdr lv kd nd sp q rest(path_mapped _ _ _ _ M Global)Stack N Pu Member Low Fit(Ybej start u YXM M Base eq_refl Global)Data Run a Region).
Qed.
End QaSa.
Module QaSb.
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
Import Qii Qae Qad QaO.
Import QaSB QaS0 QaIk QcW QdO.
Lemma Ycea {F}(s:state 64 F)j n:j<=n ->n<=2^32 ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->eval s(Yc8E "nwd")=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I Nn;cbn[Yc8E loc eval];rewrite I,Nn;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold YeQ in*;change(INT_MIN 64)with 9223372036854775808 in*;change(2^32)with 4294967296 in Cap;rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in*by lia.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64))), (N.ltb_spec j n);try reflexivity;lia.
Qed.
Theorem Yceb {F}(s t:state 64 F)base hp j n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n base+n*16<=w2n hp ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->n<=2^32 ->Ycd7 s base n j(w2n hp) ->evaluate(Ycco,s)=(None,t) ->exists top,Yn t top/\w2n hp<=w2n top<=w2n Yy/\Ycd7 t base n n(w2n top) /\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j M H Cap Room Arr I Nn Le Bound Prefix Run.
change(evaluate(While(Yc8E "nwd")Yccs,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ycea s j n Le Bound I Nn)in Run.
destruct(j<?n)eqn:Cmp.
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;injection Run as<-;apply N.ltb_ge in Cmp;assert(j=n)by lia;subst j.
exists hp;split;[exact H|split;[lia|split;[exact Prefix|auto]]]. }
apply N.ltb_lt in Cmp;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yccs,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfF Yccs eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ycd9(dec_clock s)z hp base j n M H Cap Room Arr I Cmp Prefix Step)as(Pz&G&Grow&Limit&Iz&Older).
set(next:=Yab hp(n2w 64))in*.
assert(Hz:Yn z next)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Nz:Ya z(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybf(strlit "nwd")Yccs eq_refl _ _ _ Step Logic.I);exact Nn).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1) (YI _ _ _ _ Step M)Hz Limit ltac:(lia)Az Iz Nz ltac:(lia)Bound Pz Run)as(top&Ht&Limits&Pt&Keys&Low).
exists top;split;[exact Ht|split;[lia|split;[exact Pt|split]]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a Old;exact(eq_trans(Low a Old)(Older a Old)).
Qed.
End QaSb.
Module QaSc.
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
Import Qii Qae Qad.
Import QaSA QaSB QaS0 QaIk QdO.
Theorem Ycec {F}(s t:state 64 F)base hp j:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n base<=w2n hp ->j<=w2n hp ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->evaluate(Ycco,s)=(None,t) ->exists top,Yn t top/\w2n hp<=w2n top<=w2n Yy/\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j M H Cap Low J Arr I Run.
change(evaluate(While(Yc8E "nwd")Yccs,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s(Yc8E "nwd"))as[[[w]| |]|];try discriminate Run.
destruct(negb _);[|injection Run as<-;exists hp;split;[exact H|split;[lia|auto]]].
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yccs,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfF Yccs eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ycd5(dec_clock s)z hp base(n2w j)M H Cap Arr I Step)as(size&Size&G&Grow&Limit&Iz&_&_&Older).
rewrite word_add_n2w in Iz;rewrite word_mul_n2w in Older;fold(Ycd6 base j)in Older.
assert(Fit:w2n base+(j+1)*16<dimword 64)by(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Ycd8 base(j+1)j ltac:(lia)Fit)as(A&B).
set(next:=Yab hp(n2w 64))in*.
assert(Hz:Yn z next)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;exact Arr).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1) (YI _ _ _ _ Step M)Hz Limit ltac:(lia)ltac:(lia)Az Iz Run)as(top&Ht&Limits&Keys&Before).
exists top;split;[exact Ht|split;[lia|split]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a Old;rewrite Before by exact Old;apply Older;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End QaSc.
Module QaSd.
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
Import Qae Qad QaO QaS0 QUA Qac QhL QaS QbL QcH QJ QdO QaA QaSc.
Theorem Yced {F}(s t:state 64 F)hdr wd ret:mapped s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->evaluate(YxK,s)=(Some(panSem.Return ret),t) ->exists base top count u last,reached YxK s YNj u/\ evaluate(YNj,u)=(Some(panSem.Return ret),last) /\ eval s(Yj8(strlit "pl")56)=Some(ValWord count) /\ FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\Ya u(strlit "nwd")count/\Ya u(strlit "wr")wd/\ Yn u top/\w2n hdr<=w2n base<=w2n top/\w2n top<=w2n Yy/\ (YcB s hdr ->YcB u hdr).
Proof.
intros M Floor D Run.
destruct(Yccq s t hdr wd ret M Floor D Run)as(n&base&hp&head&last&Hit&Phase&Val&I&Nn&W&Array&Hp&Low&Room&Cap&Table).
change(evaluate(Seq Ycco YNj,head)=(Some(panSem.Return ret),last))in Phase.
destruct(QaA.YdA Ycco _ head last ret(fun x y v X=>YfF Ycco eq_refl x y _ X)Phase)as(u&Loop&Tail).
destruct(Ycec head u base hp 0(path_mapped _ _ _ _ M Hit)Hp Cap ltac:(lia)ltac:(lia)Array I Loop)as(top&Ht&TRange&Keys&Older).
exists base,top,n,u,last;split;[eapply reached_child;[exact Hit|apply seq_right_run;exact Loop]|split;[exact Tail|split;[exact Val|split]]].
- rewrite Keys by discriminate;exact Array.
- assert(Nu:Ya u(strlit "nwd")n)by(unfold Ya;rewrite(Ybf(strlit "nwd")Ycco eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Wu:Ya u(strlit "wr")wd)by(unfold Ya;rewrite(Ybf(strlit "wr")Ycco eq_refl _ _ _ Loop Logic.I);exact W).
split;[exact Nu|split;[exact Wu|split;[exact Ht|split;[lia|split;[lia|]]]]].
intro Tab;apply(Yqi head u hdr hdr(Table Tab)(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Loop))|intros a _ H;apply Older;lia].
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
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QaS.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QY QaS QcH QQ QbL Qaw QaT Qah Qac.
Import SourceSemantics.
Import QUA QaD.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e Qdm QaA Qai Qak QaRx QaRy QhL Qgv QaS1 Qii QaSd QaSa.
Theorem Ycee input ctxt s0 k s t hdr wd ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YxK s ->YaK(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->evaluate(YxK,s)=(Some(panSem.Return ret),t) ->exists u last,reached YxK s YLA u/\evaluate(YLA,u)=(Some(panSem.Return ret),last) /\ YaK(w2n hdr)(globals u) /\(YcB s hdr -> (eval s(Yj8(strlit "pl")56)=Some(ValWord(n2w 0)) ->YcB u hdr) /\ (forall lower,lower<=clock t ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall h,w2n hdr<=w2n h ->YceY start h hdr lower) ->YcB u hdr)).
Proof.
intros D start At Floor W Low Fit E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yced s t hdr wd ret(path_mapped _ _ _ _ M At)Floor W E)as(base&top&n&b&last&Hit&Phase&Count&Arr&Nn&Wb&Hp&Before&Limit&Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaE(Call(Some(None,None))(strlit "build_mpt_indexed")args)YLA b last ret eq_refl Phase)as(u&Call&Tail).
assert(Next:reached YxK s YLA u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(Yxf _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaK(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(Yccb b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
intro Tab;specialize(Table Tab);split.
- intro Empty;rewrite Empty in Count;injection Count as<-.
exact(Yccr b u(Var Global(strlit "wd_rlp_slices"))(Var Local(strlit "nwd"))(Var Local(strlit "wr"))wd hdr Mb Credit Table Nn Wb Low Fit Call).
- intros lower Cut Prior Saved Fill.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkA _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
eapply(Yccc input ctxt s0 k entry mid hdr wd lower rv D Enter Prior Saved(fun h L=>YceZ start h hdr lower M(Yac _ _ _ D)L Prior Saved(Fill h L))Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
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
Import Qad Qae QaSC QdO QaO5.
Theorem Ycef {F}(s t:state 64 F)base hp j n:mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->n<=j<=5 ->Yn s hp ->w2n hp<=w2n Yy ->w2n base+80<=w2n hp ->YcdA s base n(w2n hp) ->evaluate(YcVI,s)=(None,t) ->exists top count,count<=5/\Ya t(strlit "arr")base/\Ya t(strlit "n")(n2w count) /\Yn t top/\ w2n hp<=w2n top<=w2n Yy/\YcdA t base count(w2n top) /\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j n;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j n M Arr I Nn B H Cap Room Prefix Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 5)):exp 64).
change(evaluate(While g YcVJ,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On.
2:{ injection Run as<-;exists hp,n;split;[lia|split;[exact Arr|split;[exact Nn|split;[exact H|split;[lia|split;[exact Prefix|auto]]]]]]. }
assert(Lt:j<5).
{ destruct(N.eq_dec j 5)as[->|Ne];[|lia].
unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as<-;discriminate On. }
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YcVJ,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfF YcVJ eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(YcdB(dec_clock s)z base hp n M Arr Nn ltac:(lia)H Cap Room Prefix Step)as(next&c&Len&Nz&Pz&Hz&Lz&Keys&Older).
pose proof(Yp1(strlit "i")YcVJ 1(proj2 request_counter_checks)(dec_clock s)(n2w j)I)as Iz.
rewrite Step in Iz;change(Ya z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
pose proof(Yp1(strlit "arr")YcVJ 0 eq_refl(dec_clock s)base Arr)as Az.
rewrite Step in Az;change(Ya z(strlit "arr")(base+n2w 0)%w)in Az;rewrite(proj1 WORD_ADD_0)in Az.
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1)c(YI _ _ _ _ Step M)Az Iz Nz ltac:(lia)Hz ltac:(lia)ltac:(lia)Pz Run)as(top&count&Bound&At_&Nt&Ht&Range&Pt&Kg&L).
exists top,count;split;[exact Bound|split;[exact At_|split;[exact Nt|split;[exact Ht|split;[lia|split;[exact Pt|split]]]]]].
- intros key K;exact(eq_trans(Kg key K)(Keys key K)).
- intros a Low;exact(eq_trans(L a Low)(Older a Low)).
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
Import QaO5 QaS7 Qad Qae Qa1 QdO QaA QaSf QaSC.
Theorem Yceg {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_encode_execution_requests,s)=(Some(panSem.Return ret),t) ->exists n top,n<=5/\ret=panSem.RStruct[ValWord hp;ValWord(n2w n)] /\Yn t top/\w2n hp+80<=w2n top<=w2n Yy/\ YcdA t hp n(w2n top) /\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap E.
destruct(Ycd1 s t(strlit "arr") (Panop Mul[Const(n2w 5);Const(n2w 16)])YcVH 80 hp ret M H Cap ltac:(vm_compute;reflexivity)eq_refl E)as(b&last&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(z&f& [= <-] &Body2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body2)as(z&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(QaA.YdA YcVI _ head fin ret(fun x y v X=>YfF YcVI eq_refl x y _ X)Phase)as(u&Loop&Ret).
assert(N0:Ya head(strlit "n")(n2w 0))by reflexivity.
assert(A0:Ya head(strlit "arr")hp).
{ unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;reflexivity. }
assert(Prefix:YcdA head hp 0(w2n(Yab hp(n2w 80))))by(intros a Lt;lia).
destruct(Ycef head u hp(Yab hp(n2w 80))0 0 Mb A0 eq_refl N0 ltac:(lia)Hb Limit Room Prefix Loop)as(top&n&Bound&A&Nu&Hu&Bounds&Pu&Keys&Older).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval OPT_MMAP]in Ret;rewrite A,Nu in Ret;injection Ret as<- <-.
exists n,top;split;[exact Bound|split;[reflexivity|split;[unfold Yn;rewrite Gt;exact Hu|split;[lia|split]]]].
- unfold YcdA;rewrite Mt;exact Pu.
- split.
+intros key K;rewrite Gt;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Keys by exact K;change(FLOOKUP(globals b)key=FLOOKUP(globals s)key);rewrite Gb,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
+intros a Low;rewrite Mt;change(memory u a=memory s a);rewrite Older by exact Low;exact(f_equal(fun m=>m a)Mem).
Qed.
End QaSg.
Module QaSh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QaS.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QaS QcH QQ QbL QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e QJP Qak Qae Qgv Qii QaSg QaSC.
Definition after_request_encoding:=match YLA with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem Yceh {F}(s t:state 64 F)hdr ret:mapped s ->YaK(w2n hdr)(globals s) ->evaluate(YLA,s)=(Some(panSem.Return ret),t) ->exists base top n u last,reached YLA s after_request_encoding u/\ evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5/\ FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\ Yn u top/\w2n hdr<=w2n base/\w2n base+80<=w2n top<=w2n Yy/\YcdA u base n(w2n top) /\ (forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\ (YcB s hdr ->YcB u hdr).
Proof.
intros M(base&Hp&Low&Limit)E.
destruct(YrJ _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yceg en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros T;apply(Yqi s u hdr hdr T(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Call))|intros a _ B;apply Older;lia].
Qed.
End QaSh.
Module Qij.
Import QUA QaSK.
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
Import Qdb QaIk QaSP Qib Qef QaM Qhf QJ QaNu QiE Qie QZ.
Example header_payload_slot_checked:byte_spine_slot Yccf(strlit "pl")YcUV=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycei {F}(s pre:state 64 F)si pl:mapped s ->Ya s(strlit "si")si ->memory s si=Word pl ->reached Ygo s indexed_transactions pre ->Ya pre(strlit "pl")pl.
Proof.
intros M Si Obj Site;destruct header_trie_single_site as(Closed&Spine).
pose proof(YWj Yccf Ycci Closed Ygo Spine s pre indexed_transactions(proj1 M)Site eq_refl)as Path.
change(caller_path Yccf indexed_transactions pre(Dec(strlit "pl")One(Yj8(strlit "si")0)YcUV)s)in Path.
inversion Path;subst.
lazymatch goal with Read:eval _ _=Some ?v,Tail:caller_path _ _ _ _ _|- _=>destruct(Yg4 _ _ _ Read)as(w& ->);destruct(YMK _ _ _ _ Read)as(x&X&W);unfold Ya in X,Si;rewrite Si in X;injection X as<-;unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<-;unfold Ya;rewrite(Yce5 _ _ _ _ _ _ Tail header_payload_slot_checked);reflexivity end.
Qed.
End Qij.
Module QhO.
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
Import QaIk.
Import Parameters SourceSemantics.
Import Qd1 QaKn QaO9 QcH QJ QG Qw7.
Local Opaque guestAst.
Definition Yya {F}(start:state 64 F)(hdr arr:word64):=w2n hdr<=w2n arr \/forall key,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Theorem Ycej input ctxt s0 k row hdr arr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yhm row ->YcB row hdr ->Yya start hdr arr ->exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr.
Proof.
intros D start M Base At(bs&tab&Bs&_&_&B&T&_) [Before|Before].
- destruct(YcVb input ctxt s0 k row D At)as(key&b&K&G&Low);rewrite Bs in G;injection G as<-.
exists key;split;[exact K|lia].
- destruct(YcI0 start row Yhm M Base eq_refl At)as(key&K&G&_).
exists key;split;[exact G|exact(Before key K)].
Qed.
End QhO.
Module QaSi.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QrC.
Definition fill_encoding_loop:=match YDU with Seq p _=>p|_=>panLang.Skip end.
End QaSi.
Module QaSj.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QrC QaSR QaSi.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIk.
Import alignment.
Import Parameters SourceSemantics.
Import Qgh Qzz QaP QqZ QaKF QaCl Qcr.
Definition indexed_cache_nodes(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=fun a=>exists n,live n/\a=(n+n2w 16)%w;holds:=fun m=>forall n,live n ->aligned 3 n/\ordinaryDomain(n+n2w 16)%w/\w2n(theWord(m(n+n2w 16)%w))<=heapEnd|}.
intros m m' W H n In;destruct(H n In)as(Al&D&Size);split;[exact Al|split;[exact D|rewrite W;[exact Size|exists n;auto]]].
Defined.
Lemma YkK k:32<=YcY k.
Proof. destruct k;cbn[YcY];lia. Qed.
Theorem indexed_branch_input {F}(s:state 64 F)h hp kinds live node:mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->(forall n,live n ->w2n h+16<=w2n n) ->Yjr(w2n hp)live kinds ->holds(Ylb kinds live)(memory s) ->holds(YSm h kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->live node ->kinds node=branch_block ->(forall i,i<16 ->YkY(memory s)node i<>node) ->Yb6 s Yc1 Yc0 YG ->YbKh s node hp Yc1 Yc0.
Proof.
intros M Low Cap High(Fit&Apart)Graph Values Cache In K NotSelf(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edges);rewrite K in Tag,Edges;cbn[YDL]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w/\ordinaryDomain(node+n2w 168)%w/\YmM h(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_&_&Length&Value).
assert(Geo:forall c,live c ->32<=YcY(kinds c) /\w2n c+YcY(kinds c)<=w2n hp/\w2n h+16<=w2n c)by(intros c H;auto using YkK).
destruct(Geo node In)as(_&Size&Above);rewrite K in Size;cbn[YcY]in Size.
pose proof(Cache node In)as(Al&_).
apply(YcDl s(fun c=>live c/\c<>node)node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom&VL&VH);split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|left;lia]]].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+intros c(Ic&Ne);destruct(Geo c Ic)as(Min&FitC&Hi);destruct(Cache c Ic)as(_&Dom&Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_&_&VH);left;lia.
+intros c d(Ic&_) (Id&_);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold Ybef;lia].
Qed.
End QaSk.
Module QaSl.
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
Import Qan Qad QaIk.
Import alignment.
Import Parameters SourceSemantics.
Import QaSk Qzz QaP Qa8z QaDH Qcr QGg.
Theorem indexed_extension_input {F}(s:state 64 F)(h hp:word64)kinds live node child:mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->(forall n,live n ->w2n h+16<=w2n n) ->Yjr(w2n hp)live kinds ->holds(Ylb kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->live node ->kinds node=extension_block ->memory s(node+n2w 48)%w=Word child ->child<>n2w 0 ->child<>node ->Yb6 s Yc1 Yc0 YG ->YbKa s node hp Yc1 Yc0.
Proof.
intros M Low Cap High(Fit&Apart)Graph Cache In K Ptr Non Ne(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edge);rewrite K in Tag,Edge;cbn[YDL]in Edge;rewrite Ptr in Edge.
assert(Ic:live child)by(destruct Edge as[Z|I];[contradiction|exact I]).
destruct(Cache node In)as(Al&_);destruct(Cache child Ic)as(_&Dom&Len).
assert(T:memory s node=Word(n2w 2))by(destruct(memory s node)as[w];change(w=n2w 2)in Tag;rewrite Tag;reflexivity).
pose proof(Fit node In)as Fn;rewrite K in Fn;cbn[YcY]in Fn.
pose proof(Fit child Ic)as Fc;pose proof(YkK(kinds child))as Min;pose proof(High node In)as N;pose proof(High child Ic)as Ch.
apply(Ybi1 s node child hp Yc1 Yc0).
- unfold Ybi0;split;[exact Cap|split;[exact Fn|split;[lia|split]]].
+destruct(Apart child node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X].
+repeat split;try assumption;lia.
- exact T.
- exact Ptr.
- rewrite(proj2 M);apply Y5K.
+rewrite Yo by(pose proof(w2n_lt hp);lia);change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia.
+rewrite Yo by(pose proof(w2n_lt hp);lia);change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Cap;lia.
+apply aligned_iff;rewrite Yo by(pose proof(w2n_lt hp);lia);apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+48)mod 8=0);lia.
- exact Dom.
- exact Len.
Qed.
End QaSl.
