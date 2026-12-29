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

Module QaQz.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaLP Qa7B QaLO Qa7U Qfo QaMC QaQ0 QaPU.
Theorem Yca2 {F}(start s t:state 64 F)h hp live kinds nib pl child ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y27 s ->
Yd2 s h hp live kinds ->YeX s h hp live kinds nib pl ->live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->
evaluate(Y27,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YGh s t h hp live kinds r k.
Proof.
intros M B At Pool Buf Valid X Y Z E.
let p:=eval hnf in Y27 in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YGh s t h hp live kinds r k).
{ intro R;destruct(YlZ s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exists child,(kinds child);split;[reflexivity|exists hp,live,kinds;split;[exact Pool|split;[exact Valid|auto 6]]] . }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb8q s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
destruct(YcYI start s t h hp live kinds _ _ _ nib pl child ret M B Side Pool Buf(or_intror Valid)X Y Z Tail)as(R&P);exists hp,extension_block;auto.
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
End QaQz.

Module QaR0.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaMC QaLQ QaLP QcX QaMD QaQz QaPU.
Theorem Yca3 {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJ3 s ->
Yd2 s h hp live kinds ->YeX s h hp live kinds ek el ->YeX s h hp live kinds rk rl ->
Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
evaluate(YcJ3,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YGh s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 E.
let p:=eval hnf in YcJ3 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y27,s)=(Some(panSem.Return ret),t))in E.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>
change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;
cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];
destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(Yg0 _ _ _ P)as(oldp& ->);destruct(Yg0 _ _ _ Sz)as(oldsz& ->).
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcKa en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcKi s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:YcKa en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcKi s h hp live kinds rk rl pl Incoming B2)]]]]. }
destruct(YcKd start en z h hp live kinds val M B Enter Pool F1 F2 Run)as(-> &next&more&ks&Post&Live&ChildKind&Grow&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
destruct(Yca2 start after u h next more ks ek pl hp ret M B Site Post(Keep ek pl(YcKh s h hp live kinds ek el pl Old B1))Live X Y Z End)as(r&k&R&nh&final&tags&Pf&Member&Kr&Grow2&Keep2).
exists r,k;split;[exact R|exists nh,final,tags;split;[exact Pf|split;[exact Member|split;[exact Kr|split]]]].
- intros n In;destruct(Grow n In)as(V1&K1);destruct(Grow2 n V1)as(V2&K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End QaR0.

Module QaR1.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag QaMF QaR0 QaPU.
Theorem Yca4 {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y7w s ->
Yd2 s h hp live kinds ->YeX s h hp live kinds ek el ->YeX s h hp live kinds rk rl ->
Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
evaluate(Y7w,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YGh s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL E.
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
destruct(YVi s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&K).
assert(Params:Ya after(strlit "ek")ek/\Ya after(strlit "el")el/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Params as(X&Y&U&V0&Z&P0&L0).
destruct(Yca3 start after u h hp live kinds ek el rk rl pl ptr size ret M B Site(P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 End)as(r&kind&R&nh&more&ks&Pf&In&Kind&Grow&Keep).
exists r,kind;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]]]].
Qed.
End QaR1.

Module QaR2.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM4 QaG Qws QaM2.
Theorem Yca5 {F}(s t:state 64 F)h hp live kinds node offsets p outcome:
Yd2 s h hp live kinds ->live node ->
(forall off,List.In off offsets ->off+8<=Ydl(kinds node) /\(Yug(kinds node) ->off<>32/\off<>40)) ->
evaluate(p,s)=(outcome,t) ->globals t=globals s ->holds(Ylz kinds live)(memory t) ->
YvJ(YcKN node offsets)(memory s)(memory t) ->
Yd2 t h hp live kinds/\forall k l,YeX s h hp live kinds k l ->YeX t h hp live kinds k l.
Proof.
intros(out&dst&sec&P&O&D&Room&Low&Idx&Above&Sec&Blocks&Graph&Paths&Keys)In Off Run G Post W.
pose proof(w2n_lt hp)as Lim.
assert(InNode:forall a,YcKN node offsets a ->YvT live kinds a).
{ intros a(i&I& ->);destruct(Off i I)as(Size&Safe);exact(proj1(YcJX live kinds(w2n hp)node i ltac:(lia)Blocks In Size Safe)). }
split.
- destruct(YcKO s t(w2n hp)(w2n h+16)kinds live node offsets p outcome ltac:(lia)Blocks In Off Paths Keys Run W)as(New&High).
exists out,dst,sec;rewrite G;split;[exact P|split;[exact O|split;[exact D|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj New High)))].
rewrite W;[exact Sec|intro Touch;destruct(InNode _ Touch)as(x&Ix&Le&_);specialize(Above x Ix);rewrite Yq in Le by lia;lia].
- intros k l((Slice&Disj) &Lower);split;[split;[|exact Disj]|exact Lower].
destruct Slice as[Zero|Data];[left;exact Zero|right].
apply(YcEz s t p outcome k l(w2n hp)(YcKN node offsets)Run Data W);intros a Byte Touch;exact(Disj a Byte(InNode a Touch)).
Qed.
End QaR2.

Module QaR3.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Qoc QyM QjG QaZ Qfo QaB QaKx Qqg Qaw QaD QaL0 Qsc Q5F QaM4 QaR2 QaPU QPa.
Theorem Yca6 {F}(s t:state 64 F)h hp live kinds n ptr len ret:
code s=Yi ->Yd2 s h hp live kinds ->live n ->kinds n=leaf_block ->
Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(YUI,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\YGh s t h hp live kinds n leaf_block.
Proof.
intros C Pool In K Nd P L E;pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Ydl]in Fit.
destruct(YcI6 s t(w2n hp)kinds live n ptr len ret C ltac:(lia)Blocks In K Graph Nd P L E)as(R&G&Post).
destruct(YcI7 s t n ptr len ret C Nd P L E)as(_&_&Frame).
assert(Offs:forall off,List.In off[48;56] ->off+8<=Ydl(kinds n) /\(Q0X.Yug(kinds n) ->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:QaO.YvJ(YcKN n[48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(Yca5 s t h hp live kinds n[48;56]YUI _ Pool In Offs E G Post W)as(Pt&Keep).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact In|split;[exact K|auto]]]].
Qed.
End QaR3.

Module QaR4.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag QaMF QaL0 QaMK Qyg QaML Qsc Qws QaR1 QaR3 QaPU.
Theorem Yca7 {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->
Yd2 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
YeX s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YGh s t h hp live kinds r k.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&Paths&High).
pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w)as[ek]eqn:K;destruct(memory s(node+n2w 40)%w)as[el]eqn:L.
assert(Path:Yug(kinds node))by(left;exact Kind).
assert(Old:YeX s h hp live kinds ek el)by(split;[eapply YcJe;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(Yzc s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(Yzc a node 40 el v Na L A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&P&Ln).
change(evaluate(Seq YUI Y7w,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YUI Y7w)en)in Site.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YUI,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-;exists node,leaf_block;exact(Yca6 en mid h hp live kinds node ptr size ret C Pool In Kind Nd P Ln Probe).
- destruct(YcL1 en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
destruct(YVi en mid h hp live kinds Mem G D BE)as(PoolAfter&KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Args:Ya mid(strlit "ek")ek/\Ya mid(strlit "el")el/\Ya mid(strlit "rk")rk/\Ya mid(strlit "rl")rl/\Ya mid(strlit "vptr")ptr/\Ya mid(strlit "vlen")size)by(unfold Ya;rewrite Loc;auto 7).
destruct Args as(X1&Y1&X2&Y2&V1&V2).
destruct(Yca4 start mid z h hp live kinds ek el rk rl ptr size ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 Run)as(r&tag&R&nh&more&ks&Pf&Member&Kr&Grow&Keep).
exists r,tag;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]]]].
Qed.
End QaR4.

Module QaR5.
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

Import QM5 QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag QaMF QaL0 QaMK Qyg QaML Qsc Qws QaMM QaM5 QPA Qfu Qa6H QMC Qp4 QaM4 QaR4 QaPU QaMN.
Lemma Yca8 {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size:
let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
Yd2 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->
YeX s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->evaluate(call,s)=(None,t) ->exists r tag,Ya t dst r/\YGh s t h hp live kinds r tag.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL E.
destruct(Yq6 _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&L&Run& ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply YEB;exact E]]]. }
unfold args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "node")))with(FLOOKUP(locals s)(strlit "node"))in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd&K&Ln&P&Sz).
destruct(Yca7 start en z h hp live kinds node rk rl ptr size v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Run)as(r&tag& -> &Post).
exists r,tag;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Post].
Qed.
Theorem Yca9 {F}(start s t:state 64 F)h hp live kinds node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YsY s ->
Yd2 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->
YeX s h hp live kinds(key+level)%w(len-level)%w ->Ynp s key len level ptr size ->evaluate(YsY,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\YGh s t h hp live kinds r tag/\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)E;
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in YsY in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(YnV _ _ _ _ G)in E;destruct(Yym _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yzc s node 0(n2w 1)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya4 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcGG en x(n2w 1)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya4 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YcL3 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(YrY _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test))as Call.
assert(Args:Ynp u key len level ptr size).
{ unfold Ynp,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk&Ul&Ue&Uv&Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
destruct(Yca8 start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Choice)as(r&tag&R&nh&more&ks&Pf&Member&KindR&Grow&Bf).
exists r,tag;split;[apply YcJ;[discriminate|exact R]|split].
{ exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]. }
intros k w Kr Kk H;apply YcJ;[congruence|].
destruct(Yq6 _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&fin&_&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QaR5.

Module QaR6.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD QYm QPA QaLW QaLV QaQg QaQh QaMN QcE QaMF QPa QyM Qws QaQt QaQj QaQu QaQx QaPU QaLw Q5F QaQy QaR5 QaP5 QaMD.
Theorem YcaA {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yea s ->Yd2 s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Y9B live kinds slot ->YeX s h hp live kinds key len ->
Ynp s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(Yea,s)=(None,t) ->
Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\path_returned_root t h root/\Ycz t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(Yym _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya4 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya4 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcX _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Ynp en key len level ptr size)by(unfold en,Ynp,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(YcKi s h hp live kinds key len level Buf Bound)as Suffix.
destruct(Yca9 start en z h hp live kinds node key len level ptr size M Base Site Pool Member Kind Nz Nd Suffix Args Choice)as(r&tag&R& (nh&more&ks&Pz&Fresh&_&Grow&_) &Loc).
pose proof(YcWg start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YP _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(YcZs z fin h nh more ks hdr slot r C Pz Tz Low(Yca0 _ _ _ _ _ Grow Parent)(or_intror Fresh)Sl R Tail)as(Pf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybk(strlit "go")YZf eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply YcJ;[discriminate|]);exact Done|split;[repeat(apply YcJ;[discriminate|]);exact(Result _ Rs)|split;[apply Y5M;exists nh,more,ks;exact(conj Pf(or_intror(proj1(Grow root In))))|exact Tf]]].
Qed.
End QaR6.

Module QaR7.
Import QaO7 Qcn.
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

Import QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag QaOD QcE QaOE QM5 QBJ QaLo Q5F Qai QaOr QaOz QaOw QaKe QaKf QaOq QaKV QaKw QfW QaP0 QDU QaP1 QaPD QaPE QaPF.

Import Qa7W QPA QaPR Qk7.

Import Qa7V Qnb QaPS Qyg Qip QcK Qay Qll QaMF QaPV QaPW QaQA QaQS QaQ9 Qk9 QaQt QaQj QaQh Qa6I QaFm QaQy.
Definition insertion_parent(live:word 64->Prop)(kinds:word 64->trie_block_kind)(root slot:word 64):=
slot=n2w 0 \/(live root/\Y9B live kinds slot).
Lemma YcaB live kinds more ks root slot:
(forall n,live n ->more n/\ks n=kinds n) ->insertion_parent live kinds root slot ->insertion_parent more ks root slot.
Proof. intros Grow[Z|(In&S)];[left;exact Z|right;split;[exact(proj1(Grow root In))|eapply Yca0;eassumption]]. Qed.
Theorem YcaC(track:bool) {F}(s t:state 64 F)h hp live kinds hdr root slot r:
code s=Yi ->Yd2 s h hp live kinds ->(YmV track)s hdr ->w2n hdr<=w2n h ->insertion_parent live kinds root slot ->
live r ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Ya s(strlit "r")r ->evaluate(YZf,s)=(None,t) ->
exists pub,live pub/\Ya t(strlit "result")pub/\Yd2 t h hp live kinds/\(YmV track)t hdr/\
(forall k l,YeX s h hp live kinds k l ->YeX t h hp live kinds k l) /\
(memory s slot=panSem.Word r \/slot=n2w 0 ->forall a,memory t a=memory s a) /\
forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next/\Ya t(strlit "node")child.
Proof.
intros C Pool T Low[->|(In&Par)]Live Sl R0 R E.
- destruct(YcZ8 s t r C Sl R E)as(Res&Mem&Gl&Sel);pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_).
destruct(YVi s t h hp live kinds Mem Gl D BE)as(Pt&Bt).
exists r;split;[exact Live|split;[exact Res|split;[exact(Pt Pool)|split;[apply((YcVA track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Bt|split;[intros;rewrite Mem;reflexivity|exact Sel]]]]]].
- destruct((YcZr track)s t h hp live kinds hdr slot r C Pool T Low Par(or_intror Live)Sl R E)as(Pt&Tt&Buf&Root&Cell&Away&Sel).
exists root;split;[exact In|split;[exact(Root _ R0)|split;[exact Pt|split;[exact Tt|split;[exact Buf|split;[|exact Sel]]]]]].
intros[Before|Zero]a;[destruct(decide(a=slot))as[->|Ne];[congruence|exact(Away _ Ne)]|].
unfold Y4m in*;subst slot;pose proof E as Run;rewrite insertion_tail_shape in Run;destruct(Ya4 _ _ _ _ Run)as(u&Put&Rot).
unfold Y4m in Put;pose proof(branch_guard s _(n2w 0)(n2w 0)Sl)as G;rewrite(YrY _ _ _ _ G)in Put;rewrite(YN4 _ _ _ _ _ R Put)in Rot;rewrite(Ybtj _ _ Rot);reflexivity.
Qed.
Definition YcaD {F} := @YcaC true F.
End QaR7.

Module QaR8.
Import QaO7 Qcn.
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

Import QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO QaOD QcE QaOE QM5 QBJ QaLo Q5F Qai QaOr QaOz QaOw QaKe QaKf QaOq QaKV QaKw QfW QaP0 QDU QaP1 QaPD QaPE QaPF.

Import Qa7W QPA QaPR Qk7.

Import Qa7V Qnb QaPS Qyg Qip QcK Qay Qll QaMF QaPV QaPW QaQA QaQS QaQ9 Qk9 QaFn QaLS QaLa QaLY Qag QcD Qa6L QaQj.
Theorem YcaE(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node:
code s=Yi ->Yd2 s h hp live kinds ->(YmV track)s hdr ->live node ->kinds node=extension_block ->
Ya s(strlit "node")node ->evaluate(Yb0y,s)=(None,t) ->
let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in
Yd2 t h hp live kinds/\(YmV track)t hdr/\(forall k l,YeX s h hp live kinds k l ->YeX t h hp live kinds k l) /\
Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\
YgC live child/\Y9B live kinds slot/\memory t=memory s/\globals t=globals s.
Proof.
intros C Pool T In Kind N E slot child.
pose proof E as Setup;rewrite(proj1 checked_child_setups)in Setup.
destruct(YcJ6 false _ s t node slot N(Ybd s _ node(n2w 48)N)Setup)as(S&V).
destruct(Ybtp false _ s t node N Setup)as(Mem&R&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj2(Graph node In))as Ch;rewrite Kind in Ch.
pose proof(Yf5 no_reads(@Yg5 F)Yb0y eq_refl s t None C E)as Obs;pose proof(f_equal snd Obs:globals t=globals s)as Gl.
pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_);destruct(YVi s t h hp live kinds Mem Gl D BE)as(P&Buf).
split;[exact(P Pool)|split;[apply((YcVA track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Buf|split;[exact R|split;[exact(YcJK s t E)|split;[exact S|split;[exact V|split;[exact Ch|split;[exists node;split;[exact In|left;auto]|exact(conj Mem Gl)]]]]]]]]].
Qed.
Definition YcaF {F} := @YcaE true F.
End QaR8.

Module QaR9.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QYm.

Import QaLY QaLZ QaLa QCz Qak.
Import asm.
Import QaLb QG6 Qyg QUo Qzv QVv QaLc QaPP QaM7 QaPU QcE Qdt QPa QyM.
Definition YcaG {F}(start:state 64 F)h hdr:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,
reached QG.entry_call start YcJM s ->Yd2 s h hp live kinds ->live br ->kinds br=branch_block ->YgC live child ->
YeX s h hp live kinds seg sl ->YeX s h hp live kinds rk rl ->Ycz s hdr ->
Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->
Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(YcJM,s)=(Some(panSem.Return ret),t) ->
ret=ValWord br/\YGh s t h hp live kinds br branch_block/\Ycz t hdr.
Theorem YcaH {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->YcaG start h hdr ->
reached QG.entry_call start YcJL s ->Yd2 s h hp live kinds ->live node ->kinds node=extension_block ->
YeX s h hp live kinds rk rl ->Ycz s hdr ->w2n hdr<=w2n h ->
Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "pl")pl ->
memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->
evaluate(YcJL,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YGh s t h hp live kinds hp branch_block/\Ycz t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(x&last&Read&_&At1&Run1& ->).
pose proof(Yzc s node 32 seg x N Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1)as(y&end2&Read2&_&At2&Run2& ->).
pose proof(Yzc a node 40 sl y Na Size Read2)as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
assert(Nb:Ya b(strlit "node")node)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2)as(z&end3&Read3&_&At3&Run3& ->).
destruct(memory s(node+n2w 48)%w)as[child]eqn:Cell;pose proof(Yzc b node 48 child z Nb Cell Read3)as ->.
set(c:=set_var(strlit "child")(ValWord child)b)in*.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At3 Run3)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&Shape&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
pose proof(YP _ _(proj1 M)_ _ At3)as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&H0&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YTn start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(YaGo en u hp val Code H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tu:Ycz u hdr)by(apply(Yp6 en u hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(YcKR start en u h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")hp/\Ya after(strlit "child")child/\Ya after(strlit "seg")seg/\Ya after(strlit "sl")sl/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size).
{ unfold after,c,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br&Ch&Se&Sl&K&L&Pf&Pt&Sz).
pose proof(YcXD s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(YgC live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(YgC live child)in Edge.
destruct(YcXL en u h hp live kinds _ branch_block Pool New Keep)as(nh&more&ks&Pu&BrLive&BrKind&Grow&Preserve).
assert(NewChild:YgC more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct(Suffix after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Tail)as(R& (endhp&finlive&finks&Pfin&Mem&Rkind&Grow2&Last) &Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Mem|split;[exact Rkind|split]]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2&K2);destruct(Grow2 n V2)as(V3&K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End QaR9.

Module QaRA.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QYm.

Import QaLY QaLZ QaPU QaPz QaOC QyM QPa QcE.
Theorem YcaI {F}(start s t:state 64 F)h hp live kinds hdr seg pl br:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJJ s ->
Yd2 s h hp live kinds ->YeX s h hp live kinds seg pl ->live br ->Ycz s hdr ->w2n hdr<=w2n h ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->
evaluate(YcJJ,s)=(None,t) ->exists r k,Ya t(strlit "r")r/\YGh s t h hp live kinds r k/\Ycz t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br E.
let p:=eval hnf in YcJJ in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no)end.
change(evaluate(If test alloc direct,s)=(None,t))in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s test)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G))as Side.
destruct(negb _)eqn:T in Choice,Side.
- destruct(Yq6 _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Enter:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YEB;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Se,Pl,Br in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")seg/\Ya en(strlit "nlen")pl/\Ya en(strlit "child")br).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N&L&C).
pose proof(YcVJ start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(YcYG start en z h hp live kinds seg pl br v M B Enter Pool Buf N L C(or_intror In)Run)as(-> &Pz&Keep).
exists hp,extension_block;split;[reflexivity|split;[apply(YcXL s _ h hp live kinds _ extension_block Pool Pz);exact Keep|exact Tz]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t))in Choice.
rewrite(YN4 _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[exists hp,live,kinds;auto 8|exact Tab]].
Qed.
End QaRA.

Module QaRB.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QYm.

Import QaLY QaLZ QaLa QCz Qak.
Import asm.
Import QaLb QaR9 QaRA QaPU QaMD QaPP QPa QcE QyM.
Theorem YcaJ {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size:
mapped start ->base_addr start=n2w sourceBase ->YcaG start h hdr ->reached QG.entry_call start YcJF s ->
Yd2 s h hp live kinds ->live node ->kinds node=extension_block ->YeX s h hp live kinds key len ->Ycz s hdr ->w2n hdr<=w2n h ->
Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "pl")pl ->
memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->
evaluate(YcJF,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\YGh s t h hp live kinds r tag/\Ycz t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining E.
let p:=eval hnf in YcJF in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es YcJJ,s)=(None,t))in E.
pose proof(YHU _ _ _ _ _ s t E)as Tick.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&fin&Args&Look&Run&Wrap& ->).
assert(Call:QJ.entry_call s(strlit "_split_extension")es pc ls rt)by(exists vs;auto).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(YcJL,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "node")node/\Ya en(strlit "rk")(key+level)%w/\Ya en(strlit "rl")(len-level)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size/\Ya en(strlit "pl")pl).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd&Rk&Rl&Pt&Sz&Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct(YcaH start en z h hp live kinds hdr node(key+level)%w(len-level)%w seg sl pl ptr size v M B Suffix Site Pool In Kind(YcKi s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Run)as(-> & (nh&more&ks&Pz&BrIn&BrK&Grow&Keep) &Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(End:reached QG.entry_call start YcJJ after)by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW&PlW&BrW);pose proof(YcXD s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct(YcaI start after fin h nh more ks hdr seg pl hp M B End Pz(Keep _ _(YcKh s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Wrap)as(r&tag&R& (endhp&final&tags&Pfin&Mem&Kr&G2&K2) &Tfin).
exists r,tag;split;[apply YcJ;[discriminate|exact R]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Mem|split;[exact Kr|split]]]|exact Tfin]].
- intros n Hit;destruct(Grow n Hit)as(A1&Eq);destruct(G2 n A1)as(A2&Eq2);split;[exact A2|congruence].
- intros a l Data;exact(K2 _ _(Keep _ _ Data)).
Qed.
End QaRB.

Module QaRC.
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

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC.


Import QoK Qbo Qeb QaB.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qn4 QXl Quz.
Local Abbreviation optional_tail:=(YmO(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
End QaRC.

Module QaRD.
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

Import Qgb Qdz.
Theorem YcaK {F}(s t:state 64 F)owner hp src frontier dst stop size stride later name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->
88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n dst ->
w2n stop<=w2n hp<=w2n Yz ->record_offset later+8<=72 ->
Yan s owner 8 src ->YHe s frontier src size stride ->Yky size ->w2n src+88<=w2n frontier ->YAq s owner dst stop later ->
Ya s(strlit name)key ->evaluate(YdX 8 name,s)=(None,t) ->
YAq t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff Slot Live Width Sh(Field&Dh&Later)Key Mark.
destruct(Yk9 s t _ _ owner src key(proj1 M)G Slot Key Mark)
as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YHe(Yl s)frontier src size stride)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->
forall a,YB base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yble en fin src ks ns ord pos size stride cap next hp key
(n2w 1)rv base bytes Me Hp ltac:(lia) (proj2 Bound)ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- right;split;[exact Width|split;[exact Ready|repeat split;intros;lia]].
- unfold YnB,YU;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
destruct Field as(D&WordAt);split.
- split;[rewrite Dom;exact D|]. unfold Yj;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+exact WordAt.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(YNo s t stop stop dst _ _ _ Later(N.le_refl _)Dom).
intros off Small;unfold Yj;apply(Frame dst 88);try lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaRD.

Module Qu0.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD.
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

Import Qdp QfK Qgf Qgb Qg0 Qdj Qi9 QBI Qdz.
Local Lemma YcaL {F}(s t:state 64 F)owner hp src frontier row name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->
88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp<=w2n Yz ->
record_offset row+8<=72 ->YAq s owner src frontier row ->
Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
globals t=globals s/\Yan t owner(record_offset row)src/\
YHe t frontier src(record_key_size row)(record_stride row).
Proof.
intros M G H Floor Before Lim Off(Slot&Bound&Initial)Key Mark.
destruct(Yk9 s t _ _ owner src key(proj1 M)G Slot Key Mark)
as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(Yzt(Yl s)frontier src(record_key_size row)(record_stride row)YzV)in Initial;rewrite<-Entry in Initial.
destruct Initial as(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(YbWh en fin src(n2w 1) (record_key_size row)(record_stride row)ks ns ord
(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl&Ready).
split;[change(globals(Yl t)=globals(Yl s));rewrite Exit,<-Entry;exact Gl|split].
- destruct Slot as(D&Field);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Mark));exact D|].
unfold Yj in*;rewrite<-Field.
change(memory(Yl t)(owner+n2w(record_offset row))%w=memory(Yl s)(owner+n2w(record_offset row))%w);rewrite Exit,<-Entry.
refine(Yble en fin src ks ns ord(n2w 0) (record_key_size row)(record_stride row)cap(n2w 1)hp key
(n2w 1)rv owner 72 Me Hp ltac:(lia) (proj2 Lim)ltac:(unfold cap;lia)T K V _ Floor ltac:(lia)ltac:(lia)_ Call _ _).
+left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
+unfold YnB,YU;pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_);repeat split;lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split.
+change(YvD(Yl t)src ks ns ord(record_key_size row)(record_stride row)cap(n2w 1)(n2w 2)).
rewrite Exit;exact(YbcU fin src ks ns ord(record_key_size row)(record_stride row)cap ltac:(unfold cap;lia)Ready).
+change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in*;repeat split;assumption||lia.
Qed.
Local Lemma YcaM {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdX 8 "addr",mark)=(None,after) ->
exists owner hp src frontier,mapped after/\ 88<=w2n owner/\ w2n owner+72<=w2n src/\ w2n src+88<=w2n frontier/\ w2n hp<=w2n Yz/\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\Yo after hp/\
Yan after owner 8 src/\YHe after frontier src 20 24/\
forall later,List.In later(List.tl tx_rows) ->record_offset later+8<=72 ->
exists tab stop,YAq after owner tab stop later/\w2n frontier<=w2n tab/\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YNr start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(YcaL mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(YQ _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold Yo;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(YcQw _ _ _ _ _ later Member More)as(tab&stop&Gap&Dst&Bound).
destruct(YcPi mark after owner hp src frontier tab stop(Build_record_table 8 20 24 32)later "addr" target
Map G H Low ltac:(lia)Gap(conj Bound(proj2 Limit))Off Src Dst Key Mark)as(_&Later).
exists tab,stop;auto.
Qed.
End Qu0.

Module QaRE.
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

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC.


Import QoK Qbo Qeb QaB.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qn4 QXl Quz.
Local Abbreviation optional_tail:=(YmO(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
End QaRE.

Module QLu.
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
Import QeK Qaq Qgb Qag Qio Qlb QdI Qbc.
Definition YcaN {F}(s:state 64 F)owner tab stop:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\Yan s owner 40 tab/\
YHe s stop tab 52 56.
Lemma YcaO {F}(s t:state 64 F)owner tab stop:
Ysn s owner tab stop ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->Yj t owner 40=Yj s owner 40 ->
(forall off,off<=80 ->Yj t tab off=Yj s tab off) ->Ysn t owner tab stop.
Proof.
intros(Ts& (Dom&Field) &Fit&Table)Gl Addr Slot Header;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Addr;exact Dom|exact(eq_trans Slot Field)].
- split;[exact Fit|exact(YNo s t stop stop tab _ _ _ Table(N.le_refl _)Addr Header)].
Qed.
Lemma YcaP {F}(s t:state 64 F)owner tab stop:
Ysn s owner tab stop ->Yy t=Yy s ->memaddrs t=memaddrs s ->Ysn t owner tab stop.
Proof.
intros R Data Dom;injection Data as Mem Gl;apply(YcaO s t _ _ _ R);unfold Yj;intros;congruence.
Qed.
Lemma YcaQ {F}(s t:state 64 F)owner tab stop:
YcaN s owner tab stop ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
YcaN t owner tab stop.
Proof.
intros(Ts& (D&Sl) &ks&ns&ord&half&pos&next&Ready&Bound&Count&Min&Ak&An&Ao&End)Data Dom Endian.
injection Data as Mem Gl;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Dom;exact D|unfold Yj in*;rewrite Mem;exact Sl].
- exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(Yblm s t tab ks ns ord 52 56 7(2*half)pos next Ready(proj2 Bound)Ak eq_refl ltac:(unfold Yky;lia)Dom Endian);intros;rewrite Mem;reflexivity.
Qed.
Lemma YcaR {F}(s t:state 64 F)owner tab stop buf val:
mapped s ->Ysn s owner tab stop ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n owner ->w2n owner+72<=w2n tab ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return val),t) ->Ysn t owner tab stop.
Proof.
intros M R Buf Below Gap E;destruct(Yjp s t buf val(proj1 M)Buf ltac:(pose proof(w2n_lt owner);lia)E)as(G&Keep).
pose proof(proj1(proj2(proj2 R)))as Fit.
apply(YcaO s t owner tab stop R);[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))| |].
- unfold Yj;apply Keep;right;rewrite Yq by(pose proof(w2n_lt tab);lia);lia.
- intros off Small;unfold Yj;apply Keep;right;rewrite Yq by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QLu.

Module Qqd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaw Qae Qad QQ QU Qbf QBb QsS Qfo Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qxo QzF Qc5 QbL QaB Qdo QaS.
Definition Ygf:=panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_empty")[]:prog 64.
Definition Yqn:=Cmp asm.Equal(loc "a")(Const(n2w 1)):exp 64.
Lemma YvS:Yh guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If Yqn Ygf panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Lemma YcaS {F}(s t:state 64 F)hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Ygf,s)=(None,t) ->
forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Lim Run;unfold Ygf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 Map),Fn in Run;destruct(_&&_)%bool in Run;[|discriminate Run].
cbn[list.LENGTH list.MAP list.ZIP]in Run;destruct(clock s=?0)in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?p,?en)]=>destruct(evaluate(p,en))as[[r|]z]eqn:E in Run end;try destruct r;try discriminate Run.
destruct(negb _)in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
lazymatch type of E with evaluate(_,?st)=_=>exact(YVX st z hp _ Map Hp Lim E)end.
Qed.
Theorem YcaT {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\
lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall a,w2n a<w2n hp ->memory t a=memory z a.
Proof.
intros Map Hp Lim Run;rewrite YvS in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
destruct(YbVj(w2n hp)(strlit "get_account_optional")eq_refl args _ ls _ L(dec_clock s)z _ Map
ltac:(exists hp;split;[exact Hp|lia])Get)as(cur&H&Lo&Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD(If Yqn Ygf panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yqd _ _ _ _ Test)as[(flag&_&_&Call)| ->];[|intros;reflexivity].
intros a Old;apply(YcaS b u cur(YQ _ _ _ _ Get Map)H Hi Call);lia.
Qed.
End Qqd.

Module Qh8.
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
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 Qam QdE QcB Qdu Qbv QcU Qdx QcY Qaf.
Example nibble_key_checked:
List.forallb(entry_ok YaH YsP)(functions guestAst)=true/\
keeps_key YaH YsP YEz=true/\
keeps_key YaH YsP Ybf=true/\
List.forallb(YaG YbiK YGt)(functions guestAst)=true/\
List.forallb(YaG YbiK QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcaU {F} a b(s u:state 64 F):code s=Yi ->
YbiK(Seq a b)=false ->excludes_site YbiK YGt a=true ->
reached(Seq a b)s Ybf u ->exists t,evaluate(a,s)=(None,t) /\reached b t Ybf u.
Proof.
intros C Off Clean Path;assert(Mark:YbiK Ybf=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1(proj2(proj2(proj2 nibble_key_checked))))_ _ _ _ C Clean Rest);congruence|eauto].
Qed.
End Qh8.

Module QaRF.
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
Import Qfk QaY Qcw QzI Qdn QaW QgI QcD Qbg QeK QQv QbX QdP Qbw Qao Qaf Qag Qbu Qah QjD Qqd QaN Qjb Qh8 Qn4 QiB Qaa QJ.
Import extra.
Definition YcaV:=Eval vm_compute in grow_preparation 18[strlit "get_account"].
Definition YcaW f:=existsb(fun g=>bool_decide(f=g))YcaV.
Example account_ts_frame:
forallb(Qah.entry_ok(strlit "ts")YcaW)(functions guestAst)=true/\
keeps_key(strlit "ts")YcaW(Yh guestFn_get_account)=true/\
keeps_key(strlit "ts")YcaW(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YcaX {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args/\
lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
forall owner tab stop,w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Ysn z owner tab stop ->Ysn t owner tab stop.
Proof.
intros M H Hi Run;destruct(YcaT s t hp ret M H Hi Run)as(args&ls&val&z&A&L&Get&Frame).
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
intros owner tab stop O T(Ts&Slot&Fit&Table).
destruct account_ts_frame as(Closed&Full&Opt).
assert(Dom:memaddrs t=memaddrs z)by(rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj1(evaluate_invariants _ _ _ _ Get));reflexivity).
split.
- rewrite(Yap _ _ Closed(Yh guestFn_get_account,s) (proj1 M)Full _ _ Run).
rewrite(Yap _ _ Closed(Yh guestFn_get_account_optional,set_locals ls(dec_clock s)) (proj1 M)Opt _ _ Get)in Ts;exact Ts.
- split;[split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite Frame;[exact(proj2 Slot)|change(w2n(owner+n2w 40)%w<w2n hp);rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|split;[exact Fit|]].
apply(YNo z t stop stop tab _ _ _ Table(N.le_refl _)Dom).
intros off Small;unfold Yj;rewrite Frame;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QaRF.

Module QaRG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI QiS QdU QaK Qad QaAF Qm2 QaZ QaG Qdt Qae.
Local Opaque evaluate Yi.
Import QLu QeK Qek Qgb Qio QfK Qdp Qgf QaH QcC Qw5 QaQ Qlt Qdj Qah QZ Qdz Qlb QU.
Theorem new_environment_heap_prefix {F}(s t:state 64 F)ret:code s=Yi ->
evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
exists m,Yo s m/\ret=ValWord m/\
(w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdT st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(YtR _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YK1 in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YWj in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbRz st z m 200 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.

Import QaRF.
Local Definition ctor(env:bool):=(if env then Yh guestFn_te_new else Yh guestFn_msg_new).


Lemma YcaY {F}(s t:state 64 F) (hp owner tab stop:word 64):
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->w2n stop<=w2n hp ->
(Ysn s owner tab stop \/YcaN s owner tab stop) ->
Ysn t owner tab stop \/YcaN t owner tab stop.
Proof.
intros G Dom Byte Same O T S Row.
assert(Slot:Yj t owner 40=Yj s owner 40)by(unfold Yj;apply Same;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
destruct Row as[Empty|(Ts& (D&Field) &ks&ns&ord&half&pos&next&Ready&Bound&Count&Min&Ak&An&Ao&End)].
- left;apply(YcaO s t owner tab stop Empty G Dom Slot);intros off Small.
unfold Yj;apply Same;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;split;[rewrite G;exact Ts|split;[split;[rewrite Dom;exact D|exact(eq_trans Slot Field)]|]].
exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(Yblm s t tab ks ns ord 52 56 7(2*half)pos next Ready(proj2 Bound)Ak eq_refl ltac:(unfold Yky;lia)Dom Byte).
intros seg len a Member(Low&High);pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 52 56(2*half)stop Lay End seg len Member);apply Same;lia.
Qed.
End QaRG.

Module QaRH.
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
Import QT QN QU Qa0K Qa0M.
Open Scope N_scope.
Import Qa0d Qa0c Qa28 Qdl Qmk.
Local Opaque evaluate.
Import Qa2e.
Lemma YcaZ {F} bs(s:state 64 F)p i n:
Ya s(strlit "p")p ->Ya s YB0 i ->Ya s(strlit "n")n ->
w2n i+N.of_nat(List.length bs)<=w2n n ->length_bytes s p i bs ->YaUh bs=n2w 0 ->
checks s(While(fst zero_parts) (snd zero_parts))
(fun _=>False) (fun v=>v=ValWord(n2w 0)).
Proof.
revert s i;induction bs as[|b rest IH];intros s i P I L Bound Bytes Nonzero r t E;
change(fst zero_parts)with(Cmp Lower(Var Local YB0) (Var Local(strlit "n")):exp 64)in E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
assert(G:eval s(Cmp Lower(Var Local YB0) (Var Local(strlit "n")))=Some(ValWord(if w2n i<? w2n n then n2w 1 else n2w 0)))by
(cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- discriminate Nonzero.
- change(w2n i+N.of_nat(Datatypes.S(List.length rest))<=w2n n)in Bound;rewrite Nat2N.inj_succ in Bound.
assert(D:(w2n i<? w2n n)=true)by(apply N.ltb_lt;lia).
rewrite D in E;cbn[ValWord]in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as[Byte Rest];rewrite(YaUi(dec_clock s)p i b P I Byte)in E.
destruct(decide(b=n2w 0))as[Z|NZ].
+set(u:=set_var YB0(ValWord(YaB6 i)) (dec_clock s))in*.
eapply(IH u(YaB6 i));[| | | | | |exact E].
*unfold u,Ya,YB0;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
*unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold u,Ya,YB0;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
*unfold YaB6,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by(pose proof(w2n_lt n);lia);lia.
*eapply(YaB7 s);[reflexivity|reflexivity|reflexivity|exact Rest].
*subst b;exact Nonzero.
+injection E as<- <-;reflexivity.
Qed.
Theorem Ycaa {F} (s t:state 64 F)p n bs v:
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
N.of_nat(List.length bs)<=w2n n ->length_bytes s p(n2w 0)bs ->YaUh bs=n2w 0 ->
evaluate(YaPj,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 0).
Proof.
intros P L Width Bytes Nonzero E.
assert(H:checks s YaPj(fun _=>False) (fun x=>x=ValWord(n2w 0))).
{ apply Ya84;intros i[= <-];apply Ya7z.
set(st:=set_var YB0(ValWord(n2w 0))s).
assert(V:Ya st(strlit "p")p/\ Ya st YB0(n2w 0) /\ Ya st(strlit "n")n).
{ unfold st,Ya,YB0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(P' &I&L');intros r u R;pose proof(YcaZ bs st p(n2w 0)n P' I L' Width(YaB7 s st _ _ _ eq_refl eq_refl eq_refl Bytes)Nonzero r u R)as Post.
destruct r as[res|];[destruct res;exact Post|];contradiction. }
exact(H _ _ E).
Qed.
End QaRH.

Module QaRI.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qbn Qba.
Lemma Ycab {F} (s t:state 64 F)msg r:
Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word(n2w 0) ->
evaluate(Ykh,s)=(r,t) ->Yy t=Yy s.
Proof.
intros Msg Zero Run.
pose proof(Ybd s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in Run;cbn[Ykh prologue Yh guestFn_frame_prologue body evaluate_body]in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayr s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in Run;injection Run as _<-;reflexivity. }
pose proof(YKW s _ _ _ Addr Dom Zero)as Read;unfold QU.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st)in Run;rewrite(evaluate_eqn(Seq x y))in Run end.
cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord(n2w 0:word 64)))in Run.
cbn in Run.
repeat first[rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run
|rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run
|rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run].
destruct(_<=?_)in Run;injection Run as _<-;reflexivity.
Qed.
End QaRI.

Module QaRJ.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qbn Qba QaAI QV8 QUJ QeZ QaAJ.
Definition Ycac:prog 64:=match Ykh with Dec _ _ _(Seq(If _ b _)_)=>b|_=>panLang.Skip end.
Definition Ycad {F} (s:state 64 F)addr:=forall(entry last:state 64 F)rv,
Yy entry=Yy s ->Ya entry(strlit "addr")addr ->
evaluate(Yh guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma Ycae {F} (s t:state 64 F)addr r:
mapped s ->Ya s(strlit "ca")addr ->Ycad s addr ->
evaluate(Ycac,s)=(r,t) ->Yy t=Yy s.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn[Ycac Ykh prologue Yh guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbSZ in E.
destruct(_&&_)%bool in E;[|injection E as _<-;reflexivity].
destruct(clock s=?0)in E;[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[out last]eqn:Run in E.
pose proof(YbSY entry last out(proj1 M)Run)as Safe.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;exact Safe].
rewrite(Miss entry last v eq_refl eq_refl Run)in E.
destruct(_&&_)%bool in E;[|injection E as _<-;exact Safe].
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
lazymatch type of E with context[FLOOKUP(locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi"))with(Some(ValWord(n2w 0:word 64)))in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;injection E as _<-;exact Safe.
Qed.
Import QaRI QcD.
Definition Ycaf:prog 64:=match Ykh with Dec _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Lemma Ycag {F}:@Y3z F Ycaf.
Proof. apply(Yf5 no_reads Yg5);reflexivity. Qed.
Lemma Ycah {F} (s t:state 64 F)msg addr r:
mapped s ->Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word addr ->
Ycad s addr ->evaluate(Ykh,s)=(r,t) ->Yy t=Yy s.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ exact(Ycab s t msg r Msg Ca E). }
pose proof(Ybd s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Ykh prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayr s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as _<-;reflexivity. }
pose proof(YKW s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycaf in E;rewrite(evaluate_eqn(Seq a Ycaf))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Ycac in E end.
destruct(evaluate(Ycac,entry))as[o u]eqn:P in E.
pose proof(Ycae entry u addr o M eq_refl Miss P)as Keep.
destruct o;[injection E as _<-;exact Keep|].
destruct(evaluate(Ycaf,u))as[q v]eqn:Q in E;injection E as _<-;rewrite ?Q.
exact(eq_trans(Ycag u v q(eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M))Q)Keep).
Qed.
End QaRJ.

Module Q8d.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qbn Qba QaAI QV8 QUJ QeZ QaAJ QaRJ QdR QQ7 QaBO.
Definition Ycai:=Cmp Equal(Ykn(strlit "msg")168)(Const(n2w 0)).
Definition Ycaj:=match Ycac with DecCall _ _ _ _(If _(Seq a _)_)=>a|_=>Skip end.
Lemma Ycak {F}(s t:state 64 F)msg r:
Ya s(strlit "msg")msg ->Yj s msg 168=panSem.Word(n2w 1) ->
evaluate(Ycaj,s)=(r,t) ->Yy t=Yy s.
Proof.
intros Msg Flag E.
change(evaluate(If Ycai(Call(Some(None,None))(strlit "run_precompile")[Var Local(strlit "pi")])Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Ycai)as[[[w]| |]|]eqn:T;try solve[injection E as _<-;reflexivity].
assert(w=n2w 0).
{ unfold Ycai in T;cbn[eval]in T.
destruct(eval s(Ykn(strlit "msg")168))as[[[v]| |]|]eqn:R;try discriminate T.
destruct(YKK s _ _ v R)as(p&P&Read);unfold Ya in P,Msg;rewrite Msg in P;injection P as<-.
rewrite Flag in Read;injection Read as<-;now injection T. }
subst w;cbn in E;rewrite(evaluate_eqn Skip)in E;injection E as _<-;reflexivity.
Qed.

Definition Ycal:=match Ycac with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma Ycam {F}(s t:state 64 F)msg r:
Ya s(strlit "msg")msg ->Yj s msg 168=panSem.Word(n2w 1) ->
evaluate(Ycal,s)=(r,t) ->Yy t=Yy s.
Proof.
intros Msg Flag E;change(evaluate(If(Cmp NotEqual(Var Local(strlit "pi"))(Const(n2w 0))) (Seq Ycaj(Return(Const(n2w 1))))Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G in E;try solve[injection E as _<-;reflexivity].
destruct(negb _)in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ycaj,s))as[[exit|]u]eqn:A in E;pose proof(Ycak s u msg _ Msg Flag A)as Kept.
+injection E as _<-;exact Kept.
+rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as _<-;exact Kept.
- rewrite evaluate_eqn in E;injection E as _<-;reflexivity.
Qed.

Import QaRI QcD.
Definition YQw {F}(s:state 64 F)addr:=forall(entry last:state 64 F)rv,
Yl entry=Yl s ->Ya entry(strlit "addr")addr ->
evaluate(Yh guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma Ycan {F} (s t:state 64 F)addr msg r:
mapped s ->Ya s(strlit "ca")addr ->Ya s(strlit "msg")msg ->(YQw s addr \/Yj s msg 168=panSem.Word(n2w 1)) ->
evaluate(Ycac,s)=(r,t) ->Yy t=Yy s.
Proof.
intros M Ca Msg Flag E;rewrite evaluate_eqn in E;cbn[Ycac Ykh prologue Yh guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbSZ in E.
destruct(_&&_)%bool in E;[|injection E as _<-;reflexivity].
destruct(clock s=?0)in E;[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[out last]eqn:Run in E.
pose proof(YbSY entry last out(proj1 M)Run)as Safe.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;exact Safe].
destruct(_&&_)%bool in E;[|injection E as _<-;exact Safe].
lazymatch type of E with context[evaluate(?b,?st)]=>change b with Ycal in E;set(next:=st)in E end.
destruct(evaluate(Ycal,next))as[q u]eqn:End in E;injection E as _<-.
destruct Flag as[Miss|Flag].
{ pose proof(Miss entry last v eq_refl eq_refl Run)as Value.
unfold next in End;rewrite Value in End;rewrite evaluate_eqn in End;cbn[Ycal Ycac Ykh prologue Yh guestFn_frame_prologue body evaluate_body eval set_var set_locals locals]in End.
rewrite FLOOKUP_UPDATE in End;cbn in End;rewrite(evaluate_eqn Skip)in End;injection End as _<-;exact Safe. }
refine(eq_trans(Ycam next u msg q _ _ End)Safe).
- unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
- unfold Yj;change(memory last(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite(f_equal fst Safe:memory last=memory s);exact Flag.
Qed.
Lemma Ycao {F} (s t:state 64 F)msg addr r:
mapped s ->Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word addr ->
(YQw s addr \/Yj s msg 168=panSem.Word(n2w 1)) ->evaluate(Ykh,s)=(r,t) ->Yy t=Yy s.
Proof.
intros M Msg Ca Flag E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ exact(Ycab s t msg r Msg Ca E). }
pose proof(Ybd s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Ykh prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayr s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as _<-;reflexivity. }
pose proof(YKW s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycaf in E;rewrite(evaluate_eqn(Seq a Ycaf))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Ycac in E end.
destruct(evaluate(Ycac,entry))as[o u]eqn:P in E.
assert(Bind:Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
pose proof(Ycan entry u addr msg o M eq_refl Bind Flag P)as Keep.
destruct o;[injection E as _<-;exact Keep|].
destruct(evaluate(Ycaf,u))as[q v]eqn:Q in E;injection E as _<-;rewrite ?Q.
exact(eq_trans(Ycag u v q(eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M))Q)Keep).
Qed.
End Q8d.

Module QaRK.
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
Import QT QN QU Qa0K Qa0M.
Open Scope N_scope.
Import Qa0d Qa0c Qa28 Qdl Qmk Qa22 Qa2e Qhm Qig Qag QcD.
Local Opaque evaluate Yi.
Import QaRH Q8d Qa2f Qac Qa2e Qa0d QQ.
Theorem Ycap {F}(s:state 64 F)addr bs:
code s=Yi ->N.of_nat(List.length bs)<=18 ->length_bytes s addr(n2w 0)bs ->
YaUh bs=n2w 0 ->YQw s addr.
Proof.
intros C W Bytes Zero entry last rv Eq A Run.
assert(Ce:code entry=Yi)by(change(code(Yl entry)=Yi);rewrite Eq;exact C).
destruct(YPJ _ _ _ _ _ _ _ _(or_intror(ex_intro _ rv eq_refl))Run)
as(args&pc&ls&sh&ret&u&fin&Args&Lookup&Call&Tail&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Ce,YaUm in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(b:=st)in Call end.
assert(B:length_bytes b addr(n2w 0)bs).
{ apply(YaB7 s b);[exact(f_equal(@memory _ _)Eq)|exact(f_equal(@memaddrs _ _)Eq)|exact(f_equal(@be _ _)Eq)|exact Bytes]. }
assert(P:Ya b(strlit "p")addr/\Ya b(strlit "n")(n2w 18)).
{ split;unfold b,Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "p",ValWord addr) |+ (strlit "n",ValWord(n2w 18)));rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ycaa b u addr(n2w 18)bs ret(proj1 P)(proj2 P)W B Zero Call)as V;subst ret.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;cbn in Tail.
rewrite evaluate_eqn in Tail;injection Tail as<- _;reflexivity.
Qed.
End QaRK.

Module QaRL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QqF Qa2e Qa0d QaRK Q8d QN.
Open Scope N_scope.

Definition Ycaq(hi:word 64):list(word 64):=
List.map(fun shift=>n2w((N.shiftr(w2n hi)shift)mod 256))[24;16;8;0].
End QaRL.

Module QaRM.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QhP QVv QdR QjO Qac.
Definition Ycar {F}(s t:state 64 F) (dst value:word 64):=forall a,
Yhn t a=if decide(a=dst)then Some(w2w value)else Yhn s a.
Lemma Ycas {F}(s t:state 64 F)p v off rhs value tail ret:
Ya s(strlit "p")p ->Ya s(strlit "v")v ->eval s rhs=Some(ValWord value) ->
evaluate(Seq(StoreByte(YaeP(strlit "p")off)rhs)tail,s)=(Some(panSem.Return ret),t) ->
exists u,Ya u(strlit "p")p/\Ya u(strlit "v")v/\Ycar s u(p+n2w off)%w value/\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros P V Val E;destruct(Ydq _ _ _ _ _(fun a b v R=>Y0D(StoreByte(YaeP(strlit "p")off)rhs)eq_refl a b _ R)E)as(u&W&End).
pose proof(Yb91 _ _ _ _ W)as L.
destruct(Ybo9 s u _ _ _ value(YaeQ s _ off p P)Val W)as[At Other].
exists u;split;[unfold Ya;rewrite L;exact P|split;[unfold Ya;rewrite L;exact V|split;[|exact End]]].
intros a;destruct(decide _)as[->|D];auto.
Qed.
Theorem Ycat {F}(s t:state 64 F)p v ret:
Ya s(strlit "p")p ->Ya s(strlit "v")v ->
evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->
forall a,Yhn t a=
if decide(a=(p+n2w 3)%w)then Some(w2w v)else
if decide(a=(p+n2w 2)%w)then Some(w2w(word_lsr v 8))else
if decide(a=(p+n2w 1)%w)then Some(w2w(word_lsr v 16))else
if decide(a=(p+n2w 0)%w)then Some(w2w(word_lsr v 24))else
Yhn s a.
Proof.
intros P0 V0 Run;set(s0:=s)in*.
destruct(Ycas s0 t p v 0(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 24))) (word_lsr v 24)_ ret P0 V0 ltac:(cbn[eval];rewrite V0;reflexivity)Run)as(s1&P1&V1&B1&Tail1).
destruct(Ycas s1 t p v 1(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 16))) (word_lsr v 16)_ ret P1 V1 ltac:(cbn[eval];rewrite V1;reflexivity)Tail1)as(s2&P2&V2&B2&Tail2).
destruct(Ycas s2 t p v 2(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 8))) (word_lsr v 8)_ ret P2 V2 ltac:(cbn[eval];rewrite V2;reflexivity)Tail2)as(s3&P3&V3&B3&Tail3).
destruct(Ycas s3 t p v 3(Var Local(strlit "v"))v _ ret P3 V3 V3 Tail3)as(s4&P4&V4&B4&Tail4).
rewrite evaluate_eqn in Tail4;cbn[evaluate_body eval]in Tail4;injection Tail4 as _<-;intro a.
change(Yhn(empty_locals s4)a)with(Yhn s4 a).
rewrite B4,B3,B2,B1;reflexivity.
Qed.

Import QaRL Qa0d Qa0c.
Lemma Ycau(v:word 64)n:
n2w((N.shiftr(w2n v)n)mod 256)=w2w(w2w(word_lsr v n):word 8):>word 64.
Proof. unfold w2w;rewrite w2n_n2w,w2n_lsr,N.shiftr_div_pow2;reflexivity. Qed.
Theorem Ycav {F}(s t:state 64 F)p v ret:
w2n p+4<=dimword 64 ->Ya s(strlit "p")p ->Ya s(strlit "v")v ->
evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->
length_bytes t p(n2w 0)(Ycaq v).
Proof.
intros Fit P V Run;pose proof(Ycat s t p v ret P V Run)as Bytes.
cbn[Ycaq List.map length_bytes YaB6].
repeat rewrite word_add_n2w.
assert(D:forall i j,i<4 ->j<4 ->i<>j ->(p+n2w i)%w<>(p+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
repeat split.
- exists(w2w(word_lsr v 24):word 8);split.
+change(Yhn t(p+n2w 0)%w=Some(w2w(word_lsr v 24)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply Ycau.
- exists(w2w(word_lsr v 16):word 8);split.
+change(Yhn t(p+n2w 1)%w=Some(w2w(word_lsr v 16)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply Ycau.
- exists(w2w(word_lsr v 8):word 8);split.
+change(Yhn t(p+n2w 2)%w=Some(w2w(word_lsr v 8)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply Ycau.
- exists(w2w v:word 8);split.
+change(Yhn t(p+n2w 3)%w=Some(w2w v));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+unfold w2w;rewrite w2n_n2w;reflexivity.
Qed.
End QaRM.

Module QaRN.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaRM QhP QjO.
Lemma Ycaw {F} f body(s t:state 64 F)dst rhs tail ret p v:
FLOOKUP Yi f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->
code s=Yi ->eval s dst=Some(ValWord p) ->eval s rhs=Some(ValWord v) ->
evaluate(Seq(Call(Some(None,None))f[dst;rhs])tail,s)=(Some(panSem.Return ret),t) ->
exists en z rv,code en=Yi/\Ya en(strlit "p")p/\ Ya en(strlit "v")v/\
(forall a,Yhn en a=Yhn s a) /\evaluate(body,en)=(Some(panSem.Return rv),z) /\
evaluate(tail,set_locals(locals s)z)=(Some(panSem.Return ret),t).
Proof.
intros Fn C D V E;destruct(Yql _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&Args&L&Call&End).
cbn[extra.OPT_MMAP]in Args;rewrite D,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,z,rv end;repeat split;auto.
Qed.
Lemma Ycax {F}(s t:state 64 F)p v rv:
Ya s(strlit "p")p ->Ya s(strlit "v")v ->w2n p+4<=dimword 64 ->
evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a<w2n p ->Yhn t a=Yhn s a.
Proof.
intros P V Fit Run a Earlier;rewrite(Ycat s t p v rv P V Run a).
repeat match goal with|- context[decide ?prop]=>let H:=fresh "Same" in destruct(decide prop)as[H|H];[subst a;rewrite Yq in Earlier by lia;lia|]end;reflexivity.
Qed.
Definition Ycay:exp 64:=Cmp Equal(Op And[Var Local(strlit "p");Const(n2w 7)])(Const(n2w 0)).
Lemma Ycaz {F}(s:state 64 F)p:Ya s(strlit "p")p ->w2n p mod 8=4 ->
eval s Ycay=Some(ValWord(n2w 0)).
Proof.
intros P Off;cbn[Ycay eval extra.OPT_MMAP];rewrite P.
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
change(Some(ValWord(if bool_decide(word_and p(n2w 7)=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 0))).
unfold word_and;change(w2n(n2w 7:word 64))with(N.ones 3);rewrite N.land_ones.
change(w2n p mod 2^3)with(w2n p mod 8);rewrite Off;reflexivity.
Qed.
Theorem Ycb0 {F}(s t:state 64 F)p v ret:
code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "v")v ->
w2n p mod 8=4 ->w2n p+8<=dimword 64 ->
evaluate(Yh guestFn_st_be64,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n p ->Yhn t a=Yhn s a.
Proof.
intros C P V Off Fit Run a Early;cbv[Yh guestFn_st_be64 body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>change g with Ycay in Run end.
rewrite(Ycaz s p P Off)in Run;cbn iota in Run;rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
destruct(Ycaw _ _ s t(Var Local(strlit "p")) (panLang.Shift ast.Lsr(Var Local(strlit "v"))(Const(n2w 32)))_ ret p(word_lsr v 32)YaeX C P ltac:(cbn[eval];rewrite V;reflexivity)ltac:(exact Run))
as(en&z&rv&Ce&Pe&Ve&Data&B&Tail).
set(u:=set_locals(locals s)z)in Tail.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)Ce).
destruct(Ycaw _ _ u t _(Var Local(strlit "v"))_ ret(p+n2w 4)%w v YaeX Cu(YaeQ u _ 4 p P)V Tail)
as(en2&last&rv2&_&P2&V2&Data2&B2&End).
rewrite evaluate_eqn in End;injection End as _<-.
change(Yhn last a=Yhn s a).
assert(A:w2n(p+n2w 4)%w=w2n p+4)by(rewrite Yq by lia;reflexivity).
rewrite(Ycax _ _ _ _ _ P2 V2 ltac:(lia)B2 a ltac:(lia)),Data2.
change(Yhn z a=Yhn s a);rewrite(Ycax _ _ p(word_lsr v 32)rv Pe Ve ltac:(lia)B a Early);apply Data.
Qed.
End QaRN.

Module QaRO.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaRN QaRM QhP QjO QaRL Qa0d Qa0c.
Lemma Ycb1 {F}(s t:state 64 F)p hi:
(forall i,i<4 ->Yhn t(p+n2w i)%w=Yhn s(p+n2w i)%w) ->
length_bytes s p(n2w 0)(Ycaq hi) ->length_bytes t p(n2w 0)(Ycaq hi).
Proof.
intros Keep.
assert(One:forall i b,i<4 ->prefix_byte s(p+n2w i)%w b ->prefix_byte t(p+n2w i)%w b).
{ intros i b Small(w&R& ->);exists w;split;[change(Yhn t(p+n2w i)%w=Some w);rewrite Keep by exact Small;exact R|reflexivity]. }
cbn[Ycaq List.map length_bytes YaB6];repeat rewrite word_add_n2w.
intros(B0&B1&B2&B3&_);repeat split.
- exact(One 0 _ ltac:(lia)B0).
- exact(One 1 _ ltac:(lia)B1).
- exact(One 2 _ ltac:(lia)B2).
- exact(One 3 _ ltac:(lia)B3).
Qed.
Theorem Ycb2 {F}(s t:state 64 F)p hi mid lo ret:
code s=Yi ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->
Ya s(strlit "out")p ->Ya s(strlit "hi4")hi ->Ya s(strlit "mid8")mid ->Ya s(strlit "lo8")lo ->
evaluate(Yh guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->
length_bytes t p(n2w 0)(Ycaq hi).
Proof.
intros C Align Fit P H M L Run.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(Ycaw _ _ s t(Var Local(strlit "out"))(Var Local(strlit "hi4"))_ ret p hi YaeX C P H Run)as(e1&z1&r1&C1&P1&V1&_&R1&T1).
set(u1:=set_locals(locals s)z1)in T1.
assert(Cu1:code u1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R1)C1).
destruct(Ycaw _ _ u1 t _(Var Local(strlit "mid8"))_ ret(p+n2w 4)%w mid Fn Cu1(YaeQ u1 _ 4 p P)M T1)
as(e2&z2&r2&C2&P2&V2&D2&R2&T2).
set(u2:=set_locals(locals u1)z2)in T2.
assert(Cu2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R2)C2).
destruct(Ycaw _ _ u2 t _(Var Local(strlit "lo8"))_ ret(p+n2w 12)%w lo Fn Cu2(YaeQ u2 _ 12 p P)L T2)
as(e3&z3&r3&C3&P3&V3&D3&R3&T3).
rewrite evaluate_eqn in T3;injection T3 as _<-.
apply(Ycb1 z1);[|exact(Ycav e1 z1 p hi r1 ltac:(clear -Fit;lia)P1 V1 R1)].
intros i Small;change(Yhn z3(p+n2w i)%w=Yhn z1(p+n2w i)%w).
assert(A:forall j,j<=12 ->w2n(p+n2w j)%w=w2n p+j)by(intros j J;apply Yq;clear -Fit J;lia).
rewrite(Ycb0 e3 z3 _ lo r3 C3 P3 V3 ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)R3(p+n2w i)%w ltac:(rewrite !A by(clear -Small;lia);clear -Small;lia)),D3.
change(Yhn z2(p+n2w i)%w=Yhn z1(p+n2w i)%w).
rewrite(Ycb0 e2 z2 _ mid r2 C2 P2 V2 ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)R2(p+n2w i)%w ltac:(rewrite !A by(clear -Small;lia);clear -Small;lia)),D2;reflexivity.
Qed.
End QaRO.

Module QaRP.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaRN QaRM QhP QjO QaRL Qa0d Qa0c QaRO.
Definition Ycb3 key(hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma Ycb4 {F}(s:state 64 F)f ps body rt(vs:list(panSem.v 64))pc ls sh:
FLOOKUP(code s)f=Some(ps,(body,rt)) ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->
pc=body/\ls=FEMPTY|++list.ZIP(list.MAP fst ps,vs).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;auto|discriminate].
Qed.
Theorem Ycb5 {F} (s t:state 64 F)key p hi mid lo:
code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->
evaluate(Ycb3 key hi mid lo,s)=(None,t) ->length_bytes t p(n2w 0)(Ycaq hi).
Proof.
intros C Ptr Align Fit Write;unfold Ycb3 in Write.
destruct(YbC _ _ _ _ _ Write Logic.I)as(vs&b&ls&sh&val&z&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(Yh guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ycb4 s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Ycb2 en z p hi mid lo val C Align Fit eq_refl eq_refl eq_refl eq_refl Call)end.
Qed.
End QaRP.

Module QaRQ.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QhP QcK QaRP.
Lemma Ycb6 {F}(s t:state 64 F)p ret:
code s=Yi ->Ya s(strlit "out")p ->w2n p+20<=dimword 64 ->
evaluate(Yh guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->
YN0 s t(w2n p)20.
Proof.
intros C P Fit Run.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(YaeV _ _ s t(Var Local(strlit "out"))_ _ ret p(w2n p)20 YaeX C P
(fun u z rv _ Pu B=>st_be32_writes u z p rv(w2n p)20 Pu ltac:(lia)ltac:(lia)ltac:(lia)B)Run)as(u&Lu&Cu&Wu&Tail).
assert(Pu:Ya u(strlit "out")p)by(unfold Ya;rewrite Lu;exact P).
assert(A4:w2n(p+n2w 4)%w=w2n p+4)by(apply Yq;lia).
destruct(YaeV _ _ u t _ _ _ ret(p+n2w 4)%w(w2n p)20 Fn Cu(YaeQ u _ 4 p Pu)
(fun b z rv Code Pb B=>st_be64_writes b z _ rv(w2n p)20 Code Pb ltac:(lia)ltac:(lia)ltac:(lia)B)Tail)as(v&Lv&Cv&Wv&More).
assert(Pv:Ya v(strlit "out")p)by(unfold Ya;rewrite Lv,Lu;exact P).
assert(A12:w2n(p+n2w 12)%w=w2n p+12)by(apply Yq;lia).
destruct(YaeV _ _ v t _ _ _ ret(p+n2w 12)%w(w2n p)20 Fn Cv(YaeQ v _ 12 p Pv)
(fun b z rv Code Pb B=>st_be64_writes b z _ rv(w2n p)20 Code Pb ltac:(lia)ltac:(lia)ltac:(lia)B)More)as(last&_&_&Wlast&End).
exact(YaeW _ _ _ _ _ Wu(YaeW _ _ _ _ _ Wv(YaeW _ _ _ _ _ Wlast(YaeS _ _ _ _ _ _ End)))).
Qed.

Theorem Ycb7 {F}(s t:state 64 F)key p hi mid lo:
code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+20<=dimword 64 ->
evaluate(Ycb3 key hi mid lo,s)=(None,t) ->YN0 s t(w2n p)20.
Proof.
intros C Ptr Fit W;unfold Ycb3 in W.
destruct(YbC _ _ _ _ _ W Logic.I)as(vs&b&ls&sh&val&z&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(Yh guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ycb4 s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Ycb6 en z p val C eq_refl Fit Call)end.
Qed.
End QaRQ.

Module QaRR.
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
Import QaB QT QU QN Qae Qaw QaN QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcb QqF QaRP.
Lemma Ycb8 {F}(s t:state 64 F)key size:
code s=Yi ->evaluate(Ylk key size,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;unfold Ylk in E;rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Bytes:Ya entry(strlit "n")(n2w size))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdT entry z _ _ C Bytes B)as(base&At&Room&Lim& -> &Mem&G).
exact Mem.
Qed.
Definition Ycb9 key off(v:word 64):prog 64:=
Call(Some(None,None))(strlit "st_be64")[Op asm.Add[Var Global key;Const(n2w off)];Const v].
Inductive signature_initialization(key:mlstring):prog 64->Prop:=
|signature_done:signature_initialization key(panLang.Return(Const(n2w 0)))
|signature_store off value tail:off<=24 ->signature_initialization key tail ->
signature_initialization key(Seq(Ycb9 key off value)tail).
Inductive address_initializations:prog 64->Prop:=
|final_signature key tail:key<>strlit "heap_ptr" ->signature_initialization key tail ->
address_initializations(Seq(Ylk key 32)tail)
|next_address key hi mid lo tail:key<>strlit "heap_ptr" ->address_initializations tail ->
address_initializations(Seq(Ylk key 24)(Seq(Ycb3 key hi mid lo)tail)).
Definition after_address key:prog 64:=match YcR8 key with Seq _ tail=>tail|_=>Skip end.
Lemma YcbA key:List.In key YtX ->address_initializations(after_address key).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
repeat first[apply next_address;[discriminate|]|apply final_signature;[discriminate|]|
apply signature_store;[apply N.leb_le;reflexivity|]|apply signature_done].
Qed.
End QaRR.

Module QaRS.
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
Import QaB QT QU QN Qae Qaw QaN QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcb Qad QaRP QhP QaRQ QaRR Qak QZ QaP Qay.
Lemma YcbB {F} key p plan:signature_initialization key plan ->
forall(s t:state 64 F)ret,code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->
w2n p+32<=dimword 64 ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->YN0 s t(w2n p)32.
Proof.
intros Shape;induction Shape as[|off value tail Small Steps IH];intros s t ret C Ptr Fit Run.
- exact(YaeS s t _ ret _ _ Run).
- assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
assert(Off:w2n(p+n2w off)%w=w2n p+off)by(apply Yq;lia).
destruct(YaeV _ _ s t _ _ _ ret(p+n2w off)%w(w2n p)32 Fn C(Ydx s key p off Ptr)
(fun en last rv Ce D E=>st_be64_writes en last _ rv(w2n p)32 Ce D ltac:(lia)ltac:(lia)ltac:(lia)E)Run)as(u&_&Cu&B&E).
apply(YaeW _ _ _ _ _ B);apply(IH u t ret Cu);[rewrite(proj1 B);exact Ptr|exact Fit|exact E].
Qed.

Theorem YcbC {F}plan:address_initializations plan ->
forall(s t:state 64 F)ret cursor cell,code s=Yi ->Yo s cursor ->
w2n cursor<=w2n Yz ->w2n cell+8<=w2n cursor ->
evaluate(plan,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros Shape;induction Shape as[key tail Ne Signature|key hi mid lo tail Ne Steps IH];intros s t ret hp cell C Heap Limit Earlier Run.
- destruct(YaD(Ylk key 32)_ _ _ _ eq_refl Run)as(u&Alloc&End).
destruct(Ysj s u key 32 hp C Heap Limit eq_refl Alloc)as(Room&_&_&G).
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(YcbB key hp tail Signature u t ret(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)Ptr ltac:(pose proof(w2n_lt(Yab hp(n2w 32)));lia)End)as B.
rewrite(proj2 B cell(or_introl Earlier)),(Ycb8 _ _ _ _ C Alloc);reflexivity.
- destruct(YaD(Ylk key 24)_ _ _ _ eq_refl Run)as(u&Alloc&T).
destruct(YaD(Ycb3 key hi mid lo)_ _ _ _ eq_refl T)as(z&Fill&End).
destruct(Ysj s u key 24 hp C Heap Limit eq_refl Alloc)as(Room&Upper&_&G).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)as Cu.
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(Ycb7 u z key hp hi mid lo Cu Ptr ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Fill)as B.
assert(Next:Yo z(Yab hp(n2w 24))).
{ unfold Yo;rewrite(proj1 B),G,!FLOOKUP_UPDATE;repeat match goal with|-context[decide ?D]=>destruct(decide D)end;congruence. }
rewrite(IH z t ret _ cell(eq_trans(evaluate_code_invariant _ _ _ _ Fill)Cu)Next Upper ltac:(lia)End),
(proj2 B cell(or_introl Earlier)),(Ycb8 _ _ _ _ C Alloc);reflexivity.
Qed.
End QaRS.

Module QaRT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import Qp8 QcK QqZ Qq2 QaS Qgh ProtectedGlobal Qdo Qys.
Import Qab Qaa QaNQ QaCo QuX QcG QfM Qcb QaKR Qau QiY Qe6 QaRP Qay Qac QqF QaRL QaRO Q8d QaRK Qa2e Qa0d.
Definition YcbD key(hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma YcbE key:List.In key YtX ->
exists hi mid lo tail,YcR8 key=Seq(YcbD key hi mid lo)tail/\YaUh(Ycaq hi)=n2w 0.
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat eexists;reflexivity. Qed.
Theorem YcbF {F}(start s t:state 64 F)key ret:
List.In key YtX ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YAe s ->evaluate(YAe,s)=(Some(panSem.Return ret),t) ->
exists p hi mid lo tail before after final,
YcR8 key=Seq(YcbD key hi mid lo)tail/\YaUh(Ycaq hi)=n2w 0/\
reached QG.entry_call start(YcR8 key)before/\FLOOKUP(globals before)key=Some(ValWord p) /\
evaluate(YcbD key hi mid lo,before)=(None,after) /\
reached QG.entry_call start tail after/\evaluate(tail,after)=(Some(panSem.Return ret),final) /\Yy t=Yy final/\(exists cursor,Yo before cursor/\ w2n p+24<=w2n cursor<=w2n Yz/\aligned 3 p) /\length_bytes after p(n2w 0)(Ycaq hi).
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y16 in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcR9 key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcR6 _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(Yrs _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YBN(YcR7 key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(YaD(Ylk key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ysj u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YQ _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(YcbE key Member)as(hi&mid&lo&tail&Shape&Z).
assert(Before:reached QG.entry_call start(YcR8 key)v)by(eapply reached_child;[exact Reach|apply seq_right_run;exact Alloc]).
pose proof Before as Before';rewrite Shape in Tail,Before'.
destruct(YaD(YcbD key hi mid lo)tail v last _ eq_refl Tail)as(after&Write&Remaining).
exists hp,hi,mid,lo,tail,v,after,last;split;[exact Shape|split;[exact Z|split;[exact Before|split;[exact Ptr|split;[exact Write|split]]]]].
- eapply reached_child;[exact Before'|apply seq_right_run;exact Write].
- split;[exact Remaining|split;[exact Frame|]].
split.
+exists(Yab hp(n2w 24));split;[|split;[lia|exact Al]].
unfold Yo;rewrite G,!FLOOKUP_UPDATE;repeat match goal with|-context[decide ?D]=>destruct(decide D)end;congruence.
+apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
exact(Ycb5 v after key hp hi mid lo(proj1 Mv)Ptr Al ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Write).
Qed.
End QaRT.

Module QaRU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import Qp8 QcK QqZ Qq2 QaS Qgh ProtectedGlobal Qdo Qys.
Import Qab Qaa QaNQ QaCo QuX QcG QfM Qcb QaKR Qau QiY Qe6 QaRP Qay Qac QqF QaRL QaRO Q8d QaRK Qa2e Qa0d QaRQ QaRR QaRS QaRT QjO QQb Qad.
Import byte alignment.
Theorem YcbG {F}(start s t:state 64 F)key ret:
List.In key YtX ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YAe s ->evaluate(YAe,s)=(Some(panSem.Return ret),t) ->
exists p hi,FLOOKUP(globals t)key=Some(ValWord p) /\aligned 3 p/\w2n p+4<=dimword 64/\length_bytes t p(n2w 0)(Ycaq hi) /\YaUh(Ycaq hi)=n2w 0.
Proof.
intros K M Base Enter Run;destruct(YcbF start s t key ret K M Base Enter Run)
as(p&hi&mid&lo&tail&before&after&fin&Shape&Nonzero&Before&Ptr&Fill&At&End&Frame& (hp&H& (Floor&Limit) &Align) &Bytes).
pose proof(YP _ _(proj1 M)_ _ Before)as C.
pose proof(Ycb7 before after key p hi mid lo C Ptr ltac:(pose proof(w2n_lt hp);lia)Fill)as Write.
assert(Cursor:Yo after hp)by(unfold Yo;rewrite(proj1 Write);exact H).
pose proof(YcbA key K)as ShapeTail;unfold after_address in ShapeTail;rewrite Shape in ShapeTail;cbn iota in ShapeTail.
assert(Eval:evaluate(YcR8 key,before)=(Some(panSem.Return ret),fin)).
{ rewrite Shape,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Fill;exact End. }
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y16 in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &Stable) &_) &_) &_).
exists p,hi;split.
- rewrite(f_equal snd Frame:globals t=globals fin),(Yap _ _ Closed(_,before)C Stable _ _ Eval);exact Ptr.
- split;[exact Align|split;[pose proof(w2n_lt hp);lia|]].
split;[|exact Nonzero];apply(Ycb1 after t p hi);[|exact Bytes].
intros i I;set(a:=(p+n2w i)%w).
assert(Low:w2n(byte_align a)+8<=w2n hp).
{ unfold byte_align;rewrite w2n_align;change(w2n a/8*8+8<=w2n hp);unfold a;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YcbC tail ShapeTail after fin ret hp(byte_align a) (YP _ _(proj1 M)_ _ At)Cursor Limit Low End)as Kept.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(Dom:memaddrs t=memaddrs after)by(rewrite Dt,(YbD _ _ _ _ Enter),(YbD _ _ _ _ At);reflexivity).
assert(Be:be t=be after)by(rewrite Bt,(QQb.reached_byte_order _ _ _ _ Enter),(QQb.reached_byte_order _ _ _ _ At);reflexivity).
unfold Yhn,mem_load_byte;rewrite Dom,Be,(f_equal fst Frame:memory t=memory fin),Kept;reflexivity.
Qed.

Theorem YcbH {F}(s t:state 64 F)p hi:
aligned 3 p ->w2n p+4<=dimword 64 ->code t=Yi ->
memaddrs t=memaddrs s ->be t=be s ->memory t p=memory s p ->
length_bytes s p(n2w 0)(Ycaq hi) ->YaUh(Ycaq hi)=n2w 0 ->
YQw t p.
Proof.
intros Align Fit C Dom Endian Keep Bytes Flag;apply(Ycap t p(Ycaq hi)C ltac:(change(4<=18);lia));[|exact Flag].
apply(Ycb1 s t p hi);[|exact Bytes];intros i Small.
assert(A:byte_align(p+n2w i)%w=p).
{ apply word_eq_w2n;unfold byte_align;rewrite w2n_align;change(w2n(p+n2w i)%w/8*8=w2n p).
rewrite Yq by lia;apply aligned_w2n in Align;change(w2n p mod 8=0)in Align;lia. }
unfold Yhn,mem_load_byte;rewrite Dom,Endian,A,Keep;reflexivity.
Qed.
End QaRU.

Module QaRV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbl Qp8 QJ Qaf QT QN Qaa QaCo Qq2 QaCp Qax QG Qau QQ Qam Qbo Qac QaL Qgq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU Qbi QpM Qah ProtectedGlobal QpH Qfs QqF QaRU Q8d QQb.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Definition YcbI {F}(start last:state 64 F):Prop:=
exists before,
evaluate(fst(split_sequence 13 Yo7),set_locals FEMPTY(dec_clock start))=(None,before) /\
evaluate(Y48,before)=(None,last).




Lemma YcbJ {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start sys s ->
exists u v ret last,reached QG.entry_call start YAe u/\evaluate(YAe,u)=(Some(panSem.Return ret),v) /\
Yl last=Yl v/\reached YCJ last sys s/\code last=Yi/\
YcbI start last.
Proof.
intros C Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L]end.
destruct before_system_fork as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybcx _ _ 13 Yo7 main sys s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcRQ 13 Yo7 main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y48 YCJ)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YP _ _ C _ _ From).
destruct(Ya2 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _ Closed Y48 _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y48,x)=(None,_) |- _=>destruct(Yc1 x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YAe,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact Frame|split;[exact Rest|split]]].
*exact(YP _ _ C _ _(reached_child _ _ _ _ _ _ From Edge)).
*exists x;split;[exact Prefix|assumption].
Qed.

Lemma YcbK {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start sys s ->
exists u v ret last,reached QG.entry_call start YAe u/\evaluate(YAe,u)=(Some(panSem.Return ret),v) /\
Yl last=Yl v/\reached YCJ last sys s/\code last=Yi.
Proof.
intros Code At.
destruct(YcbJ start s Code At)as(u&v&ret&last&Visit&Run&Frame&Path&C&_).
exists u,v,ret,last;exact(conj Visit(conj Run(conj Frame(conj Path C)))).
Qed.
End QaRV.

Module QT1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw.
Definition system_fields:=match YbSK with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YLS system_fields.
Import QaM Qpy Qq2 QaNP QaRV Q8d Qfs QpM QpH QqF QiB Qbx QvI Qai QbH Qud Qaa Qab QbC.
Theorem YcbL {F}(start last:state 64 F)msg ptr lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yhe last ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->Ya last(strlit "target")ptr ->
Yj last msg 104=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(YeF _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdO _ _ _ _ _ Steps)as Reach.
pose proof(YaE _ _ _ _ Reach)as Order.
pose proof(YLH start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 YbSW),(proj2 YbSW)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YQ _ _ _ _ B Map)as Mu;
destruct(YbSA st _ _(proj1 Map)Arena B)as(m& -> &Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:QaNP.target_fact ptr 104 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(YcR3 ptr entry last m Fact Rest)as(_&Ml&R&_&Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exact(Cell eq_refl).
Qed.
End QT1.

Module QaRW.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve QeK Qi2 QLu.

Import Q9F Qbx Qdi Qam.

Import QaHH Qow QT1 QmI QaG QaK QaP.
Fixpoint record_store_prefix(key:mlstring)(size:N)(steps:nat)(p:prog 64):option(prog 64):=
match steps with
|O=>Some p
|S n=>match p with Seq(Store addr _)b=>
match b,Yyi key addr with
|Store _ _,_=>None
|_,Some off=>if off<? size then record_store_prefix key size n b else None
|_,_=>None end
|_=>None end end.
Lemma YcbM {F} key size n p q:
record_store_prefix key size n p=Some q ->forall(s last:state 64 F)base rest target,
mapped s ->Ya s key base ->w2n base+size<=dimword 64 ->
follows_route(List.repeat seq_second n++rest)p s target last ->
exists u,reached p s q u/\follows_route rest q u target last/\locals u=locals s/\globals u=globals s/\be u=be s/\
forall a,w2n a<w2n base ->memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p Check s last base rest target M K Fit Path.
- injection Check as<-;exists s;split;[apply reached_root|auto 8].
- destruct p;try discriminate Check;destruct p1;try discriminate Check.
lazymatch type of Check with context[Yyi _ ?addr]=>idtac end||cbn[record_store_prefix]in Check.
lazymatch type of Check with context[Yyi _ ?addr]=>destruct(Yyi key addr)as[off|]eqn:Off end.
all:assert(Ne:forall a v,p2<>Store a v)by(destruct p2;intros;discriminate).
2:destruct p2;discriminate Check.
assert(Red: (if off<? size then record_store_prefix key size n p2 else None)=Some q)by(destruct p2;exact Check||discriminate).
destruct(off<? size)eqn:Sm in Red;[apply N.ltb_lt in Sm|discriminate].
destruct Path as(b&z& [= <-] &Edge&Tail);inversion Edge;subst;[exfalso;eapply Ne;reflexivity|].
lazymatch goal with E:evaluate(Store ?a ?e,s)=(None,z) |- _=>
pose proof(Ybj _ _ _ _ E)as(L&G);pose proof(evaluate_invariants _ _ _ _ E)as(_&_&Byte&_);
pose proof(record_store key size a e off Off Sm F s z None base)as Keep;
destruct(IH _ Red z last base rest target(YQ _ _ _ _ E M)
ltac:(unfold Ya;rewrite L;exact K)Fit Tail)as(u&Here&End&Loc&Glob&Endian&Mem);
exists u;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact Here]|];
split;[exact End|split;[congruence|split;[congruence|split;[congruence|intros x Low;rewrite(Mem x Low);exact(proj1(Keep x M K Fit Low E))]]]]end.
Qed.
Example system_environment_store_check:record_store_prefix(strlit "te")200 5 YcRb=Some YbSK.
Proof. reflexivity. Qed.
Definition YcbN:=match record_store_prefix(strlit "m")176 12 QT1.system_fields with Some q=>q|None=>Skip end.
Example system_message_store_check:record_store_prefix(strlit "m")176 12 QT1.system_fields=Some YcbN.
Proof. reflexivity. Qed.

Import QaRG.
End QaRW.

Module QaRX.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve QeK Qi2 QLu.

Import QaRG QaNU Q9F Qbx Qdi Qam.
Definition YcbO:=List.tl YF9.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Example environment_route_to_output:unique_route(binding_tail::YcbO)YLS YcRh Yhe.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaRX.

Module QaRY.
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

Import Qdp QfK Qgf Qgb Qg0 Qdj Qi9 QBI Qdz.
Lemma YcbP {F}(s:state 64 F)out sp fp tab ks ns ord pos size stride cap:
YdE s tab ks ns ord pos size stride cap ->w2n out+96<=w2n tab ->
Ybji out sp fp ks ns ord stride cap.
Proof.
intros((Lo&Ns&_) &Keys&Nodes&_)Before a Cell.
change(a=(out+n2w 80)%w \/a=(out+n2w 88)%w)in Cell.
destruct Cell as[->| ->];unfold YvA;rewrite Yq by(pose proof(w2n_lt tab);lia);repeat split;left;lia.
Qed.

Lemma YcbQ {F}(s:state 64 F)out sp fp tab stop size stride:
YxE s tab stop size stride ->w2n out+96<=w2n tab ->
Ybk4 s out sp fp stop tab.
Proof.
intros(_&_&Bounds&ks&ns&ord&half&Lay&Head&Empty&Min&_)Before.
exists ks,ns,ord,(n2w 0),size,stride,(2*half),(n2w 1).
split;[lia|split;[lia|split;[right;lia|split]]].
- exact(YcbP s out sp fp tab ks ns ord(n2w 0)size stride(2*half)Lay Before).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact Lay]]]].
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
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qpy QdL.
Import extra.
Import QaRY QbQ Qdp Qac Qbx.
Definition warm_tail:=let fix skip_stores(p:prog 64):prog 64:=match p with Seq(Store _ _)q=>skip_stores q|DecCall _ _ _ _ q=>q|_=>Skip end in skip_stores system_fields.
Definition YcbR:=spine_route YLS warm_tail.
Definition YcbS {F}(last:state 64 F)msg:=exists u tab stop,
mapped u/\Ya u(strlit "aa")tab/\sourceBase<=w2n tab/\w2n msg+176<=w2n tab/\YxE u tab stop 20 24/\
Ybk4 u(msg+n2w 48)%w(n2w 0)(n2w 0)stop tab/\follows_route YcbR warm_tail u Yhe last.
Definition YcbT {F} ds p:=forall(s last:state 64 F)msg,mapped s ->Ypq s msg ->
follows_route ds p s Yhe last ->YcbS last msg.
Lemma YcbU {F} e v ds b:Store e v<>b ->@YcbT F ds b ->
@YcbT F(seq_second::ds)(Seq(Store e v)b).
Proof.
intros Ne More s last msg M A(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>exact(More _ _ msg(YQ _ _ _ _ E M)(YZP _ _ _(proj2(Ybj _ _ _ _ E))A)Tail)end.
Qed.
Lemma warm_binding {F}:@YcbT F(binding_tail::YcbR)(DecCall(strlit "aa")One(strlit "htab_new")(YGv 20 4)warm_tail).
Proof.
intros s last msg Map(tab&fp&sp&Ptr&Ord&End)(q&u& [= <-] &Edge&Rest).
pose proof(proj1 Ptr)as Hp;destruct Ord as(Low&Hi&_&_&_&Al&_).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),?fin) |- _=>
destruct E as(vs&Args&Look&_);cbn[YGv extra.OPT_MMAP eval]in Args;injection Args as<-;
unfold lookup_code in Look;rewrite(proj1 Map),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];
lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y1S ent fin tab 20 24 4 _ Map Hp Low Hi Al eq_refl eq_refl eq_refl B)as(-> &stop&New)end;
lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,tab,stop;split;[exact(YQ _ _ _ _ B Map)|];split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Low|];split;[exact End|split;[exact New|split;[apply YcbQ with(size:=20)(stride:=24);[exact New|rewrite Yq by(pose proof(w2n_lt tab);lia);lia]|exact Rest]]]]end end.
Qed.
Theorem YcbV {F}:@YcbT F system_field_steps system_fields.
Proof. repeat(apply YcbU;[discriminate|]);apply warm_binding. Qed.

Import Q41 Qaj QbC QaM QbE QaNY Qau QvI Qai QbH QaY Qab QbN.
Import SourceSemantics.
Theorem YcbW input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yhe last ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->YcbS last msg.
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YeF _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Steps))as Order.
pose proof(YLH start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
rewrite(proj1 YbSW),(proj2 YbSW)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YQ _ _ _ _ B Map)as Mu;destruct(YcSI st _ _(proj1 Map)Arena B)as(m& -> &Region&Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in*end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(Yl6 _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as<-.
exact(YcbV entry last m Mu Region Rest).
Qed.
Import QrM QaQ QaH Qad Qaw.
Definition YcbX:=match warm_tail with Seq _ q=>q|_=>Skip end.
Definition YcbY:=spine_route YLS YcbX.
Lemma YcbZ:warm_tail=Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))YcbX/\YcbR=seq_second::YcbY.
Proof. split;reflexivity. Qed.
Example warm_publication_route:unique_route YcbR YLS warm_tail Yhe.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycba {F}(last:state 64 F)msg:
YcbS last msg ->Ya last(strlit "m")msg ->
exists next tab stop,mapped next/\Ya next(strlit "m")msg/\Yan next msg 152 tab/\sourceBase<=w2n tab/\w2n msg+176<=w2n tab/\
YxE next tab stop 20 24/\follows_route YcbY YcbX next Yhe last.
Proof.
intros(u&tab&stop&M&Aa&Base&Low&Created&Layout&Route)Bound.
assert(Msg:Ya u(strlit "m")msg).
{ unfold Ya in*;rewrite<-(Yl6 _ _ _ _(strlit "m")u last warm_publication_route ltac:(vm_compute;reflexivity) (proj1 M)Route);exact Bound. }
rewrite(proj1 YcbZ),(proj2 YcbZ)in Route.
destruct Route as(q&next& [= <-] &Edge&Tail);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Store _ _,u)=(None,_) |- _=>rename E into W end.
destruct(Yblo u next _(Var Local(strlit "aa"))_(panSem.Word tab) (Ybd u _ msg(n2w 152)Msg)Aa W)as(Access&Store&Other).
pose proof(proj1(evaluate_invariants _ _ _ _ W))as Dom;destruct Created as(H&Al&Size&Empty).
exists next,tab,stop;split;[exact(YQ _ _ _ _ W M)|split;[unfold Ya;rewrite(proj1(Ybj _ _ _ _ W));exact Msg|]]. split;[split;[rewrite Dom;exact Access|exact Store]|split;[exact Base|];split;[exact Low|split;[|exact Tail]]].
split;[unfold Yo;rewrite(proj2(Ybj _ _ _ _ W));exact H|split;[exact Al|split;[exact Size|]]].
apply(YNo u next stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Small;unfold Yj;apply Other;intro Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QaRZ.

Module QSU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qpy QdL.
Import extra.
Import QaRY QbQ Qdp Qac Qbx.
Import alignment.
Import QaRZ QrM QaQ QaH Qad Qaw QgS QcC.
Definition warm_final_fields:=match YcbX with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route YLS warm_final_fields.
Lemma storage_constructor_shape:YcbX=DecCall(strlit "ak")One(strlit "htab_new")(YGv 52 4)warm_final_fields/\YcbY=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.

Definition Ycbb {F}(s:state 64 F)msg tab hp:=
mapped s/\Ya s(strlit "m")msg/\Yan s msg 152 tab/\w2n msg+176<=w2n tab/\YxE s tab hp 20 24.
Lemma Ycbc {F}(s t:state 64 F)msg tab old stop:
Ycbb s msg tab old ->mapped t ->Ya t(strlit "m")msg ->Yo t stop ->aligned 3 stop ->
w2n old<=w2n stop<=w2n Yz ->memaddrs t=memaddrs s ->
(forall a,w2n a+8<=w2n old ->(a=(msg+n2w 152)%w \/w2n tab<=w2n a) ->memory t a=memory s a) ->
Ycbb t msg tab stop.
Proof.
intros(_&_& (D&Field) &Low&_&_&Room&Empty)M Msg Heap Al Grow Dom Keep.
split;[exact M|split;[exact Msg|split;[split;[rewrite Dom;exact D|unfold Yj in*;rewrite Keep;[exact Field|rewrite Yq by(pose proof(w2n_lt old);lia);lia|auto]]|split;[exact Low|]]]].
split;[exact Heap|split;[exact Al|split;[lia|]]];apply(YNo s t old stop tab _ _ _ Empty ltac:(lia)Dom).
intros off O;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt old);lia);[lia|right;lia].
Qed.

Lemma Ycbd {F}(s last:state 64 F)msg tab hp:
Ycbb s msg tab hp ->sourceBase<=w2n tab ->
follows_route YcbY YcbX s Yhe last ->
exists u stop,Ycbb u msg tab stop/\Ya u(strlit "ak")hp/\w2n hp+88<=w2n stop/\follows_route warm_final_steps warm_final_fields u Yhe last.
Proof.
intros Own Low Route;pose proof Own as(M&Msg&Field&Before&Heap&Al&Room&Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q&u& [= <-] &Edge&Rest).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>
destruct E as(vs&Args&Look&_);cbn[YGv extra.OPT_MMAP eval]in Args;injection Args as<-;
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];
lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y1S ent fin hp 52 56 4 _ M Heap ltac:(lia) (proj2 Room)Al eq_refl eq_refl eq_refl B)as(-> &stop&H&Align&Range&New);
lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj(proj1 Range)Rest)]];
apply(Ycbc s u msg tab hp stop Own(YQ _ _ _ _ B M));[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact H|exact Align|lia|exact(proj1(evaluate_invariants _ _ _ _ B))|intros a Bound _;exact(YbjH ent fin hp _ a M Heap(proj2 Room)Bound B)]end end end.
Qed.
Definition Ycbe:=Seq Skip Yhe.
Lemma Ycbf:warm_final_fields=Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))Ycbe/\warm_final_steps=[seq_second;seq_second].
Proof. split;reflexivity. Qed.
Lemma Ycbg {F}(s last:state 64 F)msg tab hp ak:
Ycbb s msg tab hp ->Ya s(strlit "ak")ak ->
follows_route warm_final_steps warm_final_fields s Yhe last ->
Ycbb last msg tab hp/\Yan last msg 160 ak.
Proof.
intros Own Ak Route;pose proof Own as(M&Msg&_&Low&H&Al&Room&_).
rewrite(proj1 Ycbf),(proj2 Ycbf)in Route.
destruct Route as(q&u& [= <-] &E&q2&z& [= <-] &Sk&_& <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as<- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(Ybj _ _ _ _ W)as(L&G).
destruct(Yblo s _ _(Var Local(strlit "ak"))_(panSem.Word ak)(Ybd s _ msg(n2w 160)Msg)Ak W)as(Access&Written&Same).
split;[|split;[rewrite(proj1(evaluate_invariants _ _ _ _ W));exact Access|exact Written]].
eapply(Ycbc s _ msg tab hp hp Own(YQ _ _ _ _ W M));[unfold Ya;rewrite L;exact Msg|unfold Yo;rewrite G;exact H|exact Al|lia|exact(proj1(evaluate_invariants _ _ _ _ W))|].
intros a Bound Case;apply Same;intro Eq;subst a;destruct Case as[Eq|Above].
- apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- rewrite Yq in Above by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import Qai QbH QaM.
Import SourceSemantics.
End QSU.

Module QaRa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Definition Ycbh(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "m")&&bool_decide(f=strlit "msg_new")
|Seq panLang.Skip(DecCall k _ _ _ _)=>bool_decide(k=strlit "empty")
|Seq(panLang.Call _ f(Var Local k::_))_=>bool_decide(k=strlit "aa")&&bool_decide(f=strlit "htab_set")
|_=>false end.
Example ordinary_writers_exclusion:forallb(YaG Ycbh writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example ordinary_init_exclusion:forallb(YaG Ycbh Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycbi {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Ycbh p=true ->reached QG.entry_call s p u ->Ygd u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YfX YnD)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT Ycbh Yje ordinary_init_exclusion YfX(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YfX,?st)=(None,?a) |- _=>
pose proof(YxV st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);
pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);
assert(InitRange:Ygd a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YTD YnD a 0)by
(apply(Yb2I YnD a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YbL2 YnD a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Ybcu YnD a 0 C B Rel Ycbh ordinary_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QaRa.

Module QaRb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI QiS QdU QaK Qad QaAF Qm2 QaZ QaG Qdt Qae.
Local Opaque evaluate Yi.
Theorem Ycbj {F}(s t:state 64 F)ret:code s=Yi ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists te,Yo s te/\ret=ValWord te/\Yo t(Yab te(n2w 176)) /\
(w2n te<=w2n Yz ->w2n te+176<=w2n(Yab te(n2w 176))).
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdT st u(n2w 176)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(YtR _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YK1 in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YWj in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbS0 st z _ Ce Clear)as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab m(n2w 176))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yab m(n2w 176))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Import Qbf Qdi Qbx Qea Qch QDl Qud QaRa Q8G Q8p Q8A Qab.
Theorem Ycbk {F}(start s:state 64 F)msg tab:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y8b s ->
Ya s(strlit "m")msg ->Yo s tab ->w2n msg+176<=w2n tab.
Proof.
intros M Base At Msg Ht.
destruct(YeF _ _ _ _ _ _ paid_region_route(proj1 M)At)as(en&Site&Steps).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct Steps as(q&bound& [= <-] &Edge&Path).
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ paid_region_route(proj1 Me)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &B& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
destruct(Ycbj(set_locals ls(dec_clock en))z val(proj1 Me)B)as(m&Ptr& -> &Next&Grow).
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ B Me).
pose proof(Yl6 _ _ _ _(strlit "m")b s Ybdq(proj2(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Lm.
unfold Ya in Msg;rewrite Lm in Msg;change(Ya b(strlit "m")msg)in Msg.
assert(Mm:Ya b(strlit "m")m)by apply YaS;unfold Ya in Msg,Mm;rewrite Mm in Msg;injection Msg as<-.

destruct(Ycbi start en YYs M Base eq_refl Site)as(h&H&Lo&Fit&Al).
change(Yo en m)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as ->.
specialize(Grow Fit).
pose proof(Ytx _ _ Ybdn _ _ b s Ybdq(proj1(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Prefix.
destruct(YfH _ _ _ _ _ Prefix)as(last&Run&Eq);change(evaluate(Ybdp,b)=(None,last))in Run.
assert(Gb:globals last=globals b).
{ apply(proj1(proj2(Ybvo _ installed_message_fields b last m Mb(YaS _ _ _)ltac:(pose proof(w2n_lt(Yab m(n2w 176)));lia)Run))). }
pose proof(f_equal snd Eq)as Gl;change(globals last=globals s)in Gl;unfold Yo in Ht;rewrite<-Gl,Gb in Ht;change(Yo z tab)in Ht;unfold Yo in Ht,Next;rewrite Next in Ht;injection Ht as<-;exact Grow.
Qed.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve QeK Qi2 QLu.

Import QaRG QaNU Q9F Qbx Qdi Qam.

Import QaRW QT1 QaRX QNK Qw5 QaS QlA QaRb Qoz QaZ.
Lemma Ycbl {F}(s t:state 64 F)te ret:
code s=Yi ->Yo s te ->w2n te<=scratchStart ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
w2n te+176<=w2n(Yab te(n2w 176))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdT st u(n2w 176)val C eq_refl B)as(p&Old&Space&Lim&_)end.
change(Yo s p)in Old;unfold Yo in Old,Hp;rewrite Hp in Old;injection Old as<-.
exact(conj(Space Hi)Lim).
Qed.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Definition Ycbm:=List.skipn 12 QT1.system_field_steps.
End QaRc.

Module Qvp.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qve QeK Qi2 QLu.

Import QaRG QaNU Q9F Qbx Qdi Qam.

Import QaRW QT1 QaRX QNK Qw5.

Import QgS QzF QaS QaHH Qow QaK Qah QaRF QaG QaRZ QSU QaP QbE Qbv QaL Qi1 Qav QaRc.
Definition YAP f:=negb(existsb(fun n=>bool_decide(f=strlit n))["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";"verify_stateless_new_payload"]).
Example message_transaction_pointer:
forallb(Qah.entry_ok(strlit "ts")YAP)(functions guestAst)=true/\
keeps_key(strlit "ts")YAP Ybf=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma reached_byte_order {F} root(start:state 64 F)p s:reached root start p s ->be s=be start.
Proof.
intros R;induction R;[reflexivity|rewrite<-IHR;destruct H;try reflexivity].
all:match goal with E:evaluate(_,?s)=(_,?t) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
End Qvp.

Module QaRd.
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

Import QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag QaOD QcE QaOE QM5 QBJ QaLo Q5F Qai QaOr QaOz QaOw QaKe QaKf QaOq QaKV QaKw QfW QaP0 QDU QaP1 QaPD QaPE QaPF.

Import Qa7W QPA QaPR Qk7.

Import Qa7V Qnb QaPS Qyg Qip QcK Qay Qll QaMF QaPV QaPW QaQA QaQS QaQ9 Qk9 QaR8 QaRB QaR9 QaMN QaLY QaLa QaQj Qvp Qbi QaPU Qa6L.
Theorem Ycbn {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->YcaG start h hdr ->reached QG.entry_call start Yb0w s ->
Yd2 s h hp live kinds ->live node ->kinds node=extension_block ->YeX s h hp live kinds key len ->
Ya s(strlit "node")node ->Ynp s key len level ptr size ->Ya s(strlit "go")(n2w 0) ->
w2n level<=w2n len ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(Yb0w,s)=(None,t) ->
(exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\YGh s t h hp live kinds r tag/\Ycz t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YgC live child/\memory t=memory s/\globals t=globals s).
Proof.
intros M B Suffix At Pool In Kind Buf N(K&Len&Lv&P&V)Off Bound Low T E.
destruct(YcJI start s t node key level len M At N K Lv Len Bound E)as(en&fin&seg&sl&pl&Site&Run&_&Mem&Gl&RetMem&RetGl&Keep&Exit&Se&Sl&Pl&Seg&Size&A&Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(YbD _ _ _ _ Site),(YbD _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qvp.reached_byte_order _ _ _ _ Site),(Qvp.reached_byte_order _ _ _ _ At);reflexivity).
destruct(YVi s en h hp live kinds Mem Gl D BE)as(Pen&Ben).
assert(Te:Ycz en hdr)by(apply(Yp6 s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:Ya en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_);pose proof(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct(YcaF en fin h hp live kinds hdr node(YP _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_&_&_&R&On&Ns&Nc&Valid&_&M1&G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(YcaJ start en fin h hp live kinds hdr node key len level seg sl pl ptr size M B Suffix Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne
(Keep(strlit "key")_ ltac:(repeat split;discriminate)K)(Keep(strlit "level")_ ltac:(repeat split;discriminate)Lv)(Keep(strlit "klen")_ ltac:(repeat split;discriminate)Len)
(Keep(strlit "vptr")_ ltac:(repeat split;discriminate)P)(Keep(strlit "vlen")_ ltac:(repeat split;discriminate)V)Se Sl Pl ltac:(rewrite Mem;exact Seg)ltac:(rewrite Mem;exact Size)Bound Short Blen Run)as(r&tag&R& (nh&more&ks&Pf&Hit&Kr&Grow&Buff) &Tf).
destruct(YVi fin t h nh more ks RetMem RetGl D2 B2)as(Pt&Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold Ya;rewrite(Ybk(strlit "go")YcJF eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split]].
+exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]].
+apply(Yp6 fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End QaRd.

Module QaRe.
Import QaO7 Qcn.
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

Import QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QaL2 Qdt QaM7 QaLR QaKK QaKL QaKJ QaKI QaM9 QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag QaOD QcE QaOE QM5 QBJ QaLo Q5F Qai QaOr QaOz QaOw QaKe QaKf QaOq QaKV QaKw QfW QaP0 QDU QaP1 QaPD QaPE QaPF.

Import Qa7W QPA QaPR Qk7.

Import Qa7V Qnb QaPS Qyg Qip QcK Qay Qll QaMF QaPV QaPW QaQA QaQS QaQ9 Qk9 QaLd QaM8 QPa Qws QaPK QaLT.
Lemma Ycbo {F}(s:state 64 F)h hp live kinds key len pl name:
YeX s h hp live kinds key len ->w2n pl<w2n len ->Ya s name key ->Ya s(strlit "pl")pl ->
exists i,i<16/\eval s(YcJN name)=Some(ValWord(n2w i)).
Proof.
intros Buf Less K L;pose proof(proj2(YcX4 s h hp live kinds key len Buf)_ Less)as Byte;rewrite n2w_w2n in Byte.
destruct(YboC s(key+pl)%w Byte)as(i&Range&V);exists i;split;[exact Range|].
unfold YcJN;rewrite(YcJ9 _ _(key+pl)%w);[exact V|cbn[eval extra.OPT_MMAP];rewrite K,L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Theorem Ycbp(track:bool) {F}(s t:state 64 F)h hp live kinds hdr br child i idx name:
Yd2 s h hp live kinds ->live br ->kinds br=branch_block ->YgC live child ->(YmV track)s hdr ->w2n hdr<=w2n h ->
i<16 ->eval s idx=Some(ValWord(n2w i)) ->Ya s(strlit "br")br ->Ya s name child ->evaluate(Ybbk idx name,s)=(None,t) ->
Yd2 t h hp live kinds/\(YmV track)t hdr/\(forall k l,YeX s h hp live kinds k l ->YeX t h hp live kinds k l) /\locals t=locals s.
Proof.
intros P In Kind V T Low Small I Br Ch E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YcKU s t h hp live kinds br i child addr(Var Local name)P In Kind Small V A Ch E)as(Pt&Buf).
destruct(YbH s t addr(Var Local name)(slot_address br i)child A Ch E)as(_&_&Away);destruct(Ybj _ _ _ _ E)as(Loc&Gl).
pose proof P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_);pose proof(proj1 Blocks br In)as Fit;rewrite Kind in Fit;cbn[Ydl]in Fit;specialize(Above br In).
split;[exact Pt|split;[apply((YcVA track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Cap;apply Away;intros ->;unfold slot_address in Cap;rewrite Yq in Cap by(pose proof(w2n_lt hp);lia);lia]|exact(conj Buf Loc)]].
Qed.
Definition Ycbq {F} := @Ycbp true F.
End QaRe.

Module QaRf.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QYm.

Import QaLY QaLZ QaLa QCz Qak.
Import asm.
Import QaLb QG6 Qyg QUo Qdt Qzv QVv QaLc Qws Qc5 QaLd QBJ QaRe QaPz QaOC QaMD QaPU QyM QPa QcE.
Theorem Ycbr {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJP s ->
Yd2 s h hp live kinds ->live br ->kinds br=branch_block ->YgC live child ->YeX s h hp live kinds seg sl ->
w2n pl<w2n sl ->w2n hdr<=w2n h ->Ycz s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->
Ya s(strlit "seg")seg ->Ya s(strlit "sal")(sl-pl)%w ->Ya s(strlit "pl")pl ->
evaluate(YcJP,s)=(None,t) ->YGh s t h hp live kinds br branch_block/\Ycz t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Run.
let q:=eval hnf in YcJP in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args(Ybbk(YcJN(strlit "seg"))(strlit "ex")),s)=(None,t))in Run.
destruct(YBu _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:YeX s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(YcKi _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yq by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':Ya en(strlit "nib")(seg+off)%w/\Ya en(strlit "nlen")(sl-off)%w/\Ya en(strlit "child")child).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&C).
pose proof(YcVJ start en u h hp live kinds(seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(YcYG start en u h hp live kinds(seg+off)%w(sl-off)%w child val M B Enter Pool Suf N L C Valid Alloc)as(-> &Pu&Bu).
destruct(YcXL en u h hp live kinds _ extension_block Pool Pu Bu)as(nh&more&ks&P2&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "ex")hp/\Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Ex&Seg2&Pl2);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(Ycbo after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i&Small&Idx).
destruct(Ycbq after fin h nh more ks hdr br hp i(YcJN(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf&Tf&Last&_).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End QaRf.

Module QaRg.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QYm.

Import QaLY QaLZ QaLa QCz Qak.
Import asm.
Import QaLb QG6 Qyg QUo Qdt Qzv QVv QaLc Qws Qc5 QaLd QBJ QaRe QaPz QaOC QaMD QaPU QyM QPa QcE QaPM QaM7.
Theorem Ycbs {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJQ s ->
Yd2 s h hp live kinds ->live br ->kinds br=branch_block ->YeX s h hp live kinds rk rl ->
w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->Ycz s hdr ->Ya s(strlit "br")br ->Ya s(strlit "idx")(n2w i) ->
Ya s(strlit "rk")rk ->Ya s(strlit "kal")(rl-pl)%w ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
evaluate(YcJQ,s)=(None,t) ->YGh s t h hp live kinds br branch_block/\Ycz t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Run.
let q:=eval hnf in YcJQ in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(Ybbk(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(YBu _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:YeX s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(YcKi _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yq by(pose proof(w2n_lt rl);lia);lia).
assert(Args':Ya en(strlit "nib")(rk+off)%w/\Ya en(strlit "nlen")(rl-off)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&P&Len).
destruct(YcX8 start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_&_&Tu&_).
destruct(YcKS start en u h hp live kinds(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf N L P Len Alloc)as(-> &Pu&Bu).
destruct(YcXL en u h hp live kinds _ leaf_block Pool Pu Bu)as(nh&more&ks&P2&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "lf")hp/\Ya after(strlit "idx")(n2w i))by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Lf&Id);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(Ycbq after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf&Tf&Last&_).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End QaRg.

Module QaRh.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QYm.

Import QaLY QaLZ QaLa QCz Qak.
Import asm.
Import QaLb QG6 Qyg QUo Qdt Qzv QVv QaLc Qws Qc5 QBJ QaLd Q4Z QaB Qul Qfo QaRg QaRe QaM9 QaO9 QPa QaPU QcE QyM.
Theorem Ycbt {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJO s ->Yd2 s h hp live kinds ->live br ->kinds br=branch_block ->
YeX s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->Ycz s hdr ->Ya s(strlit "br")br ->
Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
evaluate(YcJO,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\YGh s t h hp live kinds br branch_block/\Ycz t hdr.
Proof.
intros M B At Pool In Kind Buf Fit Low Tab Br RK RL Pl P V E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(kal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])=Some kal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite RL,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl Body)as(u&Choice&Return)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as Site.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct L as(BrE&Pe&Ve).
assert(BrU:Ya u(strlit "br")br).
{ unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybk(strlit "br")p eq_refl _ _ _ Choice I)end;exact BrE. }
destruct(YlZ u _(Var Local(strlit "br"))br ret BrU Return)as(-> & ->);split;[reflexivity|].
assert(Args:Ya en(strlit "rk")rk/\Ya en(strlit "pl")pl/\Ya en(strlit "kal")(rl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K&PlE&Kal);pose proof(branch_guard en _(rl-pl)%w(n2w 0)Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(YrY _ _ _ _ G)in Choice.
destruct(YcKW en u h hp live kinds br(strlit "vptr")(strlit "vlen")ptr size Pool In Kind BrE Pe Ve Choice)as(nh&more&ks&Pf&Member&Kbr&_&Grow&Keep).
split;[exists nh,more,ks;auto 7|exact(YcVE en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(YnV _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite<-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(Yym _ _ _ _ _ _ _ _ AtDec Choice)as(iw&last&ReadI&AtSeq&Run& ->).
destruct(Ycbo en h hp live kinds rk rl pl(strlit "rk")Buf Less K PlE)as(i&Small&I);change(eval en(YcJN(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as<-.
destruct(Ya4 _ _ _ _ Run)as(z&Check&Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in*end.
pose proof(YMt _ _ inner z(YP _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:Ya inner(strlit "br")br/\Ya inner(strlit "idx")(n2w i) /\Ya inner(strlit "rk")rk/\Ya inner(strlit "kal")(rl-pl)%w/\Ya inner(strlit "pl")pl/\Ya inner(strlit "vptr")ptr/\Ya inner(strlit "vlen")size)by(unfold inner,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI&Id&Ki&Ka&PlI&Pi&Vi);exact(Ycbs start inner last h hp live kinds hdr br rk rl pl i ptr size M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Alloc).
Qed.
End QaRh.

Module QaRi.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QYm.

Import QaLY QaLZ QaLa QCz Qak.
Import asm.
Import QaLb QG6 Qyg QUo Qdt Qzv QVv QaLc Qws Qc5 QBJ QaLd Q4Z QaB Qul Qfo QaLf QaR9 QaRf QaRh QaRe QaPU QyM QPa QcE.
Theorem Ycbu {F}(start:state 64 F)h hdr:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YcaG start h hdr.
Proof.
intros M B Low s t hp live kinds br child rk rl seg sl pl ptr size ret At Pool Live Kind Valid Old Buf Tab Br Ch Se Sl Rk Rl Pl P V Short Rem E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(sal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])=Some sal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite Sl,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl Body)as(u&Direct&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl Rest)as(z&Wrap&Last)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as DirAt.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_right_run _ _ _ _ Direct))as RestAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_left_run _ _ _))as WrapAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_right_run _ _ _ _ Wrap))as LastAt.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "child")child/\Ya en(strlit "seg")seg/\Ya en(strlit "pl")pl/\Ya en(strlit "sal")(sl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6).
destruct L as(Be&Ce&Seg&PlE&Sal).
assert(First:Yd2 u h hp live kinds/\Ycz u hdr/\forall k l,YeX s h hp live kinds k l ->YeX u h hp live kinds k l).
{ destruct(YcJT start en u _ _ _ DirAt Direct)as[(_&Put)|(_&Skip)].
- destruct(Ycbo en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i&Small&Id).
destruct(Ycbq en u h hp live kinds hdr br child i(YcJN(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu&Tu&Keep&_);auto.
- rewrite evaluate_eqn in Skip;injection Skip as<-;auto. }
destruct First as(Pu&Tu&KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in*end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in*end.
assert(Ku:forall k w,framed k direct=true ->Ya en k w ->Ya u k w)by(intros k w Fd H;unfold Ya;rewrite(Ybk k direct Fd _ _ _ Direct I);exact H).
assert(Second:YGh u z h hp live kinds br branch_block/\Ycz z hdr).
{ destruct(YcJT start u z _ _ _ WrapAt Wrap)as[(Act&Alloc)|(_&Skip)].
- exact(Ycbr start u z h hp live kinds hdr br child seg sl pl M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku(strlit "br")_ eq_refl Be)(Ku(strlit "child")_ eq_refl Ce)(Ku(strlit "seg")_ eq_refl Seg)(Ku(strlit "sal")_ eq_refl Sal)(Ku(strlit "pl")_ eq_refl PlE)Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as<-;split;[exists hp,live,kinds;auto 8|exact Tu]. }
destruct Second as((nh&more&ks&Pz&Bz&Kz&Grow&KeepZ) &Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->Ya s k w ->Ya z k w).
{ intros k w Fd Fw Ne H;unfold Ya;rewrite(Ybk k wrap Fw _ _ _ Wrap I),(Ybk k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(Ycbt start z fin h nh more ks hdr br rk rl pl ptr size ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf))Rem Low Tz(K(strlit "br")_ eq_refl eq_refl ltac:(discriminate)Br)(K(strlit "rk")_ eq_refl eq_refl ltac:(discriminate)Rk)(K(strlit "rl")_ eq_refl eq_refl ltac:(discriminate)Rl)(K(strlit "pl")_ eq_refl eq_refl ltac:(discriminate)Pl)(K(strlit "vptr")_ eq_refl eq_refl ltac:(discriminate)P)(K(strlit "vlen")_ eq_refl eq_refl ltac:(discriminate)V)Last)as(R& (nh2&final&tags&Pf&Bf&Kf&Grow2&KeepF) &Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Bf|split;[exact Kf|split]]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1&X);destruct(Grow2 n H1)as(H2&Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.
End QaRi.

Module QaRj.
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

Import QM5 QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag QaMF QaL0 QaMK Qyg QaML Qsc QaMM QaM5 QPA Qfu Qa6H QMC Qp4 QaM4 QaP4 QaOm QcE QaMN QaQf Qws Qa6L QDb QaRd QaRi QaQu QaQj QaLX QaFq QaPU.
Theorem Ycbv {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YsY s ->
Yd2 s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->
YeX s h hp live kinds key len ->Ynp s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->
w2n hdr<=w2n h ->Ycz s hdr ->evaluate(YsY,s)=(None,t) ->
(exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\YGh s t h hp live kinds r tag/\Ycz t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in
Yd2 t h hp live kinds/\Ycz t hdr/\YeX t h hp live kinds key len/\Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YgC live child/\
forall a,Y9B live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table E;
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2)in Tag;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in YsY in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(YnV _ _ _ _ G)in E;destruct(Yym _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yzc s node 0(n2w 2)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya4 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 2))by reflexivity.
destruct(YcGG en x(n2w 2)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya4 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y5M;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof(YcWA en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcL3 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 2))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 2)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)Ku)as T2.
rewrite(YnV _ _ _ _ T1),(YrY _ _ _ _ T2)in Choice.
assert(Args:Ynp u key len level ptr size)by(unfold Ynp,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _(If ?g ?yes(If ?f ?m ?n))_=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes(If f m n)u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
destruct(Ycbn start u z h hp live kinds hdr node key len level ptr size M B(Ycbu start h hdr M B Low)Ext Post In Kind(KeepBuf _ _ Buf)Nu Args Off Bound Low Tu Choice)as[(r&tag&R&Done& (nh&more&ks&Pf&Hit&Kr&Grow&Bf) &Tf)|(R&On&Ns&Nc&Valid&Mem&Gl)].
- left;exists r,tag;split;[apply YcJ;[discriminate|exact R]|split;[apply YcJ;[discriminate|exact Done]|split;[exists nh,more,ks;split;[exact Pf|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]|exact Tf]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D&_&BE&_);destruct(YVi u z h hp live kinds Mem Gl D BE)as(Pz&Bz).
assert(Tz:Ycz z hdr)by(apply(Yp6 u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
right;cbv zeta;change(memory(YcQ s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply YcJ;[discriminate|exact R]|split;[apply YcJ;[discriminate|exact On]|split;[apply YcJ;[discriminate|exact Ns]|split;[apply YcJ;[discriminate|exact Nc]|split;[exact Valid|]]]]]]]].
intros a Hit;destruct(Ybi1 en u node C Ne W)as(_&Away).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(YcJE(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(YcZt _ _ _ Hit))as Out;apply Away;unfold Ybu1 in Out;tauto.
Qed.
End QaRj.

Module QaRk.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD QYm QPA QaLW QaLV QaQg QaQh QaMN QcE QaMF QPa QyM Qws QaQt QaQj QaQu QaR7 QaRj Q5F QaPU.
Theorem Ycbw {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yea s ->Yd2 s h hp live kinds ->live node ->kinds node=extension_block ->
node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->
insertion_parent live kinds root oldslot ->(oldslot=n2w 0 \/memory s oldslot=Word node) ->YeX s h hp live kinds key len ->
Ynp s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(Yea,s)=(None,t) ->
(exists r,Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")r/\path_returned_root t h r/\Ycz t hdr) \/
(let next:=(node+n2w 48)%w in let child:=theWord(memory t next)in exists pub,live pub/\Ya t(strlit "result")pub/\
Yd2 t h hp live kinds/\Ycz t hdr/\YeX t h hp live kinds key len/\
Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")next/\Ya t(strlit "node")child/\YgC live child).
Proof.
intros M Base At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(Yym _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya4 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya4 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcX _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Ynp en key len level ptr size)by(unfold en,Ynp,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(Ycbv start en z h hp live kinds node key len level ptr size hdr M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as Act.
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybk(strlit "slot")YsY eq_refl _ _ _ Choice I)|rewrite(Ybk(strlit "result")YsY eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YP _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybk(strlit "go")YZf eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r&tag&R&Off& (nh&more&ks&Pz&Hit&Kr&Grow&Bz) &Tz)|(Pz&Tz&Bz&R&On&Ns&Nc&Valid&OldCells)].
- destruct(YcaD z fin h nh more ks hdr root oldslot r C Pz Tz Low(YcaB _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&_).
left;exists pub;split;[repeat(apply YcJ;[discriminate|]);exact(Go _ Off)|split;[repeat(apply YcJ;[discriminate|]);exact Res|split;[apply Y5M;exists nh,more,ks;exact(conj Pf(or_intror Live))|exact Tf]]].
- destruct(YcaD z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&Bf&Mem&Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_&Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf&Cf).
right;cbv zeta;exists pub;change(memory _)with(memory fin);rewrite Same.
split;[exact Live|split;[repeat(apply YcJ;[discriminate|]);exact Res|split;[exact Pf|split;[exact Tf|split;[exact(Bf _ _ Bz)|split;[repeat(apply YcJ;[discriminate|]);exact(Go _ On)|split;[repeat(apply YcJ;[discriminate|]);exact Sf|split;[repeat(apply YcJ;[discriminate|]);exact Cf|exact Valid]]]]]]]].
Qed.
End QaRk.

Module QaRl.
Import QaO7 Qcn.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD QYm QPA QaLW QaLV QaQg QaQh QaMN QcE QaMF QPa QyM Qws QaQt QaQj QaQu QaQx QaPU QaLw Q5F QaQy QaR5 QaP5 QaMD QaR6 QaQv QaRk QaMI QaPv.
Definition Ycbx {F}(s:state 64 F)h hdr:=exists r,Ya s(strlit "go")(n2w 0) /\Ya s(strlit "result")r/\path_returned_root s h r/\Ycz s hdr.
Definition Ycby(track:bool) {F}(s:state 64 F)h hp live kinds hdr key len:=exists root slot child,
live root/\Ya s(strlit "result")root/\Y9B live kinds slot/\Ya s(strlit "slot")slot/\
YgC live child/\Ya s(strlit "node")child/\memory s slot=Word child/\Ya s(strlit "go")(n2w 1) /\
Yd2 s h hp live kinds/\(YmV track)s hdr/\YeX s h hp live kinds key len.

Definition Ycbz {F} := @Ycby true F.
Theorem Ycc0 {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yea s ->Yd2 s h hp live kinds ->live root ->YgC live node ->
Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Y9B live kinds slot ->memory s slot=Word node ->
YeX s h hp live kinds key len ->Ynp s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(Yea,s)=(None,t) ->
Ycbx t h hdr \/Ycbz t h hp live kinds hdr key len.
Proof.
intros M B Site P Live Child N Sl R Parent Cell Buf Keys Bound Low T E.
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact(Yca1 start s t h hp live kinds hdr root slot key len level ptr size M B Site P Live N Sl R Parent Buf Keys Bound Low T E).
- destruct Child as[Z|In];[contradiction|];pose proof P as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag.
destruct(kinds node)eqn:Kind.
+exfalso;apply(YcKt s t node(YP _ _(proj1 M)_ _ Site)N Nz E);exact Tag.
+left;exists root;exact(YcaA start s t h hp live kinds hdr root slot node key len level ptr size M B Site P Live In Kind Nz N Sl R Parent Buf Keys Bound Low T E).
+destruct(Ycbw start s t h hp live kinds hdr root slot node key len level ptr size M B Site P In Kind Nz N Sl R(or_intror(conj Live Parent))(or_intror Cell)Buf Keys Bound Low T E)as[Done|(pub&V&Res&Pf&Tf&Bf&Go&Slot&Nd&Link)].
*left;exact Done.
*right;set(next:=(node+n2w 48)%w)in*;exists pub,next,(theWord(memory t next));split;[exact V|split;[exact Res|split;[exists node;split;[exact In|left;auto]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
+destruct(YcZw start s t h hp live kinds hdr root slot node key len level ptr size M Site P In Kind Nz N Sl R Parent Cell Buf Keys Bound Low T E)as(Pf&Tf&Bf&Res& [Off|(i&Small&Go&Slot&Nd&Link)]).
*left;exists root;split;[exact Off|split;[exact Res|split;[apply Y5M;exists hp,live,kinds;exact(conj Pf(or_intror Live))|exact Tf]]].
*right;set(next:=slot_address node i)in*;exists root,next,(theWord(memory t next));split;[exact Live|split;[exact Res|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End QaRl.

Module QaRm.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD Qa6T Qds Qul QaZ Qfo QYm QaLQ.

Import QaLW QaQi QaQj QaMN QPa QcE QaQr QaQs Qws Q5F QyM QaQv QaQw QaRl.
Theorem Ycc1 {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YcZx start h hdr lower.
Proof.
intros M B Low s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds root slot node key len level ptr size At Go Res Sl N Cell Pool Table Root Node Parent Buf Keys Bound E Time.
assert(G:eval s YeY=Some(ValWord(n2w 1)))by(cbn[YeY Yx8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yea,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Yea eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yea(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(Ycc0 start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size M B Site Pool Root Node N Sl Res Parent Cell Buf Keys Bound Low Table Row)as[(r&Off&R&Pr&Tt)|(pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB)].
+assert(Stop:eval u YeY=Some(ValWord(n2w 0)))by(cbn[YeY Yx8 eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While YeY Yea)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcZo start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Yea=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybk name Yea Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
exact(IH(clock u)ltac:(lia)u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd Link P T Vpub Ch Slot KeyB(conj K(conj L(conj Lv(conj V Size))))Fit E Time).
Qed.
End QaRm.

Module QaRn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 QgQ Qan Qgc QaKp Qay QaB QQ7 Qgo QDg QaKr Qds QaOl QaPC Qai QaM0 QaOU QaOk QaOi QRm QaKo QaP9 QaQd QaKw Q5F QaLo QaS.
Definition Ycc2 {F}(start:state 64 F)h hdr lower:=forall s t old,
reached QG.entry_call start YxX s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->
old<>n2w 0 ->memory s h=Word old ->YXf s h ->
(theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3) ->
YaJ(w2n hdr)(globals s) ->Ycz s hdr ->evaluate(YxX,s)=(None,t) ->lower<=clock t ->
path_replacement t h/\Ycz t hdr.
End QaRn.

Module QaRo.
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

Import QM5 QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QRm QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO QaMF QaL0 QaMK Qyg QaML Qsc Qws QaMM QaM5 QMC Qp4 QaM4 QaMN QaLx Qa6T Qds Qul QaZ Qfo Qa3 Qrh QPA Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD Q0c QaKw QYm QaLt QaLo QaLw QaLy QaMP QaLz QaLs Q5F QaP7 QcE QaQs QaRn.
Theorem Ycc3 {F}(start:state 64 F)h hdr lower:
mapped start ->YcZp start h hdr lower ->Ycc2 start h hdr lower.
Proof.
intros M Body s t node At H Old Nz Cell Own Tag Floor Table E Time;destruct(Yq6 _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YEB;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcJv s h Own)as(key&len&Pair&hp&out&dst&root&sec&live&kinds&Layout&Data&Upper).
destruct Layout as(Ptr&Hash&Idx&Room&Low&KLow&Above& (Root&Secure) &Blocks&Graph&Valid&Paths&High).
rewrite Cell in Root;injection Root as<-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as V;destruct Tag as[Tag|Tag];rewrite Tag in V;destruct(kinds node);try discriminate V;auto).
assert(Pool:Yd2 s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:YeX s h hp live kinds key len)by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr"))as[p|],(FLOOKUP(locals s)(strlit "vlen"))as[l|];try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn[List.map]in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
destruct(Ye9 p ltac:(congruence))as(ptr& ->);destruct(Ye9 l ltac:(congruence))as(size& ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Ynp entry key len(n2w 0)ptr size)by(unfold entry,Ynp,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(YcZq start entry z h hp live kinds node key len ptr size v hdr lower Body Visit N Pool In Nz Kind Buf Keys Table Run Time)as(r& -> &GraphRoot&Tab).
split;[|exact Tab];eapply(YcJs _ h r);[| |exact GraphRoot];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End QaRo.

Module QaRp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 QgQ Qan Qgc QaKp Qay QaB QQ7 Qgo QDg QaKr Qds QaOl QaPC Qai QaM0 QaOU QaOk QaOi QRm QaKo QaP9 QaQd QaKw QaLo QaS QaRn QaQw QaRo QaQs QaMN QyM Q5F QPa Qa6L Qli Qh1.
Definition Ycc4 {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds node key len ptr size,
reached QG.entry_call start(While YeY Yea)s ->Ya s(strlit "node")node ->
Ya s(strlit "result")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->
Yd2 s h hp live kinds ->live node ->node<>n2w 0 ->kinds node=extension_block ->YeX s h hp live kinds key len ->
Ynp s key len(n2w 0)ptr size ->Ycz s hdr ->evaluate(While YeY Yea,s)=(None,t) ->lower<=clock t ->
exists r,Ya t(strlit "result")r/\path_returned_root t h r/\Ycz t hdr.
End QaRp.

Module QaRq.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD Qa6T Qds Qul QaZ Qfo QYm QaLQ.

Import QaLW QaQi QaQj QaMN QPa QcE QaQr QaQs Qws Q5F QyM QaRm QaRk QaQw QaRp.
Theorem Ycc5 {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->Ycc4 start h hdr lower.
Proof.
intros M B Low s t hp live kinds node key len ptr size At N Res Slot Go Pool In Nz Kind Buf Keys Table E Time.
assert(G:eval s YeY=Some(ValWord(n2w 1)))by(cbn[YeY Yx8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yea,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Yea eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yea(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(Ycbw start(dec_clock s)u h hp live kinds hdr(n2w 0)(n2w 0)node key len(n2w 0)ptr size M B Site Pool In Kind Nz N Slot Res(or_introl eq_refl)(or_introl eq_refl)Buf Keys(N.le_0_l _)Low Table Row)as[(r&Off&R&Ready&Tab)|(pub&Member&R&P&T&KeyB&On&Sl&Nd&Ch)].
+assert(Stop:eval u YeY=Some(ValWord(n2w 0)))by(cbn[YeY Yx8 eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While YeY Yea)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcZo start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Yea=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybk name Yea Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
set(slot:=(node+n2w 48)%w)in*;set(child:=theWord(memory u slot))in*.
apply(Ycc1 start h hdr lower M B Low u t hp live kinds pub slot child k l lev v n Next On R Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact Member|exact Ch|exists node;split;[exact In|left;auto]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
Qed.
End QaRq.

Module QaRr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 QgQ Qan Qgc QaKp Qay QaB QQ7 Qgo QDg QaKr Qds QaOl QaPC Qai QaM0 QaOU QaOk QaOi QRm QaKo QaP9 QaQd QaKw Q5F QaLo QaS QaRq QaRm QaQw QaRo QaRn QaQs QaMN QPa.
Theorem Ycc6 {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YcWl start h hdr lower.
Proof.
intros M B Low Prior Saved.
assert(Ins:Ycc2 start h hdr lower).
{ apply(Ycc3 start h hdr lower M).
intros s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz[Kind|Kind]Buf Args T Loop Bound.
- exact(Ycc5 start h hdr lower M B Low s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz Kind Buf Args T Loop Bound).
- exact(YcZy start s t h hp live kinds hdr node key len(n2w 0)ptr size lower M B Low(Ycc1 start h hdr lower M B Low)Hit Go Slot N P T In Kind Nz Buf Args(N.le_0_l _)Loop Bound). }
intros del s t old;destruct del;cbv zeta;intros Hit H N Nz Cell Graph Tag Alloc Tab E Time.
- exact(YcZ4 start s t h old hdr lower M B Prior Saved Hit H N Graph Cell Low Tab E Time).
- apply(Ins s t old Hit H N Nz Cell Graph);tauto.
Qed.
Theorem Ycc7 input ctxt s0 k head t hdr h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n hdr<=w2n h ->
reached QG.entry_call start YuW head ->YcW8 head hdr h ->
evaluate(YuW,head)=(None,t) ->lower<=clock t ->YcW8 t hdr h.
Proof.
intros D start Prior Saved Low Hit Inv E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
exact(YcWp input ctxt s0 k head t hdr h lower D Prior Saved(Ycc6 start h hdr lower M(Yae _ _ _ D)Low Prior Saved)Low Hit Inv E Time).
Qed.
End QaRr.

Module QaRs.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qaw QaOH QgB QaNl QaK QaOI QaOJ Qmd QcX Qa8I Q4Z Qdb QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy Qay QlJ.
Theorem Ycc8 {F}(s t:state 64 F)mark ret:
code s=Yi ->Yo s mark ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->Yo t mark.
Proof.
intros C Hp E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&_&Look&Run&Tail& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YOn Look)as ->.
destruct(YlZ(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(av&body&ps&sh&h&fin&end_&_&_&New&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&final&_&Phase& ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in*end.
assert(Mk:Ya head(strlit "mark")mark)by(unfold head,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq YuW index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(YuW,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfQ YuW eq_refl _ _ _ Loop)as Bad;contradiction. }
assert(Mp:Ya post(strlit "mark")mark)by(unfold Ya;rewrite(Ybk(strlit "mark")YuW eq_refl head post None Loop Logic.I);exact Mk).
destruct(YaD(Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ post final ret eq_refl Phase)as(after&Root&Rest).
destruct(YaD(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ after final ret eq_refl Rest)as(released&Release&End).
assert(Ma:Ya after(strlit "mark")mark)by(unfold Ya;rewrite(YhE _ _ _ _ Root);exact Mp).
assert(Ca:code after=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Root),(evaluate_code_invariant _ _ _ _ Loop);change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact C).
destruct(YbVK after released mark Ca Ma Release)as(_&_&Gr).
destruct(YlZ released final(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
change(Yo released mark);unfold Yo;rewrite Gr,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ycc9 {F}(s t:state 64 F)args low:
code s=Yi ->YaJ low(globals s) ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")args,s)=(None,t) ->YaJ low(globals t).
Proof.
intros C(mark&Hp&B)E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&_&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->;exists mark;split;[exact(Ycc8(set_locals ls(dec_clock s))mid mark rv C Hp Body)|exact B].
Qed.
End QaRs.

Module QaRt.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qaw QaOH QgB QaNl QaK QaOI QaOJ Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy.
Theorem YccA input ctxt s0 k s t hdr dst lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->YcVk start h hdr en) ->
YaJ(w2n hdr)(globals s) ->Ycz s hdr ->Ya s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycz t hdr.
Proof.
intros D start At Prior Saved Fill(mark&Hp&Low&Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YOn Look)as ->.
destruct(YlZ(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YrX _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFK inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcHa start u M B Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:Ycz u hdr).
{ apply(Yp6 s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq YuW index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(YuW,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfQ YuW eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YcW8 head hdr mark).
{ split;[exact(YcJg u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(Head:reached QG.entry_call start YuW head)by(eapply reached_child;[exact To|apply seq_left_run]).
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(Ycc7 input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph&Tpost&Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
apply(YcVl start post final mark hdr dst mark ret lower M B Low(Fill mark Low)Post Graph Handle);try assumption.
- unfold Ya;rewrite(Ybk(strlit "out")YuW eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybk(strlit "mark")YuW eq_refl head post None Loop Logic.I);exact Mark.
Qed.
End QaRt.

Module Qhe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QfO Qey.

Import Qgc Qow QgQ QaNm QaN Qgo Qgi QdR Qab.
Definition YccB(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "txr" /\ f=strlit "alloc")|_=>false end.
Definition YccC:=match prefix_target YccB[]byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition tx_root_allocation:=DecCall(strlit "txr")One(strlit "alloc")[panLang.Const(n2w 32)]YccC.
Definition YccD(p:prog 64):=match p with Seq(panLang.Call _ f[_;_;Var Local k])_=>bool_decide(f=strlit "build_mpt_indexed" /\ k=strlit "txr")|_=>false end.
Example tx_root_steps:prefix_target YccB[]byte_tail=Some tx_root_allocation/\
prefix_target YccD[strlit "txr"]YccC=Some indexed_transactions/\
forallb(YaG YccB writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YccE {F}(s t:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yz ->
evaluate(Yf0,s)=(Some(panSem.Return ret),t) ->
exists pre last dst,reached Yf0 s indexed_transactions pre/\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(strlit "txr")dst/\
w2n hdr<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
intros M H Cap Run;destruct tx_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb90 _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Yf0 s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Ym9 Yf0 s(w2n hdr) (proj1 M)_ YccB Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaT _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcTv s entry z Yf0(strlit "txr")YccC 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&_&Room&Limit&Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre&last&Next&Slots&End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qhe.

Module QfX.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbx QbE Qax QN QT Q2N Qbl.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_spine(p:prog 64):bool:=
if mark p then match p with Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a&&checked_spine b
|Dec _ _ _ b=>checked_spine b|DecCall _ _ f _ b=>allowed f&&checked_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Lemma YTQ {F} p:checked_spine p=true ->forall(s t:state 64 F)goal,
code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(Ya2 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];
pose proof(Yfb _ _ _ _ C Edge)as Cu;
cbn[checked_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso;
first[pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence|pose proof(YaT mark allowed closed _ _ _ _ Cu R Tail);congruence].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem YccF {F} p(s u v:state 64 F)goal:checked_spine p=true ->code s=Yi ->mark goal=true ->
reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply YbAP;[exact(YTQ p Q s u goal C A Mark)|exact(YTQ p Q s v goal C B Mark)].
Qed.
End Spine.
End QfX.

Module QgW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 QgQ Qan Qgc Qhe QfX.
Definition YccG f:=negb(bool_decide(f=strlit "payload_header" \/f=strlit "run_attempt" \/f=strlit "verify_stateless_new_payload" \/f=strlit "main" \/f=strlit "attempt_l1" \/f=strlit "attempt_l2" \/f=strlit "attempt_l3" \/f=strlit "attempt_l4" \/f=strlit "attempt_l5" \/f=strlit "attempt_l6" \/f=strlit "attempt_l7")).
Example header_trie_single_site:
forallb(YaG YccD YccG)(functions guestAst)=true/\
checked_spine YccD YccG Yf0=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YccH {F}(s t pre:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yz ->
evaluate(Yf0,s)=(Some(panSem.Return ret),t) ->reached Yf0 s indexed_transactions pre ->
exists dst,Ya pre(strlit "txr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
intros M H Cap Run At.
destruct(YccE s t hdr ret M H Cap Run)as(p&last&dst&Site&_&Facts).
assert(U:p=pre)by(eapply(YccF YccD YccG(proj1 header_trie_single_site)Yf0 s p pre indexed_transactions(proj2 header_trie_single_site) (proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End QgW.

Module QaRu.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ QaOH QgB QaNl QaK QaOI QaOJ Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy QaOQ QaRs QgQ QaRt QgW Qgo QfW Qgc Qfz QdR QeD Qae Qaw.
Definition YccI:exp 64:=Op asm.Add[Panop Mul[Var Local(strlit "nwd");panLang.Const(n2w 16)];panLang.Const(n2w 16)].
Definition YccJ:=Call(Some(Some(Global,strlit "wd_rlp_slices"),None))(strlit "alloc")[YccI].
Theorem YccK {F}(s t:state 64 F)hp n:
code s=Yi ->Yo s hp ->Ya s(strlit "nwd")n ->evaluate(YccJ,s)=(None,t) ->
let bytes:=((n*n2w 16)+n2w 16)%w in let next:=Yab hp bytes in
globals t=(globals s|+ (strlit "heap_ptr",ValWord next)) |+ (strlit "wd_rlp_slices",ValWord hp) /\
locals t=locals s/\memory t=memory s/\w2n next<=w2n Yz/\(w2n hp<=w2n Yz ->w2n hp+w2n bytes<=w2n next).
Proof.
intros C Hp N E;cbn zeta.
assert(A:eval s YccI=Some(ValWord((n*n2w 16)+n2w 16)%w)).
{ unfold YccI;cbn[eval extra.OPT_MMAP];rewrite N;reflexivity. }
unfold YccJ in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Bytes:Ya entry(strlit "n")((n*n2w 16)+n2w 16)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdT entry z _ _ C Bytes B)as(base&At&Room&Lim& -> &Mem&G).
change(Yo s base)in At;unfold Yo in Hp,At;rewrite Hp in At;injection At as<-.
split;[change((globals z|+ (strlit "wd_rlp_slices",ValWord hp))=(globals s|+ (strlit "heap_ptr",ValWord(Yab hp((n*n2w 16)+n2w 16)%w))) |+ (strlit "wd_rlp_slices",ValWord hp));rewrite G;reflexivity|split;[reflexivity|split;[exact Mem|auto]]].
Qed.
End QaRu.

Module QaRv.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ QaOH QgB QaNl QaK QaOI QaOJ Qmd Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy QaOQ QaRs QgQ QaRt QgW Qgo QfW Qgc Qfz QdR QeD Qae Qaw QcX QaRu.
Definition YccL:=match YwE with Dec _ _ _(Seq _(Dec _ _ _ q))=>q|_=>panLang.Skip end.
Definition YccM:=match YccL with Seq p _=>p|_=>panLang.Skip end.
Definition YLd:=match YccL with Seq _ q=>q|_=>panLang.Skip end.
Theorem YccN {F}(s t:state 64 F)hdr dst ret:
mapped s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")dst ->
evaluate(YwE,s)=(Some(panSem.Return ret),t) ->
exists n base next head last,reached YwE s YccL head/\evaluate(YccL,head)=(Some(panSem.Return ret),last) /\
eval s(Ykn(strlit "pl")56)=Some(ValWord n) /\Ya head(strlit "i")(n2w 0) /\Ya head(strlit "nwd")n/\Ya head(strlit "wr")dst/\
FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\Yo head next/\
w2n hdr<=w2n base/\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next/\w2n next<=w2n Yz/\
memory head=memory s/\(Ycz s hdr ->Ycz head hdr).
Proof.
intros M(base&Hp&Low&Cap)Dest E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&z&Read&_&Site&Body& ->).
destruct(Yg0 _ _ _ Read)as(n& ->).
set(en:=set_var(strlit "nwd")(ValWord n)s)in*.
destruct(YaD YccJ _ en z ret eq_refl Body)as(u&Alloc&Tail).
assert(N:Ya en(strlit "nwd")n)by reflexivity.
destruct(YccK en u base n(proj1 M)Hp N Alloc)as(Gu&Lu&Mem&Limit&Room).
set(next:=Yab base((n*n2w 16)+n2w 16)%w)in*.
lazymatch type of Tail with evaluate(?p,_)=_=>assert(At:reached YwE s p u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Alloc])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At Tail)as(i&last& [= <-] &_&Hit&Run& ->).
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
exists n,base,next,head,last;refine(conj Hit(conj Run(conj Read(conj eq_refl(conj _(conj _(conj _(conj _(conj Low(conj(Room Cap) (conj Limit _))))))))))).
- unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N.
- unfold head,en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dest.
- change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(Yo u next);unfold Yo;rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- split;[exact Mem|].
intro T;apply(Yp6 s head hdr hdr T(N.le_refl _));[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ _;change(memory u a=memory s a);rewrite Mem;reflexivity].
Qed.

Theorem YccO {F}(s t:state 64 F)hdr dst ret:
mapped s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")dst ->
evaluate(YwE,s)=(Some(panSem.Return ret),t) ->
exists n base next head last,reached YwE s YccL head/\evaluate(YccL,head)=(Some(panSem.Return ret),last) /\
eval s(Ykn(strlit "pl")56)=Some(ValWord n) /\Ya head(strlit "i")(n2w 0) /\Ya head(strlit "nwd")n/\Ya head(strlit "wr")dst/\
FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\Yo head next/\
w2n hdr<=w2n base/\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next/\w2n next<=w2n Yz/\
(Ycz s hdr ->Ycz head hdr).
Proof.
intros M Floor D E;destruct(YccN s t hdr dst ret M Floor D E)
as(n&base&next&head&last&Hit&Run&Read&I0&Count&W&Slots&Hp&Lo&Size&Cap&_&Tab).
exists n,base,next,head,last;repeat first[assumption|split].
Qed.
End QaRv.

Module QaRw.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qaw QaOH QgB QaNl QaK QaOI QaOJ Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy QaOQ QaRs QgQ QaRt QgW Qgo QfW Qgc Qfz QdR QeD.
Lemma YccP {F}(s t:state 64 F)array count out dst hdr:
mapped s ->YaJ(w2n hdr)(globals s) ->Ycz s hdr ->
eval s count=Some(ValWord(n2w 0)) ->eval s out=Some(ValWord dst) ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")[array;count;out],s)=(None,t) ->Ycz t hdr.
Proof.
intros M(mark&Hp&Low&Fit)Tab N O Dlow Dfit E.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,O in Args;destruct(eval s array);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Nz:Ya en(strlit "n")(n2w 0))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(D:Ya en(strlit "out")dst)by reflexivity.
destruct(YcVi en mid mark dst rv M Hp Fit Nz D Dfit Body)as(_&Globals&Older).
apply(Yp6 en mid hdr hdr Tab(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros;apply Older;lia].
Qed.
End QaRw.

Module QgX.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ QaOH QgB QaNl QaK QaOI QaOJ Qmd Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy QaOQ QaRs QgQ QaRt QgW Qgo QfW Qgc Qfz QdR QeD Qae Qaw QcX QaRu QaRv QaRw.
Definition YccQ:=match YccM with While _ row=>row|_=>panLang.Skip end.
Definition YJP:=match YLd with Seq _ p=>p|_=>panLang.Skip end.
End QgX.

Module QaRx.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgX QaK QaG Qa0.
Definition YccR:=match YccQ with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YccS {F}(s t:state 64 F)base i buf size:
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->
Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "e")=Some(panSem.RStruct[ValWord buf;ValWord size]) ->
evaluate(YccR,s)=(None,t) ->
let slot:=(base+i*n2w 16)%w in
locals t=locals s|+ (strlit "i",ValWord(i+n2w 1)%w) /\ globals t=globals s/\
memory t slot=Word buf/\ memory t(slot+n2w 8)%w=Word size/\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base I Pair Run;cbn zeta.
destruct(Ya4 _ _ _ _ Run)as(u&A&Rest).
destruct(Ya4 _ _ _ _ Rest)as(v&B&Adv).
destruct(Ybj _ _ _ _ A)as(Lu&Gu).
destruct(Ybj _ _ _ _ B)as(Lv&Gv).
set(slot:=(base+i*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de ?val,s)=_=>
assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity);
assert(V:eval s val=Some(ValWord buf))by(cbn[eval];rewrite Pair;reflexivity)end.
destruct(YbH _ _ _ _ _ _ D V A)as(_&Wa&Fa).
lazymatch type of B with evaluate(Store ?de ?val,u)=_=>
assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Gu,Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity);
assert(V':eval u val=Some(ValWord size))by(cbn[eval];rewrite Lu,Pair;reflexivity)end.
destruct(YbH _ _ _ _ _ _ D' V' B)as(_&Wb&Fb).
assert(Ne:slot<>(slot+n2w 8)%w).
{ intro Eq;apply(f_equal(fun x=>(x-slot)%w))in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate. }
destruct(YcX _ _ _ _ Adv)as(val&Inc& ->).
cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,I in Inc;injection Inc as<-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End QaRx.

Module QaRy.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qfo Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8C Qa8B Qa88 Qa89 Qa8A.
Local Opaque Ykr.
Import Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q.
Import alignment.
Import Qa8I Qa8J Qa8L Qa8K Qfo Qa8M Qa8Y Qa84 QnD QbJ Qa88 QoE QfI.
Theorem YccT {F} (s t:state 64 F)payload tail ret:
mapped s ->Ya s(strlit "payload")payload ->evaluate(DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"]tail,s)=(Some(panSem.Return ret),t) ->
exists entry fin:state 64 F,evaluate(tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ globals t=globals fin/\
locals entry=locals s|+ (strlit "hl",ValWord(n2w(Ykr payload))) /\mapped entry/\
globals entry=globals s/\memory entry=memory s/\be entry=be s.
Proof.
intros Map Pay E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Measure&Run& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Pay in A;injection A as<-;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn L)as(w& [= <-] &Arg& ->).
assert(Pure:@Y3z F(Yh guestFn_rlp_list_header_len)).
{ apply(YSG(arithmetic_function 4) (Yta 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals ls(dec_clock s))z _(proj1 Map)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YbGz(set_locals ls(dec_clock s))z payload rv(proj1 Map)Arg Measure)as ->.
pose proof(YQ _ _ _ _ Measure Map)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(D&_&BE&_).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]]];auto.
Qed.
End QaRy.

Module QaRz.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo.
Definition finish_list_tail:=
match Yh guestFn_rlp_finish_list with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Theorem YccU {F}(s t:state 64 F)dst n ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "hl")(n2w 1) ->
Ya s(strlit "payload")(n2w n) ->n<=48 ->w2n dst+64<dimword 64 ->
evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+n)) /\globals t=globals s/\YdH s t(w2n dst)64.
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaD copy _ _ _ _ eq_refl E)as(u&Copy&R).
destruct(YaD header _ _ _ _ eq_refl R)as(v&Header&End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w 1)%w))by
(unfold finish_copy_dst;cbn[eval OPT_MMAP loc];rewrite D,H;reflexivity).
assert(Pos:w2n(dst+n2w 1)%w=w2n dst+1)by(apply Yq;lia).
destruct(Qgv.copy_call_range s u finish_copy_dst finish_copy_source(loc "payload")_ n(proj1 M)A P
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as(Lu&W).
assert(Gu:globals u=globals s)by(exact(globals_check_sound _ YAF copy eq_refl s u _(proj1 M)Copy)).
pose proof(YQ _ _ _ _ Copy M)as Mu.
destruct(YbC _ _ _ _ _ Header Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Lu,D,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>
destruct(Ybfq entry z dst val(proj1 Mu)eq_refl ltac:(lia)Call)as(k&K&_&Gz&Z)end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(1+n)))).
{ cbn[eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64(n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(YlZ _ _ _ _ _ Rv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by(cbn[set_locals dec_clock]in*;lia);apply W;lia]].
Qed.
End QaRz.

Module QaS0.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaRy QaRz QaZ Qa88.
Theorem YccV {F}(s t:state 64 F)dst n ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_end")(dst+n2w(9+n))%w ->
n<=48 ->w2n dst+64<dimword 64 ->evaluate(Yh guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+n)) /\globals t=globals s/\YdH s t(w2n dst)64.
Proof.
intros M D P Bound Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&V&E& ->).
cbn[eval OPT_MMAP]in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v)in V.
rewrite<-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as<-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s)in E.
assert(Pay:Ya st(strlit "payload")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YccT st z(n2w n)finish_list_tail ret M Pay E)
as(entry&fin&Tail&Mem&Gl&L&Me&Ge&We&_).
assert(W:Ykr(n2w n)=1).
{ unfold Ykr;cbn[asm.word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 55:word 64))with 55;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(55<? n)eqn:C;[apply N.ltb_lt in C;lia|reflexivity]. }
rewrite W in L.
assert(Ds:Ya entry(strlit "dst")dst)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:Ya entry(strlit "hl")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:Ya entry(strlit "payload")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(YccU entry fin dst n ret Me Ds H Pn Bound Fit Tail)as(R&G&Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End QaS0.

Module QaS1.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YccW:=
match Yh guestFn_encode_withdrawal_rlp with
|DecCall _ _ _ _(Dec _ _ _ rest) =>rest|_=>Skip end.
Definition YccX:=
match YccW with
|DecCall _ _ _[_;v]_=>v|_=>Const(n2w 0)end.

Theorem YccY {F} (s t:state 64 F)buf ret:
mapped s ->Ya s(strlit "buf")buf ->
Ya s(strlit "p")(buf+n2w 9)%w ->w2n buf+180<dimword 64 ->
evaluate(YccW,s)=(Some(panSem.Return ret),t) ->
exists u fin n,evaluate(YcUg,u)=(Some(panSem.Return ret),fin) /\
mapped u/\ Ya u(strlit "buf")buf/\ 24<=n<=48/\
Ya u(strlit "p")(buf+n2w(9+n))%w/\ globals u=globals s/\
YdH s u(w2n buf+9)n/\ memory t=memory fin/\globals t=globals fin.
Proof.
intros M Buf P Fit E;set(p:=(buf+n2w 9)%w)in*.
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yq;lia).
change(evaluate(DecCall(strlit "w")One(strlit "rlp_encode_word")[loc "p";YccX]
(Seq cursor_advance YcUf),s)=(Some(panSem.Return ret),t))in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Tail& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s YccX)as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
destruct(Yav5 YccX s v eq_refl V)as(w& ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2c,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>
destruct(YbDm entry z p w val(proj1 M)eq_refl eq_refl ltac:(lia)Call)as(k&K& -> &G&Mem)end.
destruct(YaD cursor_advance _ _ _ _ eq_refl Tail)as(next&Adv&Rest).
destruct(YbEd _ _ _ _ _ P Adv)as(Pn&Gn&Mn).
assert(Mnxt:mapped next)by(eapply YQ;[exact Adv|exact(YQ _ _ _ _ Call M)]).
assert(Bn:Ya next(strlit "buf")buf).
{ destruct(YcX _ _ _ _ Adv)as(v&A& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(Pos':w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
destruct(YcUi next fin _ ret Mnxt Pn ltac:(lia)Rest)
as(u&j&Finish&Mu&Bu&J&Pu&Gu&Wu).
exists u,fin,(k+j);split;[exact Finish|split;[exact Mu|split;[unfold Ya in*;rewrite Bu;exact Bn|split;[lia|split]]]].
- unfold p in Pu;rewrite<- !word_add_n2w,!WORD_ADD_ASSOC;exact Pu.
- split;[change(globals z=globals s)in G;congruence|split;[|split;reflexivity]].
intros a H;rewrite Wu by lia;rewrite Mn;apply Mem;lia.
Qed.
End QaS1.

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
Import QN QQ Qaw Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YccZ {F}(s t:state 64 F)key e tail n hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
Yo b(Yab hp(n2w n)) /\w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yz/\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\globals t=globals fin/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w n))).
Proof.
intros M H Fit Small V E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YQ _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body(conj eq_refl(conj eq_refl Gl))))).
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS1 Q2n QaS2 QaZ Qae QbJ Qad.
Definition Ycca:=
match Yh guestFn_encode_withdrawal_rlp with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem Yccb {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->
exists u fin n,evaluate(YcUg,u)=(Some(panSem.Return ret),fin) /\
mapped u/\ Ya u(strlit "buf")hp/\ 24<=n<=48/\ Ya u(strlit "p")(hp+n2w(9+n))%w/\
Yo u(Yab hp(n2w 64)) /\ w2n hp+64<=w2n(Yab hp(n2w 64)) /\
w2n(Yab hp(n2w 64))<=w2n Yz/\ YdH s u(w2n hp+9)n/\ memory t=memory fin/\globals t=globals fin/\globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 64))).
Proof.
intros M Hp Bound E.
destruct(YccZ s t(strlit "buf") (Const(n2w 64))Ycca 64 hp ret M Hp Bound
ltac:(vm_compute;reflexivity)eq_refl E)as(b&out&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb).
assert(Buf:Ya b(strlit "buf")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(Dec(strlit "p")One(Op asm.Add[loc "buf";Const(n2w 9)])YccW,b)=(Some(panSem.Return ret),out))in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&z&V&Run& ->).
cbn[eval OPT_MMAP]in V;rewrite Buf in V;injection V as<-.
set(entry:=set_var _ _ b)in Run.
assert(Be:Ya entry(strlit "buf")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Pe:Ya entry(strlit "p")(hp+n2w 9)%w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YccY entry z hp ret Mb Be Pe ltac:(change(w2n Yz)with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia)Run)
as(u&fin&n&End&Mu&Bu&Nn&Pu&Gu&Frame&Last&Scope).
exists u,fin,n;split;[exact End|split;[exact Mu|split;[exact Bu|split;[exact Nn|split;[exact Pu|split]]]]].
- unfold Yo;rewrite Gu;exact Hb.
- split;[exact Room|split;[exact Limit|split;[intros a H;rewrite Frame by exact H;exact(f_equal(fun m=>m a)Mem)|split;[exact(eq_trans Mt Last)|split;[exact(eq_trans Gt Scope)|exact(eq_trans Gu Gb)]]]]].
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS0 QaS3 Q2n Qae Qad.
Theorem Yccc {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->
exists size,25<=size<=49/\ret=panSem.RStruct[ValWord hp;ValWord(n2w size)] /\
w2n hp+64<=w2n(Yab hp(n2w 64)) /\w2n(Yab hp(n2w 64))<=w2n Yz/\
globals t=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 64))) /\ YdH s t(w2n hp)64.
Proof.
intros M Hp Fit Run.
destruct(Yccb s t hp ret M Hp Fit Run)
as(u&fin&n&End&Mu&Buf&Nn&P&Hu&Room&Limit&Frame&Mem&Gt&Gu).
destruct(Ya8 _ _ _ _ _ _ _ _ End)
as(vs&pc&ls&sh&value&z&last&Args&Look&Compact&Ret& ->).
change(OPT_MMAP(eval u)[loc "buf";loc "p"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Buf,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Compact with evaluate(_,?entry)=_=>
destruct(YccV entry z hp n value Mu eq_refl eq_refl ltac:(lia)
ltac:(change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Compact)as(-> &G&Out)end.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval OPT_MMAP set_var set_locals locals]in Ret;
rewrite !FLOOKUP_UPDATE in Ret;cbn in Ret;rewrite Buf in Ret;injection Ret as<- <-.
exists(1+n);split;[lia|split;[reflexivity|split;[exact Room|split;[exact Limit|split;[exact(eq_trans Gt(eq_trans G Gu))|]]]]].
intros a Outside;rewrite Mem;change(memory z a=memory s a);rewrite Out by exact Outside;apply Frame;lia.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgX QaRx QaS4 Qad Qae Qam QaD QaP.
Theorem Yccd {F}(s t:state 64 F)hp base i:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")i ->
evaluate(YccQ,s)=(None,t) ->
let slot:=(base+i*n2w 16)%w in let next:=Yab hp(n2w 64)in
exists size,25<=size<=49/\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\
w2n hp+64<=w2n next/\w2n next<=w2n Yz/\Ya t(strlit "i")(i+n2w 1)%w/\
memory t slot=Word hp/\memory t(slot+n2w 8)%w=Word(n2w size) /\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr I E;cbn zeta.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>
destruct(Yccc en z hp val M H Cap Call)as(size&B& -> &Room&Limit&G&W)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Gr:FLOOKUP(globals entry)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Ir:Ya entry(strlit "i")i)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
destruct(YccS entry u base i hp(n2w size)Gr Ir eq_refl Body)as(Lu&Gu&Wa&Wb&Keep).
exists size;split;[exact B|split;[exact(eq_trans Gu G)|split;[exact Room|split;[exact Limit|split]]]].
- apply YcJ;[discriminate|unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity].
- split;[exact Wa|split;[exact Wb|intros a Low X Y;exact(eq_trans(Keep a X Y)(W a(or_introl Low)))]].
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgX QaRx QaS4 Qad Qae Qam QaD QaP.

Import QaS5.
Definition Ycce(base:word 64)(i:N):=(base+n2w(i*16))%w.
Definition Yccf {F}(s:state 64 F)(base:word 64)(n filled top:N):=
forall k,k<filled ->exists buf size,
w2n base+n*16<=w2n buf/\ w2n buf+64<=top/\ 25<=size<=49/\
memory s(Ycce base k)=Word buf/\memory s(Ycce base k+n2w 8)%w=Word(n2w size).

Lemma Yccg(base:word 64)n k:
k<n ->w2n base+n*16<dimword 64 ->
w2n(Ycce base k)=w2n base+k*16/\w2n(Ycce base k+n2w 8)%w=w2n base+k*16+8.
Proof.
intros K Fit;assert(P:w2n(Ycce base k)=w2n base+k*16)by(apply Yq;lia).
split;[exact P|rewrite Yq by lia;lia].
Qed.

Theorem Ycch {F}(s t:state 64 F)hp base j n:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n base+n*16<=w2n hp ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->j<n ->
Yccf s base n j(w2n hp) ->evaluate(YccQ,s)=(None,t) ->
let next:=Yab hp(n2w 64)in
Yccf t base n(j+1)(w2n next) /\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\
w2n hp+64<=w2n next/\w2n next<=w2n Yz/\Ya t(strlit "i")(n2w(j+1)) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M H Cap Room Ar I Lt Prior Run;cbn zeta.
destruct(Yccd s t hp base(n2w j)M H Cap Ar I Run)
as(size&B&G&Grow&Limit&It&Wa&Wb&Keep).
rewrite word_add_n2w in It;rewrite word_mul_n2w in Wa,Wb,Keep.
fold(Ycce base j)in Wa,Wb,Keep.
assert(Fit:w2n base+n*16<dimword 64)by(change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Yccg base n j Lt Fit)as(P&Q).
split.
- intros k K;destruct(N.eq_dec k j)as[->|Diff].
+exists hp,size;auto.
+assert(Kj:k<j)by lia;destruct(Prior k Kj)as(buf&len&Lo&Hi&Width&A&D).
destruct(Yccg base n k ltac:(lia)Fit)as(X&Y).
exists buf,len;split;[exact Lo|split;[lia|split;[exact Width|]]].
split;[rewrite Keep;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|
rewrite Keep;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[exact G|split;[exact Grow|split;[exact Limit|split;[exact It|]]]].
intros a Low;apply Keep;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO3 QaO2 QaO0 QaO1 QaS6 Qae Qad.
Definition Ycci {F}(s:state 64 F)(base:word 64)(filled top:N):=
forall k,k<filled ->exists buf size,w2n base+80<=w2n buf/\ 1<=w2n size/\w2n buf+w2n size<=top/\
memory s(Ycce base k)=Word buf/\memory s(Ycce base k+n2w 8)%w=Word size.
Theorem Yccj {F}(s t:state 64 F)base hp n:
mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->n<5 ->
Yo s hp ->w2n hp<=w2n Yz ->w2n base+80<=w2n hp ->Ycci s base n(w2n hp) ->
evaluate(YcUq,s)=(None,t) ->
exists next count,n<=count<=n+1/\Ya t(strlit "n")(n2w count) /\Ycci t base count(w2n next) /\
Yo t next/\w2n hp<=w2n next<=w2n Yz/\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M Arr Nn Count H Cap Room Prefix Run.
destruct(YcV1 s t base(n2w n)M Arr Nn Run)as(b&v&Mb&Mem&G&Ab&Nb&If&Mt&Gt&Transfer).
destruct(Yqd _ _ _ _ If)as[(w&_&_&Blob)| ->].
2:{ exists hp,n;split;[lia|split;[exact(Transfer _ Nb)|split;[unfold Ycci;rewrite Mt,Mem;exact Prefix|]]].
split;[unfold Yo;rewrite Gt,G;exact H|split;[lia|rewrite Gt,G,Mt,Mem;auto]]. }
assert(Hb:Yo b hp)by(unfold Yo;rewrite G;exact H).
destruct(YcUy b v hp base(n2w n)Mb Hb Cap Ab Nb Blob)as(len&next&Size&Limit&Gv&Nv&Wa&Wb&Keep).
rewrite word_add_n2w in Nv;rewrite word_mul_n2w in Wa,Wb,Keep;fold(Ycce base n)in Wa,Wb,Keep.
assert(Fit:w2n base+5*16<dimword 64)by(change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Yccg base 5 n Count Fit)as(P&Q).
exists next,(n+1);split;[lia|split;[exact(Transfer _ Nv)|split]].
- intros k K;rewrite Mt;destruct(N.eq_dec k n)as[->|Diff].
+exists hp,(len+n2w 1)%w;assert(S:w2n(len+n2w 1)%w=w2n len+1)by(apply Yq;change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
split;[exact Room|split;[lia|split;[lia|auto]]].
+destruct(Prefix k ltac:(lia))as(ptr&sz&Lo&One&End&A&D).
destruct(Yccg base 5 k ltac:(lia)Fit)as(X&Y).
exists ptr,sz;split;[exact Lo|split;[exact One|split;[lia|]]].
split;[rewrite Keep,Mem;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|
rewrite Keep,Mem;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[unfold Yo;rewrite Gt,Gv,FLOOKUP_UPDATE;reflexivity|split;[lia|split]].
+intros key K;rewrite Gt,Gv,FLOOKUP_UPDATE,G;destruct(decide _);congruence||reflexivity.
+intros a L;rewrite Mt,Keep,Mem;[reflexivity|lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsP QaO Qex QaHi QiZ QcD.
Definition Ycck:list N:=[0;8;16;24;32;40;48;56].
Definition Yccl(block:bool):=Yh(if block then guestFn_sha256_block else guestFn_sha256_state_init).
Example sha_state_checked block:YbCf(strlit "stp")Ycck(Yccl block)=true/\
QiZ.globals_check no_reads(Yccl block)=true.
Proof. destruct block;vm_compute;auto. Qed.
Example sha_be32_checked:byte_output_check(strlit "p")4(Yh guestFn_st_be32)=true/\
QiZ.globals_check no_reads(Yh guestFn_st_be32)=true.
Proof. vm_compute;auto. Qed.
Lemma Yccm {F} block(s t:state 64 F)ptr ret:
code s=Yi ->Ya s(strlit "stp")ptr ->w2n ptr+64<=dimword 64 ->
evaluate(Yccl block,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\YdH s t(w2n ptr)64.
Proof.
intros C P Fit E;destruct(sha_state_checked block)as(W&G).
split;[exact(QiZ.globals_check_sound no_reads(fun f(H:no_reads f=true)=>False_rect _ ltac:(discriminate))_ G s t _ C E)|].
intros a Sep;assert(Avoid:forall i,In i Ycck ->a<>(ptr+n2w i)%w).
{ intros off Inside Eq;assert(B:off<=56)by(unfold Ycck in Inside;cbn in Inside;intuition lia).
subst a;rewrite Yq in Sep by lia;lia. }
exact(proj2(YbCm _ _ _ W s t _ ptr a P Avoid(or_intror(ex_intro _ _ eq_refl))E)).
Qed.


Lemma Yccn {F}(s t:state 64 F)ptr r:
code s=Yi ->Ya s(strlit "p")ptr ->w2n ptr+4<=dimword 64 ->
evaluate(Yh guestFn_st_be32,s)=(r,t) ->globals t=globals s/\YdH s t(w2n ptr)4.
Proof.
intros C P Fit E;destruct sha_be32_checked as(W&G);split.
- exact(QiZ.globals_check_sound no_reads(fun f(H:no_reads f=true)=>False_rect _ ltac:(discriminate))_ G s t r C E).
- intros a Sep;exact(proj1(Yc3Q _ _ _ W s t ptr r a P Fit Sep E)).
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS8 Qt3 QFQ Qa1 Qay Qa0 Qds.
Definition Ycco:exp 64:=Cmp asm.NotLower(loc "len")(increment(strlit "i")(n2w 64)).
Definition Yccp:=While Ycco YVf.

Lemma Yccq {F}(s t:state 64 F)src ptr:
code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->
evaluate(discard "sha256_block"[Var Global(strlit "sha_st");src],s)=(None,t) ->
globals t=globals s/\YdH s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite P in Args;destruct(eval s src)as[w|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "sha256_block")=Some([(strlit "stp",One);(strlit "blk",One)],(Yh guestFn_sha256_block,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Yccm true en z ptr val C eq_refl Fit B)end.
Qed.
Lemma Yccr {F}(s:state 64 F)n i:
Ya s(strlit "len")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->
eval s Ycco=Some(ValWord(if i+64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;unfold Ycco;cbn[eval loc];rewrite(Ybd _ _ _ _ I),N,word_add_n2w.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+64)),(N.leb_spec(i+64)n);try lia;reflexivity.
Qed.
Theorem Yccs {F}(s t:state 64 F)ptr n i:
code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->
Ya s(strlit "len")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->
evaluate(Yccp,s)=(None,t) ->
exists j,Ya t(strlit "i")(n2w j) /\j<=n/\n-j<64/\globals t=globals s/\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\YdH s t(w2n ptr)64.
Proof.
remember(n-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i ->C P Fit N I Le Bound E;unfold Yccp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yccr s n i N I Le Bound)in E.
destruct(N.leb_spec(i+64)n)as[More|Done].
2:{ injection E as<-;exists i;split;[exact I|split;[exact Le|split;[lia|split;[reflexivity|split;[auto|intros a _;reflexivity]]]]]. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YVf,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfQ YVf eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya4 _ _ _ _ Row)as(v&Call&Inc).
destruct(Yccq(dec_clock s)v YFh ptr C P Fit Call)as(G&W).
pose proof(YhE _ _ _ _ Call)as L.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(YcX _ _ _ _ Inc)as(x&Add& ->);rewrite(Ybd _ _ _ _ Iv),word_add_n2w in Add;injection Add as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+64)))v)in*.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k)by(intros k K;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _);congruence||reflexivity).
assert(Iz:Ya next(strlit "i")(n2w(i+64)))by reflexivity.
assert(Pz:FLOOKUP(globals next)(strlit "sha_st")=Some(ValWord ptr))by(change(FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord ptr));rewrite G;exact P).
destruct(IH(n-(i+64))ltac:(lia)next(i+64)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)Pz Fit
ltac:(unfold Ya;rewrite Names by discriminate;exact N)Iz More Bound E)as(j&J&B&R&Gt&Keys&Wt).
exists j;split;[exact J|split;[exact B|split;[exact R|split;[exact(eq_trans Gt G)|split]]]].
- intros k K;exact(eq_trans(Keys k K)(Names k K)).
- intros a Sep;exact(eq_trans(Wt a Sep)(W a Sep)).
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS8 Qa1 Qay QaK Qhm Qa0 Qds QaZ.
Definition Ycct:=match Yh guestFn_sha256_finish with Dec _ _ _(Seq p _)=>p|_=>Skip end.
Definition Yccu:=match Ycct with While _ p=>p|_=>Skip end.

Lemma Yccv {F}(s t:state 64 F)dest value ptr:
code s=Yi ->eval s dest=Some(ValWord ptr) ->w2n ptr+4<=dimword 64 ->
evaluate(discard "st_be32"[dest;value],s)=(None,t) ->
locals t=locals s/\globals t=globals s/\YdH s t(w2n ptr)4.
Proof.
intros C D Fit Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[dest;value]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value)as[w|]in Args;[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be32,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split;[reflexivity|];lazymatch type of B with evaluate(_,?en)=_=>exact(Yccn en z ptr _ C eq_refl Fit B)end.
Qed.

Lemma Yccw {F}(s t:state 64 F)out j:
code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "i")(n2w j) ->j<=8 ->w2n out+32<=dimword 64 ->
evaluate(Ycct,s)=(None,t) ->globals t=globals s/\YdH s t(w2n out)32.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->j C Out I J Fit Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 8)):exp 64).
change(evaluate(While g Yccu,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run;destruct(negb _)eqn:On;[|injection Run as<-;split;[reflexivity|intros a _;reflexivity]].
assert(Lt:j<8)by(destruct(N.eq_dec j 8)as[->|Ne];[unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as<-;discriminate On|lia]).
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yccu,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ Yccu eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ya4 _ _ _ _ Step)as(u&Call&Inc).
pose proof(Yus(dec_clock s)(strlit "out")(strlit "i")out(n2w j)4 Out I)as D.
unfold Ygp in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(out+n2w(j*4))%w=w2n out+j*4)by(apply Yq;lia).
lazymatch type of Call with evaluate(panLang.Call _ _[?de;?val],_)=_=>destruct(Yccv(dec_clock s)u de val(out+n2w(j*4))%w C D ltac:(lia)Call)as(L&Gu&Frame)end.
destruct(YcX _ _ _ _ Inc)as(v&Add& ->);cbn[eval OPT_MMAP]in Add;rewrite L,I in Add;injection Add as<-.
set(next:=set_var _ _ u)in*.
assert(Iz:Ya next(strlit "i")(n2w(j+1)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0),word_add_n2w;reflexivity).
assert(Oz:Ya next(strlit "out")out)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Out).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock next<=clock s-1)in Spent.
destruct(IH(clock next)ltac:(lia)next eq_refl(j+1) (eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Oz Iz ltac:(lia)Fit Run)as(Gt&W).
split;[exact(eq_trans Gt Gu)|intros a Sep;rewrite W by exact Sep;apply Frame;lia].
Qed.
Theorem Yccx {F}(s t:state 64 F)out ret:
code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_sha256_finish,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\YdH s t(w2n out)32.
Proof.
intros C Out Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin& [= <-] &Run& ->).
set(head:=set_var _ _ s)in Run.
destruct(Qay.Ydq Ycct _ head fin ret(fun x y v X=>YfQ Ycct eq_refl x y _ X)Run)as(u&Loop&End).
assert(O:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
destruct(YlZ u fin(Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exact(Yccw head u out 0 C O eq_refl ltac:(lia)Fit Loop).
Qed.
End QaSA.

Module QzL.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS8 QaSA QaS9 QhP QhY Qa1 Qa0 Qay.
Definition Yccy k:exp 64:=Var Global(strlit k).
Definition Yccz:exp 64:=Op asm.Sub[Op asm.Add[Yccy "sha_pad";loc "total"];Const(n2w 8)].
Definition Ycd0:exp 64:=panLang.Shift ast.Lsl(loc "len")(Const(n2w 3)).
Definition Ycd1 src:=discard "sha256_block"[Yccy "sha_st";src].
Definition Ycd2:=If(Cmp asm.Equal(loc "total")(Const(n2w 128)))
(Ycd1(Op asm.Add[Yccy "sha_pad";Const(n2w 64)]))Skip.
Definition Ycd3:=discard "sha256_finish"[Yccy "sha_st";loc "out"].
Definition Ycd4:=Seq(discard "st_be64"[Yccz;Ycd0])
(Seq(Ycd1(Yccy "sha_pad"))(Seq Ycd2(Seq Ycd3(panLang.Return(Const(n2w 0)))))).
Definition outside_bytes(a p:word 64)n:=w2n a+8<=w2n p \/w2n p+n<=w2n a.
Definition Ycd5 a st pad out:=outside_bytes a st 64/\outside_bytes a pad 128/\outside_bytes a out 32.
Definition YJC {F}(s:state 64 F)(st pad:word 64):=
FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "sha_pad")=Some(ValWord pad).
Lemma Ycd6 {F}(s t:state 64 F)out:
code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Ycd3,s)=(None,t) ->
globals t=globals s/\YdH s t(w2n out)32.
Proof.
intros C O Fit E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[Yccy "sha_st";loc "out"]=Some vs)in Args;cbn[OPT_MMAP eval loc Yccy]in Args;rewrite O in Args;destruct(FLOOKUP(globals s)(strlit "sha_st"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "sha256_finish")=Some([(strlit "stp",One);(strlit "out",One)],(Yh guestFn_sha256_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Yccx en z out val C eq_refl Fit B)end.
Qed.

Lemma Ycd7 {F}(s t:state 64 F)st pad out total ret:
code s=Yi ->YJC s st pad ->Ya s(strlit "total")(n2w total) ->Ya s(strlit "out")out ->
(total=64 \/total=128) ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Ycd4,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,Ycd5 a st pad out ->memory t a=memory s a.
Proof.
intros C(St&Pad)Tot O Size StFit PadFit OutFit Run.
assert(D:eval s Yccz=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold Yccz;cbn[eval OPT_MMAP loc Yccy];rewrite Pad,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply Yq;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(YaeV _ _ _ _ _ _ _ ret _(w2n pad)128 Yah5 C D
(fun en last rv Ce Arg E=>st_be64_writes en last _ rv(w2n pad)128 Ce Arg ltac:(lia)ltac:(lia)ltac:(lia)E)Run)
as(u&Lu&Cu& (Gu&Wu) &Rest).
destruct(YaD(Ycd1(Yccy "sha_pad"))_ u t ret eq_refl Rest)as(v&First&More).
destruct(Yccq u v _ st Cu ltac:(rewrite Gu;exact St)StFit First)as(Gv&Wv).
destruct(YaD Ycd2 _ v t ret eq_refl More)as(z&Second&Tail).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
assert(Sv:FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord st))by(rewrite Gv,Gu;exact St).
assert(SecondFrame:locals z=locals v/\globals z=globals v/\YdH v z(w2n st)64).
{ destruct(Yqd _ _ _ _ Second)as[(w&_&_&Call)| ->];[split;[exact(YhE _ _ _ _ Call)|exact(Yccq _ _ _ st Cv Sv StFit Call)]|split;[reflexivity|split;[reflexivity|intros a _;reflexivity]]]. }
destruct SecondFrame as(Lz&Gz&Wz).
destruct(YaD Ycd3 _ z t ret eq_refl Tail)as(q&Finish&End).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite Lz,(YhE _ _ _ _ First),Lu;exact O).
destruct(Ycd6 z q out(eq_trans(evaluate_code_invariant _ _ _ _ Second)Cv)Oz OutFit Finish)as(Gq&Wq).
destruct(YlZ q t(Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(globals q=globals s);congruence|intros a(A&B&Fout);change(memory q a=memory s a);rewrite Wq,Wz,Wv,Wu;assumption||reflexivity].
Qed.
End QzL.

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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QzL Qa1 Qex QdI QiZ Qm2 QdR Qa0 QaZ.
Definition Ycd8:=Yccy "sha_pad".
Definition Ycd9:=If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))
(Assign Local(strlit "total")(Const(n2w 128)))Skip.
Definition YcdA:exp 64:=Op asm.Add[Ycd8;loc "rem"].
Definition YcdB:=Seq(discard "memzero"[Ycd8;Const(n2w 128)])
(Seq(discard "memcpy"[Ycd8;Op asm.Add[loc "p";loc "i"];loc "rem"])
(Seq(StoreByte YcdA(Const(n2w 128)))
(Dec(strlit "total")One(Const(n2w 64))(Seq Ycd9 Ycd4)))).

Theorem YcdC {F}(s t:state 64 F)st pad out n ret:
mapped s ->YJC s st pad ->Ya s(strlit "rem")(n2w n) ->n<64 ->Ya s(strlit "out")out ->
w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(YcdB,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,Ycd5 a st pad out ->memory t a=memory s a.
Proof.
intros M(St&Pad)Rem Small O StFit PadFit OutFit E.
destruct(YaD(discard "memzero" _)_ s t ret eq_refl E)as(u&Zero&R).
destruct(YPd s u Ycd8(Const(n2w 128))pad 128(proj1 M)Pad eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Zero)as(Lu&Gu&Wu).
set(copy:=discard "memcpy"[Ycd8;Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(YaD copy _ u t ret eq_refl R)as(v&Copy&R2).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact(proj1 M)).
assert(Pu:eval u Ycd8=Some(ValWord pad))by(change(FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad));rewrite Gu;exact Pad).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w n)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w n)));rewrite Lu;exact Rem).
pose proof(Qex.copy_call_range u v Ycd8(Op asm.Add[loc "p";loc "i"])(loc "rem")pad n Cu Pu Ru ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Wv.
assert(Gv:globals v=globals u)by(exact(QiZ.globals_check_sound _ YAF copy eq_refl u v _ Cu Copy)).
pose proof(YhE _ _ _ _ Copy)as Lv.
destruct(Yb90 _ _ _ _ _ _ R2)as(z&Tag&R3).
assert(TagAddr:eval v YcdA=Some(ValWord(pad+n2w n)%w)).
{ unfold YcdA;cbn[eval OPT_MMAP Ycd8 Yccy loc];rewrite Gv,Gu,Lv,Lu,Pad,Rem;change(Some(ValWord(pad+(n2w n+n2w 0))%w)=Some(ValWord(pad+n2w n)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w n)%w=w2n pad+n)by(apply Yq;lia).
destruct(YEE YcdA(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia)Tag)as(Lz&Gz&Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value&fin& [= <-] &R4& ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(YaD Ycd9 Ycd4 head fin ret eq_refl R4)as(q&Test&End).
assert(Tested:exists total,(total=64 \/total=128) /\Ya q(strlit "total")(n2w total) /\globals q=globals z/\memory q=memory z/\Ya q(strlit "out")out).
{ destruct(Yqd _ _ _ _ Test)as[(w&_&_&A)| ->].
- destruct(YcX _ _ _ _ A)as(x& [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total&Sz&Tq&Gq&Mq&Oq).
assert(Cq:code q=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Tag),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Sq:YJC q st pad)by(unfold YJC;rewrite Gq,Gz,Gv,Gu;auto).
destruct(Ycd7 q fin st pad out total ret Cq Sq Tq Oq Sz StFit PadFit OutFit End)as(Gf&Wf).
split;[change(globals fin=globals s);congruence|intros a Sep;change(memory fin a=memory s a);rewrite Wf by exact Sep;rewrite Mq].
destruct Sep as(_&PadSep&_);unfold outside_bytes in PadSep;rewrite Wz,Wv,Wu;lia||reflexivity.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS8 QaS9 QzL QaSB Qt3 Qa1 Qay QaZ Qa0 Qds QaO Qex.
Definition YcdD:=discard "sha256_state_init"[Yccy "sha_st"].
Lemma YcdE {F}(s t:state 64 F)ptr:
code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->
evaluate(YcdD,s)=(None,t) ->globals t=globals s/\YdH s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[Yccy "sha_st"]=Some vs)in Args;cbn[OPT_MMAP eval Yccy]in Args;rewrite P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sha256_state_init")=Some([(strlit "stp",One)],(Yh guestFn_sha256_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Yccm false en z ptr val C eq_refl Fit B)end.
Qed.

Theorem YcdF {F}(s t:state 64 F)st pad out n ret:
mapped s ->YJC s st pad ->Ya s(strlit "out")out ->Ya s(strlit "len")(n2w n) ->n+64<dimword 64 ->
w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_sha256,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,Ycd5 a st pad out ->memory t a=memory s a.
Proof.
intros M(St&Pad)O Len Small StFit PadFit OutFit E.
destruct(YaD YcdD _ s t ret eq_refl E)as(u&Init&Rest).
destruct(YcdE s u st(proj1 M)St StFit Init)as(Gu&Wu);pose proof(YhE _ _ _ _ Init)as Lu.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qay.Ydq Yccp _ head fin ret(fun x y v X=>YfQ Yccp eq_refl x y _ X)Phase)as(z&Blocks&After).
assert(Mh:mapped head)by(exact(YQ _ _ _ _ Init M)).
assert(LenH:Ya head(strlit "len")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Len).
assert(StH:FLOOKUP(globals head)(strlit "sha_st")=Some(ValWord st))by(change(FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st));rewrite Gu;exact St).
destruct(Yccs head z st n 0(proj1 Mh)StH StFit LenH eq_refl ltac:(lia)Small Blocks)
as(j&Iz&Le&R&Gz&Keys&Wz).
assert(Nz:Ya z(strlit "len")(n2w n))by(unfold Ya;rewrite Keys by discriminate;exact LenH).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value&last&V&Body& ->).
cbn[eval OPT_MMAP]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;
rewrite<-n2w_sub in V by lia;injection V as<-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Gb:YJC b st pad)by(unfold YJC;change(globals b)with(globals z);rewrite Gz;change(globals head)with(globals u);rewrite Gu;auto).
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact O).
destruct(YcdC b last st pad out(n-j)ret(YQ _ _ _ _ Blocks Mh)Gb eq_refl R Ob StFit PadFit OutFit Body)as(Gf&Wf).
split;[exact(eq_trans Gf(eq_trans Gz Gu))|intros a Sep;change(memory last a=memory s a);rewrite Wf by exact Sep].
change(memory z a=memory s a);rewrite Wz by exact(proj1 Sep);exact(Wu a(proj1 Sep)).
Qed.
End QaSC.

Module QzV.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah Qcb QjX QmN QbK Qav Qae QQ QT QaN QaB Qam Qa1 Qay QU Qj2 Qaw Qul Qfo Qpc QaO Qbc Qex.
Local Opaque evaluate Yi.
Import QzL Qan Qad.
Lemma YcdG {F} (s t:state 64 F)hp:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
evaluate(Yml,s)=(None,t) ->
YJC t hp(Yab hp(n2w 64)).
Proof.
intros C Hp Hi E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
assert(Fn:FLOOKUP Yi(strlit "sha256_init")=Some([],(Yh guestFn_sha256_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e)in*end.
destruct(YaD(Ylk(strlit "sha_st")64)_ entry z rv eq_refl B)as(a&A&E1).
destruct(YaD(Ylk(strlit "sha_pad")128)_ a z rv eq_refl E1)as(b&P&End).
destruct(Ysj entry a _ 64 hp C Hp Hi eq_refl A)as(_&Hi1&_&G).
set(next:=Yab hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ysj a b _ 128 next(eq_trans(evaluate_code_invariant _ _ _ _ A)C)Ha Hi1 eq_refl P)as(_&_&_&G2).
destruct(YlZ b z(panLang.Const(n2w 0))(n2w 0)rv eq_refl End)as(-> & ->).
unfold YJC;cbn[set_locals empty_locals globals];rewrite G2,G,!FLOOKUP_UPDATE;split;reflexivity.
Qed.
Definition YcdH(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "sha256_init")).
Definition YcdI:=Seq YmS YD0.
Example sha_runtime_checks:
List.forallb(entry_ok(strlit "sha_st")YcdH)(functions guestAst)=true/\
List.forallb(entry_ok(strlit "sha_pad")YcdH)(functions guestAst)=true/\
keeps_key(strlit "sha_st")YcdH YcdI=true/\keeps_key(strlit "sha_pad")YcdH YcdI=true.
Proof. vm_compute;auto. Qed.
Definition YOO:word 64:=n2w sourceBase.
Definition YQ6:=Yab YOO(n2w 64).
Example sha_buffers_before_sponge:w2n YOO+64<=w2n YG/\w2n YQ6+128<=w2n YG.
Proof. vm_compute;split;discriminate. Qed.
Theorem YcdJ {F}(s a b:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->evaluate(YfX,s)=(None,a) ->evaluate(Yml,a)=(None,b) ->
forall p u,reached YcdI b p u ->YJC u YOO YQ6.
Proof.
intros M Base Mem Sha p u Path;pose proof(YQ _ _ _ _ Mem M)as Ma;pose proof(YQ _ _ _ _ Sha Ma)as Mb.
pose proof(YbKn s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
destruct(YcdG a b YOO(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as(St&Pad).
destruct sha_runtime_checks as(A&B&C&D).
unfold YJC;rewrite(proj2(Yak _ _ A YcdI b p u(proj1 Mb)C Path)),(proj2(Yak _ _ B YcdI b p u(proj1 Mb)D Path));auto.
Qed.
End QzV.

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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSC QzL QzV Qan Qa1 Qay.
Import Parameters.
Definition YcdK(floor:word 64)(a:word 64):=w2n YG<=w2n a/\w2n a+8<=w2n floor.
Lemma YcdL {F}(s t:state 64 F)src len dest out floor:
mapped s ->YJC s YOO YQ6 ->
(forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->
w2n out+32<=dimword 64 ->
evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->
globals t=globals s/\forall a,YcdK floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M S Len D Fit E.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
cbn[OPT_MMAP]in Args;destruct(eval s src)as[p|]in Args;[|discriminate Args];destruct(eval s len)as[v|]eqn:V in Args;[|discriminate Args];rewrite D in Args;injection Args as<-.
destruct(Len v V)as(n& -> &Bound).
assert(Fn:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_sha256,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YcdF en z YOO YQ6 out n val M S eq_refl eq_refl Bound ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Fit Run)as(G&Frame)end.
split;[exact G|intros a(Above&Before)Apart;apply Frame;unfold Ycd5,outside_bytes;destruct sha_buffers_before_sponge as(A&B);repeat split;[right;lia|right;lia|exact Apart]].
Qed.
Lemma YcdM {F}(s t:state 64 F)src len dest out floor:
mapped s ->YJC s YOO YQ6 ->
(forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->
w2n floor<=w2n out ->w2n out+32<=dimword 64 ->
evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->
globals t=globals s/\forall a,YcdK floor a ->memory t a=memory s a.
Proof.
intros M S Len D Low Fit E;destruct(YcdL s t src len dest out floor M S Len D Fit E)as(G&W).
split;[exact G|intros a R;apply W;[exact R|left;unfold YcdK in R;lia]].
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae.
Definition request_hash_loop:=match Yh guestFn_compute_requests_hash with
|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq p _)))=>p|_=>Skip end.
Definition YcdN:=match request_hash_loop with While _ row=>row|_=>Skip end.
Definition YcdO:exp 64:=Op asm.Add[loc "arr";Panop Mul[loc "i";Const(n2w 16)];Const(n2w 8)].
Theorem YcdP {F}(s t:state 64 F)base cat n j:
mapped s ->YJC s YOO YQ6 ->Ya s(strlit "arr")base ->Ya s(strlit "cat")cat ->
Ya s(strlit "i")(n2w j) ->j<n<=5 ->w2n cat+n*32+8<=w2n Yz ->
Ycci s base n(w2n cat) ->evaluate(YcdN,s)=(None,t) ->
globals t=globals s/\(forall a,YcdK cat a ->memory t a=memory s a).
Proof.
intros M SG A C I(Lt&Small)Fit Prefix E.
destruct(Ya4 _ _ _ _ E)as(u&Run&Inc).
destruct(Prefix j Lt)as(buf&len&Lo&Nonempty&Bound&_&Ln).
assert(LAddr:eval s YcdO=Some(ValWord(Ycce base j+n2w 8)%w)).
{ unfold YcdO;cbn[eval OPT_MMAP loc];rewrite A,I.
change(Some(ValWord(base+(n2w j*n2w 16+n2w 8))%w)=Some(ValWord(Ycce base j+n2w 8)%w));unfold Ycce;rewrite WORD_ADD_ASSOC,word_mul_n2w;reflexivity. }
assert(Len:forall v,eval s(panLang.Load One YcdO)=Some v ->exists l,v=ValWord(n2w l) /\l+64<dimword 64).
{ intros v V;destruct(Yg0 s _ v V)as(w& ->);pose proof(Ymk _ _ _ _ LAddr V)as Eq;rewrite Ln in Eq;injection Eq as<-.
exists(w2n len);rewrite n2w_w2n;split;[reflexivity|change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia]. }
pose proof(Yus s(strlit "cat")(strlit "i")cat(n2w j)32 C I)as D;unfold Ygp in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(cat+n2w(j*32))%w=w2n cat+j*32)by(apply Yq;change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Run with evaluate(panLang.Call _ _[?src;?le;?de],_)=_=>
destruct(YcdM s u src le de(cat+n2w(j*32))%w cat M SG Len D ltac:(lia)
ltac:(change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run)as(G&W)end.
destruct(YcX _ _ _ _ Inc)as(v&V& ->);split;[exact G|exact W].
Qed.
End QaSE.

Module QfD.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP.
Import alignment.
Import Parameters SourceSemantics.
Import QaO QyM Qqz Qoc Qa8G Qws.
Definition YtK(h ptr len:word64):=w2n len<=heapEnd/\
((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n YG<=w2n(byte_align ptr) /\w2n(byte_align ptr)+8<=w2n h).
Definition YSw(k:trie_block_kind):option N:=match k with leaf_block=>Some 48|branch_block=>Some 160|_=>None end.
Definition YcdQ kinds(live:word64->Prop) (a:word64):=exists n off,live n/\YSw(kinds n)=Some off/\
(a=(n+n2w off)%w \/a=(n+n2w(off+8))%w).
Definition Y4g(h:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=YcdQ kinds live;holds:=fun m=>forall n off,live n ->YSw(kinds n)=Some off ->
ordinaryDomain(n+n2w off)%w/\ordinaryDomain(n+n2w(off+8))%w/\YtK h(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A&B&V);split;[exact A|split;[exact B|]].
rewrite(W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma YcdR {F}(s:state 64 F)h hp live kinds n:
mapped s ->Yj6(w2n hp)live kinds ->w2n h<=w2n hp ->holds(Ylz kinds live)(memory s) ->
holds(Y4g h kinds live)(memory s) ->live n ->kinds n=leaf_block ->YbI8 s hp n.
Proof.
intros M(Room&_)Before Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[Ydl]in Room.
destruct(Graph n In)as(Tag&_);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w/\ordinaryDomain(n+n2w 56)%w/\YtK h(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd&Ld&Bound&First);change(w2n len<=heapEnd)in Bound.
destruct(YbKB s ptr len)as(f&Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[intro Pos;exact(N.le_trans _ _ _(proj2(proj2(First Pos)))Before)|exact Bound]]]]]]].
Qed.
End QfD.

Module Qg5.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qaw QaOH QgB QaNl QaK QaOI QaOJ Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy QaOQ QaRs QgQ QaRt QgW Qgo QfW Qgc Qfz QdR QeD QaV.
Theorem YcdS input ctxt s0 k pre last hdr dst wd ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
YaJ(w2n hdr)(globals pre) ->Ycz pre hdr ->
Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yz ->Ya pre(strlit "wr")wd ->
lower<=clock last ->exists b,reached indexed_transactions pre YwE b/\evaluate(YwE,b)=(Some(panSem.Return ret),last) /\
Ya b(strlit "wr")wd/\YaJ(w2n hdr)(globals b) /\
(eval pre(Ykn(strlit "pl")40)=Some(ValWord(n2w 0)) ->Ycz b hdr) /\
(YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->YcVk start h hdr en) ->Ycz b hdr).
Proof.
intros D start At Run Floor Table Dest Low Fit W EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaD(Call(Some(None,None))(strlit "build_mpt_indexed")YcUc)YwE pre last ret eq_refl Run)as(b&Call&Tail).
assert(Next:reached indexed_transactions pre YwE b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(YhE _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(Ycc9 pre b YcUc(w2n hdr)C Floor Call)|]]]].
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[Ykn(strlit "pl")32;Ykn(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
destruct(eval pre(Ykn(strlit "pl")32))as[arr|]eqn:Array;[|discriminate Args];destruct(eval pre(Ykn(strlit "pl")40))as[count|]eqn:Count;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- intros Zero;injection Zero as Z;subst count.
assert(N:Ya entry(strlit "n")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Floor as(mark&Heap&Before&Limit).
destruct(YcVi entry mid mark dst rv(path_mapped _ _ _ _ M Enter)Heap Limit N O ltac:(pose proof(w2n_lt Yz);lia)Body)as(_&Globals&Older).
apply(Yp6 entry mid hdr hdr Table(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ Bound;apply Older;lia].
- intros Prior Saved Fill;exact(YccA input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved Fill Floor Table O Low ltac:(pose proof(w2n_lt Yz);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End Qg5.

Module Qhg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QfO Qey.

Import Qgc Qow QgQ QaNm QaN Qgo Qgi QdR Qab QfX Qhe QgW.
Definition YcdT(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "wr" /\ f=strlit "alloc")|_=>false end.
Definition YcdU:=match prefix_target YcdT[]byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition withdrawal_root_allocation:=DecCall(strlit "wr")One(strlit "alloc")[panLang.Const(n2w 32)]YcdU.
Example withdrawal_root_steps:prefix_target YcdT[]byte_tail=Some withdrawal_root_allocation/\
prefix_target YccD[strlit "wr"]YcdU=Some indexed_transactions/\
forallb(YaG YcdT writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcdV {F}(s t:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yz ->
evaluate(Yf0,s)=(Some(panSem.Return ret),t) ->
exists pre last dst,reached Yf0 s indexed_transactions pre/\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(strlit "wr")dst/\
w2n hdr<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
intros M H Cap Run;destruct withdrawal_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb90 _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Yf0 s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Ym9 Yf0 s(w2n hdr) (proj1 M)_ YcdT Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaT _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcTv s entry z Yf0(strlit "wr")YcdU 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&_&Room&Limit&Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre&last&Next&Slots&End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcdW {F}(s t pre:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yz ->
evaluate(Yf0,s)=(Some(panSem.Return ret),t) ->reached Yf0 s indexed_transactions pre ->
exists dst,Ya pre(strlit "wr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
intros M Hp Cap E Site.
destruct(YcdV s t hdr ret M Hp Cap E)as(p&last&dst&At&Tail&Facts).
assert(U:p=pre)by(eapply(YccF YccD YccG(proj1 header_trie_single_site)Yf0 s p pre indexed_transactions(proj2 header_trie_single_site)(proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qhg.

Module Qhi.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK QdR QJ QaHH QaN QQ Qbf Qow Qaa Qak QaP QY QaK QaHK Qa7 Qc5 Qgc Q3F Qbc Qa1 Qcb QQ7 QaNk QaNl QaNm QcX Qad Qae QaS QaNn QaNo QaNp QcE Qan Qa9 Qc8 Qah Qab.

Example header_keeps_block_key:keeps_key(strlit "bs")Ydj Yf0=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcdX {F}(s t:state 64 F)ret hp st pad:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ycz s hp ->
Yb4 s st pad YG ->evaluate(Yf0,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached Yf0 s YOr pre/\evaluate(YOr,pre)=(Some(panSem.Return ret),last) /\
Ya pre(strlit "h")hp/\Ycz pre hp/\(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
Proof.
intros M Hp Upper Table(St&Pad&Bounds)Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs&tab&_&_&_&_&Bound&_);lia).
change(evaluate(Dec(strlit "pl")One(Ykn(strlit "si")0)YcU2,s)=(Some(panSem.Return ret),t))in Run.
destruct(YDe _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&t1&Read&_&R1&E1).
destruct(YDe _ _ _ _ _ _ _ _ _ R1 E1)as(raw&t2&_&_&R2&E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YcTv s entry t2 _(strlit "h")YcTp 248 hp ret M Hp Upper eq_refl R2 E2)
as(b&lastb&Rb&Mb&Lb&Memb&Gb&First&Cap1&Eb).
set(oh:=Yab hp(n2w 248))in*.
assert(Hb:Ya b(strlit "h")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64)by(pose proof(w2n_lt oh);lia).
destruct(YcTz F b lastb ret hp Mb Hb Lo Fit Eb)as(c&lastc&Rc&Mc&Lc&Gc&Memc&Ec).
assert(Hc:Yo c oh)by(unfold Yo;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]YcU3,c)=(Some(panSem.Return ret),lastc))in Ec.
destruct(YcTv b c lastc _(strlit "oh")YcU3 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)
as(d&lastd&Rd&Md&Ld&Memd&Gd&Second&Cap2&Ed).
set(tmp:=Yab oh(n2w 32))in*.
assert(Hd:Yo d tmp)by(unfold Yo;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YcTv b d lastd _(strlit "tmp") (Seq Yb8w byte_tail)8 tmp ret Md Hd Cap2 eq_refl Rd Ed)
as(e&laste&Re&Me&Le&Meme&Ge&Third&Cap3&Ee).
assert(He:Ya e(strlit "h")hp)by(unfold Ya;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb4 e st pad YG)by(unfold Yb4;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(YcU0 e laste ret hp tmp oh st pad YG Me He Te Oe Ke Fit ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Ee)as(pre&last&At&Pay&H&Mem).
assert(Visit:reached Yf0 s YOr pre)by(eapply Yn;[exact Rb|];eapply Yn;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
{ intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity. }
split;[|exact W];apply(Yp6 s pre hp hp Table(N.le_refl _)).
- exact(proj2(Yak _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- exact W.
Qed.
End Qhi.

Module Qhb.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK QdR QJ QaHH QaN QQ Qaa Qak QaP QY QaHK Qa7 Qgc Q3F Qbc Qa1 Qcb QQ7 QaNl QaNm QcX Qad Qae QaS QaNn QaNo QaNp QcE Qan Qa9 Qc8 Qah Qab.


Import Qm2 QaK Qow Qc5 QaNk Qbf.

Import asm.
Import QaNq QaNv Qgi QgB QbD Qam QcI QiB QaNw.
Local Opaque guestAst Yi evaluate.
Definition indexed_transactions:=match YcUB with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition size_guard:exp 64:=Cmp Lower(panLang.Const(n2w 8388608))(Var Local(strlit "bl")).
Definition reject_size:prog 64:=If size_guard(Raise(strlit "BlockErr")(panLang.Const(n2w 7)))panLang.Skip.
Example header_size_call:YcUB=DecCall(strlit "bl")One(strlit "block_rlp_length")[loc "h";loc "pl"](Seq reject_size indexed_transactions).
Proof. reflexivity. Qed.
Lemma size_guard_return {F}(s t:state 64 F)size ret:
Ya s(strlit "bl")size ->evaluate(Seq reject_size indexed_transactions,s)=(Some(panSem.Return ret),t) ->
w2n size<=8388608/\reached(Seq reject_size indexed_transactions)s indexed_transactions s/\evaluate(indexed_transactions,s)=(Some(panSem.Return ret),t).
Proof.
intros Key E;assert(G:eval s size_guard=Some(ValWord(if 8388608<?w2n size then n2w 1 else n2w 0))).
{ unfold size_guard;cbn[eval];rewrite Key;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(8388608<?w2n size)eqn:High.
- unfold reject_size in E;rewrite(evaluate_eqn(If _ _ _)s)in E;cbn[evaluate_body]in E;rewrite G in E.
change(match evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 7)),s)with
|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(indexed_transactions,z)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn(Raise _ _)s)in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));[destruct(_&&_)%bool|];discriminate E.
- assert(R:evaluate(reject_size,s)=(None,s)).
{ unfold reject_size;rewrite(evaluate_eqn(If _ _ _)s);cbn[evaluate_body];rewrite G;change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite R in E;apply N.ltb_ge in High;split;[exact High|split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact R]|exact E]].
Qed.
Theorem YcdY {F}(s t:state 64 F)hp ret:
mapped s ->Ya s(strlit "h")hp ->w2n hp<=w2n Yz ->Ycz s hp ->YaJ(w2n hp)(globals s) ->
evaluate(YOr,s)=(Some(panSem.Return ret),t) ->
exists u fin size,reached YOr s indexed_transactions u/\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\
Ya u(strlit "bl")size/\w2n size<=8388608/\YaJ(w2n hp)(globals u) /\Ycz u hp/\(forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
Proof.
intros M H Hi R Credit E.
destruct(YcUI F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Credit E)
as(en&end_&Site&Body&Hh& (base&Hp&Floor&Fit) &Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")Ydj YOr=true)by(vm_compute;reflexivity).
assert(Re:Ycz en hp).
{ apply(Yp6 s en hp hp R(N.le_refl _));[exact(proj2(Yak _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(YJS _ _ _ _ _ _ _ _ _ _ Site Body)as(vs&p&ls&rt&v&mid&last&Args&L&In&Call&Post&Tail&Exit).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(Ye9 v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YcUY st mid base _ Me Hp Fit Call)as(Ptr&Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(K:Ya u(strlit "bl")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap&Step&Run).
exists u,last,size;split;[exact(Yn _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
split;[|intros a B;change(memory mid a=memory s a);rewrite(Same a ltac:(lia));exact(Keep a B)].
apply(Yp6 en u hp hp Re(N.le_refl _)).
- rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ s _ u(proj1 M)Key Post)),(proj2(Yak _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End Qhb.

Module QRY.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaN QJ.
Definition YcdZ(key:mlstring)(p:prog 64):=match p with
|Call(Some(Some(Global,_),None))_ _=>true|_=>framed key p end.
Lemma Ycda {F} k p(s t:state 64 F):YcdZ k p=true ->evaluate(p,s)=(None,t) ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try solve[intros Q E;exact(Ybk k _ Q _ _ _ E Logic.I)].
destruct o as[[[[scope key]|]handler]|];try destruct scope;try destruct handler;try solve[intros Q E;exact(Ybk k _ Q _ _ _ E Logic.I)].
intros _ E;rewrite(Yauj _ _ _ _ _ E);reflexivity.
Qed.
Fixpoint spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=
if mark p then true else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&spine_slot mark key b
|Seq a b=>YcdZ key a&&spine_slot mark key b|_=>false end.
Lemma Yxv {F} mark target(u:state 64 F)p s key:
caller_path mark target u p s ->spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep&Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply Ycda;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
Qed.
End QRY.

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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaN QJ QRY QdR.
Definition Ycdb(key:mlstring)(p:prog 64):=match p with StoreByte _ _=>true|_=>YcdZ key p end.
Lemma Ycdc {F} k p(s t:state 64 F):Ycdb k p=true ->evaluate(p,s)=(None,t) ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try exact(Ycda _ _ s t);intros _ E;rewrite(Yb91 _ _ _ _ E);reflexivity.
Qed.
Fixpoint byte_spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=
if mark p then true else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&byte_spine_slot mark key b
|Seq a b=>Ycdb key a&&byte_spine_slot mark key b|_=>false end.
Lemma Ycdd {F} mark target(u:state 64 F)p s key:
caller_path mark target u p s ->byte_spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[byte_spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep&Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply Ycdc;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP Qad Qag Qtw.
Lemma Ycde {F}(s t:state 64 F)tail hp ret:
mapped s ->Yo s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),mapped b/\locals b=locals s|+(strlit "mark",ValWord hp) /\Yy b=Yy s/\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\globals t=globals fin.
Proof.
intros M H E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(Qtw.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YQ _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yo in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|split;reflexivity].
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP.
Theorem Ycdf {F}(s t:state 64 F)base cat n j:
mapped s ->YJC s YOO YQ6 ->
Ya s(strlit "arr")base ->Ya s(strlit "cat")cat ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w j) ->
j<=n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n cat ->w2n cat+n*32+8<=w2n Yz ->
Ycci s base n(w2n cat) ->evaluate(request_hash_loop,s)=(None,t) ->
globals t=globals s/\forall a,YcdK cat a ->memory t a=memory s a.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->j M SG Arr Cat Nn I(Le&Small)Low Before Fit Prefix Run.
change(evaluate(While(Yc7j "n")YcdN,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Yc7j "n"))as[[[w]| |]|]eqn:Guard;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;split;[reflexivity|intros a _;reflexivity]].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(Yc7p s "n" j n w Le ltac:(change(2^32)with 4294967296;lia)I Nn Guard Nz)as Less.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YcdN,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ YcdN eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(YcdP(dec_clock s)z base cat n j M SG Arr Cat I ltac:(lia)Fit Prefix Step)as(G&W).
assert(SGz:YJC z YOO YQ6)by(unfold YJC;rewrite G;exact SG).
assert(Nz':Ya z(strlit "n")(n2w n))by(unfold Ya;rewrite(Ybk(strlit "n")YcdN eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Az:Ya z(strlit "arr")base)by(unfold Ya;rewrite(Ybk(strlit "arr")YcdN eq_refl _ _ _ Step Logic.I);exact Arr).
assert(Cz:Ya z(strlit "cat")cat)by(unfold Ya;rewrite(Ybk(strlit "cat")YcdN eq_refl _ _ _ Step Logic.I);exact Cat).
pose proof(YoX(strlit "i")YcdN 1 eq_refl(dec_clock s)(n2w j)I)as Iz.
rewrite Step in Iz;change(Ya z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
assert(Pz:Ycci z base n(w2n cat)).
{ intros k K;destruct(Prefix k K)as(buf&size&Lo&One&B&A&D).
assert(Safe:w2n base+n*16<dimword 64)by(change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
destruct(Yccg base n k K Safe)as(P&Q).
exists buf,size;split;[exact Lo|split;[exact One|split;[exact B|]]].
split;rewrite W by(unfold YcdK;lia);assumption. }
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl(j+1)(YQ _ _ _ _ Step M)SGz Az Cz Nz' Iz ltac:(lia)Low Before Fit Pz Run)as(Gt&Wt).
split;[exact(eq_trans Gt G)|intros a Region;exact(eq_trans(Wt a Region)(W a Region))].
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaSH QlJ Qay.
Definition Ycdg:exp 64:=Panop Mul[loc "n";Const(n2w 32)].
Definition concat_finish:prog 64:=Seq(discard "sha256"[loc "cat";Ycdg;loc "out"])
(Seq(discard "heap_release"[loc "mark"])(panLang.Return(Const(n2w 0)))).
Lemma Ycdh {F}(s:state 64 F)n:
Ya s(strlit "n")(n2w n) ->eval s Ycdg=Some(ValWord(n2w(n*32))).
Proof. intro H;unfold Ycdg;cbn[loc eval OPT_MMAP];rewrite H;change(Some(@ValWord 64(n2w n*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Theorem Ycdi {F}(s t:state 64 F)mark n out floor ret:
mapped s ->YJC s YOO YQ6 ->n<=5 ->Ya s(strlit "n")(n2w n) ->
Ya s(strlit "mark")mark ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->
globals t=globals s|+(strlit "heap_ptr",ValWord mark) /\forall a,YcdK floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG Small Nn Mk Dst Fit E;unfold concat_finish in E.
Ltac take_call E u Call Tail:=lazymatch type of E with evaluate(Seq ?p _,_)=_=>
destruct(Ydq p _ _ _ _(fun x y v X=>YfQ p eq_refl x y _ X)E)as(u&Call&Tail)end.
take_call E u Sha Tail;take_call Tail z Release End.
assert(Len:forall v,eval s Ycdg=Some v ->exists k,v=ValWord(n2w k) /\k+64<dimword 64).
{ intros v H;rewrite(Ycdh s n Nn)in H;injection H as<-;exists(n*32);split;[reflexivity|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YcdL s u(loc "cat")Ycdg(loc "out")out floor M SG Len Dst Fit Sha)as(G&Frame).
assert(Mu:Ya u(strlit "mark")mark)by(unfold Ya;rewrite(Ybk(strlit "mark")(discard "sha256"[loc "cat";Ycdg;loc "out"])eq_refl _ _ _ Sha Logic.I);exact Mk).
destruct(YbVK u z mark(proj1(YQ _ _ _ _ Sha M))Mu Release)as(_&Mem&Gl).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(globals z=globals s|+(strlit "heap_ptr",ValWord mark) /\forall a,YcdK floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory z a=memory s a);rewrite Gl,G,Mem;auto.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaSG QaS2 QaSH QaSI Qad QaZ Qag Qay Qbf.
Definition Ycdj:exp 64:=Op asm.Add[Ycdg;Const(n2w 8)].
Definition Ycdk:prog 64:=Dec(strlit "i")One(Const(n2w 0))(Seq request_hash_loop concat_finish).
Theorem Ycdl {F}(s t:state 64 F)base hp n out floor ret:
mapped s ->YJC s YOO YQ6 ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->
n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n out+32<=dimword 64 ->
Ycci s base n(w2n hp) ->evaluate(Yh guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,YcdK floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E.
change(evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "cat")One(strlit "alloc")[Ycdj]Ycdk),s)=(Some(panSem.Return ret),t))in E.
destruct(Ycde _ _ _ _ _ M H E)as(b&fin&Mb&Lb&Data&Alloc&Mt&Gt).
unfold Yy in Data;injection Data as MemB Gb.
Ltac Ycdm name L:=unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[|];first[reflexivity|assumption|congruence|exfalso;congruence].
assert(Nb:Ya b(strlit "n")(n2w n))by(Ycdm "n" Lb).
assert(Sz:eval b Ycdj=Some(ValWord(n2w(n*32+8)))).
{ unfold Ycdj;cbn[eval OPT_MMAP];rewrite(Ycdh b n Nb);change(Some(@ValWord 64(n2w(n*32)+n2w 8)%w)=Some(ValWord(n2w(n*32+8))));rewrite word_add_n2w;reflexivity. }
assert(Hb:Yo b hp)by(unfold Yo;rewrite Gb;exact H).
destruct(YccZ b fin(strlit "cat")Ycdj Ycdk(n*32+8)hp ret Mb Hb Cap ltac:(change(dimword 64)with 18446744073709551616;lia)Sz Alloc)
as(c&last&Mc&Lc&MemC&Hc&Room&Limit&Phase&Mf&Gf&Gc).
destruct(returned_decl _ _ _ _ _ _ _ Phase)as(x&endst&V&Run& ->);injection V as<-.
set(head:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
destruct(Ydq request_hash_loop concat_finish head endst ret(fun a z v X=>YfQ request_hash_loop eq_refl a z _ X)Run)as(u&Loop&Finish).
Ltac local_c lc lb:=unfold Ya in*;rewrite lc,FLOOKUP_UPDATE;destruct(decide _);[congruence|];rewrite lb,FLOOKUP_UPDATE;destruct(decide _);congruence.
assert(Ac:Ya c(strlit "arr")base)by(local_c Lc Lb).
assert(Nc:Ya c(strlit "n")(n2w n))by(local_c Lc Lb).
assert(Oc:Ya c(strlit "out")out)by(local_c Lc Lb).
assert(Kc:Ya c(strlit "mark")hp)by(local_c Lc Lb).
assert(Cc:Ya c(strlit "cat")hp)by(Ycdm "cat" Lc).
assert(SGc:YJC head YOO YQ6).
{ change(YJC c YOO YQ6);unfold YJC;rewrite Gc,Gb;destruct SG as(S1&S2);split;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Pc:Ycci head base n(w2n hp))by(change(Ycci c base n(w2n hp));unfold Ycci;rewrite MemC,MemB;exact Prefix).
Ltac YbLe:=apply Yat;[discriminate|assumption].
destruct(Ycdf head u base hp n 0 Mc SGc ltac:(YbLe)ltac:(YbLe)ltac:(YbLe)ltac:(apply YaS)ltac:(lia)Low Before ltac:(lia)Pc Loop)as(Gu&Wu).
assert(SGu:YJC u YOO YQ6)by(unfold YJC;rewrite Gu;exact SGc).
Ltac YaPa key loopE:=unfold Ya;rewrite(Ybk(strlit key)request_hash_loop eq_refl _ _ _ loopE Logic.I);apply Yat;[discriminate|assumption].
destruct(Ycdi u endst hp n out floor ret(YQ _ _ _ _ Loop Mc)SGu Small ltac:(YaPa "n" Loop)ltac:(YaPa "mark" Loop)ltac:(YaPa "out" Loop)Fit Finish)as(Ge&We).
change(globals fin=globals endst)in Gf;change(memory fin=memory endst)in Mf.
change(globals u=globals c)in Gu.
split.
- rewrite Gt,Gf,Ge,Gu,Gc,Gb,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;symmetry;exact H|reflexivity].
- intros a Reg Apart;rewrite Mt,Mf,We by assumption;rewrite Wu by(unfold YcdK in*;lia);change(memory c a=memory s a);rewrite MemC,MemB;reflexivity.
Qed.
Theorem Ycdn {F}(s t:state 64 F)base hp n out floor ret:
mapped s ->YJC s YOO YQ6 ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->
n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n floor<=w2n out ->w2n out+32<=dimword 64 ->
Ycci s base n(w2n hp) ->evaluate(Yh guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,YcdK floor a ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Dlow Fit Prefix E;destruct(Ycdl s t base hp n out floor ret M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E)as(G&W).
split;[exact G|intros a R;apply W;[exact R|left;unfold YcdK in R;lia]].
Qed.
End QaSJ.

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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP.
Import list.
Import QaSJ QcE Qad QaZ Qay.
Definition header_request_args:list(exp 64):=[RField 0(loc "reqs");RField 1(loc "reqs");loc "rh"].
Theorem Ycdo {F}(s t:state 64 F)base hp n dst hdr:
mapped s ->YJC s YOO YQ6 ->Yo s hp ->w2n hp<=w2n Yz ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
Ycci s base n(w2n hp) ->Ycz s hdr ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\Ycz t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Table E.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Before:w2n YG<=w2n base)by(destruct Table as(bs&tab&_&_&A&B&C&_);lia).
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(Ycdn entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)
Small Before Room ltac:(lia)Floor Fit Prefix Run)as(G&W).
split;[exact G|apply(Yp6 entry z hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a A B;apply W;split;assumption]].
Qed.
End QaSK.

Module QaSL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr Qot.
Theorem Ycdp {F}(s t:state 64 F)fr node hp:
code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
w2n hp<=w2n fr ->w2n fr+48<=dimword 64 ->evaluate(YbGf,s)=(None,t) ->
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Fr Node Hp Fit Low End Run.
destruct(Ya4 _ _ _ _ Run)as(x&A&R1).
destruct(Ya4 _ _ _ _ R1)as(y&B&R2).
destruct(Ya4 _ _ _ _ R2)as(u&D&Call).
destruct(header_store s x _ fr 0(panLang.Const(n2w 0)) (n2w 0)Fr eq_refl A)as(Lx&Gx&Mx).
assert(Fx:Ya x(strlit "fr")fr)by(unfold Ya;rewrite Lx;exact Fr).
assert(Nx:Ya x(strlit "node")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8(Var Local(strlit "node"))node Fx Nx B)as(Ly&Gy&My).
assert(Fy:Ya y(strlit "fr")fr)by(unfold Ya;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16(panLang.Const(n2w 0)) (n2w 0)Fy eq_refl D)as(Lu&Gu&Mu).
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z&Args&Look&Exec&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lu,Ly,Lx,Fr,Node in Args;injection Args as<-.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ D),(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord fr;ValWord node]=Some(p,(ls,sh)))in Look.
unfold lookup_code in Look;rewrite Cu,YbFZ in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(FE:Ya entry(strlit "fr")fr)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(YbFc entry z hp fr ret Cu HE Fit FE Exec)as Rest.
intros a Small.
assert(Sep:forall off,off<=40 ->a<>(fr+n2w off)%w)by(intros off Bound Eq;subst a;rewrite Yq in Small by lia;lia).
change(memory z a=memory s a);rewrite Rest by(first[left;exact Small|apply Sep;lia]).
change(memory u a=memory s a);rewrite Mu,My,Mx;repeat destruct(decide _);first[reflexivity|exfalso;apply(Sep 0 ltac:(lia));congruence|exfalso;apply(Sep 8 ltac:(lia));congruence|exfalso;apply(Sep 16 ltac:(lia));congruence].
Qed.
End QaSL.

Module QaSM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr Qot.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qav QnG QaDb QaS QbK QQ QJ QaSL Qyg Qo1 Qxp Qds QaB Qfo.
Definition fill_encoding_loop:=match YLs with Seq p _=>p|_=>panLang.Skip end.
Theorem Ycdq {F}(s t:state 64 F)fr node hp ret:
code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yz ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
evaluate(YbGo,s)=(Some(panSem.Return ret),t) ->
exists entry post,reached YbGo s fill_encoding_loop entry/\evaluate(fill_encoding_loop,entry)=(None,post) /\YmR entry fr[fr] /\
memory entry(fr+n2w 8)%w=Word node/\(forall a,w2n a+8<=w2n hp ->memory entry a=memory s a) /\memory t=memory post/\(mapped s ->Y8 s ->Y8 entry/\YaJ(w2n hp)(globals entry)).
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
destruct(YcO _ _ _ _ _ _ Run)as(x&A&R1).
destruct(YcO _ _ _ _ _ _ R1)as(y&B&R2).
destruct(YcO _ _ _ _ _ _ R2)as(u&D&R3).
lazymatch type of R3 with evaluate(Seq ?p _,_)=_=>
destruct(Ydq p _ _ _ _(fun a b v R=>YuI p eq_refl a b(Some(panSem.Return v))R)R3)as(z&Call&Rest)end.
assert(Setup:evaluate(YbGf,s)=(None,z)).
{ eapply normal_sequence;[exact A|eapply normal_sequence;[exact B|eapply normal_sequence;[exact D|exact Call]]]. }
destruct(YbGg _ _ _ _ _ C Fr Node Sp Hp Fit Low Room Setup)as(Stack&Child&LocalFr).
lazymatch type of Rest with evaluate(?decl,_)=_=>assert(Site:reached YbGo s decl z)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact A]|apply seq_right_run;exact B]|apply seq_right_run;exact D]|apply seq_right_run;exact Call])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Rest)as(v&last&Read&_&Hit&Body& ->).
change(FLOOKUP(locals z)(strlit "fr")=Some v)in Read;rewrite LocalFr in Read;injection Read as<-.
set(head:=set_var YbJ(ValWord fr)z)in*.
change(evaluate(Seq fill_encoding_loop(Seq(Y1P(strlit "scratch_release")(Var Local(strlit "mark")))(panLang.Return(panLang.Const(n2w 0)))),head)=(Some(panSem.Return ret),last))in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(fill_encoding_loop,head))as[[r|]post]eqn:Walk.
{ injection Body as ->_;pose proof(YfQ fill_encoding_loop eq_refl _ _ _ Walk)as Bad;contradiction. }
destruct(YaD(Y1P(strlit "scratch_release")(Var Local(strlit "mark")))_ post last ret eq_refl Body)as(fin&Release&End).
assert(Cp:code post=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Walk);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Setup);exact C).
destruct(Yb5L _ _ _ post fin scratch_release_decl Cp Release)as(mark&_&_&Mem&_).
destruct(YlZ fin last(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exists head,post;split;[eapply reached_child;[exact Hit|apply seq_left_run]|split;[exact Walk|split;[exact Stack|split;[exact Child|split;[|split;[exact Mem|]]]]]].
- exact(Ycdp s z fr node hp C Fr Node Hp Fit ltac:(change(2952790016<=w2n fr)in Low;change(w2n hp<=2952790016)in Fit;lia)ltac:(pose proof(w2n_lt hp);unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia)Setup).
- intros Map Arena;split;[exact(YbGl s z None Map Arena Setup Logic.I)|].
destruct(Ybhy YbGf s z hp None(proj2 walk_arenas_checked)Map Hp Fit Setup Logic.I)as(next&Ptr&Limits);exists next;exact(conj Ptr Limits).
Qed.
End QaSM.

Module QaSN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr Qot.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QaSL Qyg Qo1 Qxp Qds QaB Qfo QnG QvU QaS QQ Qaa QaSM Qav QG6 QG Qad.
Theorem Ycdr {F}(origin:prog 64)(start s t:state 64 F)node hp ret:
mapped s ->Y8 s ->Yo s hp ->Ya s(strlit "node")node ->
reached origin start(Yh guestFn__node_rlp_fill)s ->
evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
exists fr head post,reached origin start fill_encoding_loop head/\evaluate(fill_encoding_loop,head)=(None,post) /\
YmR head fr[fr] /\memory head(fr+n2w 8)%w=Word node/\
(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post/\Y8 head/\YaJ(w2n hp)(globals head).
Proof.
intros M Arena;pose proof(proj1 M)as C;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&_);intros H Node At E.
unfold Yo in H;rewrite H in Hp;injection Hp as<-.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&p&ls&sh&rv&u&fin& [= <-] &L&_&Mark&_&Site&Tail& ->).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark)as[-> ->].
destruct(YrX _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&pc&locals0&rt&v&z&fin' & [= <-] &Look&_&Alloc&_&Init&Run& ->).
unfold lookup_code in Look;change(code(set_var _ _ _))with(code s)in Look;rewrite C,YzF in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dom.
lazymatch type of Alloc with evaluate(_,?st)=_=>assert(Az:Y8 z)by(exact(YaBk st z(n2w 48)v Arena C eq_refl Alloc))end.
apply(YyT(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p0&low&Gp&Gf&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=Yp4(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact H. }
destruct(Ycdq entry fin' q node hp ret(eq_trans Cz C)(proj1 Q)(proj2 Q)S H0 Fit ltac:(lia)ltac:(lia)Run)
as(head&post&Hit&Walk&Packed&Child&Older&Exit&Layout).
assert(Me:mapped entry)by(split;[exact(eq_trans Cz C)|exact(eq_trans Dom(proj2 M))]).
exists q,head,post;split;[exact(Yn _ _ _ _ _ _ Init Hit)|split;[exact Walk|split;[exact Packed|split;[exact Child|split;[|split;[exact Exit|exact(Layout Me Az)]]]]]].
intros a Small;rewrite Older by exact Small;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaSN.

Module QaSO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr Qa8b Qa85 Qav.

Import QNZ QJ Qan Qa8e QaO QaK.
Definition Ycds floor(a:word 64):=w2n YG<=w2n a/\w2n a+8<=floor.
Theorem Ycdt {F} (s u t:state 64 F)hp fp sp q rest(floor:N):
floor<=w2n hp ->code s=Yi ->YaL s hp fp sp ->YbI hp fp sp ->
YmR s sp(q::rest) ->Ya s(strlit "child")(n2w 0) ->
evaluate(YwP,s)=(None,u) ->
(reached(If Yb6a YY0 Y68)u Y68 u ->evaluate(Y68,u)=(None,t) ->forall mid,evaluate(YEJ,u)=(None,mid) ->forall p,In p(q::rest) \/Ycds floor p ->memory mid p=memory u p) ->
evaluate(If Yb6a YY0 Y68,u)=(None,t) ->
exists next after,YmR t next after/\YbFi sp next(q::rest)after/\forall a,Ycds floor a ->memory t a=memory s a.
Proof.
intros Floor C(Hp&Fp&Sp) (_&Fit&Low&Order&High&_)Stack Init Scan Protect Choice.
pose proof(YbI3 s u sp q rest C Stack Scan)as Packed.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)as Cu.
assert(ScanMem:forall a,w2n a+8<=floor ->memory u a=memory s a).
{ destruct Stack as(_&Lsp&Top&Links).
destruct Links as(Base&Nz&Link&Tail).
pose proof(YbFe _ _ _ Tail)as Room.
assert(FitQ:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
intros a Small;apply(YbGc s u q a C Top);[intro Eq;subst a;rewrite Yq in Small by lia;change(2952790016<=w2n sp)in Lsp;change(w2n hp<=2952790016)in Fit;lia|exact Scan]. }
destruct(YbMS _ _ _ _ _ _ _(reached_root _ _)Choice)as[(_&Push)|(Hit&Pop)].
- destruct(YbFa s u YwP _ _ eq_refl Init Scan)as(node&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key K;exact(YbG _ _(Ybx _ 4)YwP(scan_preserves_pointer key K)s u None C Scan). }
destruct Packed as(Su&_&Top&Links).
destruct(YbFn u t sp fp hp node(q::rest)Cu Su ltac:(rewrite Keep by(cbn;auto);exact Fp)
ltac:(unfold scratchStart in Low;lia)Top Links Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low Push)
as(new&Above&Drop&_&New&_&Writes).
exists new,(new::q::rest);split;[exact New|split;[left;exists new;auto|intros a[_ Small];rewrite Writes by(left;lia);exact(ScanMem a Small)]].
- specialize(Protect Hit Pop);exists sp,rest;destruct(YbHx u t sp q rest Cu Packed ltac:(intros mid Done a In;apply(Protect mid Done a);left;exact In)Pop)as(StackT&Move).
split;[exact StackT|split;[exact Move|]].
destruct(Ya4 _ _ _ _ Pop)as(mid&Done&Step);destruct(YcX _ _ _ _ Step)as(v&_& ->).
intros a Small;change(memory mid a=memory s a);rewrite(Protect mid Done a(or_intror Small));apply ScanMem;exact(proj2 Small).
Qed.
End QaSO.

Module QaSP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr Qa8e Qa8b Qa85 Qav Qa8f QaSO QaS.
Definition Ycdu {F} root(start:state 64 F)floor:=forall u sp q rest,
reached root start Y6t u ->YmR u sp(q::rest) ->forall popped,reached Y6t u Y68 u ->evaluate(Y68,u)=(None,popped) ->forall mid,evaluate(YEJ,u)=(None,mid) ->
forall p,In p(q::rest) \/Ycds floor p ->memory mid p=memory u p.
Theorem Ycdv {F} root(start s t:state 64 F)sp q rest floor:
reached root start Ykp s ->code s=Yi ->Y8 s ->YmR s sp(q::rest) ->
YaJ floor(globals s) ->Ycdu root start floor ->evaluate(Ykp,s)=(None,t) ->
exists next after,YmR t next after/\YbFi sp next(q::rest)after/\forall a,Ycds floor a ->memory t a=memory s a.
Proof.
intros Here C(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed(heap&Gp&Lower&Cap)Protect Run;rewrite Hp in Gp;injection Gp as<-.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(YdU _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(Yg0 _ _ _ Read)as(node& ->).
destruct(YdU _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(Yg0 _ _ _ Tag)as(k& ->).
destruct(YdU _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(YdU _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya4 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry YbJ q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbJ,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:YmR entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
assert(Site:reached root start Y6t mid).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ Scan)].
unfold entry.
lazymatch type of A with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ Here
(dec_run(strlit "nd")One _ p s _ Read eq_refl))as H1 end.
lazymatch type of B with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H1
(dec_run(strlit "k")One _ p _ _ Tag eq_refl))as H2 end.
lazymatch type of D with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H2
(dec_run(strlit "child")One(panLang.Const(n2w 0))p _(ValWord(n2w 0))eq_refl eq_refl))as H3 end.
eapply reached_child;[exact H3|apply dec_run;reflexivity]. }
pose proof(YbI3 entry mid sp q rest C Initial Scan)as Mid.
destruct(Ycdt entry mid last hp fp sp q rest floor Lower C(conj Hp(conj Fp G))Ordered Initial
(proj2 K)Scan(Protect mid sp q rest Site Mid last)Choice)as(next&after&Final&Move&Older).
exists next,after;split;[repeat(apply YbI6;[discriminate|]);exact Final|exact(conj Move Older)].
Qed.
End QaSP.

Module QaSQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr Qa8e Qa8b Qa85 Qav Qa8f QaSO QaSP QaSM QnG QaDb Qds Qdo QaS.
Import panProps.
Theorem Ycdw {F} root(start s t:state 64 F)floor sp frames:
reached root start fill_encoding_loop s ->mapped s ->Y8 s ->YaJ floor(globals s) ->YmR s sp frames ->
Ycdu root start floor ->evaluate(fill_encoding_loop,s)=(None,t) ->forall a,Ycds floor a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames Same At M Arena Floor Packed Finish E.
change(evaluate(While(Cmp asm.NotEqual(Var Local YbJ)(panLang.Const(n2w 0)))Ykp,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as<-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Row:reached root start Ykp(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption]).
destruct(evaluate(Ykp,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(YfQ Ykp eq_refl _ _ _ Run)as Bad;destruct r;contradiction||discriminate E. }
destruct frames as[|q rest].
{ destruct Packed as(_&_&Top&_);cbn[eval]in G;rewrite Top in G;injection G as<-;contradiction Nz;reflexivity. }
destruct(Ycdv root start(dec_clock s)u sp q rest floor Row(proj1 M)Arena Packed Floor Finish Run)as(next&after&Live&Move&Old).
assert(U:mapped u)by(exact(YQ _(dec_clock s)_ _ Run M)).
assert(Au:Y8 u)by(exact(YbGk(dec_clock s)u None M Arena Run Logic.I)).
assert(Fu:YaJ floor(globals u))by(exact(YpB _(YsE floor)_(Ybhx floor)Ykp(proj1 walk_arenas_checked)(dec_clock s)u None M Floor Run Logic.I)).
assert(Next:reached root start fill_encoding_loop u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|exact Nz|exact Tick|exact Run|left;reflexivity]]).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in*;lia).
intros a Bound;rewrite(IH(clock u)Short u t next after eq_refl Next U Au Fu Live Finish E a Bound);apply Old;exact Bound.
Qed.
End QaSQ.

Module QaSR.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qad Qaw QaOH QgB QaNl QaK QaOI QaOJ QG6 Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR QRm.
Import QaOS QaDb QnG QiY Qdo Qam ProtectedGlobal Qa3.
Definition Ycdx f:=walk_helpers f||bool_decide(f=strlit "scratch_mark" \/f=strlit "scratch_release").
Lemma Ycdy:arena_check Ycdx(Yh guestFn__node_rlp_fill)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycdz {F} low:@Yso(YaJ low)F Ycdx.
Proof.
intros f Checked;unfold Ycdx in Checked;apply Bool.orb_true_iff in Checked;destruct Checked as[Walk|Scratch];[exact(Ybhx low f Walk)|].
apply bool_decide_spec in Scratch;destruct Scratch as[->| ->];intros vs pc ls rt L s t value M(hp&Hp&B)Run;
exists hp;split;[|exact B| |exact B].
- assert(Fn:FLOOKUP Yi(strlit "scratch_mark")=Some([],(Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(YbG _ _(Ybx(strlit "heap_ptr")1)(Yh guestFn_scratch_mark)eq_refl(set_locals ls s)t _(proj1 M)Run);exact Hp.
- assert(Fn:FLOOKUP Yi(strlit "scratch_release")=Some([(strlit "m",One)],(Yh guestFn_scratch_release,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(YbG _ _(Ybx(strlit "heap_ptr")1)(Yh guestFn_scratch_release)eq_refl(set_locals ls s)t _(proj1 M)Run);exact Hp.
Qed.
Theorem Yce0 {F}(s t:state 64 F)hdr ret:
mapped s ->YcVe s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
Ycz t hdr ->YcVe t hdr.
Proof.
intros M(hp&Hp&Low&Fit& (St&Pad&A&P&H&H2) &T)E Tab.
assert(Floor:YaJ(w2n hdr)(globals s))by(exists hp;auto).
destruct(YpB _(YsE _)_(Ycdz _)_ Ycdy s t _ M Floor E Logic.I)as(next&Next&L&Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|split;[|exact Tab]]]].
split;[|split;[|auto]].
- rewrite(YbG _ _(Ybx(strlit "keccak_st")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact St.
- rewrite(YbG _ _(Ybx(strlit "keccak_pad")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact Pad.
Qed.
End QaSR.

Module QaSS.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QPa QyM QaDW Qa8s Qa8o Qoc QaSO.
Lemma Yce1 {F}(s:state 64 F)live kinds node child:
holds(Ylz kinds live)(memory s) ->live node ->child<>n2w 0 ->Ybhf(memory s)node child ->live child.
Proof.
intros G In Nz[[T C]|(T&i&Bound&C)];destruct(G node In)as(Tag&Edges);rewrite T in Tag;destruct(kinds node);try discriminate Tag.
- cbn[YHq]in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
- specialize(Edges i Bound);unfold Ynf in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
Qed.
Theorem Yce2 {F}(s:state 64 F)h hp(hdr:word 64)live kinds node a value:
Yd2 s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n Yz ->
Yb4 s Yc8 Yc7 YG ->
(Ycds(w2n hdr)a \/w2n Yz<=w2n a) ->
Ybhg s node(YiB a value).
Proof.
intros(o&d&sec&Heap&_&_&Floor&_&_&High&_&Blocks&Graph&_)In Low Fit(St&Pad&Al&Ap&Rs&Rp)Region.
assert(Above:w2n YG<=w2n a)by(destruct Region as[[A B]|A];[exact A|change(2701132496<=w2n a);change(2952790016<=w2n a)in A;lia]).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds&_);specialize(Bounds n Member);specialize(High n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
unfold Ycds in Region;subst a;rewrite Yq in Region by(pose proof(w2n_lt hp);lia).
destruct Region as[[_ Gap]|Gap];lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;rewrite Heap in P;injection P as<-;intros x Eq;change(x=a)in Eq;subst x;destruct Region as[[_ H]|H];[left;lia|right;exact H].
- intros _ st pad S P;rewrite St in S;injection S as<-;rewrite Pad in P;injection P as<-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold Yny in Over;lia.
- intros child C(Nz&_);intro Eq;apply(Away child(Yce1 s live kinds node child Graph In Nz C)24 ltac:(lia));symmetry;exact Eq.
Qed.
End QaSS.

Module QaST.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QPa QyM QaDW Qa8s Qa8o Qoc QaSO QaSS Qay QlJ QmB Qa8f Qa8b Qo7 Qad.
Lemma Yce3 m low frames:packed_rlp_links m low frames ->forall p,In p frames ->low<=w2n p.
Proof.
revert low;induction frames as[|q rest IH];intros low Links p Inside;[contradiction|].
destruct Links as(Base&_&_&Tail);destruct Inside as[<-|In];[exact Base|pose proof(IH _ Tail p In);lia].
Qed.
Theorem Yce4 {F}(s t:state 64 F)h hp(hdr:word 64)live kinds node sp q rest:
mapped s ->YmR s sp(q::rest) ->Ya s(strlit "nd")node ->
Yd2 s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n Yz ->
Yb4 s Yc8 Yc7 YG ->YPi s q node ->
evaluate(YEJ,s)=(None,t) ->forall a,In a(q::rest) \/Ycds(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M(_&Low&Top&Links)Nd Pool InN Below Fit Scratch Data E a Region.
change(Ya s(strlit "top")q)in Top.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Fr:Ya en(strlit "fr")q)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya en(strlit "node")node)by reflexivity.
assert(P:Ybhg en node(YiB a(memory s a))).
{ apply(Yce2 en h hp hdr live kinds node a(memory s a)Pool InN Below Fit Scratch).
destruct Region as[Member|T];[right;pose proof(Yce3 _ _ _ Links a Member);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia|left;exact T]. }
exact(Ybhh en mid node q(YiB a(memory s a))rv M Fr N Data P eq_refl Run).
Qed.
End QaST.

Module QaSU.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qad Qaw QaOH QgB QaNl QaK QaOI QaOJ QG6 Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR QRm.
Import QaOS QaDb QnG QiY Qdo Qam ProtectedGlobal Qa3.
Import QaSN QaSP QaSQ QaSM QaSR QmB Qa8f Qql Qav.
Theorem Yce5 {F}(start s t:state 64 F)hp node hdr ret:
mapped start ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)s ->
Y8 s ->Yo s hp ->Ya s(strlit "node")node ->w2n hdr<=w2n hp ->
YcVe s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
(forall head fr,reached(Yh guestFn__node_rlp_fill)s fill_encoding_loop head ->YmR head fr[fr] ->
memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->
Ycdu fill_encoding_loop head(w2n hdr)) ->YcVe t hdr.
Proof.
intros M At A Hp Node Low Layout Run Finish.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ycdr(Yh guestFn__node_rlp_fill)s s t node hp ret Ms A Hp Node(reached_root _ _)Run)as(fr&head&post&Hit&Walk&Packed&Child&Older&Exit&Arenas& (next&Ptr&Floor&Cap)).
pose proof(Ycdw fill_encoding_loop head head post(w2n hdr)fr[fr] (reached_root _ _) (path_mapped _ _ _ _ Ms Hit)Arenas ltac:(exists next;split;[exact Ptr|lia])Packed(Finish head fr Hit Packed Child Older)Walk)as Keep.
apply(Yce0 s t hdr ret Ms Layout Run);destruct Layout as(base&_&_&_&_&Tab).
apply(Yp6 s t hdr hdr Tab(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
- exact(YbG _ _(Ybx(strlit "bs")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 Ms)Run).
- intros a Above Below;rewrite Exit,Keep by exact(conj Above Below);apply Older;lia.
Qed.
End QaSU.

Module QaSV.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qad Qaw QaOH QgB QaNl QaK QaOI QaOJ QG6 Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR QRm.
Import QaOS QaDb QnG QiY Qdo Qam ProtectedGlobal Qa3.
Import QaSN QaSP QaSQ QaSM QaSR QmB Qa8f Qql Qav Qna Qcz Qai QaST QaSU Qa8b Qo7 QaSO.
Definition Yce6 {F}(start:state 64 F)h(hdr:word 64)lo:=forall s hp live kinds node,
reached QG.entry_call start(Yh guestFn__node_rlp_fill)s ->lo<=clock s ->Yd2 s h hp live kinds ->
live node ->Ya s(strlit "node")node ->memory s(node+n2w 8)%w=Word(n2w 0) ->YcVe s hdr ->
forall z rv,evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return rv),z) ->
forall head fr,reached(Yh guestFn__node_rlp_fill)s fill_encoding_loop head ->YmR head fr[fr] ->
memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->
forall u sp q rest popped mid,reached fill_encoding_loop head Y6t u ->YmR u sp(q::rest) ->reached Y6t u Y68 u ->evaluate(Y68,u)=(None,popped) ->evaluate(YEJ,u)=(None,mid) ->
exists hp' local_live local_kinds nd,Yd2 u h hp' local_live local_kinds/\local_live nd/\Ya u(strlit "nd")nd/\w2n hp'<=w2n Yz/\YPi u q nd.
Theorem Yce7 {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yce6 start h hdr lower ->forall en,lower<=clock en ->YcVk start h hdr en.
Proof.
intros M Base Low Prior Saved Inputs en Time z hp live kinds node rv At Pool In Nd Miss Layout E.
assert(Heap:Yo en hp)by(destruct Pool as(o&d&sec&P&_);exact P).
assert(Floor:w2n hdr<=w2n hp)by(destruct Pool as(o&d&sec&_&_&_&R&_);lia).
apply(Yce5 start en z hp node hdr rv M At(Ymq start en(Yh guestFn__node_rlp_fill)lower M Base Prior Saved eq_refl At Time)Heap Nd Floor Layout E).
intros head fr Hit Packed Child Older u sp q rest Site Stack popped Actual Pop mid Run a Region.
destruct(Inputs en hp live kinds node At Time Pool In Nd Miss Layout z rv E head fr Hit Packed Child Older u sp q rest popped mid Site Stack Actual Pop Run)as(next&lv&kd&nd&Pu&Member&N&Fit&Data).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))as Global.
exact(Yce4 u mid h next hdr lv kd nd sp q rest(path_mapped _ _ _ _ M Global)Stack N Pu Member Low Fit(YbeA start u Y6t M Base eq_refl Global)Data Run a Region).
Qed.
End QaSV.

Module QaSW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgX QaRx QaS4 Qad Qae Qam QaD QaP.

Import QaS6 QaRv QaIk Qdl Qds.
Lemma Yce8 {F}(s:state 64 F)j n:
j<=n ->n<=2^32 ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->
eval s(Yc7j "nwd")=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I Nn;cbn[Yc7j loc eval];rewrite I,Nn;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold Ye5 in*;
change(INT_MIN 64)with 9223372036854775808 in*;change(2^32)with 4294967296 in Cap;
rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*;
repeat rewrite N.mod_small in*by lia.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64))), (N.ltb_spec j n);try reflexivity;lia.
Qed.

Theorem Yce9 {F}(s t:state 64 F)base hp j n:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n base+n*16<=w2n hp ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->
Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->n<=2^32 ->
Yccf s base n j(w2n hp) ->evaluate(YccM,s)=(None,t) ->
exists top,Yo t top/\w2n hp<=w2n top<=w2n Yz/\Yccf t base n n(w2n top) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j M H Cap Room Arr I Nn Le Bound Prefix Run.
change(evaluate(While(Yc7j "nwd")YccQ,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Yce8 s j n Le Bound I Nn)in Run.
destruct(j<?n)eqn:Cmp.
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;injection Run as<-;apply N.ltb_ge in Cmp;assert(j=n)by lia;subst j.
exists hp;split;[exact H|split;[lia|split;[exact Prefix|auto]]]. }
apply N.ltb_lt in Cmp;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YccQ,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ YccQ eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ycch(dec_clock s)z hp base j n M H Cap Room Arr I Cmp Prefix Step)as(Pz&G&Grow&Limit&Iz&Older).
set(next:=Yab hp(n2w 64))in*.
assert(Hz:Yo z next)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Nz:Ya z(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybk(strlit "nwd")YccQ eq_refl _ _ _ Step Logic.I);exact Nn).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1) (YQ _ _ _ _ Step M)Hz Limit ltac:(lia)Az Iz Nz ltac:(lia)Bound Pz Run)
as(top&Ht&Limits&Pt&Keys&Low).
exists top;split;[exact Ht|split;[lia|split;[exact Pt|split]]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a Old;exact(eq_trans(Low a Old)(Older a Old)).
Qed.
End QaSW.

Module QaSX.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgX QaRx QaS4 Qad Qae Qam QaD QaP.

Import QaS5 QaS6 QaRv QaIk Qdl Qds.

Theorem YceA {F}(s t:state 64 F)base hp j:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n base<=w2n hp ->j<=w2n hp ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->
evaluate(YccM,s)=(None,t) ->
exists top,Yo t top/\w2n hp<=w2n top<=w2n Yz/\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j M H Cap Low J Arr I Run.
change(evaluate(While(Yc7j "nwd")YccQ,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s(Yc7j "nwd"))as[[[w]| |]|];try discriminate Run.
destruct(negb _);[|injection Run as<-;exists hp;split;[exact H|split;[lia|auto]]].
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YccQ,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ YccQ eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Yccd(dec_clock s)z hp base(n2w j)M H Cap Arr I Step)
as(size&Size&G&Grow&Limit&Iz&_&_&Older).
rewrite word_add_n2w in Iz;rewrite word_mul_n2w in Older;fold(Ycce base j)in Older.
assert(Fit:w2n base+(j+1)*16<dimword 64)by(change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Yccg base(j+1)j ltac:(lia)Fit)as(A&B).
set(next:=Yab hp(n2w 64))in*.
assert(Hz:Yo z next)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;exact Arr).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1) (YQ _ _ _ _ Step M)Hz Limit ltac:(lia)ltac:(lia)Az Iz Run)
as(top&Ht&Limits&Keys&Before).
exists top;split;[exact Ht|split;[lia|split]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a Old;rewrite Before by exact Old;apply Older;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End QaSX.

Module QaSY.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgX QaRx QaS4 Qad Qae Qam QaD QaP QaS6 QaSW QaRv QQ7 Qab Qgo QaS Qaf QbD Qaa QcE QJ Qds Qay QgQ Qai QG6 Qfz QcX QaNl Qdy QaSX.
Theorem YceB {F}(s t:state 64 F)hdr wd ret:
mapped s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->
evaluate(YwE,s)=(Some(panSem.Return ret),t) ->
exists base top count u last,reached YwE s YLd u/\
evaluate(YLd,u)=(Some(panSem.Return ret),last) /\
eval s(Ykn(strlit "pl")56)=Some(ValWord count) /\
FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\Ya u(strlit "nwd")count/\Ya u(strlit "wr")wd/\
Yo u top/\w2n hdr<=w2n base<=w2n top/\w2n top<=w2n Yz/\
(Ycz s hdr ->Ycz u hdr).
Proof.
intros M Floor D Run.
destruct(YccO s t hdr wd ret M Floor D Run)as(n&base&hp&head&last&Hit&Phase&Val&I&Nn&W&Array&Hp&Low&Room&Cap&Table).
change(evaluate(Seq YccM YLd,head)=(Some(panSem.Return ret),last))in Phase.
destruct(Qay.Ydq YccM _ head last ret(fun x y v X=>YfQ YccM eq_refl x y _ X)Phase)as(u&Loop&Tail).
destruct(YceA head u base hp 0(path_mapped _ _ _ _ M Hit)Hp Cap ltac:(lia)ltac:(lia)Array I Loop)
as(top&Ht&TRange&Keys&Older).
exists base,top,n,u,last;split;[eapply reached_child;[exact Hit|apply seq_right_run;exact Loop]|split;[exact Tail|split;[exact Val|split]]].
- rewrite Keys by discriminate;exact Array.
- assert(Nu:Ya u(strlit "nwd")n)by(unfold Ya;rewrite(Ybk(strlit "nwd")YccM eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Wu:Ya u(strlit "wr")wd)by(unfold Ya;rewrite(Ybk(strlit "wr")YccM eq_refl _ _ _ Loop Logic.I);exact W).
split;[exact Nu|split;[exact Wu|split;[exact Ht|split;[lia|split;[lia|]]]]].
intro Tab;apply(Yp6 head u hdr hdr(Table Tab)(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Loop))|intros a _ H;apply Older;lia].
Qed.
End QaSY.

Module QaSZ.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ QaOH QgB QaNl QaK QaOI QaOJ Qmd Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy QaOQ QaRs QgQ QaRt QgW Qgo QfW Qgc Qfz QdR QeD Qae Qaw QcX QaRu QaRv QaRw QgX QaSY QaSV QaV.
Theorem YceC input ctxt s0 k s t hdr wd ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YwE s ->
YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->
evaluate(YwE,s)=(Some(panSem.Return ret),t) ->
exists u last,reached YwE s YJP u/\evaluate(YJP,u)=(Some(panSem.Return ret),last) /\
YaJ(w2n hdr)(globals u) /\(Ycz s hdr ->
(eval s(Ykn(strlit "pl")56)=Some(ValWord(n2w 0)) ->Ycz u hdr) /\
(forall lower,lower<=clock t ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->Yce6 start h hdr lower) ->Ycz u hdr)).
Proof.
intros D start At Floor W Low Fit E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YceB s t hdr wd ret(path_mapped _ _ _ _ M At)Floor W E)
as(base&top&n&b&last&Hit&Phase&Count&Arr&Nn&Wb&Hp&Before&Limit&Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "build_mpt_indexed")args)YJP b last ret eq_refl Phase)as(u&Call&Tail).
assert(Next:reached YwE s YJP u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(Ywc _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaJ(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(Ycc9 b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
intro Tab;specialize(Table Tab);split.
- intro Empty;rewrite Empty in Count;injection Count as<-.
exact(YccP b u(Var Global(strlit "wd_rlp_slices"))(Var Local(strlit "nwd"))(Var Local(strlit "wr"))wd hdr Mb Credit Table Nn Wb Low Fit Call).
- intros lower Cut Prior Saved Fill.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
eapply(YccA input ctxt s0 k entry mid hdr wd lower rv D Enter Prior Saved(fun h L=>Yce7 start h hdr lower M(Yae _ _ _ D)L Prior Saved(Fill h L))Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QaSZ.

Module QaSa.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO3 QaO2 QaO1 QaS6 Qae Qad QaS7 Qds QaO0 QaNz.
Theorem YceD {F}(s t:state 64 F)base hp j n:
mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->
n<=j<=5 ->Yo s hp ->w2n hp<=w2n Yz ->w2n base+80<=w2n hp ->
Ycci s base n(w2n hp) ->evaluate(YcUp,s)=(None,t) ->
exists top count,count<=5/\Ya t(strlit "arr")base/\Ya t(strlit "n")(n2w count) /\Yo t top/\
w2n hp<=w2n top<=w2n Yz/\Ycci t base count(w2n top) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j n;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j n M Arr I Nn B H Cap Room Prefix Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 5)):exp 64).
change(evaluate(While g YcUq,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On.
2:{ injection Run as<-;exists hp,n;split;[lia|split;[exact Arr|split;[exact Nn|split;[exact H|split;[lia|split;[exact Prefix|auto]]]]]]. }
assert(Lt:j<5).
{ destruct(N.eq_dec j 5)as[->|Ne];[|lia].
unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as<-;discriminate On. }
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YcUq,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ YcUq eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Yccj(dec_clock s)z base hp n M Arr Nn ltac:(lia)H Cap Room Prefix Step)
as(next&c&Len&Nz&Pz&Hz&Lz&Keys&Older).
pose proof(YoX(strlit "i")YcUq 1(proj2 request_counter_checks)(dec_clock s)(n2w j)I)as Iz.
rewrite Step in Iz;change(Ya z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
pose proof(YoX(strlit "arr")YcUq 0 eq_refl(dec_clock s)base Arr)as Az.
rewrite Step in Az;change(Ya z(strlit "arr")(base+n2w 0)%w)in Az;rewrite(proj1 WORD_ADD_0)in Az.
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1)c(YQ _ _ _ _ Step M)Az Iz Nz ltac:(lia)Hz ltac:(lia)ltac:(lia)Pz Run)
as(top&count&Bound&At_&Nt&Ht&Range&Pt&Kg&L).
exists top,count;split;[exact Bound|split;[exact At_|split;[exact Nt|split;[exact Ht|split;[lia|split;[exact Pt|split]]]]]].
- intros key K;exact(eq_trans(Kg key K)(Keys key K)).
- intros a Low;exact(eq_trans(L a Low)(Older a Low)).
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO0 QaS2 Qae Qad QaZ QaD QaP Qds Qay QaDb QnG QbK QaSa QaS7.
Theorem YceE {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_encode_execution_requests,s)=(Some(panSem.Return ret),t) ->
exists n top,n<=5/\ret=panSem.RStruct[ValWord hp;ValWord(n2w n)] /\Yo t top/\w2n hp+80<=w2n top<=w2n Yz/\ Ycci t hp n(w2n top) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap E.
destruct(YccZ s t(strlit "arr") (Panop Mul[Const(n2w 5);Const(n2w 16)])YcUo 80 hp ret M H Cap
ltac:(vm_compute;reflexivity)eq_refl E)as(b&last&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(z&f& [= <-] &Body2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body2)as(z&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qay.Ydq YcUp _ head fin ret(fun x y v X=>YfQ YcUp eq_refl x y _ X)Phase)as(u&Loop&Ret).
assert(N0:Ya head(strlit "n")(n2w 0))by reflexivity.
assert(A0:Ya head(strlit "arr")hp).
{ unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;reflexivity. }
assert(Prefix:Ycci head hp 0(w2n(Yab hp(n2w 80))))by(intros a Lt;lia).
destruct(YceD head u hp(Yab hp(n2w 80))0 0 Mb A0 eq_refl N0 ltac:(lia)Hb Limit Room Prefix Loop)
as(top&n&Bound&A&Nu&Hu&Bounds&Pu&Keys&Older).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval OPT_MMAP]in Ret;rewrite A,Nu in Ret;injection Ret as<- <-.
exists n,top;split;[exact Bound|split;[reflexivity|split;[unfold Yo;rewrite Gt;exact Hu|split;[lia|split]]]].
- unfold Ycci;rewrite Mt;exact Pu.
- split.
+intros key K;rewrite Gt;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Keys by exact K;
change(FLOOKUP(globals b)key=FLOOKUP(globals s)key);rewrite Gb,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
+intros a Low;rewrite Mt;change(memory u a=memory s a);rewrite Older by exact Low;exact(f_equal(fun m=>m a)Mem).
Qed.
End QaSb.

Module QaSc.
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

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qaw QaOH QgB QaNl QaK QaOI QaOJ Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy QaRs QgQ QaRt QgW Qgo QfW Qgc Qfz QdR QeD QaSV QgX QaSZ QaV QaSb QaS7.
Definition after_request_encoding:=match YJP with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YceF {F}(s t:state 64 F)hdr ret:
mapped s ->YaJ(w2n hdr)(globals s) ->evaluate(YJP,s)=(Some(panSem.Return ret),t) ->
exists base top n u last,reached YJP s after_request_encoding u/\
evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5/\
FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\
Yo u top/\w2n hdr<=w2n base/\w2n base+80<=w2n top<=w2n Yz/\Ycci u base n(w2n top) /\
(forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
(Ycz s hdr ->Ycz u hdr).
Proof.
intros M(base&Hp&Low&Limit)E.
destruct(YrX _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YceE en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros T;apply(Yp6 s u hdr hdr T(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Call))|intros a _ B;apply Older;lia].
Qed.
End QaSc.

Module QgY.
Import QQ7 QaSF.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QRY QaSK QaSc QgQ QdR QaN QfX Qax QJ QaNp Qhe Qhg QgW QY Qg8.
Example header_payload_slot_checked:byte_spine_slot YccD(strlit "pl")YcU2=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YceG {F}(s pre:state 64 F)si pl:
mapped s ->Ya s(strlit "si")si ->memory s si=Word pl ->reached Yf0 s indexed_transactions pre ->
Ya pre(strlit "pl")pl.
Proof.
intros M Si Obj Site;destruct header_trie_single_site as(Closed&Spine).
pose proof(YTQ YccD YccG Closed Yf0 Spine s pre indexed_transactions(proj1 M)Site eq_refl)as Path.
change(caller_path YccD indexed_transactions pre(Dec(strlit "pl")One(Ykn(strlit "si")0)YcU2)s)in Path.
inversion Path;subst.
lazymatch goal with Read:eval _ _=Some ?v,Tail:caller_path _ _ _ _ _|- _=>
destruct(Yg0 _ _ _ Read)as(w& ->);destruct(YKK _ _ _ _ Read)as(x&X&W);
unfold Ya in X,Si;rewrite Si in X;injection X as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<-;
unfold Ya;rewrite(Ycdd _ _ _ _ _ _ Tail header_payload_slot_checked);reflexivity end.
Qed.
End QgY.

Module Qgz.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP.

Import Parameters SourceSemantics.
Import Qau Qaj QdE QaKn QaO4 QcE Qj9 QJ QG QDg Qan.
Local Opaque guestAst.
Definition YxG {F}(start:state 64 F)(hdr arr:word64):=
w2n hdr<=w2n arr \/forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Theorem YceH input ctxt s0 k row hdr arr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yin row ->Ycz row hdr ->YxG start hdr arr ->
exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr.
Proof.
intros D start M Base At(bs&tab&Bs&_&_&B&T&_) [Before|Before].
- destruct(YcV8 input ctxt s0 k row D At)as(key&b&K&G&Low);rewrite Bs in G;injection G as<-.
exists key;split;[exact K|lia].
- destruct(YcHU start row Yin M Base eq_refl At)as(key&K&G&_).
exists key;split;[exact G|exact(Before key K)].
Qed.
End Qgz.

Module QaSd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr Qot.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qav QnG QaDb QaS QbK QQ QJ QaSL Qyg Qo1 Qxp Qds QaB Qfo.
Definition fill_encoding_loop:=match YLs with Seq p _=>p|_=>panLang.Skip end.
Import Qo7.
End QaSd.

Module QaSe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr Qot.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QaSL Qyg Qo1 Qxp Qds QaB Qfo QnG QvU QaS QQ Qaa QaSM Qav QG6 QG Qad Qo7 Qrd QaSd.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP.
Import alignment.
Import Parameters SourceSemantics.
Import QfD QyM QaO Qoc QaKF QaCu Qcb Qo4.
Definition YceI(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=fun a=>exists n,live n/\a=(n+n2w 16)%w;holds:=fun m=>forall n,live n ->
aligned 3 n/\ordinaryDomain(n+n2w 16)%w/\w2n(theWord(m(n+n2w 16)%w))<=heapEnd|}.
intros m m' W H n In;destruct(H n In)as(Al&D&Size);split;[exact Al|split;[exact D|rewrite W;[exact Size|exists n;auto]]].
Defined.
Lemma YoT k:32<=Ydl k.
Proof. destruct k;cbn[Ydl];lia. Qed.
Theorem YceJ {F}(s:state 64 F)h hp kinds live node:
mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yz ->(forall n,live n ->w2n h+16<=w2n n) ->
Yj6(w2n hp)live kinds ->holds(Ylz kinds live)(memory s) ->
holds(Y4g h kinds live)(memory s) ->holds(YceI live)(memory s) ->
live node ->kinds node=branch_block ->(forall i,i<16 ->Ynf(memory s)node i<>node) ->
Yb4 s Yc8 Yc7 YG ->
YbKC s node hp Yc8 Yc7.
Proof.
intros M Low Cap High(Fit&Apart)Graph Values Cache In K NotSelf(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edges);rewrite K in Tag,Edges;cbn[YHq]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w/\ordinaryDomain(node+n2w 168)%w/\YtK h(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_&_&Length&Value).
assert(Geo:forall c,live c ->32<=Ydl(kinds c) /\w2n c+Ydl(kinds c)<=w2n hp/\w2n h+16<=w2n c)
by(intros c H;auto using YoT).
destruct(Geo node In)as(_&Size&Above);rewrite K in Size;cbn[Ydl]in Size.
pose proof(Cache node In)as(Al&_).
apply(YcDG s(fun c=>live c/\c<>node)node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom&VL&VH);split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|left;lia]]].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+intros c(Ic&Ne);destruct(Geo c Ic)as(Min&FitC&Hi);destruct(Cache c Ic)as(_&Dom&Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_&_&VH);left;lia.
+intros c d(Ic&_) (Id&_);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold Ybe6;lia].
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP.
Import alignment.
Import Parameters SourceSemantics.
Import QaSf QfD QyM QaO Qa9G QaDQ Qcb Qo4 QB7.
Theorem YceK {F}(s:state 64 F)(h hp:word64)kinds live node child:
mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yz ->(forall n,live n ->w2n h+16<=w2n n) ->
Yj6(w2n hp)live kinds ->holds(Ylz kinds live)(memory s) ->holds(YceI live)(memory s) ->
live node ->kinds node=extension_block ->memory s(node+n2w 48)%w=Word child ->child<>n2w 0 ->child<>node ->
Yb4 s Yc8 Yc7 YG ->
YbK5 s node hp Yc8 Yc7.
Proof.
intros M Low Cap High(Fit&Apart)Graph Cache In K Ptr Non Ne(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edge);rewrite K in Tag,Edge;cbn[YHq]in Edge;rewrite Ptr in Edge.
assert(Ic:live child)by(destruct Edge as[Z|I];[contradiction|exact I]).
destruct(Cache node In)as(Al&_);destruct(Cache child Ic)as(_&Dom&Len).
assert(T:memory s node=Word(n2w 2))by(destruct(memory s node)as[w];change(w=n2w 2)in Tag;rewrite Tag;reflexivity).
pose proof(Fit node In)as Fn;rewrite K in Fn;cbn[Ydl]in Fn.
pose proof(Fit child Ic)as Fc;pose proof(YoT(kinds child))as Min;pose proof(High node In)as N;pose proof(High child Ic)as Ch.
apply(YbhU s node child hp Yc8 Yc7).
- unfold YbhT;split;[exact Cap|split;[exact Fn|split;[lia|split]]].
+destruct(Apart child node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X].
+repeat split;try assumption;lia.
- exact T.
- exact Ptr.
- rewrite(proj2 M);apply Y7f.
+rewrite Yq by(pose proof(w2n_lt hp);lia);change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia.
+rewrite Yq by(pose proof(w2n_lt hp);lia);change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Cap;lia.
+apply aligned_iff;rewrite Yq by(pose proof(w2n_lt hp);lia);apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+48)mod 8=0);lia.
- exact Dom.
- exact Len.
Qed.
End QaSg.
