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
Module QaR1.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaLR Qa7A QaLQ Qa7T Qfu QaME QaQ2 QaPW.
Theorem Yca7 {F}(start s t:state 64 F)h hp live kinds nib pl child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y3u s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib pl ->live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->evaluate(Y3u,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YGD s t h hp live kinds r k.
Proof.
intros M B At Pool Buf Valid X Y Z E.
let p:=eval hnf in Y3u in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YGD s t h hp live kinds r k).
{ intro R;destruct(Yl7 s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exists child,(kinds child);split;[reflexivity|exists hp,live,kinds;split;[exact Pool|split;[exact Valid|auto 6]]] . }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb8q s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
destruct(YcYN start s t h hp live kinds _ _ _ nib pl child ret M B Side Pool Buf(or_intror Valid)X Y Z Tail)as(R&P);exists hp,extension_block;auto.
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
End QaR1.
Module QaR2.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaME QaLS QaLR QcX QaMF QaR1 QaPW.
Theorem Yca8 {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJ6 s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds ek el ->Ye2 s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->evaluate(YcJ6,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YGD s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 E.
let p:=eval hnf in YcJ6 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y3u,s)=(Some(panSem.Return ret),t))in E.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(Yg4 _ _ _ P)as(oldp& ->);destruct(Yg4 _ _ _ Sz)as(oldsz& ->).
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcKe en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcKm s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:YcKe en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcKm s h hp live kinds rk rl pl Incoming B2)]]]]. }
destruct(YcKh start en z h hp live kinds val M B Enter Pool F1 F2 Run)as(-> &next&more&ks&Post&Live&ChildKind&Grow&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
destruct(Yca7 start after u h next more ks ek pl hp ret M B Site Post(Keep ek pl(YcKl s h hp live kinds ek el pl Old B1))Live X Y Z End)as(r&k&R&nh&final&tags&Pf&Member&Kr&Grow2&Keep2).
exists r,k;split;[exact R|exists nh,final,tags;split;[exact Pf|split;[exact Member|split;[exact Kr|split]]]].
- intros n In;destruct(Grow n In)as(V1&K1);destruct(Grow2 n V1)as(V2&K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End QaR2.
Module QaR3.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaR2 QaPW.
Theorem Yca9 {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y7S s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds ek el ->Ye2 s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Y7S,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YGD s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL E.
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
destruct(YVR s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&K).
assert(Params:Ya after(strlit "ek")ek/\Ya after(strlit "el")el/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Params as(X&Y&U&V0&Z&P0&L0).
destruct(Yca8 start after u h hp live kinds ek el rk rl pl ptr size ret M B Site(P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 End)as(r&kind&R&nh&more&ks&Pf&In&Kind&Grow&Keep).
exists r,kind;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]]]].
Qed.
End QaR3.
Module QaR4.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM6 QaG Qw0 QaM4.
Theorem YcaA {F}(s t:state 64 F)h hp live kinds node offsets p outcome:Yd3 s h hp live kinds ->live node ->
(forall off,List.In off offsets ->off+8<=Ydr(kinds node) /\(Yuo(kinds node) ->off<>32/\off<>40)) ->evaluate(p,s)=(outcome,t) ->globals t=globals s ->holds(YlK kinds live)(memory t) ->YvQ(YcKR node offsets)(memory s)(memory t) ->Yd3 t h hp live kinds/\forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l.
Proof.
intros(out&dst&sec&P&O&D&Room&Low&Idx&Above&Sec&Blocks&Graph&Paths&Keys)In Off Run G Post W.
pose proof(w2n_lt hp)as Lim.
assert(InNode:forall a,YcKR node offsets a ->Yv2 live kinds a).
{ intros a(i&I& ->);destruct(Off i I)as(Size&Safe);exact(proj1(YcJa live kinds(w2n hp)node i ltac:(lia)Blocks In Size Safe)). }
split.
- destruct(YcKS s t(w2n hp)(w2n h+16)kinds live node offsets p outcome ltac:(lia)Blocks In Off Paths Keys Run W)as(New&High).
exists out,dst,sec;rewrite G;split;[exact P|split;[exact O|split;[exact D|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj New High)))].
rewrite W;[exact Sec|intro Touch;destruct(InNode _ Touch)as(x&Ix&Le&_);specialize(Above x Ix);rewrite Yq in Le by lia;lia].
- intros k l((Slice&Disj) &Lower);split;[split;[|exact Disj]|exact Lower].
destruct Slice as[Zero|Data];[left;exact Zero|right].
apply(YcF2 s t p outcome k l(w2n hp)(YcKR node offsets)Run Data W);intros a Byte Touch;exact(Disj a Byte(InNode a Touch)).
Qed.
End QaR4.
Module QaR5.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Qoi Qzl QjP QaY Qfu QaB QaKz Qql Qaw QaC QaL2 QsA Q6q QaM6 QaR4 QaPW QPG.
Theorem YcaB {F}(s t:state 64 F)h hp live kinds n ptr len ret:code s=Yh ->Yd3 s h hp live kinds ->live n ->kinds n=leaf_block ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YVk,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\YGD s t h hp live kinds n leaf_block.
Proof.
intros C Pool In K Nd P L E;pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Ydr]in Fit.
destruct(YcI9 s t(w2n hp)kinds live n ptr len ret C ltac:(lia)Blocks In K Graph Nd P L E)as(R&G&Post).
destruct(YcIA s t n ptr len ret C Nd P L E)as(_&_&Frame).
assert(Offs:forall off,List.In off[48;56] ->off+8<=Ydr(kinds n) /\(Q1H.Yuo(kinds n) ->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:QaP.YvQ(YcKR n[48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(YcaA s t h hp live kinds n[48;56]YVk _ Pool In Offs E G Post W)as(Pt&Keep).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact In|split;[exact K|auto]]]].
Qed.
End QaR5.
Module QaR6.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaL2 QaMM Qyk QaMN QsA Qw0 QaR3 QaR5 QaPW.
Theorem YcaC {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn__insert_into_leaf)s ->Yd3 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ye2 s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Yi guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YGD s t h hp live kinds r k.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&Paths&High).
pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w)as[ek]eqn:K;destruct(memory s(node+n2w 40)%w)as[el]eqn:L.
assert(Path:Yuo(kinds node))by(left;exact Kind).
assert(Old:Ye2 s h hp live kinds ek el)by(split;[eapply YcJh;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(Yzj s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(Yzj a node 40 el v Na L A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&P&Ln).
change(evaluate(Seq YVk Y7S,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YVk Y7S)en)in Site.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YVk,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-;exists node,leaf_block;exact(YcaB en mid h hp live kinds node ptr size ret C Pool In Kind Nd P Ln Probe).
- destruct(YcL5 en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
destruct(YVR en mid h hp live kinds Mem G D BE)as(PoolAfter&KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Args:Ya mid(strlit "ek")ek/\Ya mid(strlit "el")el/\Ya mid(strlit "rk")rk/\Ya mid(strlit "rl")rl/\Ya mid(strlit "vptr")ptr/\Ya mid(strlit "vlen")size)by(unfold Ya;rewrite Loc;auto 7).
destruct Args as(X1&Y1&X2&Y2&V1&V2).
destruct(Yca9 start mid z h hp live kinds ek el rk rl ptr size ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 Run)as(r&tag&R&nh&more&ks&Pf&Member&Kr&Grow&Keep).
exists r,tag;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]]]].
Qed.
End QaR6.
Module QaR7.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaL2 QaMM Qyk QaMN QsA Qw0 QaMO QaM7 QPV Qfv Qa6G QNp Qqo QaM6 QaR6 QaPW QaMP.
Lemma YcaD {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size:let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Yd3 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ye2 s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->evaluate(call,s)=(None,t) ->exists r tag,Ya t dst r/\YGD s t h hp live kinds r tag.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL E.
destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&L&Run& ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply YET;exact E]]]. }
unfold args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "node")))with(FLOOKUP(locals s)(strlit "node"))in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(Yi guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd&K&Ln&P&Sz).
destruct(YcaC start en z h hp live kinds node rk rl ptr size v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Run)as(r&tag& -> &Post).
exists r,tag;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Post].
Qed.
Theorem YcaE {F}(start s t:state 64 F)h hp live kinds node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yta s ->Yd3 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ye2 s h hp live kinds(key+level)%w(len-level)%w ->Ynx s key len level ptr size ->evaluate(Yta,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\YGD s t h hp live kinds r tag/\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yta in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(YnW _ _ _ _ G)in E;destruct(Yyq _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yzj s node 0(n2w 1)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya3 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcGJ en x(n2w 1)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya3 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YcL7 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yr8 _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test))as Call.
assert(Args:Ynx u key len level ptr size).
{ unfold Ynx,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk&Ul&Ue&Uv&Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
destruct(YcaD start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Choice)as(r&tag&R&nh&more&ks&Pf&Member&KindR&Grow&Bf).
exists r,tag;split;[apply YcI;[discriminate|exact R]|split].
{ exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]. }
intros k w Kr Kk H;apply YcI;[congruence|].
destruct(Yrh _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&fin&_&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QaR7.
Module QaR8.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QPV QaLY QaLX QaQi QaQj QaMP QcE QaMH QPG Qzl Qw0 QaQv QaQl QaQw QaQz QaPW QaLy Q6q QaR0 QaR7 QaP7 QaMF.
Theorem YcaF {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yec s ->Yd3 s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Y98 live kinds slot ->Ye2 s h hp live kinds key len ->Ynx s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yec,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\path_returned_root t h root/\YcA t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(Yyq _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya3 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya3 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcY _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Ynx en key len level ptr size)by(unfold en,Ynx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(YcKm s h hp live kinds key len level Buf Bound)as Suffix.
destruct(YcaE start en z h hp live kinds node key len level ptr size M Base Site Pool Member Kind Nz Nd Suffix Args Choice)as(r&tag&R& (nh&more&ks&Pz&Fresh&_&Grow&_) &Loc).
pose proof(YcWl start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YP _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(YcZx z fin h nh more ks hdr slot r C Pz Tz Low(Yca5 _ _ _ _ _ Grow Parent)(or_intror Fresh)Sl R Tail)as(Pf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybi(strlit "go")YZF eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply YcI;[discriminate|]);exact Done|split;[repeat(apply YcI;[discriminate|]);exact(Result _ Rs)|split;[apply Y59;exists nh,more,ks;exact(conj Pf(or_intror(proj1(Grow root In))))|exact Tf]]].
Qed.
End QaR8.
Module QaR9.
Import QaO9 Qch.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qa7V QPV QaPT Qk8.
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQC QaQU QaQB Qlb QaQv QaQl QaQj Qa6H QaFm QaR0.
Definition insertion_parent(live:word 64->Prop)(kinds:word 64->trie_block_kind)(root slot:word 64):=slot=n2w 0 \/(live root/\Y98 live kinds slot).
Lemma YcaG live kinds more ks root slot:
(forall n,live n ->more n/\ks n=kinds n) ->insertion_parent live kinds root slot ->insertion_parent more ks root slot.
Proof. intros Grow[Z|(In&S)];[left;exact Z|right;split;[exact(proj1(Grow root In))|eapply Yca5;eassumption]]. Qed.
Theorem YcaH(track:bool) {F}(s t:state 64 F)h hp live kinds hdr root slot r:code s=Yh ->Yd3 s h hp live kinds ->(Ym3 track)s hdr ->w2n hdr<=w2n h ->insertion_parent live kinds root slot ->live r ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Ya s(strlit "r")r ->evaluate(YZF,s)=(None,t) ->exists pub,live pub/\Ya t(strlit "result")pub/\Yd3 t h hp live kinds/\(Ym3 track)t hdr/\
(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\
(memory s slot=panSem.Word r \/slot=n2w 0 ->forall a,memory t a=memory s a) /\
forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next/\Ya t(strlit "node")child.
Proof.
intros C Pool T Low[->|(In&Par)]Live Sl R0 R E.
- destruct(YcZD s t r C Sl R E)as(Res&Mem&Gl&Sel);pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_).
destruct(YVR s t h hp live kinds Mem Gl D BE)as(Pt&Bt).
exists r;split;[exact Live|split;[exact Res|split;[exact(Pt Pool)|split;[apply((YcVF track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Bt|split;[intros;rewrite Mem;reflexivity|exact Sel]]]]]].
- destruct((YcZw track)s t h hp live kinds hdr slot r C Pool T Low Par(or_intror Live)Sl R E)as(Pt&Tt&Buf&Root&Cell&Away&Sel).
exists root;split;[exact In|split;[exact(Root _ R0)|split;[exact Pt|split;[exact Tt|split;[exact Buf|split;[|exact Sel]]]]]].
intros[Before|Zero]a;[destruct(decide(a=slot))as[->|Ne];[congruence|exact(Away _ Ne)]|].
unfold Y4J in*;subst slot;pose proof E as Run;rewrite insertion_tail_shape in Run;destruct(Ya3 _ _ _ _ Run)as(u&Put&Rot).
unfold Y4J in Put;pose proof(branch_guard s _(n2w 0)(n2w 0)Sl)as G;rewrite(Yr8 _ _ _ _ G)in Put;rewrite(YOq _ _ _ _ _ R Put)in Rot;rewrite(Ybtm _ _ Rot);reflexivity.
Qed.
Definition YcaI {F} := @YcaH true F.
End QaR9.
Module QaRA.
Import QaO9 Qch.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qa7V QPV QaPT Qk8.
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQC QaQU QaQB Qlb QaFn QaLU QaLc QaLa Qah QcD Qa6K QaQl.
Theorem YcaJ(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node:code s=Yh ->Yd3 s h hp live kinds ->(Ym3 track)s hdr ->live node ->kinds node=extension_block ->Ya s(strlit "node")node ->evaluate(Yb0y,s)=(None,t) ->let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in
Yd3 t h hp live kinds/\(Ym3 track)t hdr/\(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\
Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\
YgI live child/\Y98 live kinds slot/\memory t=memory s/\globals t=globals s.
Proof.
intros C Pool T In Kind N E slot child.
pose proof E as Setup;rewrite(proj1 checked_child_setups)in Setup.
destruct(YcJ9 false _ s t node slot N(Ybe s _ node(n2w 48)N)Setup)as(S&V).
destruct(Ybts false _ s t node N Setup)as(Mem&R&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj2(Graph node In))as Ch;rewrite Kind in Ch.
pose proof(Yf7 no_reads(@Yhb F)Yb0y eq_refl s t None C E)as Obs;pose proof(f_equal snd Obs:globals t=globals s)as Gl.
pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_);destruct(YVR s t h hp live kinds Mem Gl D BE)as(P&Buf).
split;[exact(P Pool)|split;[apply((YcVF track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Buf|split;[exact R|split;[exact(YcJN s t E)|split;[exact S|split;[exact V|split;[exact Ch|split;[exists node;split;[exact In|left;auto]|exact(conj Mem Gl)]]]]]]]]].
Qed.
Definition YcaK {F} := @YcaJ true F.
End QaRA.
Module QaRB.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QZo.
Import QaLa QaLb QaLc QC6 Qak.
Import asm.
Import QaLd QH2 Qyk QVf QzY QWH QaLe QaPR QaM9 QaPW QcE Qdr QPG Qzl.
Definition YcaL {F}(start:state 64 F)h hdr:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,reached QG.entry_call start YcJP s ->Yd3 s h hp live kinds ->live br ->kinds br=branch_block ->YgI live child ->Ye2 s h hp live kinds seg sl ->Ye2 s h hp live kinds rk rl ->YcA s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(YcJP,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\YGD s t h hp live kinds br branch_block/\YcA t hdr.
Theorem YcaM {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->YcaL start h hdr ->reached QG.entry_call start YcJO s ->Yd3 s h hp live kinds ->live node ->kinds node=extension_block ->Ye2 s h hp live kinds rk rl ->YcA s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(YcJO,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YGD s t h hp live kinds hp branch_block/\YcA t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(x&last&Read&_&At1&Run1& ->).
pose proof(Yzj s node 32 seg x N Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1)as(y&end2&Read2&_&At2&Run2& ->).
pose proof(Yzj a node 40 sl y Na Size Read2)as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
assert(Nb:Ya b(strlit "node")node)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2)as(z&end3&Read3&_&At3&Run3& ->).
destruct(memory s(node+n2w 48)%w)as[child]eqn:Cell;pose proof(Yzj b node 48 child z Nb Cell Read3)as ->.
set(c:=set_var(strlit "child")(ValWord child)b)in*.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At3 Run3)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&Shape&Site&Tail& ->).
assert(D:FLOOKUP Yh(strlit "node_new_branch")=Some([],(Yi guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
pose proof(YP _ _(proj1 M)_ _ At3)as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&H0&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YTY start en(Yi guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(YaGn en u hp val Code H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tu:YcA u hdr)by(apply(Yqk en u hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(YcKV start en u h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")hp/\Ya after(strlit "child")child/\Ya after(strlit "seg")seg/\Ya after(strlit "sl")sl/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size).
{ unfold after,c,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br&Ch&Se&Sl&K&L&Pf&Pt&Sz).
pose proof(YcXI s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(YgI live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(YgI live child)in Edge.
destruct(YcXQ en u h hp live kinds _ branch_block Pool New Keep)as(nh&more&ks&Pu&BrLive&BrKind&Grow&Preserve).
assert(NewChild:YgI more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct(Suffix after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Tail)as(R& (endhp&finlive&finks&Pfin&Mem&Rkind&Grow2&Last) &Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Mem|split;[exact Rkind|split]]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2&K2);destruct(Grow2 n V2)as(V3&K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End QaRB.
Module QaRC.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QZo.
Import QaLa QaLb QaPW QaQ1 QaOE Qzl QPG QcE.
Theorem YcaN {F}(start s t:state 64 F)h hp live kinds hdr seg pl br:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJM s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds seg pl ->live br ->YcA s hdr ->w2n hdr<=w2n h ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->evaluate(YcJM,s)=(None,t) ->exists r k,Ya t(strlit "r")r/\YGD s t h hp live kinds r k/\YcA t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br E.
let p:=eval hnf in YcJM in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no)end.
change(evaluate(If test alloc direct,s)=(None,t))in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s test)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G))as Side.
destruct(negb _)eqn:T in Choice,Side.
- destruct(Yrh _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Enter:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YET;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Se,Pl,Br in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yi guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")seg/\Ya en(strlit "nlen")pl/\Ya en(strlit "child")br).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N&L&C).
pose proof(YcVO start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(YcYL start en z h hp live kinds seg pl br v M B Enter Pool Buf N L C(or_intror In)Run)as(-> &Pz&Keep).
exists hp,extension_block;split;[reflexivity|split;[apply(YcXQ s _ h hp live kinds _ extension_block Pool Pz);exact Keep|exact Tz]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t))in Choice.
rewrite(YOq _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[exists hp,live,kinds;auto 8|exact Tab]].
Qed.
End QaRC.
Module QaRD.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QZo.
Import QaLa QaLb QaLc QC6 Qak.
Import asm.
Import QaLd QaRB QaRC QaPW QaMF QaPR QPG QcE Qzl.
Theorem YcaO {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size:mapped start ->base_addr start=n2w sourceBase ->YcaL start h hdr ->reached QG.entry_call start YcJI s ->Yd3 s h hp live kinds ->live node ->kinds node=extension_block ->Ye2 s h hp live kinds key len ->YcA s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->evaluate(YcJI,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\YGD s t h hp live kinds r tag/\YcA t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining E.
let p:=eval hnf in YcJI in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es YcJM,s)=(None,t))in E.
pose proof(YIk _ _ _ _ _ s t E)as Tick.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&fin&Args&Look&Run&Wrap& ->).
assert(Call:QJ.entry_call s(strlit "_split_extension")es pc ls rt)by(exists vs;auto).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(YcJO,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "node")node/\Ya en(strlit "rk")(key+level)%w/\Ya en(strlit "rl")(len-level)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size/\Ya en(strlit "pl")pl).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd&Rk&Rl&Pt&Sz&Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct(YcaM start en z h hp live kinds hdr node(key+level)%w(len-level)%w seg sl pl ptr size v M B Suffix Site Pool In Kind(YcKm s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Run)as(-> & (nh&more&ks&Pz&BrIn&BrK&Grow&Keep) &Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(End:reached QG.entry_call start YcJM after)by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW&PlW&BrW);pose proof(YcXI s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct(YcaN start after fin h nh more ks hdr seg pl hp M B End Pz(Keep _ _(YcKl s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Wrap)as(r&tag&R& (endhp&final&tags&Pfin&Mem&Kr&G2&K2) &Tfin).
exists r,tag;split;[apply YcI;[discriminate|exact R]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Mem|split;[exact Kr|split]]]|exact Tfin]].
- intros n Hit;destruct(Grow n Hit)as(A1&Eq);destruct(G2 n A1)as(A2&Eq2);split;[exact A2|congruence].
- intros a l Data;exact(K2 _ _(Keep _ _ Data)).
Qed.
End QaRD.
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
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl QY Qiv QXB QXj Qme QKc Q3y.
Import Qlh QeW QcC.
Import QoX Qbm Qeb QaB.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qof QYq QuP.
Local Abbreviation optional_tail:=(YmT(Yi guestFn_get_account_optional)).
Local Abbreviation pre:=(Yi guestFn_get_pre_state_account_optional).
End QaRE.
Module QaRF.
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
Import Qgh Qdy.
Theorem YcaP {F}(s t:state 64 F)owner hp src frontier dst stop size stride later name key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n dst ->w2n stop<=w2n hp<=w2n Yz ->record_offset later+8<=72 ->Yan s owner 8 src ->YHB s frontier src size stride ->YkF size ->w2n src+88<=w2n frontier ->YAF s owner dst stop later ->Ya s(strlit name)key ->evaluate(YdZ 8 name,s)=(None,t) ->YAF t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff Slot Live Width Sh(Field&Dh&Later)Key Mark.
destruct(Ylk s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YHB(Yl s)frontier src size stride)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->forall a,YB base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yblg en fin src ks ns ord pos size stride cap next hp key(n2w 1)rv base bytes Me Hp ltac:(lia) (proj2 Bound)ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- right;split;[exact Width|split;[exact Ready|repeat split;intros;lia]].
- unfold YnJ,YV;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
destruct Field as(D&WordAt);split.
- split;[rewrite Dom;exact D|]. unfold Yj;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+exact WordAt.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(YNJ s t stop stop dst _ _ _ Later(N.le_refl _)Dom).
intros off Small;unfold Yj;apply(Frame dst 88);try lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaRF.
Module Qvb.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF.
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
Import Qdn QfU Qgj Qgh Qg8 Qdi Qjf QCg Qdy.
Local Lemma YcaQ {F}(s t:state 64 F)owner hp src frontier row name key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp<=w2n Yz ->record_offset row+8<=72 ->YAF s owner src frontier row ->Ya s(strlit name)key ->evaluate(YdZ(record_offset row)name,s)=(None,t) ->globals t=globals s/\Yan t owner(record_offset row)src/\
YHB t frontier src(record_key_size row)(record_stride row).
Proof.
intros M G H Floor Before Lim Off(Slot&Bound&Initial)Key Mark.
destruct(Ylk s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YzE(Yl s)frontier src(record_key_size row)(record_stride row)Yz8)in Initial;rewrite<-Entry in Initial.
destruct Initial as(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(YbWi en fin src(n2w 1) (record_key_size row)(record_stride row)ks ns ord(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl&Ready).
split;[change(globals(Yl t)=globals(Yl s));rewrite Exit,<-Entry;exact Gl|split].
- destruct Slot as(D&Field);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Mark));exact D|].
unfold Yj in*;rewrite<-Field.
change(memory(Yl t)(owner+n2w(record_offset row))%w=memory(Yl s)(owner+n2w(record_offset row))%w);rewrite Exit,<-Entry.
refine(Yblg en fin src ks ns ord(n2w 0) (record_key_size row)(record_stride row)cap(n2w 1)hp key(n2w 1)rv owner 72 Me Hp ltac:(lia) (proj2 Lim)ltac:(unfold cap;lia)T K V _ Floor ltac:(lia)ltac:(lia)_ Call _ _).
+left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
+unfold YnJ,YV;pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_);repeat split;lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split.
+change(YvL(Yl t)src ks ns ord(record_key_size row)(record_stride row)cap(n2w 1)(n2w 2)).
rewrite Exit;exact(YbcW fin src ks ns ord(record_key_size row)(record_stride row)cap ltac:(unfold cap;lia)Ready).
+change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in*;repeat split;assumption||lia.
Qed.
Local Lemma YcaR {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc2.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->exists owner hp src frontier,mapped after/\ 88<=w2n owner/\ w2n owner+72<=w2n src/\ w2n src+88<=w2n frontier/\ w2n hp<=w2n Yz/\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\Yo after hp/\
Yan after owner 8 src/\YHB after frontier src 20 24/\
forall later,List.In later(List.tl tx_rows) ->record_offset later+8<=72 ->exists tab stop,YAF after owner tab stop later/\w2n frontier<=w2n tab/\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YNM start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yab owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(YcaQ mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(YQ _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold Yo;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(YcR1 _ _ _ _ _ later Member More)as(tab&stop&Gap&Dst&Bound).
destruct(YcPn mark after owner hp src frontier tab stop(Build_record_table 8 20 24 32)later "addr" target
Map G H Low ltac:(lia)Gap(conj Bound(proj2 Limit))Off Src Dst Key Mark)as(_&Later).
exists tab,stop;auto.
Qed.
End Qvb.
Module QaRG.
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
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl QY Qiv QXB QXj Qme QKc Q3y.
Import Qlh QeW QcC.
Import QoX Qbm Qeb QaB.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qof QYq QuP.
Local Abbreviation optional_tail:=(YmT(Yi guestFn_get_account_optional)).
Local Abbreviation pre:=(Yi guestFn_get_pre_state_account_optional).
End QaRG.
Module QLV.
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
Import QeK Qaq Qgh Qah Qiv Qlh QdI Qbb.
Definition YcaS {F}(s:state 64 F)owner tab stop:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\Yan s owner 40 tab/\
YHB s stop tab 52 56.
Lemma YcaT {F}(s t:state 64 F)owner tab stop:YsB s owner tab stop ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->Yj t owner 40=Yj s owner 40 ->
(forall off,off<=80 ->Yj t tab off=Yj s tab off) ->YsB t owner tab stop.
Proof.
intros(Ts& (Dom&Field) &Fit&Table)Gl Addr Slot Header;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Addr;exact Dom|exact(eq_trans Slot Field)].
- split;[exact Fit|exact(YNJ s t stop stop tab _ _ _ Table(N.le_refl _)Addr Header)].
Qed.
Lemma YcaU {F}(s t:state 64 F)owner tab stop:YsB s owner tab stop ->Yy t=Yy s ->memaddrs t=memaddrs s ->YsB t owner tab stop.
Proof.
intros R Data Dom;injection Data as Mem Gl;apply(YcaT s t _ _ _ R);unfold Yj;intros;congruence.
Qed.
Lemma YcaV {F}(s t:state 64 F)owner tab stop:YcaS s owner tab stop ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->YcaS t owner tab stop.
Proof.
intros(Ts& (D&Sl) &ks&ns&ord&half&pos&next&Ready&Bound&Count&Min&Ak&An&Ao&End)Data Dom Endian.
injection Data as Mem Gl;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Dom;exact D|unfold Yj in*;rewrite Mem;exact Sl].
- exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(Yblo s t tab ks ns ord 52 56 7(2*half)pos next Ready(proj2 Bound)Ak eq_refl ltac:(unfold YkF;lia)Dom Endian);intros;rewrite Mem;reflexivity.
Qed.
Lemma YcaW {F}(s t:state 64 F)owner tab stop buf val:mapped s ->YsB s owner tab stop ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->w2n owner+72<=w2n tab ->evaluate(Yi guestFn_sk_make,s)=(Some(panSem.Return val),t) ->YsB t owner tab stop.
Proof.
intros M R Buf Below Gap E;destruct(Yjw s t buf val(proj1 M)Buf ltac:(pose proof(w2n_lt owner);lia)E)as(G&Keep).
pose proof(proj1(proj2(proj2 R)))as Fit.
apply(YcaT s t owner tab stop R);[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))| |].
- unfold Yj;apply Keep;right;rewrite Yq by(pose proof(w2n_lt tab);lia);lia.
- intros off Small;unfold Yj;apply Keep;right;rewrite Yq by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QLV.
Module Qqq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaw Qad Qae QQ QU Qbc QBA Qtq Qfu Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QxK QAc Qc5 QbJ QaB Qdk QaS.
Definition Ygj:=panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_empty")[]:prog 64.
Definition Yqz:=Cmp asm.Equal(loc "a")(Const(n2w 1)):exp 64.
Lemma Yv1:Yi guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If Yqz Ygj panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Lemma YcaX {F}(s t:state 64 F)hp:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Ygj,s)=(None,t) ->forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Lim Run;unfold Ygj in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:FLOOKUP Yh(strlit "acct_empty")=Some([],(Yi guestFn_acct_empty,One)))by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 Map),Fn in Run;destruct(_&&_)%bool in Run;[|discriminate Run].
cbn[list.LENGTH list.MAP list.ZIP]in Run;destruct(clock s=?0)in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?p,?en)]=>destruct(evaluate(p,en))as[[r|]z]eqn:E in Run end;try destruct r;try discriminate Run.
destruct(negb _)in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
lazymatch type of E with evaluate(_,?st)=_=>exact(YWv st z hp _ Map Hp Lim E)end.
Qed.
Theorem YcaY {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\
lookup_code Yh(strlit "get_account_optional")args=Some(Yi guestFn_get_account_optional,(ls,One)) /\
evaluate(Yi guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall a,w2n a<w2n hp ->memory t a=memory z a.
Proof.
intros Map Hp Lim Run;rewrite Yv1 in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
destruct(YbVk(w2n hp)(strlit "get_account_optional")eq_refl args _ ls _ L(dec_clock s)z _ Map
ltac:(exists hp;split;[exact Hp|lia])Get)as(cur&H&Lo&Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD(If Yqz Ygj panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(Yqs _ _ _ _ Test)as[(flag&_&_&Call)| ->];[|intros;reflexivity].
intros a Old;apply(YcaX b u cur(YQ _ _ _ _ Get Map)H Hi Call);lia.
Qed.
End Qqq.
Module Qii.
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
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD Qcz Qdq Qbr Qc1 Qdx Qc4 Qaf.
Example nibble_key_checked:List.forallb(entry_ok YaH Ys1)(functions guestAst)=true/\
keeps_key YaH Ys1 YEQ=true/\
keeps_key YaH Ys1 Ybf=true/\
List.forallb(YaG YbiM YGR)(functions guestAst)=true/\
List.forallb(YaG YbiM QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcaZ {F} a b(s u:state 64 F):code s=Yh ->YbiM(Seq a b)=false ->excludes_site YbiM YGR a=true ->reached(Seq a b)s Ybf u ->exists t,evaluate(a,s)=(None,t) /\reached b t Ybf u.
Proof.
intros C Off Clean Path;assert(Mark:YbiM Ybf=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1(proj2(proj2(proj2 nibble_key_checked))))_ _ _ _ C Clean Rest);congruence|eauto].
Qed.
End Qii.
Module QaRH.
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
Import Qfn QaX Qcy QAe Qdm QaW QgI QcD Qbe QeK QQ7 QbX QdN Qbu Qao Qaf Qah Qbt Qag QjO Qqq QaN Qjg Qii Qof QiH Qaa QJ.
Import extra.
Definition Ycaa:=Eval vm_compute in grow_preparation 18[strlit "get_account"].
Definition Ycab f:=existsb(fun g=>bool_decide(f=g))Ycaa.
Example account_ts_frame:forallb(Qag.entry_ok(strlit "ts")Ycab)(functions guestAst)=true/\
keeps_key(strlit "ts")Ycab(Yi guestFn_get_account)=true/\
keeps_key(strlit "ts")Ycab(Yi guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycac {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args/\
lookup_code Yh(strlit "get_account_optional")args=Some(Yi guestFn_get_account_optional,(ls,One)) /\
evaluate(Yi guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
forall owner tab stop,w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->YsB z owner tab stop ->YsB t owner tab stop.
Proof.
intros M H Hi Run;destruct(YcaY s t hp ret M H Hi Run)as(args&ls&val&z&A&L&Get&Frame).
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
intros owner tab stop O T(Ts&Slot&Fit&Table).
destruct account_ts_frame as(Closed&Full&Opt).
assert(Dom:memaddrs t=memaddrs z)by(rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj1(evaluate_invariants _ _ _ _ Get));reflexivity).
split.
- rewrite(Yar _ _ Closed(Yi guestFn_get_account,s) (proj1 M)Full _ _ Run).
rewrite(Yar _ _ Closed(Yi guestFn_get_account_optional,set_locals ls(dec_clock s)) (proj1 M)Opt _ _ Get)in Ts;exact Ts.
- split;[split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite Frame;[exact(proj2 Slot)|change(w2n(owner+n2w 40)%w<w2n hp);rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|split;[exact Fit|]].
apply(YNJ z t stop stop tab _ _ _ Table(N.le_refl _)Dom).
intros off Small;unfold Yj;rewrite Frame;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QaRH.
Module QaRI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT QiY QdU QaL Qae QaAD Qnh QaY QaG Qdr Qad.
Local Opaque evaluate Yh.
Import QLV QeK Qem Qgh Qiv QfU Qdn Qgj QaH QcC Qxx QaQ Qly Qdi Qag QZ Qdy Qlh QU.
Theorem new_environment_heap_prefix {F}(s t:state 64 F)ret:code s=Yh ->evaluate(Yi guestFn_te_new,s)=(Some(panSem.Return ret),t) ->exists m,Yo s m/\ret=ValWord m/\
(w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yqx _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yt3 _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YLk in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YWO in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbS0 st z m 200 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Import QaRH.
Local Definition ctor(env:bool):=(if env then Yi guestFn_te_new else Yi guestFn_msg_new).
Lemma Ycad {F}(s t:state 64 F) (hp owner tab stop:word 64):FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->w2n stop<=w2n hp ->
(YsB s owner tab stop \/YcaS s owner tab stop) ->YsB t owner tab stop \/YcaS t owner tab stop.
Proof.
intros G Dom Byte Same O T S Row.
assert(Slot:Yj t owner 40=Yj s owner 40)by(unfold Yj;apply Same;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
destruct Row as[Empty|(Ts& (D&Field) &ks&ns&ord&half&pos&next&Ready&Bound&Count&Min&Ak&An&Ao&End)].
- left;apply(YcaT s t owner tab stop Empty G Dom Slot);intros off Small.
unfold Yj;apply Same;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;split;[rewrite G;exact Ts|split;[split;[rewrite Dom;exact D|exact(eq_trans Slot Field)]|]].
exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(Yblo s t tab ks ns ord 52 56 7(2*half)pos next Ready(proj2 Bound)Ak eq_refl ltac:(unfold YkF;lia)Dom Byte).
intros seg len a Member(Low&High);pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 52 56(2*half)stop Lay End seg len Member);apply Same;lia.
Qed.
End QaRI.
Module QaRJ.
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
Import Qa0d Qa0c Qa28 Qdf Ql2.
Local Opaque evaluate.
Import Qa2e.
Lemma Ycae {F} bs(s:state 64 F)p i n:Ya s(strlit "p")p ->Ya s YCi i ->Ya s(strlit "n")n ->w2n i+N.of_nat(List.length bs)<=w2n n ->length_bytes s p i bs ->YaUg bs=n2w 0 ->checks s(While(fst zero_parts) (snd zero_parts))
(fun _=>False) (fun v=>v=ValWord(n2w 0)).
Proof.
revert s i;induction bs as[|b rest IH];intros s i P I L Bound Bytes Nonzero r t E;change(fst zero_parts)with(Cmp Lower(Var Local YCi) (Var Local(strlit "n")):exp 64)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;assert(G:eval s(Cmp Lower(Var Local YCi) (Var Local(strlit "n")))=Some(ValWord(if w2n i<? w2n n then n2w 1 else n2w 0)))by(cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- discriminate Nonzero.
- change(w2n i+N.of_nat(Datatypes.S(List.length rest))<=w2n n)in Bound;rewrite Nat2N.inj_succ in Bound.
assert(D:(w2n i<? w2n n)=true)by(apply N.ltb_lt;lia).
rewrite D in E;cbn[ValWord]in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as[Byte Rest];rewrite(YaUh(dec_clock s)p i b P I Byte)in E.
destruct(decide(b=n2w 0))as[Z|NZ].
+set(u:=set_var YCi(ValWord(YaB5 i)) (dec_clock s))in*.
eapply(IH u(YaB5 i));[| | | | | |exact E].
*unfold u,Ya,YCi;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
*unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold u,Ya,YCi;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
*unfold YaB5,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by(pose proof(w2n_lt n);lia);lia.
*eapply(YaB6 s);[reflexivity|reflexivity|reflexivity|exact Rest].
*subst b;exact Nonzero.
+injection E as<- <-;reflexivity.
Qed.
Theorem Ycaf {F} (s t:state 64 F)p n bs v:Ya s(strlit "p")p ->Ya s(strlit "n")n ->N.of_nat(List.length bs)<=w2n n ->length_bytes s p(n2w 0)bs ->YaUg bs=n2w 0 ->evaluate(YaPi,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 0).
Proof.
intros P L Width Bytes Nonzero E.
assert(H:checks s YaPi(fun _=>False) (fun x=>x=ValWord(n2w 0))).
{ apply Ya83;intros i[= <-];apply Ya7y.
set(st:=set_var YCi(ValWord(n2w 0))s).
assert(V:Ya st(strlit "p")p/\ Ya st YCi(n2w 0) /\ Ya st(strlit "n")n).
{ unfold st,Ya,YCi;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(P' &I&L');intros r u R;pose proof(Ycae bs st p(n2w 0)n P' I L' Width(YaB6 s st _ _ _ eq_refl eq_refl eq_refl Bytes)Nonzero r u R)as Post.
destruct r as[res|];[destruct res;exact Post|];contradiction. }
exact(H _ _ E).
Qed.
End QaRJ.
Module QaRK.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qbl Qa8.
Lemma Ycag {F} (s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word(n2w 0) ->evaluate(Ykq,s)=(r,t) ->Yy t=Yy s.
Proof.
intros Msg Zero Run.
pose proof(Ybe s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in Run;cbn[Ykq prologue Yi guestFn_frame_prologue body evaluate_body]in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayr s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in Run;injection Run as _<-;reflexivity. }
pose proof(YLf s _ _ _ Addr Dom Zero)as Read;unfold QU.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st)in Run;rewrite(evaluate_eqn(Seq x y))in Run end.
cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord(n2w 0:word 64)))in Run.
cbn in Run.
repeat first[rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run|rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run|rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run].
destruct(_<=?_)in Run;injection Run as _<-;reflexivity.
Qed.
End QaRK.
Module QaRL.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qbl Qa8 QaAG QW1 QUR Qe5 QaAH.
Definition Ycah:prog 64:=match Ykq with Dec _ _ _(Seq(If _ b _)_)=>b|_=>panLang.Skip end.
Definition Ycai {F} (s:state 64 F)addr:=forall(entry last:state 64 F)rv,Yy entry=Yy s ->Ya entry(strlit "addr")addr ->evaluate(Yi guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma Ycaj {F} (s t:state 64 F)addr r:mapped s ->Ya s(strlit "ca")addr ->Ycai s addr ->evaluate(Ycah,s)=(r,t) ->Yy t=Yy s.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn[Ycah Ykq prologue Yi guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbSa in E.
destruct(_&&_)%bool in E;[|injection E as _<-;reflexivity].
destruct(clock s=?0)in E;[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yi guestFn_precompile_index,entry))as[out last]eqn:Run in E.
pose proof(YbSZ entry last out(proj1 M)Run)as Safe.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;exact Safe].
rewrite(Miss entry last v eq_refl eq_refl Run)in E.
destruct(_&&_)%bool in E;[|injection E as _<-;exact Safe].
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
lazymatch type of E with context[FLOOKUP(locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi"))with(Some(ValWord(n2w 0:word 64)))in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;injection E as _<-;exact Safe.
Qed.
Import QaRK QcD.
Definition Ycak:prog 64:=match Ykq with Dec _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Lemma Ycal {F}:@Y3U F Ycak.
Proof. apply(Yf7 no_reads Yhb);reflexivity. Qed.
Lemma Ycam {F} (s t:state 64 F)msg addr r:mapped s ->Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word addr ->Ycai s addr ->evaluate(Ykq,s)=(r,t) ->Yy t=Yy s.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ exact(Ycag s t msg r Msg Ca E). }
pose proof(Ybe s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Ykq prologue Yi guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayr s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as _<-;reflexivity. }
pose proof(YLf s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycak in E;rewrite(evaluate_eqn(Seq a Ycak))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Ycah in E end.
destruct(evaluate(Ycah,entry))as[o u]eqn:P in E.
pose proof(Ycaj entry u addr o M eq_refl Miss P)as Keep.
destruct o;[injection E as _<-;exact Keep|].
destruct(evaluate(Ycak,u))as[q v]eqn:Q in E;injection E as _<-;rewrite ?Q.
exact(eq_trans(Ycal u v q(eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M))Q)Keep).
Qed.
End QaRL.
Module Q8u.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qbl Qa8 QaAG QW1 QUR Qe5 QaAH QaRL QdS QRm QaBN.
Definition Ycan:=Cmp Equal(Ykh(strlit "msg")168)(Const(n2w 0)).
Definition Ycao:=match Ycah with DecCall _ _ _ _(If _(Seq a _)_)=>a|_=>Skip end.
Lemma Ycap {F}(s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yj s msg 168=panSem.Word(n2w 1) ->evaluate(Ycao,s)=(r,t) ->Yy t=Yy s.
Proof.
intros Msg Flag E.
change(evaluate(If Ycan(Call(Some(None,None))(strlit "run_precompile")[Var Local(strlit "pi")])Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Ycan)as[[[w]| |]|]eqn:T;try solve[injection E as _<-;reflexivity].
assert(w=n2w 0).
{ unfold Ycan in T;cbn[eval]in T.
destruct(eval s(Ykh(strlit "msg")168))as[[[v]| |]|]eqn:R;try discriminate T.
destruct(YKZ s _ _ v R)as(p&P&Read);unfold Ya in P,Msg;rewrite Msg in P;injection P as<-.
rewrite Flag in Read;injection Read as<-;now injection T. }
subst w;cbn in E;rewrite(evaluate_eqn Skip)in E;injection E as _<-;reflexivity.
Qed.
Definition Ycaq:=match Ycah with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma Ycar {F}(s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yj s msg 168=panSem.Word(n2w 1) ->evaluate(Ycaq,s)=(r,t) ->Yy t=Yy s.
Proof.
intros Msg Flag E;change(evaluate(If(Cmp NotEqual(Var Local(strlit "pi"))(Const(n2w 0))) (Seq Ycao(Return(Const(n2w 1))))Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G in E;try solve[injection E as _<-;reflexivity].
destruct(negb _)in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ycao,s))as[[exit|]u]eqn:A in E;pose proof(Ycap s u msg _ Msg Flag A)as Kept.
+injection E as _<-;exact Kept.
+rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as _<-;exact Kept.
- rewrite evaluate_eqn in E;injection E as _<-;reflexivity.
Qed.
Import QaRK QcD.
Definition YQ0 {F}(s:state 64 F)addr:=forall(entry last:state 64 F)rv,Yl entry=Yl s ->Ya entry(strlit "addr")addr ->evaluate(Yi guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma Ycas {F} (s t:state 64 F)addr msg r:mapped s ->Ya s(strlit "ca")addr ->Ya s(strlit "msg")msg ->(YQ0 s addr \/Yj s msg 168=panSem.Word(n2w 1)) ->evaluate(Ycah,s)=(r,t) ->Yy t=Yy s.
Proof.
intros M Ca Msg Flag E;rewrite evaluate_eqn in E;cbn[Ycah Ykq prologue Yi guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbSa in E.
destruct(_&&_)%bool in E;[|injection E as _<-;reflexivity].
destruct(clock s=?0)in E;[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yi guestFn_precompile_index,entry))as[out last]eqn:Run in E.
pose proof(YbSZ entry last out(proj1 M)Run)as Safe.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;exact Safe].
destruct(_&&_)%bool in E;[|injection E as _<-;exact Safe].
lazymatch type of E with context[evaluate(?b,?st)]=>change b with Ycaq in E;set(next:=st)in E end.
destruct(evaluate(Ycaq,next))as[q u]eqn:End in E;injection E as _<-.
destruct Flag as[Miss|Flag].
{ pose proof(Miss entry last v eq_refl eq_refl Run)as Value.
unfold next in End;rewrite Value in End;rewrite evaluate_eqn in End;cbn[Ycaq Ycah Ykq prologue Yi guestFn_frame_prologue body evaluate_body eval set_var set_locals locals]in End.
rewrite FLOOKUP_UPDATE in End;cbn in End;rewrite(evaluate_eqn Skip)in End;injection End as _<-;exact Safe. }
refine(eq_trans(Ycar next u msg q _ _ End)Safe).
- unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
- unfold Yj;change(memory last(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite(f_equal fst Safe:memory last=memory s);exact Flag.
Qed.
Lemma Ycat {F} (s t:state 64 F)msg addr r:mapped s ->Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word addr ->
(YQ0 s addr \/Yj s msg 168=panSem.Word(n2w 1)) ->evaluate(Ykq,s)=(r,t) ->Yy t=Yy s.
Proof.
intros M Msg Ca Flag E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ exact(Ycag s t msg r Msg Ca E). }
pose proof(Ybe s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Ykq prologue Yi guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayr s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as _<-;reflexivity. }
pose proof(YLf s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycak in E;rewrite(evaluate_eqn(Seq a Ycak))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Ycah in E end.
destruct(evaluate(Ycah,entry))as[o u]eqn:P in E.
assert(Bind:Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
pose proof(Ycas entry u addr msg o M eq_refl Bind Flag P)as Keep.
destruct o;[injection E as _<-;exact Keep|].
destruct(evaluate(Ycak,u))as[q v]eqn:Q in E;injection E as _<-;rewrite ?Q.
exact(eq_trans(Ycal u v q(eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M))Q)Keep).
Qed.
End Q8u.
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
Import QT QN QU Qa0K Qa0M.
Open Scope N_scope.
Import Qa0d Qa0c Qa28 Qdf Ql2 Qa22 Qa2e Qg5 Qio Qah QcD.
Local Opaque evaluate Yh.
Import QaRJ Q8u Qa2f Qac Qa2e Qa0d QQ.
Theorem Ycau {F}(s:state 64 F)addr bs:code s=Yh ->N.of_nat(List.length bs)<=18 ->length_bytes s addr(n2w 0)bs ->YaUg bs=n2w 0 ->YQ0 s addr.
Proof.
intros C W Bytes Zero entry last rv Eq A Run.
assert(Ce:code entry=Yh)by(change(code(Yl entry)=Yh);rewrite Eq;exact C).
destruct(YQb _ _ _ _ _ _ _ _(or_intror(ex_intro _ rv eq_refl))Run)as(args&pc&ls&sh&ret&u&fin&Args&Lookup&Call&Tail&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Ce,YaUl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(b:=st)in Call end.
assert(B:length_bytes b addr(n2w 0)bs).
{ apply(YaB6 s b);[exact(f_equal(@memory _ _)Eq)|exact(f_equal(@memaddrs _ _)Eq)|exact(f_equal(@be _ _)Eq)|exact Bytes]. }
assert(P:Ya b(strlit "p")addr/\Ya b(strlit "n")(n2w 18)).
{ split;unfold b,Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "p",ValWord addr) |+ (strlit "n",ValWord(n2w 18)));rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ycaf b u addr(n2w 18)bs ret(proj1 P)(proj2 P)W B Zero Call)as V;subst ret.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;cbn in Tail.
rewrite evaluate_eqn in Tail;injection Tail as<- _;reflexivity.
Qed.
End QaRM.
Module QaRN.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QqW Qa2e Qa0d QaRM Q8u QN.
Open Scope N_scope.
Definition Ycav(hi:word 64):list(word 64):=List.map(fun shift=>n2w((N.shiftr(w2n hi)shift)mod 256))[24;16;8;0].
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QhK QWH QdS QjY Qac.
Definition Ycaw {F}(s t:state 64 F) (dst value:word 64):=forall a,Yhv t a=if decide(a=dst)then Some(w2w value)else Yhv s a.
Lemma Ycax {F}(s t:state 64 F)p v off rhs value tail ret:Ya s(strlit "p")p ->Ya s(strlit "v")v ->eval s rhs=Some(ValWord value) ->evaluate(Seq(StoreByte(YaeP(strlit "p")off)rhs)tail,s)=(Some(panSem.Return ret),t) ->exists u,Ya u(strlit "p")p/\Ya u(strlit "v")v/\Ycaw s u(p+n2w off)%w value/\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros P V Val E;destruct(Ydv _ _ _ _ _(fun a b v R=>Y01(StoreByte(YaeP(strlit "p")off)rhs)eq_refl a b _ R)E)as(u&W&End).
pose proof(Yb91 _ _ _ _ W)as L.
destruct(YboB s u _ _ _ value(YaeQ s _ off p P)Val W)as[At Other].
exists u;split;[unfold Ya;rewrite L;exact P|split;[unfold Ya;rewrite L;exact V|split;[|exact End]]].
intros a;destruct(decide _)as[->|D];auto.
Qed.
Theorem Ycay {F}(s t:state 64 F)p v ret:Ya s(strlit "p")p ->Ya s(strlit "v")v ->evaluate(Yi guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->forall a,Yhv t a=if decide(a=(p+n2w 3)%w)then Some(w2w v)else
if decide(a=(p+n2w 2)%w)then Some(w2w(word_lsr v 8))else
if decide(a=(p+n2w 1)%w)then Some(w2w(word_lsr v 16))else
if decide(a=(p+n2w 0)%w)then Some(w2w(word_lsr v 24))else
Yhv s a.
Proof.
intros P0 V0 Run;set(s0:=s)in*.
destruct(Ycax s0 t p v 0(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 24))) (word_lsr v 24)_ ret P0 V0 ltac:(cbn[eval];rewrite V0;reflexivity)Run)as(s1&P1&V1&B1&Tail1).
destruct(Ycax s1 t p v 1(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 16))) (word_lsr v 16)_ ret P1 V1 ltac:(cbn[eval];rewrite V1;reflexivity)Tail1)as(s2&P2&V2&B2&Tail2).
destruct(Ycax s2 t p v 2(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 8))) (word_lsr v 8)_ ret P2 V2 ltac:(cbn[eval];rewrite V2;reflexivity)Tail2)as(s3&P3&V3&B3&Tail3).
destruct(Ycax s3 t p v 3(Var Local(strlit "v"))v _ ret P3 V3 V3 Tail3)as(s4&P4&V4&B4&Tail4).
rewrite evaluate_eqn in Tail4;cbn[evaluate_body eval]in Tail4;injection Tail4 as _<-;intro a.
change(Yhv(empty_locals s4)a)with(Yhv s4 a).
rewrite B4,B3,B2,B1;reflexivity.
Qed.
Import QaRN Qa0d Qa0c.
Lemma Ycaz(v:word 64)n:n2w((N.shiftr(w2n v)n)mod 256)=w2w(w2w(word_lsr v n):word 8):>word 64.
Proof. unfold w2w;rewrite w2n_n2w,w2n_lsr,N.shiftr_div_pow2;reflexivity. Qed.
Theorem Ycb0 {F}(s t:state 64 F)p v ret:w2n p+4<=dimword 64 ->Ya s(strlit "p")p ->Ya s(strlit "v")v ->evaluate(Yi guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->length_bytes t p(n2w 0)(Ycav v).
Proof.
intros Fit P V Run;pose proof(Ycay s t p v ret P V Run)as Bytes.
cbn[Ycav List.map length_bytes YaB5].
repeat rewrite word_add_n2w.
assert(D:forall i j,i<4 ->j<4 ->i<>j ->(p+n2w i)%w<>(p+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
repeat split.
- exists(w2w(word_lsr v 24):word 8);split.
+change(Yhv t(p+n2w 0)%w=Some(w2w(word_lsr v 24)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply Ycaz.
- exists(w2w(word_lsr v 16):word 8);split.
+change(Yhv t(p+n2w 1)%w=Some(w2w(word_lsr v 16)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply Ycaz.
- exists(w2w(word_lsr v 8):word 8);split.
+change(Yhv t(p+n2w 2)%w=Some(w2w(word_lsr v 8)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply Ycaz.
- exists(w2w v:word 8);split.
+change(Yhv t(p+n2w 3)%w=Some(w2w v));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+unfold w2w;rewrite w2n_n2w;reflexivity.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaRO QhK QjY.
Lemma Ycb1 {F} f body(s t:state 64 F)dst rhs tail ret p v:FLOOKUP Yh f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->code s=Yh ->eval s dst=Some(ValWord p) ->eval s rhs=Some(ValWord v) ->evaluate(Seq(Call(Some(None,None))f[dst;rhs])tail,s)=(Some(panSem.Return ret),t) ->exists en z rv,code en=Yh/\Ya en(strlit "p")p/\ Ya en(strlit "v")v/\
(forall a,Yhv en a=Yhv s a) /\evaluate(body,en)=(Some(panSem.Return rv),z) /\
evaluate(tail,set_locals(locals s)z)=(Some(panSem.Return ret),t).
Proof.
intros Fn C D V E;destruct(Yqx _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&Args&L&Call&End).
cbn[extra.OPT_MMAP]in Args;rewrite D,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,z,rv end;repeat split;auto.
Qed.
Lemma Ycb2 {F}(s t:state 64 F)p v rv:Ya s(strlit "p")p ->Ya s(strlit "v")v ->w2n p+4<=dimword 64 ->evaluate(Yi guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->forall a,w2n a<w2n p ->Yhv t a=Yhv s a.
Proof.
intros P V Fit Run a Earlier;rewrite(Ycay s t p v rv P V Run a).
repeat match goal with|- context[decide ?prop]=>let H:=fresh "Same" in destruct(decide prop)as[H|H];[subst a;rewrite Yq in Earlier by lia;lia|]end;reflexivity.
Qed.
Definition Ycb3:exp 64:=Cmp Equal(Op And[Var Local(strlit "p");Const(n2w 7)])(Const(n2w 0)).
Lemma Ycb4 {F}(s:state 64 F)p:Ya s(strlit "p")p ->w2n p mod 8=4 ->eval s Ycb3=Some(ValWord(n2w 0)).
Proof.
intros P Off;cbn[Ycb3 eval extra.OPT_MMAP];rewrite P.
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
change(Some(ValWord(if bool_decide(word_and p(n2w 7)=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 0))).
unfold word_and;change(w2n(n2w 7:word 64))with(N.ones 3);rewrite N.land_ones.
change(w2n p mod 2^3)with(w2n p mod 8);rewrite Off;reflexivity.
Qed.
Theorem Ycb5 {F}(s t:state 64 F)p v ret:code s=Yh ->Ya s(strlit "p")p ->Ya s(strlit "v")v ->w2n p mod 8=4 ->w2n p+8<=dimword 64 ->evaluate(Yi guestFn_st_be64,s)=(Some(panSem.Return ret),t) ->forall a,w2n a<w2n p ->Yhv t a=Yhv s a.
Proof.
intros C P V Off Fit Run a Early;cbv[Yi guestFn_st_be64 body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>change g with Ycb3 in Run end.
rewrite(Ycb4 s p P Off)in Run;cbn iota in Run;rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
destruct(Ycb1 _ _ s t(Var Local(strlit "p")) (panLang.Shift ast.Lsr(Var Local(strlit "v"))(Const(n2w 32)))_ ret p(word_lsr v 32)YaeX C P ltac:(cbn[eval];rewrite V;reflexivity)ltac:(exact Run))as(en&z&rv&Ce&Pe&Ve&Data&B&Tail).
set(u:=set_locals(locals s)z)in Tail.
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)Ce).
destruct(Ycb1 _ _ u t _(Var Local(strlit "v"))_ ret(p+n2w 4)%w v YaeX Cu(YaeQ u _ 4 p P)V Tail)as(en2&last&rv2&_&P2&V2&Data2&B2&End).
rewrite evaluate_eqn in End;injection End as _<-.
change(Yhv last a=Yhv s a).
assert(A:w2n(p+n2w 4)%w=w2n p+4)by(rewrite Yq by lia;reflexivity).
rewrite(Ycb2 _ _ _ _ _ P2 V2 ltac:(lia)B2 a ltac:(lia)),Data2.
change(Yhv z a=Yhv s a);rewrite(Ycb2 _ _ p(word_lsr v 32)rv Pe Ve ltac:(lia)B a Early);apply Data.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaRP QaRO QhK QjY QaRN Qa0d Qa0c.
Lemma Ycb6 {F}(s t:state 64 F)p hi:
(forall i,i<4 ->Yhv t(p+n2w i)%w=Yhv s(p+n2w i)%w) ->length_bytes s p(n2w 0)(Ycav hi) ->length_bytes t p(n2w 0)(Ycav hi).
Proof.
intros Keep.
assert(One:forall i b,i<4 ->prefix_byte s(p+n2w i)%w b ->prefix_byte t(p+n2w i)%w b).
{ intros i b Small(w&R& ->);exists w;split;[change(Yhv t(p+n2w i)%w=Some w);rewrite Keep by exact Small;exact R|reflexivity]. }
cbn[Ycav List.map length_bytes YaB5];repeat rewrite word_add_n2w.
intros(B0&B1&B2&B3&_);repeat split.
- exact(One 0 _ ltac:(lia)B0).
- exact(One 1 _ ltac:(lia)B1).
- exact(One 2 _ ltac:(lia)B2).
- exact(One 3 _ ltac:(lia)B3).
Qed.
Theorem Ycb7 {F}(s t:state 64 F)p hi mid lo ret:code s=Yh ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->Ya s(strlit "out")p ->Ya s(strlit "hi4")hi ->Ya s(strlit "mid8")mid ->Ya s(strlit "lo8")lo ->evaluate(Yi guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->length_bytes t p(n2w 0)(Ycav hi).
Proof.
intros C Align Fit P H M L Run.
assert(Fn:FLOOKUP Yh(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yi guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(Ycb1 _ _ s t(Var Local(strlit "out"))(Var Local(strlit "hi4"))_ ret p hi YaeX C P H Run)as(e1&z1&r1&C1&P1&V1&_&R1&T1).
set(u1:=set_locals(locals s)z1)in T1.
assert(Cu1:code u1=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R1)C1).
destruct(Ycb1 _ _ u1 t _(Var Local(strlit "mid8"))_ ret(p+n2w 4)%w mid Fn Cu1(YaeQ u1 _ 4 p P)M T1)as(e2&z2&r2&C2&P2&V2&D2&R2&T2).
set(u2:=set_locals(locals u1)z2)in T2.
assert(Cu2:code u2=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R2)C2).
destruct(Ycb1 _ _ u2 t _(Var Local(strlit "lo8"))_ ret(p+n2w 12)%w lo Fn Cu2(YaeQ u2 _ 12 p P)L T2)as(e3&z3&r3&C3&P3&V3&D3&R3&T3).
rewrite evaluate_eqn in T3;injection T3 as _<-.
apply(Ycb6 z1);[|exact(Ycb0 e1 z1 p hi r1 ltac:(clear -Fit;lia)P1 V1 R1)].
intros i Small;change(Yhv z3(p+n2w i)%w=Yhv z1(p+n2w i)%w).
assert(A:forall j,j<=12 ->w2n(p+n2w j)%w=w2n p+j)by(intros j J;apply Yq;clear -Fit J;lia).
rewrite(Ycb5 e3 z3 _ lo r3 C3 P3 V3 ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)R3(p+n2w i)%w ltac:(rewrite !A by(clear -Small;lia);clear -Small;lia)),D3.
change(Yhv z2(p+n2w i)%w=Yhv z1(p+n2w i)%w).
rewrite(Ycb5 e2 z2 _ mid r2 C2 P2 V2 ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)R2(p+n2w i)%w ltac:(rewrite !A by(clear -Small;lia);clear -Small;lia)),D2;reflexivity.
Qed.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaRP QaRO QhK QjY QaRN Qa0d Qa0c QaRQ.
Definition Ycb8 key(hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma Ycb9 {F}(s:state 64 F)f ps body rt(vs:list(panSem.v 64))pc ls sh:FLOOKUP(code s)f=Some(ps,(body,rt)) ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->pc=body/\ls=FEMPTY|++list.ZIP(list.MAP fst ps,vs).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;auto|discriminate].
Qed.
Theorem YcbA {F} (s t:state 64 F)key p hi mid lo:code s=Yh ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->evaluate(Ycb8 key hi mid lo,s)=(None,t) ->length_bytes t p(n2w 0)(Ycav hi).
Proof.
intros C Ptr Align Fit Write;unfold Ycb8 in Write.
destruct(YbE _ _ _ _ _ Write Logic.I)as(vs&b&ls&sh&val&z&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(Yi guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ycb9 s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Ycb7 en z p hi mid lo val C Align Fit eq_refl eq_refl eq_refl eq_refl Call)end.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QhK QcJ QaRR.
Lemma YcbB {F}(s t:state 64 F)p ret:code s=Yh ->Ya s(strlit "out")p ->w2n p+20<=dimword 64 ->evaluate(Yi guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->YOm s t(w2n p)20.
Proof.
intros C P Fit Run.
assert(Fn:FLOOKUP Yh(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yi guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(YaeV _ _ s t(Var Local(strlit "out"))_ _ ret p(w2n p)20 YaeX C P(fun u z rv _ Pu B=>st_be32_writes u z p rv(w2n p)20 Pu ltac:(lia)ltac:(lia)ltac:(lia)B)Run)as(u&Lu&Cu&Wu&Tail).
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
Theorem YcbC {F}(s t:state 64 F)key p hi mid lo:code s=Yh ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+20<=dimword 64 ->evaluate(Ycb8 key hi mid lo,s)=(None,t) ->YOm s t(w2n p)20.
Proof.
intros C Ptr Fit W;unfold Ycb8 in W.
destruct(YbE _ _ _ _ _ W Logic.I)as(vs&b&ls&sh&val&z&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(Yi guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ycb9 s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YcbB en z p val C eq_refl Fit Call)end.
Qed.
End QaRS.
Module QaRT.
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
Import QaB QT QU QN Qad Qaw QaN Qi6.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qcd QqW QaRR.
Lemma YcbD {F}(s t:state 64 F)key size:code s=Yh ->evaluate(Yls key size,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;unfold Yls in E;rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Bytes:Ya entry(strlit "n")(n2w size))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU entry z _ _ C Bytes B)as(base&At&Room&Lim& -> &Mem&G).
exact Mem.
Qed.
Definition YcbE key off(v:word 64):prog 64:=Call(Some(None,None))(strlit "st_be64")[Op asm.Add[Var Global key;Const(n2w off)];Const v].
Inductive signature_initialization(key:mlstring):prog 64->Prop:=
|signature_done:signature_initialization key(panLang.Return(Const(n2w 0)))
|signature_store off value tail:off<=24 ->signature_initialization key tail ->signature_initialization key(Seq(YcbE key off value)tail).
Inductive address_initializations:prog 64->Prop:=
|final_signature key tail:key<>strlit "heap_ptr" ->signature_initialization key tail ->address_initializations(Seq(Yls key 32)tail)
|next_address key hi mid lo tail:key<>strlit "heap_ptr" ->address_initializations tail ->address_initializations(Seq(Yls key 24)(Seq(Ycb8 key hi mid lo)tail)).
Definition after_address key:prog 64:=match YcRD key with Seq _ tail=>tail|_=>Skip end.
Lemma YcbF key:List.In key Yt8 ->address_initializations(after_address key).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat first[apply next_address;[discriminate|]|apply final_signature;[discriminate|]|apply signature_store;[apply N.leb_le;reflexivity|]|apply signature_done].
Qed.
End QaRT.
Module QaRU.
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
Import QaB QT QU QN Qad Qaw QaN Qi6.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qcd Qae QaRR QhK QaRS QaRT Qak QZ QaO Qay.
Lemma YcbG {F} key p plan:signature_initialization key plan ->forall(s t:state 64 F)ret,code s=Yh ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+32<=dimword 64 ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->YOm s t(w2n p)32.
Proof.
intros Shape;induction Shape as[|off value tail Small Steps IH];intros s t ret C Ptr Fit Run.
- exact(YaeS s t _ ret _ _ Run).
- assert(Fn:FLOOKUP Yh(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yi guestFn_st_be64,One)))by(vm_compute;reflexivity).
assert(Off:w2n(p+n2w off)%w=w2n p+off)by(apply Yq;lia).
destruct(YaeV _ _ s t _ _ _ ret(p+n2w off)%w(w2n p)32 Fn C(YdC s key p off Ptr)
(fun en last rv Ce D E=>st_be64_writes en last _ rv(w2n p)32 Ce D ltac:(lia)ltac:(lia)ltac:(lia)E)Run)as(u&_&Cu&B&E).
apply(YaeW _ _ _ _ _ B);apply(IH u t ret Cu);[rewrite(proj1 B);exact Ptr|exact Fit|exact E].
Qed.
Theorem YcbH {F}plan:address_initializations plan ->forall(s t:state 64 F)ret cursor cell,code s=Yh ->Yo s cursor ->w2n cursor<=w2n Yz ->w2n cell+8<=w2n cursor ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros Shape;induction Shape as[key tail Ne Signature|key hi mid lo tail Ne Steps IH];intros s t ret hp cell C Heap Limit Earlier Run.
- destruct(YaD(Yls key 32)_ _ _ _ eq_refl Run)as(u&Alloc&End).
destruct(Ysx s u key 32 hp C Heap Limit eq_refl Alloc)as(Room&_&_&G).
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(YcbG key hp tail Signature u t ret(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)Ptr ltac:(pose proof(w2n_lt(Yab hp(n2w 32)));lia)End)as B.
rewrite(proj2 B cell(or_introl Earlier)),(YcbD _ _ _ _ C Alloc);reflexivity.
- destruct(YaD(Yls key 24)_ _ _ _ eq_refl Run)as(u&Alloc&T).
destruct(YaD(Ycb8 key hi mid lo)_ _ _ _ eq_refl T)as(z&Fill&End).
destruct(Ysx s u key 24 hp C Heap Limit eq_refl Alloc)as(Room&Upper&_&G).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)as Cu.
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(YcbC u z key hp hi mid lo Cu Ptr ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Fill)as B.
assert(Next:Yo z(Yab hp(n2w 24))).
{ unfold Yo;rewrite(proj1 B),G,!FLOOKUP_UPDATE;repeat match goal with|-context[decide ?D]=>destruct(decide D)end;congruence. }
rewrite(IH z t ret _ cell(eq_trans(evaluate_code_invariant _ _ _ _ Fill)Cu)Next Upper ltac:(lia)End),
(proj2 B cell(or_introl Earlier)),(YcbD _ _ _ _ C Alloc);reflexivity.
Qed.
End QaRU.
Module QaRV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qqj QcJ Qrj Qrh QaS Qf4 ProtectedGlobal Qdk QyO.
Import Qab Qaa QaNS QaCo Qvi QcG QfR Qcd QaKT Qav Qi3 Qe8 QaRR Qay Qac QqW QaRN QaRQ Q8u QaRM Qa2e Qa0d.
Definition YcbI key(hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma YcbJ key:List.In key Yt8 ->exists hi mid lo tail,YcRD key=Seq(YcbI key hi mid lo)tail/\YaUg(Ycav hi)=n2w 0.
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat eexists;reflexivity. Qed.
Theorem YcbK {F}(start s t:state 64 F)key ret:List.In key Yt8 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YAu s ->evaluate(YAu,s)=(Some(panSem.Return ret),t) ->exists p hi mid lo tail before after final,YcRD key=Seq(YcbI key hi mid lo)tail/\YaUg(Ycav hi)=n2w 0/\
reached QG.entry_call start(YcRD key)before/\FLOOKUP(globals before)key=Some(ValWord p) /\
evaluate(YcbI key hi mid lo,before)=(None,after) /\
reached QG.entry_call start tail after/\evaluate(tail,after)=(Some(panSem.Return ret),final) /\Yy t=Yy final/\(exists cursor,Yo before cursor/\ w2n p+24<=w2n cursor<=w2n Yz/\aligned 3 p) /\length_bytes after p(n2w 0)(Ycav hi).
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRE key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRB _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YrC _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YB1(YcRC key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(YaD(Yls key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ysx u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YQ _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(YcbJ key Member)as(hi&mid&lo&tail&Shape&Z).
assert(Before:reached QG.entry_call start(YcRD key)v)by(eapply reached_child;[exact Reach|apply seq_right_run;exact Alloc]).
pose proof Before as Before';rewrite Shape in Tail,Before'.
destruct(YaD(YcbI key hi mid lo)tail v last _ eq_refl Tail)as(after&Write&Remaining).
exists hp,hi,mid,lo,tail,v,after,last;split;[exact Shape|split;[exact Z|split;[exact Before|split;[exact Ptr|split;[exact Write|split]]]]].
- eapply reached_child;[exact Before'|apply seq_right_run;exact Write].
- split;[exact Remaining|split;[exact Frame|]].
split.
+exists(Yab hp(n2w 24));split;[|split;[lia|exact Al]].
unfold Yo;rewrite G,!FLOOKUP_UPDATE;repeat match goal with|-context[decide ?D]=>destruct(decide D)end;congruence.
+apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
exact(YcbA v after key hp hi mid lo(proj1 Mv)Ptr Al ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Write).
Qed.
End QaRV.
Module QaRW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qqj QcJ Qrj Qrh QaS Qf4 ProtectedGlobal Qdk QyO.
Import Qab Qaa QaNS QaCo Qvi QcG QfR Qcd QaKT Qav Qi3 Qe8 QaRR Qay Qac QqW QaRN QaRQ Q8u QaRM Qa2e Qa0d QaRS QaRT QaRU QaRV QjY QQw Qae.
Import byte alignment.
Theorem YcbL {F}(start s t:state 64 F)key ret:List.In key Yt8 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YAu s ->evaluate(YAu,s)=(Some(panSem.Return ret),t) ->exists p hi,FLOOKUP(globals t)key=Some(ValWord p) /\aligned 3 p/\w2n p+4<=dimword 64/\length_bytes t p(n2w 0)(Ycav hi) /\YaUg(Ycav hi)=n2w 0.
Proof.
intros K M Base Enter Run;destruct(YcbK start s t key ret K M Base Enter Run)as(p&hi&mid&lo&tail&before&after&fin&Shape&Nonzero&Before&Ptr&Fill&At&End&Frame& (hp&H& (Floor&Limit) &Align) &Bytes).
pose proof(YP _ _(proj1 M)_ _ Before)as C.
pose proof(YcbC before after key p hi mid lo C Ptr ltac:(pose proof(w2n_lt hp);lia)Fill)as Write.
assert(Cursor:Yo after hp)by(unfold Yo;rewrite(proj1 Write);exact H).
pose proof(YcbF key K)as ShapeTail;unfold after_address in ShapeTail;rewrite Shape in ShapeTail;cbn iota in ShapeTail.
assert(Eval:evaluate(YcRD key,before)=(Some(panSem.Return ret),fin)).
{ rewrite Shape,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Fill;exact End. }
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &Stable) &_) &_) &_).
exists p,hi;split.
- rewrite(f_equal snd Frame:globals t=globals fin),(Yar _ _ Closed(_,before)C Stable _ _ Eval);exact Ptr.
- split;[exact Align|split;[pose proof(w2n_lt hp);lia|]].
split;[|exact Nonzero];apply(Ycb6 after t p hi);[|exact Bytes].
intros i I;set(a:=(p+n2w i)%w).
assert(Low:w2n(byte_align a)+8<=w2n hp).
{ unfold byte_align;rewrite w2n_align;change(w2n a/8*8+8<=w2n hp);unfold a;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YcbH tail ShapeTail after fin ret hp(byte_align a) (YP _ _(proj1 M)_ _ At)Cursor Limit Low End)as Kept.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(Dom:memaddrs t=memaddrs after)by(rewrite Dt,(YbD _ _ _ _ Enter),(YbD _ _ _ _ At);reflexivity).
assert(Be:be t=be after)by(rewrite Bt,(QQw.reached_byte_order _ _ _ _ Enter),(QQw.reached_byte_order _ _ _ _ At);reflexivity).
unfold Yhv,mem_load_byte;rewrite Dom,Be,(f_equal fst Frame:memory t=memory fin),Kept;reflexivity.
Qed.
Theorem YcbM {F}(s t:state 64 F)p hi:aligned 3 p ->w2n p+4<=dimword 64 ->code t=Yh ->memaddrs t=memaddrs s ->be t=be s ->memory t p=memory s p ->length_bytes s p(n2w 0)(Ycav hi) ->YaUg(Ycav hi)=n2w 0 ->YQ0 t p.
Proof.
intros Align Fit C Dom Endian Keep Bytes Flag;apply(Ycau t p(Ycav hi)C ltac:(change(4<=18);lia));[|exact Flag].
apply(Ycb6 s t p hi);[|exact Bytes];intros i Small.
assert(A:byte_align(p+n2w i)%w=p).
{ apply word_eq_w2n;unfold byte_align;rewrite w2n_align;change(w2n(p+n2w i)%w/8*8=w2n p).
rewrite Yq by lia;apply aligned_w2n in Align;change(w2n p mod 8=0)in Align;lia. }
unfold Yhv,mem_load_byte;rewrite Dom,Endian,A,Keep;reflexivity.
Qed.
End QaRW.
Module QaRX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbj Qqj QJ Qaf QT QN Qaa QaCo Qrh QaCp Qax QG Qav QQ Qam Qbm Qac QaK QfK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QU Qbf Qp3 Qag ProtectedGlobal QpV Qfy QqW QaRW Q8u QQw.
Local Abbreviation sys:=(Yi guestFn_process_unchecked_system_transaction).
Definition YcbN {F}(start last:state 64 F):Prop:=exists before,evaluate(fst(split_sequence 13 Ypg),set_locals FEMPTY(dec_clock start))=(None,before) /\
evaluate(Y5v,before)=(None,last).
Lemma YcbO {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start sys s ->exists u v ret last,reached QG.entry_call start YAu u/\evaluate(YAu,u)=(Some(panSem.Return ret),v) /\
Yl last=Yl v/\reached YC1 last sys s/\code last=Yh/\
YcbN start last.
Proof.
intros C Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L]end.
destruct before_system_fork as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybcz _ _ 13 Ypg main sys s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcRV 13 Ypg main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y5v YC1)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yh)by exact(YP _ _ C _ _ From).
destruct(Ya2 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _ Closed Y5v _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y5v,x)=(None,_) |- _=>destruct(Yc5 x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yh(strlit "fork_init")=Some([],(YAu,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact Frame|split;[exact Rest|split]]].
*exact(YP _ _ C _ _(reached_child _ _ _ _ _ _ From Edge)).
*exists x;split;[exact Prefix|assumption].
Qed.
Lemma YcbP {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start sys s ->exists u v ret last,reached QG.entry_call start YAu u/\evaluate(YAu,u)=(Some(panSem.Return ret),v) /\
Yl last=Yl v/\reached YC1 last sys s/\code last=Yh.
Proof.
intros Code At.
destruct(YcbO start s Code At)as(u&v&ret&last&Visit&Run&Frame&Path&C&_).
exists u,v,ret,last;exact(conj Visit(conj Run(conj Frame(conj Path C)))).
Qed.
End QaRX.
Module QUh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM.
Definition system_fields:=match YbSL with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YMh system_fields.
Import QaM QpN Qrh QaNR QaRX Q8u Qfy Qp3 QpV QqW QiH Qbw QvS Qai QbE Quk Qaa Qab Qbz.
Theorem YcbQ {F}(start last:state 64 F)msg ptr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yhl last ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->Ya last(strlit "target")ptr ->Yj last msg 104=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(YeG _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdJ _ _ _ _ _ Steps)as Reach.
pose proof(YaE _ _ _ _ Reach)as Order.
pose proof(YL3 start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Ymc _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 YbSX),(proj2 YbSX)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yh(strlit "msg_new")=Some([],(Yi guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YQ _ _ _ _ B Map)as Mu;destruct(YbSB st _ _(proj1 Map)Arena B)as(m& -> &Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:QaNR.target_fact ptr 104 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(YcR8 ptr entry last m Fact Rest)as(_&Ml&R&_&Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exact(Cell eq_refl).
Qed.
End QUh.
Module QaRY.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe Qag QvB QeK QiT QLV.
Import Q9V Qbw Qdg Qam.
Import QaHJ QoM QUh QmT QaG QaL QaO.
Fixpoint record_store_prefix(key:mlstring)(size:N)(steps:nat)(p:prog 64):option(prog 64):=match steps with|O=>Some p|S n=>match p with Seq(Store addr _)b=>match b,Yyo key addr with|Store _ _,_=>None|_,Some off=>if off<? size then record_store_prefix key size n b else None|_,_=>None end|_=>None end end.
Lemma YcbR {F} key size n p q:record_store_prefix key size n p=Some q ->forall(s last:state 64 F)base rest target,mapped s ->Ya s key base ->w2n base+size<=dimword 64 ->follows_route(List.repeat seq_second n++rest)p s target last ->exists u,reached p s q u/\follows_route rest q u target last/\locals u=locals s/\globals u=globals s/\be u=be s/\
forall a,w2n a<w2n base ->memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p Check s last base rest target M K Fit Path.
- injection Check as<-;exists s;split;[apply reached_root|auto 8].
- destruct p;try discriminate Check;destruct p1;try discriminate Check.
lazymatch type of Check with context[Yyo _ ?addr]=>idtac end||cbn[record_store_prefix]in Check.
lazymatch type of Check with context[Yyo _ ?addr]=>destruct(Yyo key addr)as[off|]eqn:Off end.
all:assert(Ne:forall a v,p2<>Store a v)by(destruct p2;intros;discriminate).
2:destruct p2;discriminate Check.
assert(Red: (if off<? size then record_store_prefix key size n p2 else None)=Some q)by(destruct p2;exact Check||discriminate).
destruct(off<? size)eqn:Sm in Red;[apply N.ltb_lt in Sm|discriminate].
destruct Path as(b&z& [= <-] &Edge&Tail);inversion Edge;subst;[exfalso;eapply Ne;reflexivity|].
lazymatch goal with E:evaluate(Store ?a ?e,s)=(None,z) |- _=>pose proof(Ybl _ _ _ _ E)as(L&G);pose proof(evaluate_invariants _ _ _ _ E)as(_&_&Byte&_);pose proof(record_store key size a e off Off Sm F s z None base)as Keep;destruct(IH _ Red z last base rest target(YQ _ _ _ _ E M)ltac:(unfold Ya;rewrite L;exact K)Fit Tail)as(u&Here&End&Loc&Glob&Endian&Mem);exists u;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact Here]|];split;[exact End|split;[congruence|split;[congruence|split;[congruence|intros x Low;rewrite(Mem x Low);exact(proj1(Keep x M K Fit Low E))]]]]end.
Qed.
Example system_environment_store_check:record_store_prefix(strlit "te")200 5 YcRg=Some YbSL.
Proof. reflexivity. Qed.
Definition YcbS:=match record_store_prefix(strlit "m")176 12 QUh.system_fields with Some q=>q|None=>Skip end.
Example system_message_store_check:record_store_prefix(strlit "m")176 12 QUh.system_fields=Some YcbS.
Proof. reflexivity. Qed.
Import QaRI.
End QaRY.
Module QaRZ.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe Qag QvB QeK QiT QLV.
Import QaRI QaNW Q9V Qbw Qdg Qam.
Definition YcbT:=List.tl YGu.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Example environment_route_to_output:unique_route(binding_tail::YcbT)YMh YcRm Yhl.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaRZ.
Module QaRa.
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
Import Qdn QfU Qgj Qgh Qg8 Qdi Qjf QCg Qdy.
Lemma YcbU {F}(s:state 64 F)out sp fp tab ks ns ord pos size stride cap:YdI s tab ks ns ord pos size stride cap ->w2n out+96<=w2n tab ->Ybjk out sp fp ks ns ord stride cap.
Proof.
intros((Lo&Ns&_) &Keys&Nodes&_)Before a Cell.
change(a=(out+n2w 80)%w \/a=(out+n2w 88)%w)in Cell.
destruct Cell as[->| ->];unfold YvI;rewrite Yq by(pose proof(w2n_lt tab);lia);repeat split;left;lia.
Qed.
Lemma YcbV {F}(s:state 64 F)out sp fp tab stop size stride:YxJ s tab stop size stride ->w2n out+96<=w2n tab ->Ybk6 s out sp fp stop tab.
Proof.
intros(_&_&Bounds&ks&ns&ord&half&Lay&Head&Empty&Min&_)Before.
exists ks,ns,ord,(n2w 0),size,stride,(2*half),(n2w 1).
split;[lia|split;[lia|split;[right;lia|split]]].
- exact(YcbU s out sp fp tab ks ns ord(n2w 0)size stride(2*half)Lay Before).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact Lay]]]].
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
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QpN QdH.
Import extra.
Import QaRa QbQ Qdn Qac Qbw.
Definition warm_tail:=let fix skip_stores(p:prog 64):prog 64:=match p with Seq(Store _ _)q=>skip_stores q|DecCall _ _ _ _ q=>q|_=>Skip end in skip_stores system_fields.
Definition YcbW:=spine_route YMh warm_tail.
Definition YcbX {F}(last:state 64 F)msg:=exists u tab stop,mapped u/\Ya u(strlit "aa")tab/\sourceBase<=w2n tab/\w2n msg+176<=w2n tab/\YxJ u tab stop 20 24/\
Ybk6 u(msg+n2w 48)%w(n2w 0)(n2w 0)stop tab/\follows_route YcbW warm_tail u Yhl last.
Definition YcbY {F} ds p:=forall(s last:state 64 F)msg,mapped s ->YpF s msg ->follows_route ds p s Yhl last ->YcbX last msg.
Lemma YcbZ {F} e v ds b:Store e v<>b ->@YcbY F ds b ->
@YcbY F(seq_second::ds)(Seq(Store e v)b).
Proof.
intros Ne More s last msg M A(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>exact(More _ _ msg(YQ _ _ _ _ E M)(Y0i _ _ _(proj2(Ybl _ _ _ _ E))A)Tail)end.
Qed.
Lemma warm_binding {F}:@YcbY F(binding_tail::YcbW)(DecCall(strlit "aa")One(strlit "htab_new")(YGU 20 4)warm_tail).
Proof.
intros s last msg Map(tab&fp&sp&Ptr&Ord&End)(q&u& [= <-] &Edge&Rest).
pose proof(proj1 Ptr)as Hp;destruct Ord as(Low&Hi&_&_&_&Al&_).
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),?fin) |- _=>destruct E as(vs&Args&Look&_);cbn[YGU extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 Map),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y2j ent fin tab 20 24 4 _ Map Hp Low Hi Al eq_refl eq_refl eq_refl B)as(-> &stop&New)end;lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,tab,stop;split;[exact(YQ _ _ _ _ B Map)|];split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Low|];split;[exact End|split;[exact New|split;[apply YcbV with(size:=20)(stride:=24);[exact New|rewrite Yq by(pose proof(w2n_lt tab);lia);lia]|exact Rest]]]]end end.
Qed.
Theorem Ycba {F}:@YcbY F system_field_steps system_fields.
Proof. repeat(apply YcbZ;[discriminate|]);apply warm_binding. Qed.
Import Q4Q Qaj Qbz QaM QbC QaNa Qav QvS Qai QbE QaX Qab QbL.
Import SourceSemantics.
Theorem Ycbb input ctxt s0 k last msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yhl last ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->YcbX last msg.
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YeG _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Steps))as Order.
pose proof(YL3 start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
rewrite(proj1 YbSX),(proj2 YbSX)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yh(strlit "msg_new")=Some([],(Yi guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YQ _ _ _ _ B Map)as Mu;destruct(YcSN st _ _(proj1 Map)Arena B)as(m& -> &Region&Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in*end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(Ymc _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as<-.
exact(Ycba entry last m Mu Region Rest).
Qed.
Import Qsb QaQ QaH Qae Qaw.
Definition Ycbc:=match warm_tail with Seq _ q=>q|_=>Skip end.
Definition Ycbd:=spine_route YMh Ycbc.
Lemma Ycbe:warm_tail=Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))Ycbc/\YcbW=seq_second::Ycbd.
Proof. split;reflexivity. Qed.
Example warm_publication_route:unique_route YcbW YMh warm_tail Yhl.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycbf {F}(last:state 64 F)msg:YcbX last msg ->Ya last(strlit "m")msg ->exists next tab stop,mapped next/\Ya next(strlit "m")msg/\Yan next msg 152 tab/\sourceBase<=w2n tab/\w2n msg+176<=w2n tab/\
YxJ next tab stop 20 24/\follows_route Ycbd Ycbc next Yhl last.
Proof.
intros(u&tab&stop&M&Aa&Base&Low&Created&Layout&Route)Bound.
assert(Msg:Ya u(strlit "m")msg).
{ unfold Ya in*;rewrite<-(Ymc _ _ _ _(strlit "m")u last warm_publication_route ltac:(vm_compute;reflexivity) (proj1 M)Route);exact Bound. }
rewrite(proj1 Ycbe),(proj2 Ycbe)in Route.
destruct Route as(q&next& [= <-] &Edge&Tail);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Store _ _,u)=(None,_) |- _=>rename E into W end.
destruct(Yblq u next _(Var Local(strlit "aa"))_(panSem.Word tab) (Ybe u _ msg(n2w 152)Msg)Aa W)as(Access&Store&Other).
pose proof(proj1(evaluate_invariants _ _ _ _ W))as Dom;destruct Created as(H&Al&Size&Empty).
exists next,tab,stop;split;[exact(YQ _ _ _ _ W M)|split;[unfold Ya;rewrite(proj1(Ybl _ _ _ _ W));exact Msg|]]. split;[split;[rewrite Dom;exact Access|exact Store]|split;[exact Base|];split;[exact Low|split;[|exact Tail]]].
split;[unfold Yo;rewrite(proj2(Ybl _ _ _ _ W));exact H|split;[exact Al|split;[exact Size|]]].
apply(YNJ u next stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Small;unfold Yj;apply Other;intro Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QaRb.
Module QSW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QpN QdH.
Import extra.
Import QaRa QbQ Qdn Qac Qbw.
Import alignment.
Import QaRb Qsb QaQ QaH Qae Qaw QgM QcC.
Definition warm_final_fields:=match Ycbc with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route YMh warm_final_fields.
Lemma storage_constructor_shape:Ycbc=DecCall(strlit "ak")One(strlit "htab_new")(YGU 52 4)warm_final_fields/\Ycbd=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.
Definition Ycbg {F}(s:state 64 F)msg tab hp:=mapped s/\Ya s(strlit "m")msg/\Yan s msg 152 tab/\w2n msg+176<=w2n tab/\YxJ s tab hp 20 24.
Lemma Ycbh {F}(s t:state 64 F)msg tab old stop:Ycbg s msg tab old ->mapped t ->Ya t(strlit "m")msg ->Yo t stop ->aligned 3 stop ->w2n old<=w2n stop<=w2n Yz ->memaddrs t=memaddrs s ->
(forall a,w2n a+8<=w2n old ->(a=(msg+n2w 152)%w \/w2n tab<=w2n a) ->memory t a=memory s a) ->Ycbg t msg tab stop.
Proof.
intros(_&_& (D&Field) &Low&_&_&Room&Empty)M Msg Heap Al Grow Dom Keep.
split;[exact M|split;[exact Msg|split;[split;[rewrite Dom;exact D|unfold Yj in*;rewrite Keep;[exact Field|rewrite Yq by(pose proof(w2n_lt old);lia);lia|auto]]|split;[exact Low|]]]].
split;[exact Heap|split;[exact Al|split;[lia|]]];apply(YNJ s t old stop tab _ _ _ Empty ltac:(lia)Dom).
intros off O;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt old);lia);[lia|right;lia].
Qed.
Lemma Ycbi {F}(s last:state 64 F)msg tab hp:Ycbg s msg tab hp ->sourceBase<=w2n tab ->follows_route Ycbd Ycbc s Yhl last ->exists u stop,Ycbg u msg tab stop/\Ya u(strlit "ak")hp/\w2n hp+88<=w2n stop/\follows_route warm_final_steps warm_final_fields u Yhl last.
Proof.
intros Own Low Route;pose proof Own as(M&Msg&Field&Before&Heap&Al&Room&Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q&u& [= <-] &Edge&Rest).
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>destruct E as(vs&Args&Look&_);cbn[YGU extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y2j ent fin hp 52 56 4 _ M Heap ltac:(lia) (proj2 Room)Al eq_refl eq_refl eq_refl B)as(-> &stop&H&Align&Range&New);lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj(proj1 Range)Rest)]];apply(Ycbh s u msg tab hp stop Own(YQ _ _ _ _ B M));[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact H|exact Align|lia|exact(proj1(evaluate_invariants _ _ _ _ B))|intros a Bound _;exact(YbjJ ent fin hp _ a M Heap(proj2 Room)Bound B)]end end end.
Qed.
Definition Ycbj:=Seq Skip Yhl.
Lemma Ycbk:warm_final_fields=Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))Ycbj/\warm_final_steps=[seq_second;seq_second].
Proof. split;reflexivity. Qed.
Lemma Ycbl {F}(s last:state 64 F)msg tab hp ak:Ycbg s msg tab hp ->Ya s(strlit "ak")ak ->follows_route warm_final_steps warm_final_fields s Yhl last ->Ycbg last msg tab hp/\Yan last msg 160 ak.
Proof.
intros Own Ak Route;pose proof Own as(M&Msg&_&Low&H&Al&Room&_).
rewrite(proj1 Ycbk),(proj2 Ycbk)in Route.
destruct Route as(q&u& [= <-] &E&q2&z& [= <-] &Sk&_& <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as<- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(Ybl _ _ _ _ W)as(L&G).
destruct(Yblq s _ _(Var Local(strlit "ak"))_(panSem.Word ak)(Ybe s _ msg(n2w 160)Msg)Ak W)as(Access&Written&Same).
split;[|split;[rewrite(proj1(evaluate_invariants _ _ _ _ W));exact Access|exact Written]].
eapply(Ycbh s _ msg tab hp hp Own(YQ _ _ _ _ W M));[unfold Ya;rewrite L;exact Msg|unfold Yo;rewrite G;exact H|exact Al|lia|exact(proj1(evaluate_invariants _ _ _ _ W))|].
intros a Bound Case;apply Same;intro Eq;subst a;destruct Case as[Eq|Above].
- apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- rewrite Yq in Above by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import Qai QbE QaM.
Import SourceSemantics.
End QSW.
Module QaRc.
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
Definition Ycbm(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "m")&&bool_decide(f=strlit "msg_new")
|Seq panLang.Skip(DecCall k _ _ _ _)=>bool_decide(k=strlit "empty")
|Seq(panLang.Call _ f(Var Local k::_))_=>bool_decide(k=strlit "aa")&&bool_decide(f=strlit "htab_set")
|_=>false end.
Example ordinary_writers_exclusion:forallb(YaG Ycbm writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example ordinary_init_exclusion:forallb(YaG Ycbm Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycbn {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Ycbm p=true ->reached QG.entry_call s p u ->Ygg u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf3 YnL)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU Ycbm Yjn ordinary_init_exclusion Yf3(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf3,?st)=(None,?a) |- _=>pose proof(Yx1 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:Ygg a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YUe YnL a 0)by(apply(Yb2I YnL a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YnL a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcw YnL a 0 C B Rel Ycbm ordinary_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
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
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT QiY QdU QaL Qae QaAD Qnh QaY QaG Qdr Qad.
Local Opaque evaluate Yh.
Theorem Ycbo {F}(s t:state 64 F)ret:code s=Yh ->evaluate(Yi guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists te,Yo s te/\ret=ValWord te/\Yo t(Yab te(n2w 176)) /\
(w2n te<=w2n Yz ->w2n te+176<=w2n(Yab te(n2w 176))).
Proof.
intros C E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 176)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yqx _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yt3 _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YLk in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YWO in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbS1 st z _ Ce Clear)as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab m(n2w 176))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yab m(n2w 176))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qbc Qdg Qbw Qd9 Qcf QDG Quk QaRc Q9a Q8S Q84 Qab.
Theorem Ycbp {F}(start s:state 64 F)msg tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y8z s ->Ya s(strlit "m")msg ->Yo s tab ->w2n msg+176<=w2n tab.
Proof.
intros M Base At Msg Ht.
destruct(YeG _ _ _ _ _ _ paid_region_route(proj1 M)At)as(en&Site&Steps).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct Steps as(q&bound& [= <-] &Edge&Path).
destruct(Yma _ _ _ _ _ _ _ _ _ _ paid_region_route(proj1 Me)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &B& ->).
assert(Fn:FLOOKUP Yh(strlit "msg_new")=Some([],(Yi guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
destruct(Ycbo(set_locals ls(dec_clock en))z val(proj1 Me)B)as(m&Ptr& -> &Next&Grow).
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ B Me).
pose proof(Ymc _ _ _ _(strlit "m")b s Ybds(proj2(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Lm.
unfold Ya in Msg;rewrite Lm in Msg;change(Ya b(strlit "m")msg)in Msg.
assert(Mm:Ya b(strlit "m")m)by apply YaS;unfold Ya in Msg,Mm;rewrite Mm in Msg;injection Msg as<-.
destruct(Ycbn start en YYW M Base eq_refl Site)as(h&H&Lo&Fit&Al).
change(Yo en m)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as ->.
specialize(Grow Fit).
pose proof(YtK _ _ Ybdp _ _ b s Ybds(proj1(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Prefix.
destruct(YfJ _ _ _ _ _ Prefix)as(last&Run&Eq);change(evaluate(Ybdr,b)=(None,last))in Run.
assert(Gb:globals last=globals b).
{ apply(proj1(proj2(Ybvr _ installed_message_fields b last m Mb(YaS _ _ _)ltac:(pose proof(w2n_lt(Yab m(n2w 176)));lia)Run))). }
pose proof(f_equal snd Eq)as Gl;change(globals last=globals s)in Gl;unfold Yo in Ht;rewrite<-Gl,Gb in Ht;change(Yo z tab)in Ht;unfold Yo in Ht,Next;rewrite Next in Ht;injection Ht as<-;exact Grow.
Qed.
End QaRd.
Module QaRe.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe Qag QvB QeK QiT QLV.
Import QaRI QaNW Q9V Qbw Qdg Qam.
Import QaRY QUh QaRZ QOb Qxx QaS QlD QaRd QoL QaY.
Lemma Ycbq {F}(s t:state 64 F)te ret:code s=Yh ->Yo s te ->w2n te<=scratchStart ->evaluate(Yi guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->w2n te+176<=w2n(Yab te(n2w 176))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 176)val C eq_refl B)as(p&Old&Space&Lim&_)end.
change(Yo s p)in Old;unfold Yo in Old,Hp;rewrite Hp in Old;injection Old as<-.
exact(conj(Space Hi)Lim).
Qed.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Definition Ycbr:=List.skipn 12 QUh.system_field_steps.
End QaRe.
Module QvJ.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF Qvb QaRG Qcy Qfn QaX QAe QvB QeK QiT QLV.
Import QaRI QaNW Q9V Qbw Qdg Qam.
Import QaRY QUh QaRZ QOb Qxx.
Import QgM QAc QaS QaHJ QoM QaL Qag QaRH QaG QaRb QSW QaO QbC Qbr QaK QiV Qau QaRe.
Definition YAa f:=negb(existsb(fun n=>bool_decide(f=strlit n))["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";"verify_stateless_new_payload"]).
Example message_transaction_pointer:forallb(Qag.entry_ok(strlit "ts")YAa)(functions guestAst)=true/\
keeps_key(strlit "ts")YAa Ybf=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reached_byte_order {F} root(start:state 64 F)p s:reached root start p s ->be s=be start.
Proof.
intros R;induction R;[reflexivity|rewrite<-IHR;destruct H;try reflexivity].
all:match goal with E:evaluate(_,?s)=(_,?t) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
End QvJ.
Module QaRf.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qa7V QPV QaPT Qk8.
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQC QaQU QaQB Qlb QaRA QaRD QaRB QaMP QaLa QaLc QaQl QvJ Qbf QaPW Qa6K.
Theorem Ycbs {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->YcaL start h hdr ->reached QG.entry_call start Yb0w s ->Yd3 s h hp live kinds ->live node ->kinds node=extension_block ->Ye2 s h hp live kinds key len ->Ya s(strlit "node")node ->Ynx s key len level ptr size ->Ya s(strlit "go")(n2w 0) ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yb0w,s)=(None,t) ->
(exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\YGD s t h hp live kinds r tag/\YcA t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YgI live child/\memory t=memory s/\globals t=globals s).
Proof.
intros M B Suffix At Pool In Kind Buf N(K&Len&Lv&P&V)Off Bound Low T E.
destruct(YcJL start s t node key level len M At N K Lv Len Bound E)as(en&fin&seg&sl&pl&Site&Run&_&Mem&Gl&RetMem&RetGl&Keep&Exit&Se&Sl&Pl&Seg&Size&A&Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(YbD _ _ _ _ Site),(YbD _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(QvJ.reached_byte_order _ _ _ _ Site),(QvJ.reached_byte_order _ _ _ _ At);reflexivity).
destruct(YVR s en h hp live kinds Mem Gl D BE)as(Pen&Ben).
assert(Te:YcA en hdr)by(apply(Yqk s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:Ya en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_);pose proof(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct(YcaK en fin h hp live kinds hdr node(YP _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_&_&_&R&On&Ns&Nc&Valid&_&M1&G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(YcaO start en fin h hp live kinds hdr node key len level seg sl pl ptr size M B Suffix Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne(Keep(strlit "key")_ ltac:(repeat split;discriminate)K)(Keep(strlit "level")_ ltac:(repeat split;discriminate)Lv)(Keep(strlit "klen")_ ltac:(repeat split;discriminate)Len)
(Keep(strlit "vptr")_ ltac:(repeat split;discriminate)P)(Keep(strlit "vlen")_ ltac:(repeat split;discriminate)V)Se Sl Pl ltac:(rewrite Mem;exact Seg)ltac:(rewrite Mem;exact Size)Bound Short Blen Run)as(r&tag&R& (nh&more&ks&Pf&Hit&Kr&Grow&Buff) &Tf).
destruct(YVR fin t h nh more ks RetMem RetGl D2 B2)as(Pt&Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold Ya;rewrite(Ybi(strlit "go")YcJI eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split]].
+exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]].
+apply(Yqk fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End QaRf.
Module QaRg.
Import QaO9 Qch.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QaL4 Qdr QaM9 QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qa7V QPV QaPT Qk8.
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQC QaQU QaQB Qlb QaLf QaMA QPG Qw0 QaPM QaLV.
Lemma Ycbt {F}(s:state 64 F)h hp live kinds key len pl name:Ye2 s h hp live kinds key len ->w2n pl<w2n len ->Ya s name key ->Ya s(strlit "pl")pl ->exists i,i<16/\eval s(YcJQ name)=Some(ValWord(n2w i)).
Proof.
intros Buf Less K L;pose proof(proj2(YcX9 s h hp live kinds key len Buf)_ Less)as Byte;rewrite n2w_w2n in Byte.
destruct(YboE s(key+pl)%w Byte)as(i&Range&V);exists i;split;[exact Range|].
unfold YcJQ;rewrite(YcJC _ _(key+pl)%w);[exact V|cbn[eval extra.OPT_MMAP];rewrite K,L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Theorem Ycbu(track:bool) {F}(s t:state 64 F)h hp live kinds hdr br child i idx name:Yd3 s h hp live kinds ->live br ->kinds br=branch_block ->YgI live child ->(Ym3 track)s hdr ->w2n hdr<=w2n h ->i<16 ->eval s idx=Some(ValWord(n2w i)) ->Ya s(strlit "br")br ->Ya s name child ->evaluate(Ybbm idx name,s)=(None,t) ->Yd3 t h hp live kinds/\(Ym3 track)t hdr/\(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\locals t=locals s.
Proof.
intros P In Kind V T Low Small I Br Ch E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YcKY s t h hp live kinds br i child addr(Var Local name)P In Kind Small V A Ch E)as(Pt&Buf).
destruct(YbK s t addr(Var Local name)(slot_address br i)child A Ch E)as(_&_&Away);destruct(Ybl _ _ _ _ E)as(Loc&Gl).
pose proof P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_);pose proof(proj1 Blocks br In)as Fit;rewrite Kind in Fit;cbn[Ydr]in Fit;specialize(Above br In).
split;[exact Pt|split;[apply((YcVF track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Cap;apply Away;intros ->;unfold slot_address in Cap;rewrite Yq in Cap by(pose proof(w2n_lt hp);lia);lia]|exact(conj Buf Loc)]].
Qed.
Definition Ycbv {F} := @Ycbu true F.
End QaRg.
Module QaRh.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QZo.
Import QaLa QaLb QaLc QC6 Qak.
Import asm.
Import QaLd QH2 Qyk QVf Qdr QzY QWH QaLe Qw0 Qc5 QaLf QCe QaRg QaQ1 QaOE QaMF QaPW Qzl QPG QcE.
Theorem Ycbw {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJS s ->Yd3 s h hp live kinds ->live br ->kinds br=branch_block ->YgI live child ->Ye2 s h hp live kinds seg sl ->w2n pl<w2n sl ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sal")(sl-pl)%w ->Ya s(strlit "pl")pl ->evaluate(YcJS,s)=(None,t) ->YGD s t h hp live kinds br branch_block/\YcA t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Run.
let q:=eval hnf in YcJS in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args(Ybbm(YcJQ(strlit "seg"))(strlit "ex")),s)=(None,t))in Run.
destruct(YBG _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(Yi guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:Ye2 s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(YcKm _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yq by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':Ya en(strlit "nib")(seg+off)%w/\Ya en(strlit "nlen")(sl-off)%w/\Ya en(strlit "child")child).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&C).
pose proof(YcVO start en u h hp live kinds(seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(YcYL start en u h hp live kinds(seg+off)%w(sl-off)%w child val M B Enter Pool Suf N L C Valid Alloc)as(-> &Pu&Bu).
destruct(YcXQ en u h hp live kinds _ extension_block Pool Pu Bu)as(nh&more&ks&P2&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "ex")hp/\Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Ex&Seg2&Pl2);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(Ycbt after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i&Small&Idx).
destruct(Ycbv after fin h nh more ks hdr br hp i(YcJQ(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf&Tf&Last&_).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End QaRh.
Module QaRi.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QZo.
Import QaLa QaLb QaLc QC6 Qak.
Import asm.
Import QaLd QH2 Qyk QVf Qdr QzY QWH QaLe Qw0 Qc5 QaLf QCe QaRg QaQ1 QaOE QaMF QaPW Qzl QPG QcE QaPO QaM9.
Theorem Ycbx {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJT s ->Yd3 s h hp live kinds ->live br ->kinds br=branch_block ->Ye2 s h hp live kinds rk rl ->w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "br")br ->Ya s(strlit "idx")(n2w i) ->Ya s(strlit "rk")rk ->Ya s(strlit "kal")(rl-pl)%w ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(YcJT,s)=(None,t) ->YGD s t h hp live kinds br branch_block/\YcA t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Run.
let q:=eval hnf in YcJT in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(Ybbm(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(YBG _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yi guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:Ye2 s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(YcKm _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yq by(pose proof(w2n_lt rl);lia);lia).
assert(Args':Ya en(strlit "nib")(rk+off)%w/\Ya en(strlit "nlen")(rl-off)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&P&Len).
destruct(YcXD start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_&_&Tu&_).
destruct(YcKW start en u h hp live kinds(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf N L P Len Alloc)as(-> &Pu&Bu).
destruct(YcXQ en u h hp live kinds _ leaf_block Pool Pu Bu)as(nh&more&ks&P2&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "lf")hp/\Ya after(strlit "idx")(n2w i))by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Lf&Id);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(Ycbv after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf&Tf&Last&_).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End QaRi.
Module QaRj.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QZo.
Import QaLa QaLb QaLc QC6 Qak.
Import asm.
Import QaLd QH2 Qyk QVf Qdr QzY QWH QaLe Qw0 Qc5 QCe QaLf Q5q QaB Qua Qfu QaRi QaRg QaMB QaOB QPG QaPW QcE Qzl.
Theorem Ycby {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJR s ->Yd3 s h hp live kinds ->live br ->kinds br=branch_block ->Ye2 s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "br")br ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(YcJR,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\YGD s t h hp live kinds br branch_block/\YcA t hdr.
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
{ unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybi(strlit "br")p eq_refl _ _ _ Choice I)end;exact BrE. }
destruct(Yl7 u _(Var Local(strlit "br"))br ret BrU Return)as(-> & ->);split;[reflexivity|].
assert(Args:Ya en(strlit "rk")rk/\Ya en(strlit "pl")pl/\Ya en(strlit "kal")(rl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K&PlE&Kal);pose proof(branch_guard en _(rl-pl)%w(n2w 0)Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(Yr8 _ _ _ _ G)in Choice.
destruct(YcKa en u h hp live kinds br(strlit "vptr")(strlit "vlen")ptr size Pool In Kind BrE Pe Ve Choice)as(nh&more&ks&Pf&Member&Kbr&_&Grow&Keep).
split;[exists nh,more,ks;auto 7|exact(YcVJ en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(YnW _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite<-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(Yyq _ _ _ _ _ _ _ _ AtDec Choice)as(iw&last&ReadI&AtSeq&Run& ->).
destruct(Ycbt en h hp live kinds rk rl pl(strlit "rk")Buf Less K PlE)as(i&Small&I);change(eval en(YcJQ(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as<-.
destruct(Ya3 _ _ _ _ Run)as(z&Check&Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in*end.
pose proof(YMP _ _ inner z(YP _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:Ya inner(strlit "br")br/\Ya inner(strlit "idx")(n2w i) /\Ya inner(strlit "rk")rk/\Ya inner(strlit "kal")(rl-pl)%w/\Ya inner(strlit "pl")pl/\Ya inner(strlit "vptr")ptr/\Ya inner(strlit "vlen")size)by(unfold inner,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI&Id&Ki&Ka&PlI&Pi&Vi);exact(Ycbx start inner last h hp live kinds hdr br rk rl pl i ptr size M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Alloc).
Qed.
End QaRj.
Module QaRk.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QZo.
Import QaLa QaLb QaLc QC6 Qak.
Import asm.
Import QaLd QH2 Qyk QVf Qdr QzY QWH QaLe Qw0 Qc5 QCe QaLf Q5q QaB Qua Qfu QaLh QaRB QaRh QaRj QaRg QaPW Qzl QPG QcE.
Theorem Ycbz {F}(start:state 64 F)h hdr:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YcaL start h hdr.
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
assert(First:Yd3 u h hp live kinds/\YcA u hdr/\forall k l,Ye2 s h hp live kinds k l ->Ye2 u h hp live kinds k l).
{ destruct(YcJW start en u _ _ _ DirAt Direct)as[(_&Put)|(_&Skip)].
- destruct(Ycbt en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i&Small&Id).
destruct(Ycbv en u h hp live kinds hdr br child i(YcJQ(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu&Tu&Keep&_);auto.
- rewrite evaluate_eqn in Skip;injection Skip as<-;auto. }
destruct First as(Pu&Tu&KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in*end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in*end.
assert(Ku:forall k w,framed k direct=true ->Ya en k w ->Ya u k w)by(intros k w Fd H;unfold Ya;rewrite(Ybi k direct Fd _ _ _ Direct I);exact H).
assert(Second:YGD u z h hp live kinds br branch_block/\YcA z hdr).
{ destruct(YcJW start u z _ _ _ WrapAt Wrap)as[(Act&Alloc)|(_&Skip)].
- exact(Ycbw start u z h hp live kinds hdr br child seg sl pl M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku(strlit "br")_ eq_refl Be)(Ku(strlit "child")_ eq_refl Ce)(Ku(strlit "seg")_ eq_refl Seg)(Ku(strlit "sal")_ eq_refl Sal)(Ku(strlit "pl")_ eq_refl PlE)Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as<-;split;[exists hp,live,kinds;auto 8|exact Tu]. }
destruct Second as((nh&more&ks&Pz&Bz&Kz&Grow&KeepZ) &Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->Ya s k w ->Ya z k w).
{ intros k w Fd Fw Ne H;unfold Ya;rewrite(Ybi k wrap Fw _ _ _ Wrap I),(Ybi k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(Ycby start z fin h nh more ks hdr br rk rl pl ptr size ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf))Rem Low Tz(K(strlit "br")_ eq_refl eq_refl ltac:(discriminate)Br)(K(strlit "rk")_ eq_refl eq_refl ltac:(discriminate)Rk)(K(strlit "rl")_ eq_refl eq_refl ltac:(discriminate)Rl)(K(strlit "pl")_ eq_refl eq_refl ltac:(discriminate)Pl)(K(strlit "vptr")_ eq_refl eq_refl ltac:(discriminate)P)(K(strlit "vlen")_ eq_refl eq_refl ltac:(discriminate)V)Last)as(R& (nh2&final&tags&Pf&Bf&Kf&Grow2&KeepF) &Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Bf|split;[exact Kf|split]]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1&X);destruct(Grow2 n H1)as(H2&Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.
End QaRk.
Module QaRl.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaL2 QaMM Qyk QaMN QsA QaMO QaM7 QPV Qfv Qa6G QNp Qqo QaM6 QaP6 QaOo QcE QaMP QaQh Qw0 Qa6K QDV QaRf QaRk QaQw QaQl QaLZ QaFq QaPW.
Theorem Ycc0 {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yta s ->Yd3 s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ye2 s h hp live kinds key len ->Ynx s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yta,s)=(None,t) ->
(exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\YGD s t h hp live kinds r tag/\YcA t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in
Yd3 t h hp live kinds/\YcA t hdr/\Ye2 t h hp live kinds key len/\Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YgI live child/\
forall a,Y98 live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2)in Tag;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yta in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(YnW _ _ _ _ G)in E;destruct(Yyq _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yzj s node 0(n2w 2)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya3 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 2))by reflexivity.
destruct(YcGJ en x(n2w 2)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya3 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y59;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof(YcWF en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcL7 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 2))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 2)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)Ku)as T2.
rewrite(YnW _ _ _ _ T1),(Yr8 _ _ _ _ T2)in Choice.
assert(Args:Ynx u key len level ptr size)by(unfold Ynx,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _(If ?g ?yes(If ?f ?m ?n))_=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes(If f m n)u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
destruct(Ycbs start u z h hp live kinds hdr node key len level ptr size M B(Ycbz start h hdr M B Low)Ext Post In Kind(KeepBuf _ _ Buf)Nu Args Off Bound Low Tu Choice)as[(r&tag&R&Done& (nh&more&ks&Pf&Hit&Kr&Grow&Bf) &Tf)|(R&On&Ns&Nc&Valid&Mem&Gl)].
- left;exists r,tag;split;[apply YcI;[discriminate|exact R]|split;[apply YcI;[discriminate|exact Done]|split;[exists nh,more,ks;split;[exact Pf|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]|exact Tf]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D&_&BE&_);destruct(YVR u z h hp live kinds Mem Gl D BE)as(Pz&Bz).
assert(Tz:YcA z hdr)by(apply(Yqk u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
right;cbv zeta;change(memory(YcQ s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply YcI;[discriminate|exact R]|split;[apply YcI;[discriminate|exact On]|split;[apply YcI;[discriminate|exact Ns]|split;[apply YcI;[discriminate|exact Nc]|split;[exact Valid|]]]]]]]].
intros a Hit;destruct(Ybi3 en u node C Ne W)as(_&Away).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(YcJH(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(YcZy _ _ _ Hit))as Out;apply Away;unfold Ybu4 in Out;tauto.
Qed.
End QaRl.
Module QaRm.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QPV QaLY QaLX QaQi QaQj QaMP QcE QaMH QPG Qzl Qw0 QaQv QaQl QaQw QaR9 QaRl Q6q QaPW.
Theorem Ycc1 {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yec s ->Yd3 s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->insertion_parent live kinds root oldslot ->(oldslot=n2w 0 \/memory s oldslot=Word node) ->Ye2 s h hp live kinds key len ->Ynx s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yec,s)=(None,t) ->
(exists r,Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")r/\path_returned_root t h r/\YcA t hdr) \/
(let next:=(node+n2w 48)%w in let child:=theWord(memory t next)in exists pub,live pub/\Ya t(strlit "result")pub/\
Yd3 t h hp live kinds/\YcA t hdr/\Ye2 t h hp live kinds key len/\
Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")next/\Ya t(strlit "node")child/\YgI live child).
Proof.
intros M Base At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(Yyq _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya3 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya3 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcY _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Ynx en key len level ptr size)by(unfold en,Ynx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(Ycc0 start en z h hp live kinds node key len level ptr size hdr M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as Act.
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybi(strlit "slot")Yta eq_refl _ _ _ Choice I)|rewrite(Ybi(strlit "result")Yta eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YP _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybi(strlit "go")YZF eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r&tag&R&Off& (nh&more&ks&Pz&Hit&Kr&Grow&Bz) &Tz)|(Pz&Tz&Bz&R&On&Ns&Nc&Valid&OldCells)].
- destruct(YcaI z fin h nh more ks hdr root oldslot r C Pz Tz Low(YcaG _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&_).
left;exists pub;split;[repeat(apply YcI;[discriminate|]);exact(Go _ Off)|split;[repeat(apply YcI;[discriminate|]);exact Res|split;[apply Y59;exists nh,more,ks;exact(conj Pf(or_intror Live))|exact Tf]]].
- destruct(YcaI z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&Bf&Mem&Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_&Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf&Cf).
right;cbv zeta;exists pub;change(memory _)with(memory fin);rewrite Same.
split;[exact Live|split;[repeat(apply YcI;[discriminate|]);exact Res|split;[exact Pf|split;[exact Tf|split;[exact(Bf _ _ Bz)|split;[repeat(apply YcI;[discriminate|]);exact(Go _ On)|split;[repeat(apply YcI;[discriminate|]);exact Sf|split;[repeat(apply YcI;[discriminate|]);exact Cf|exact Valid]]]]]]]].
Qed.
End QaRm.
Module QaRn.
Import QaO9 Qch.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QPV QaLY QaLX QaQi QaQj QaMP QcE QaMH QPG Qzl Qw0 QaQv QaQl QaQw QaQz QaPW QaLy Q6q QaR0 QaR7 QaP7 QaMF QaR8 QaQx QaRm QaMK QaPx.
Definition Ycc2 {F}(s:state 64 F)h hdr:=exists r,Ya s(strlit "go")(n2w 0) /\Ya s(strlit "result")r/\path_returned_root s h r/\YcA s hdr.
Definition Ycc3(track:bool) {F}(s:state 64 F)h hp live kinds hdr key len:=exists root slot child,live root/\Ya s(strlit "result")root/\Y98 live kinds slot/\Ya s(strlit "slot")slot/\
YgI live child/\Ya s(strlit "node")child/\memory s slot=Word child/\Ya s(strlit "go")(n2w 1) /\
Yd3 s h hp live kinds/\(Ym3 track)s hdr/\Ye2 s h hp live kinds key len.
Definition Ycc4 {F} := @Ycc3 true F.
Theorem Ycc5 {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yec s ->Yd3 s h hp live kinds ->live root ->YgI live node ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Y98 live kinds slot ->memory s slot=Word node ->Ye2 s h hp live kinds key len ->Ynx s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yec,s)=(None,t) ->Ycc2 t h hdr \/Ycc4 t h hp live kinds hdr key len.
Proof.
intros M B Site P Live Child N Sl R Parent Cell Buf Keys Bound Low T E.
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact(Yca6 start s t h hp live kinds hdr root slot key len level ptr size M B Site P Live N Sl R Parent Buf Keys Bound Low T E).
- destruct Child as[Z|In];[contradiction|];pose proof P as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag.
destruct(kinds node)eqn:Kind.
+exfalso;apply(YcKx s t node(YP _ _(proj1 M)_ _ Site)N Nz E);exact Tag.
+left;exists root;exact(YcaF start s t h hp live kinds hdr root slot node key len level ptr size M B Site P Live In Kind Nz N Sl R Parent Buf Keys Bound Low T E).
+destruct(Ycc1 start s t h hp live kinds hdr root slot node key len level ptr size M B Site P In Kind Nz N Sl R(or_intror(conj Live Parent))(or_intror Cell)Buf Keys Bound Low T E)as[Done|(pub&V&Res&Pf&Tf&Bf&Go&Slot&Nd&Link)].
*left;exact Done.
*right;set(next:=(node+n2w 48)%w)in*;exists pub,next,(theWord(memory t next));split;[exact V|split;[exact Res|split;[exists node;split;[exact In|left;auto]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
+destruct(Yca1 start s t h hp live kinds hdr root slot node key len level ptr size M Site P In Kind Nz N Sl R Parent Cell Buf Keys Bound Low T E)as(Pf&Tf&Bf&Res& [Off|(i&Small&Go&Slot&Nd&Link)]).
*left;exists root;split;[exact Off|split;[exact Res|split;[apply Y59;exists hp,live,kinds;exact(conj Pf(or_intror Live))|exact Tf]]].
*right;set(next:=slot_address node i)in*;exists root,next,(theWord(memory t next));split;[exact Live|split;[exact Res|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End QaRn.
Module QaRo.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Qa6S Qds Qua QaY Qfu QZo QaLS.
Import QaLY QaQk QaQl QaMP QPG QcE QaQt QaQu Qw0 Q6q Qzl QaQx QaQy QaRn.
Theorem Ycc6 {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->Yca2 start h hdr lower.
Proof.
intros M B Low s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds root slot node key len level ptr size At Go Res Sl N Cell Pool Table Root Node Parent Buf Keys Bound E Time.
assert(G:eval s Ye3=Some(ValWord(n2w 1)))by(cbn[Ye3 Yyf eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yec,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfT Yec eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yec(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(Ycc5 start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size M B Site Pool Root Node N Sl Res Parent Cell Buf Keys Bound Low Table Row)as[(r&Off&R&Pr&Tt)|(pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB)].
+assert(Stop:eval u Ye3=Some(ValWord(n2w 0)))by(cbn[Ye3 Yyf eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While Ye3 Yec)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcZt start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Yec=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybi name Yec Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
exact(IH(clock u)ltac:(lia)u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd Link P T Vpub Ch Slot KeyB(conj K(conj L(conj Lv(conj V Size))))Fit E Time).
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
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 QgW Qan Qge QaKr Qay QaB QRm Qgs QBz QaKt Qds QaOn QaPE Qai QaM2 QaOW QaOm QaOk QRR QaKq QaPB QaQf QaKy Q6q QaLq QaS.
Definition Ycc7 {F}(start:state 64 F)h hdr lower:=forall s t old,reached QG.entry_call start Yx4 s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->old<>n2w 0 ->memory s h=Word old ->YXL s h ->
(theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3) ->YaJ(w2n hdr)(globals s) ->YcA s hdr ->evaluate(Yx4,s)=(None,t) ->lower<=clock t ->path_replacement t h/\YcA t hdr.
End QaRp.
Module QaRq.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY QaMH QaL2 QaMM Qyk QaMN QsA Qw0 QaMO QaM7 QNp Qqo QaM6 QaMP QaLz Qa6S Qds Qua QaY Qfu Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Q0C QaKy QZo QaLv QaLq QaLy QaM0 QaMR QaM1 QaLu Q6q QaP9 QcE QaQu QaRp.
Theorem Ycc8 {F}(start:state 64 F)h hdr lower:mapped start ->YcZu start h hdr lower ->Ycc7 start h hdr lower.
Proof.
intros M Body s t node At H Old Nz Cell Own Tag Floor Table E Time;destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YET;exact E]]]. }
assert(D:FLOOKUP Yh(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcJz s h Own)as(key&len&Pair&hp&out&dst&root&sec&live&kinds&Layout&Data&Upper).
destruct Layout as(Ptr&Hash&Idx&Room&Low&KLow&Above& (Root&Secure) &Blocks&Graph&Valid&Paths&High).
rewrite Cell in Root;injection Root as<-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as V;destruct Tag as[Tag|Tag];rewrite Tag in V;destruct(kinds node);try discriminate V;auto).
assert(Pool:Yd3 s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:Ye2 s h hp live kinds key len)by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr"))as[p|],(FLOOKUP(locals s)(strlit "vlen"))as[l|];try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn[List.map]in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
destruct(Yfh p ltac:(congruence))as(ptr& ->);destruct(Yfh l ltac:(congruence))as(size& ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Ynx entry key len(n2w 0)ptr size)by(unfold entry,Ynx,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(YcZv start entry z h hp live kinds node key len ptr size v hdr lower Body Visit N Pool In Nz Kind Buf Keys Table Run Time)as(r& -> &GraphRoot&Tab).
split;[|exact Tab];eapply(YcJw _ h r);[| |exact GraphRoot];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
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
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 QgW Qan Qge QaKr Qay QaB QRm Qgs QBz QaKt Qds QaOn QaPE Qai QaM2 QaOW QaOm QaOk QRR QaKq QaPB QaQf QaKy QaLq QaS QaRp QaQy QaRq QaQu QaMP Qzl Q6q QPG Qa6K Qlf Qh1.
Definition Ycc9 {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds node key len ptr size,reached QG.entry_call start(While Ye3 Yec)s ->Ya s(strlit "node")node ->Ya s(strlit "result")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->Yd3 s h hp live kinds ->live node ->node<>n2w 0 ->kinds node=extension_block ->Ye2 s h hp live kinds key len ->Ynx s key len(n2w 0)ptr size ->YcA s hdr ->evaluate(While Ye3 Yec,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "result")r/\path_returned_root t h r/\YcA t hdr.
End QaRr.
Module QaRs.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Qa6S Qds Qua QaY Qfu QZo QaLS.
Import QaLY QaQk QaQl QaMP QPG QcE QaQt QaQu Qw0 Q6q Qzl QaRo QaRm QaQy QaRr.
Theorem YccA {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->Ycc9 start h hdr lower.
Proof.
intros M B Low s t hp live kinds node key len ptr size At N Res Slot Go Pool In Nz Kind Buf Keys Table E Time.
assert(G:eval s Ye3=Some(ValWord(n2w 1)))by(cbn[Ye3 Yyf eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yec,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfT Yec eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yec(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(Ycc1 start(dec_clock s)u h hp live kinds hdr(n2w 0)(n2w 0)node key len(n2w 0)ptr size M B Site Pool In Kind Nz N Slot Res(or_introl eq_refl)(or_introl eq_refl)Buf Keys(N.le_0_l _)Low Table Row)as[(r&Off&R&Ready&Tab)|(pub&Member&R&P&T&KeyB&On&Sl&Nd&Ch)].
+assert(Stop:eval u Ye3=Some(ValWord(n2w 0)))by(cbn[Ye3 Yyf eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While Ye3 Yec)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcZt start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Yec=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybi name Yec Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
set(slot:=(node+n2w 48)%w)in*;set(child:=theWord(memory u slot))in*.
apply(Ycc6 start h hdr lower M B Low u t hp live kinds pub slot child k l lev v n Next On R Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact Member|exact Ch|exists node;split;[exact In|left;auto]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
Qed.
End QaRs.
Module QaRt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 QgW Qan Qge QaKr Qay QaB QRm Qgs QBz QaKt Qds QaOn QaPE Qai QaM2 QaOW QaOm QaOk QRR QaKq QaPB QaQf QaKy Q6q QaLq QaS QaRs QaRo QaQy QaRq QaRp QaQu QaMP QPG.
Theorem YccB {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YcWq start h hdr lower.
Proof.
intros M B Low Prior Saved.
assert(Ins:Ycc7 start h hdr lower).
{ apply(Ycc8 start h hdr lower M).
intros s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz[Kind|Kind]Buf Args T Loop Bound.
- exact(YccA start h hdr lower M B Low s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz Kind Buf Args T Loop Bound).
- exact(Yca3 start s t h hp live kinds hdr node key len(n2w 0)ptr size lower M B Low(Ycc6 start h hdr lower M B Low)Hit Go Slot N P T In Kind Nz Buf Args(N.le_0_l _)Loop Bound). }
intros del s t old;destruct del;cbv zeta;intros Hit H N Nz Cell Graph Tag Alloc Tab E Time.
- exact(YcZ9 start s t h old hdr lower M B Prior Saved Hit H N Graph Cell Low Tab E Time).
- apply(Ins s t old Hit H N Nz Cell Graph);tauto.
Qed.
Theorem YccC input ctxt s0 k head t hdr h lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n hdr<=w2n h ->reached QG.entry_call start Yu4 head ->YcWD head hdr h ->evaluate(Yu4,head)=(None,t) ->lower<=clock t ->YcWD t hdr h.
Proof.
intros D start Prior Saved Low Hit Inv E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
exact(YcWu input ctxt s0 k head t hdr h lower D Prior Saved(YccB start h hdr lower M(Yae _ _ _ D)Low Prior Saved)Low Hit Inv E Time).
Qed.
End QaRt.
Module QaRu.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qaw QaOJ QgG QaNn QaL QaOK QaOL Qmt QcX Qa8G Q5q Qda QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA Qay QlM.
Theorem YccD {F}(s t:state 64 F)mark ret:code s=Yh ->Yo s mark ->evaluate(Yi guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->Yo t mark.
Proof.
intros C Hp E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&_&Look&Run&Tail& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YOL Look)as ->.
destruct(Yl7(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(av&body&ps&sh&h&fin&end_&_&_&New&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&final&_&Phase& ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in*end.
assert(Mk:Ya head(strlit "mark")mark)by(unfold head,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq Yu4 index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Yu4,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfT Yu4 eq_refl _ _ _ Loop)as Bad;contradiction. }
assert(Mp:Ya post(strlit "mark")mark)by(unfold Ya;rewrite(Ybi(strlit "mark")Yu4 eq_refl head post None Loop Logic.I);exact Mk).
destruct(YaD(Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ post final ret eq_refl Phase)as(after&Root&Rest).
destruct(YaD(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ after final ret eq_refl Rest)as(released&Release&End).
assert(Ma:Ya after(strlit "mark")mark)by(unfold Ya;rewrite(YhL _ _ _ _ Root);exact Mp).
assert(Ca:code after=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Root),(evaluate_code_invariant _ _ _ _ Loop);change(code fin=Yh);rewrite(evaluate_code_invariant _ _ _ _ New);exact C).
destruct(YbVL after released mark Ca Ma Release)as(_&_&Gr).
destruct(Yl7 released final(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
change(Yo released mark);unfold Yo;rewrite Gr,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YccE {F}(s t:state 64 F)args low:code s=Yh ->YaJ low(globals s) ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")args,s)=(None,t) ->YaJ low(globals t).
Proof.
intros C(mark&Hp&B)E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&_&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->;exists mark;split;[exact(YccD(set_locals ls(dec_clock s))mid mark rv C Hp Body)|exact B].
Qed.
End QaRu.
Module QaRv.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qaw QaOJ QgG QaNn QaL QaOK QaOL Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA.
Theorem YccF input ctxt s0 k s t hdr dst lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_build_mpt_indexed)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->YcVp start h hdr en) ->YaJ(w2n hdr)(globals s) ->YcA s hdr ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Yi guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcA t hdr.
Proof.
intros D start At Prior Saved Fill(mark&Hp&Low&Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YOL Look)as ->.
destruct(Yl7(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yi guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFN inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcHd start u M B Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:YcA u hdr).
{ apply(Yqk s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq Yu4 index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Yu4,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfT Yu4 eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YcWD head hdr mark).
{ split;[exact(YcJk u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(Head:reached QG.entry_call start Yu4 head)by(eapply reached_child;[exact To|apply seq_left_run]).
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(YccC input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph&Tpost&Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
apply(YcVq start post final mark hdr dst mark ret lower M B Low(Fill mark Low)Post Graph Handle);try assumption.
- unfold Ya;rewrite(Ybi(strlit "out")Yu4 eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybi(strlit "mark")Yu4 eq_refl head post None Loop Logic.I);exact Mark.
Qed.
End QaRv.
Module Qhj.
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
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB.
Import Qge QoM QgW QaNo QaN Qgs Qgm QdS Qab.
Definition YccG(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "txr" /\ f=strlit "alloc")|_=>false end.
Definition YccH:=match prefix_target YccG[]byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition tx_root_allocation:=DecCall(strlit "txr")One(strlit "alloc")[panLang.Const(n2w 32)]YccH.
Definition YccI(p:prog 64):=match p with Seq(panLang.Call _ f[_;_;Var Local k])_=>bool_decide(f=strlit "build_mpt_indexed" /\ k=strlit "txr")|_=>false end.
Example tx_root_steps:prefix_target YccG[]byte_tail=Some tx_root_allocation/\
prefix_target YccI[strlit "txr"]YccH=Some indexed_transactions/\
forallb(YaG YccG writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YccJ {F}(s t:state 64 F)hdr ret:mapped s ->Yo s hdr ->w2n hdr<=w2n Yz ->evaluate(Yf6,s)=(Some(panSem.Return ret),t) ->exists pre last dst,reached Yf6 s indexed_transactions pre/\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(strlit "txr")dst/\
w2n hdr<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
intros M H Cap Run;destruct tx_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb90 _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Yf6 s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Ynf Yf6 s(w2n hdr) (proj1 M)_ YccG Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaU _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcU0 s entry z Yf6(strlit "txr")YccH 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&_&Room&Limit&Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre&last&Next&Slots&End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qhj.
Module QfY.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbw QbC Qax QN QT Q1S Qbj.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_spine(p:prog 64):bool:=if mark p then match p with Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a&&checked_spine b|Dec _ _ _ b=>checked_spine b|DecCall _ _ f _ b=>allowed f&&checked_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Lemma YUs {F} p:checked_spine p=true ->forall(s t:state 64 F)goal,code s=Yh ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya2 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(Yfi _ _ _ _ C Edge)as Cu;cbn[checked_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso;first[pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence|pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem YccK {F} p(s u v:state 64 F)goal:checked_spine p=true ->code s=Yh ->mark goal=true ->reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply YbAP;[exact(YUs p Q s u goal C A Mark)|exact(YUs p Q s v goal C B Mark)].
Qed.
End Spine.
End QfY.
Module Qg0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 QgW Qan Qge Qhj QfY.
Definition YccL f:=negb(bool_decide(f=strlit "payload_header" \/f=strlit "run_attempt" \/f=strlit "verify_stateless_new_payload" \/f=strlit "main" \/f=strlit "attempt_l1" \/f=strlit "attempt_l2" \/f=strlit "attempt_l3" \/f=strlit "attempt_l4" \/f=strlit "attempt_l5" \/f=strlit "attempt_l6" \/f=strlit "attempt_l7")).
Example header_trie_single_site:forallb(YaG YccI YccL)(functions guestAst)=true/\
checked_spine YccI YccL Yf6=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YccM {F}(s t pre:state 64 F)hdr ret:mapped s ->Yo s hdr ->w2n hdr<=w2n Yz ->evaluate(Yf6,s)=(Some(panSem.Return ret),t) ->reached Yf6 s indexed_transactions pre ->exists dst,Ya pre(strlit "txr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
intros M H Cap Run At.
destruct(YccJ s t hdr ret M H Cap Run)as(p&last&dst&Site&_&Facts).
assert(U:p=pre)by(eapply(YccK YccI YccL(proj1 header_trie_single_site)Yf6 s p pre indexed_transactions(proj2 header_trie_single_site) (proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qg0.
Module QaRw.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI QaOJ QgG QaNn QaL QaOK QaOL Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA QaOS QaRu QgW QaRv Qg0 Qgs QfZ Qge QfB QdS QeC Qad Qaw.
Definition YccN:exp 64:=Op asm.Add[Panop Mul[Var Local(strlit "nwd");panLang.Const(n2w 16)];panLang.Const(n2w 16)].
Definition YccO:=Call(Some(Some(Global,strlit "wd_rlp_slices"),None))(strlit "alloc")[YccN].
Theorem YccP {F}(s t:state 64 F)hp n:code s=Yh ->Yo s hp ->Ya s(strlit "nwd")n ->evaluate(YccO,s)=(None,t) ->let bytes:=((n*n2w 16)+n2w 16)%w in let next:=Yab hp bytes in
globals t=(globals s|+ (strlit "heap_ptr",ValWord next)) |+ (strlit "wd_rlp_slices",ValWord hp) /\
locals t=locals s/\memory t=memory s/\w2n next<=w2n Yz/\(w2n hp<=w2n Yz ->w2n hp+w2n bytes<=w2n next).
Proof.
intros C Hp N E;cbn zeta.
assert(A:eval s YccN=Some(ValWord((n*n2w 16)+n2w 16)%w)).
{ unfold YccN;cbn[eval extra.OPT_MMAP];rewrite N;reflexivity. }
unfold YccO in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Bytes:Ya entry(strlit "n")((n*n2w 16)+n2w 16)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU entry z _ _ C Bytes B)as(base&At&Room&Lim& -> &Mem&G).
change(Yo s base)in At;unfold Yo in Hp,At;rewrite Hp in At;injection At as<-.
split;[change((globals z|+ (strlit "wd_rlp_slices",ValWord hp))=(globals s|+ (strlit "heap_ptr",ValWord(Yab hp((n*n2w 16)+n2w 16)%w))) |+ (strlit "wd_rlp_slices",ValWord hp));rewrite G;reflexivity|split;[reflexivity|split;[exact Mem|auto]]].
Qed.
End QaRw.
Module QaRx.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI QaOJ QgG QaNn QaL QaOK QaOL Qmt Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA QaOS QaRu QgW QaRv Qg0 Qgs QfZ Qge QfB QdS QeC Qad Qaw QcX QaRw.
Definition YccQ:=match YwQ with Dec _ _ _(Seq _(Dec _ _ _ q))=>q|_=>panLang.Skip end.
Definition YccR:=match YccQ with Seq p _=>p|_=>panLang.Skip end.
Definition YLz:=match YccQ with Seq _ q=>q|_=>panLang.Skip end.
Theorem YccS {F}(s t:state 64 F)hdr dst ret:mapped s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")dst ->evaluate(YwQ,s)=(Some(panSem.Return ret),t) ->exists n base next head last,reached YwQ s YccQ head/\evaluate(YccQ,head)=(Some(panSem.Return ret),last) /\
eval s(Ykh(strlit "pl")56)=Some(ValWord n) /\Ya head(strlit "i")(n2w 0) /\Ya head(strlit "nwd")n/\Ya head(strlit "wr")dst/\
FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\Yo head next/\
w2n hdr<=w2n base/\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next/\w2n next<=w2n Yz/\
memory head=memory s/\(YcA s hdr ->YcA head hdr).
Proof.
intros M(base&Hp&Low&Cap)Dest E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&z&Read&_&Site&Body& ->).
destruct(Yg4 _ _ _ Read)as(n& ->).
set(en:=set_var(strlit "nwd")(ValWord n)s)in*.
destruct(YaD YccO _ en z ret eq_refl Body)as(u&Alloc&Tail).
assert(N:Ya en(strlit "nwd")n)by reflexivity.
destruct(YccP en u base n(proj1 M)Hp N Alloc)as(Gu&Lu&Mem&Limit&Room).
set(next:=Yab base((n*n2w 16)+n2w 16)%w)in*.
lazymatch type of Tail with evaluate(?p,_)=_=>assert(At:reached YwQ s p u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Alloc])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At Tail)as(i&last& [= <-] &_&Hit&Run& ->).
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
exists n,base,next,head,last;refine(conj Hit(conj Run(conj Read(conj eq_refl(conj _(conj _(conj _(conj _(conj Low(conj(Room Cap) (conj Limit _))))))))))).
- unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N.
- unfold head,en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dest.
- change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(Yo u next);unfold Yo;rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- split;[exact Mem|].
intro T;apply(Yqk s head hdr hdr T(N.le_refl _));[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ _;change(memory u a=memory s a);rewrite Mem;reflexivity].
Qed.
Theorem YccT {F}(s t:state 64 F)hdr dst ret:mapped s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")dst ->evaluate(YwQ,s)=(Some(panSem.Return ret),t) ->exists n base next head last,reached YwQ s YccQ head/\evaluate(YccQ,head)=(Some(panSem.Return ret),last) /\
eval s(Ykh(strlit "pl")56)=Some(ValWord n) /\Ya head(strlit "i")(n2w 0) /\Ya head(strlit "nwd")n/\Ya head(strlit "wr")dst/\
FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\Yo head next/\
w2n hdr<=w2n base/\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next/\w2n next<=w2n Yz/\
(YcA s hdr ->YcA head hdr).
Proof.
intros M Floor D E;destruct(YccS s t hdr dst ret M Floor D E)as(n&base&next&head&last&Hit&Run&Read&I0&Count&W&Slots&Hp&Lo&Size&Cap&_&Tab).
exists n,base,next,head,last;repeat first[assumption|split].
Qed.
End QaRx.
Module QaRy.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qaw QaOJ QgG QaNn QaL QaOK QaOL Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA QaOS QaRu QgW QaRv Qg0 Qgs QfZ Qge QfB QdS QeC.
Lemma YccU {F}(s t:state 64 F)array count out dst hdr:mapped s ->YaJ(w2n hdr)(globals s) ->YcA s hdr ->eval s count=Some(ValWord(n2w 0)) ->eval s out=Some(ValWord dst) ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")[array;count;out],s)=(None,t) ->YcA t hdr.
Proof.
intros M(mark&Hp&Low&Fit)Tab N O Dlow Dfit E.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,O in Args;destruct(eval s array);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Nz:Ya en(strlit "n")(n2w 0))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(D:Ya en(strlit "out")dst)by reflexivity.
destruct(YcVn en mid mark dst rv M Hp Fit Nz D Dfit Body)as(_&Globals&Older).
apply(Yqk en mid hdr hdr Tab(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros;apply Older;lia].
Qed.
End QaRy.
Module Qg3.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI QaOJ QgG QaNn QaL QaOK QaOL Qmt Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA QaOS QaRu QgW QaRv Qg0 Qgs QfZ Qge QfB QdS QeC Qad Qaw QcX QaRw QaRx QaRy.
Definition YccV:=match YccR with While _ row=>row|_=>panLang.Skip end.
Definition YJ7:=match YLz with Seq _ p=>p|_=>panLang.Skip end.
End Qg3.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qg3 QaL QaG Qa0.
Definition YccW:=match YccV with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YccX {F}(s t:state 64 F)base i buf size:FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "e")=Some(panSem.RStruct[ValWord buf;ValWord size]) ->evaluate(YccW,s)=(None,t) ->let slot:=(base+i*n2w 16)%w in
locals t=locals s|+ (strlit "i",ValWord(i+n2w 1)%w) /\ globals t=globals s/\
memory t slot=Word buf/\ memory t(slot+n2w 8)%w=Word size/\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base I Pair Run;cbn zeta.
destruct(Ya3 _ _ _ _ Run)as(u&A&Rest).
destruct(Ya3 _ _ _ _ Rest)as(v&B&Adv).
destruct(Ybl _ _ _ _ A)as(Lu&Gu).
destruct(Ybl _ _ _ _ B)as(Lv&Gv).
set(slot:=(base+i*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de ?val,s)=_=>assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity);assert(V:eval s val=Some(ValWord buf))by(cbn[eval];rewrite Pair;reflexivity)end.
destruct(YbK _ _ _ _ _ _ D V A)as(_&Wa&Fa).
lazymatch type of B with evaluate(Store ?de ?val,u)=_=>assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Gu,Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity);assert(V':eval u val=Some(ValWord size))by(cbn[eval];rewrite Lu,Pair;reflexivity)end.
destruct(YbK _ _ _ _ _ _ D' V' B)as(_&Wb&Fb).
assert(Ne:slot<>(slot+n2w 8)%w).
{ intro Eq;apply(f_equal(fun x=>(x-slot)%w))in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate. }
destruct(YcY _ _ _ _ Adv)as(val&Inc& ->).
cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,I in Inc;injection Inc as<-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qfu Qml Qa2t Qa28 Qpm QdI QPU Qa84 QaO Qa8A Qa89 Qa86 Qa87 Qa88.
Local Opaque Ykv.
Import Q7q Qa8C Qa8B Qa8D Qa8E Qa8F Qa7o.
Import alignment.
Import Qa8G Qa8H Qa8J Qa8I Qfu Qa8K Qa8W Qa82 QnN QbI Qa86 QoE QfI.
Theorem YccY {F} (s t:state 64 F)payload tail ret:mapped s ->Ya s(strlit "payload")payload ->evaluate(DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"]tail,s)=(Some(panSem.Return ret),t) ->exists entry fin:state 64 F,evaluate(tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ globals t=globals fin/\
locals entry=locals s|+ (strlit "hl",ValWord(n2w(Ykv payload))) /\mapped entry/\
globals entry=globals s/\memory entry=memory s/\be entry=be s.
Proof.
intros Map Pay E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Measure&Run& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Pay in A;injection A as<-;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yh(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yi guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn L)as(w& [= <-] &Arg& ->).
assert(Pure:@Y3U F(Yi guestFn_rlp_list_header_len)).
{ apply(YTh(arithmetic_function 4) (Ytn 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals ls(dec_clock s))z _(proj1 Map)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YbH0(set_locals ls(dec_clock s))z payload rv(proj1 Map)Arg Measure)as ->.
pose proof(YQ _ _ _ _ Measure Map)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(D&_&BE&_).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]]];auto.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu.
Definition finish_list_tail:=match Yi guestFn_rlp_finish_list with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Theorem YccZ {F}(s t:state 64 F)dst n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "hl")(n2w 1) ->Ya s(strlit "payload")(n2w n) ->n<=48 ->w2n dst+64<dimword 64 ->evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)) /\globals t=globals s/\YdH s t(w2n dst)64.
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaD copy _ _ _ _ eq_refl E)as(u&Copy&R).
destruct(YaD header _ _ _ _ eq_refl R)as(v&Header&End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w 1)%w))by(unfold finish_copy_dst;cbn[eval OPT_MMAP loc];rewrite D,H;reflexivity).
assert(Pos:w2n(dst+n2w 1)%w=w2n dst+1)by(apply Yq;lia).
destruct(QgA.copy_call_range s u finish_copy_dst finish_copy_source(loc "payload")_ n(proj1 M)A P
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as(Lu&W).
assert(Gu:globals u=globals s)by(exact(globals_check_sound _ YAP copy eq_refl s u _(proj1 M)Copy)).
pose proof(YQ _ _ _ _ Copy M)as Mu.
destruct(YbE _ _ _ _ _ Header Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Lu,D,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yi guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(Ybfs entry z dst val(proj1 Mu)eq_refl ltac:(lia)Call)as(k&K&_&Gz&Z)end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(1+n)))).
{ cbn[eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64(n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(Yl7 _ _ _ _ _ Rv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by(cbn[set_locals dec_clock]in*;lia);apply W;lia]].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS0 QaS1 QaY Qa86.
Theorem Ycca {F}(s t:state 64 F)dst n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_end")(dst+n2w(9+n))%w ->n<=48 ->w2n dst+64<dimword 64 ->evaluate(Yi guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)) /\globals t=globals s/\YdH s t(w2n dst)64.
Proof.
intros M D P Bound Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&V&E& ->).
cbn[eval OPT_MMAP]in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v)in V.
rewrite<-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as<-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s)in E.
assert(Pay:Ya st(strlit "payload")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YccY st z(n2w n)finish_list_tail ret M Pay E)as(entry&fin&Tail&Mem&Gl&L&Me&Ge&We&_).
assert(W:Ykv(n2w n)=1).
{ unfold Ykv;cbn[asm.word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 55:word 64))with 55;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(55<? n)eqn:C;[apply N.ltb_lt in C;lia|reflexivity]. }
rewrite W in L.
assert(Ds:Ya entry(strlit "dst")dst)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:Ya entry(strlit "hl")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:Ya entry(strlit "payload")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(YccZ entry fin dst n ret Me Ds H Pn Bound Fit Tail)as(R&G&Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Yccb:=match Yi guestFn_encode_withdrawal_rlp with|DecCall _ _ _ _(Dec _ _ _ rest) =>rest|_=>Skip end.
Definition Yccc:=match Yccb with|DecCall _ _ _[_;v]_=>v|_=>Const(n2w 0)end.
Theorem Yccd {F} (s t:state 64 F)buf ret:mapped s ->Ya s(strlit "buf")buf ->Ya s(strlit "p")(buf+n2w 9)%w ->w2n buf+180<dimword 64 ->evaluate(Yccb,s)=(Some(panSem.Return ret),t) ->exists u fin n,evaluate(YcUl,u)=(Some(panSem.Return ret),fin) /\
mapped u/\ Ya u(strlit "buf")buf/\ 24<=n<=48/\
Ya u(strlit "p")(buf+n2w(9+n))%w/\ globals u=globals s/\
YdH s u(w2n buf+9)n/\ memory t=memory fin/\globals t=globals fin.
Proof.
intros M Buf P Fit E;set(p:=(buf+n2w 9)%w)in*.
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yq;lia).
change(evaluate(DecCall(strlit "w")One(strlit "rlp_encode_word")[loc "p";Yccc]
(Seq cursor_advance YcUk),s)=(Some(panSem.Return ret),t))in E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Tail& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s Yccc)as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
destruct(Yav5 Yccc s v eq_refl V)as(w& ->).
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2C,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(YbDn entry z p w val(proj1 M)eq_refl eq_refl ltac:(lia)Call)as(k&K& -> &G&Mem)end.
destruct(YaD cursor_advance _ _ _ _ eq_refl Tail)as(next&Adv&Rest).
destruct(YbEe _ _ _ _ _ P Adv)as(Pn&Gn&Mn).
assert(Mnxt:mapped next)by(eapply YQ;[exact Adv|exact(YQ _ _ _ _ Call M)]).
assert(Bn:Ya next(strlit "buf")buf).
{ destruct(YcY _ _ _ _ Adv)as(v&A& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(Pos':w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
destruct(YcUn next fin _ ret Mnxt Pn ltac:(lia)Rest)as(u&j&Finish&Mu&Bu&J&Pu&Gu&Wu).
exists u,fin,(k+j);split;[exact Finish|split;[exact Mu|split;[unfold Ya in*;rewrite Bu;exact Bn|split;[lia|split]]]].
- unfold p in Pu;rewrite<- !word_add_n2w,!WORD_ADD_ASSOC;exact Pu.
- split;[change(globals z=globals s)in G;congruence|split;[|split;reflexivity]].
intros a H;rewrite Wu by lia;rewrite Mn;apply Mem;lia.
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
Import QN QQ Qaw Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma Ycce {F}(s t:state 64 F)key e tail n hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
Yo b(Yab hp(n2w n)) /\w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yz/\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\globals t=globals fin/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w n))).
Proof.
intros M H Fit Small V E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YQ _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body(conj eq_refl(conj eq_refl Gl))))).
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS3 Q20 QaS4 QaY Qad QbI Qae.
Definition Yccf:=match Yi guestFn_encode_withdrawal_rlp with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem Yccg {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->exists u fin n,evaluate(YcUl,u)=(Some(panSem.Return ret),fin) /\
mapped u/\ Ya u(strlit "buf")hp/\ 24<=n<=48/\ Ya u(strlit "p")(hp+n2w(9+n))%w/\
Yo u(Yab hp(n2w 64)) /\ w2n hp+64<=w2n(Yab hp(n2w 64)) /\
w2n(Yab hp(n2w 64))<=w2n Yz/\ YdH s u(w2n hp+9)n/\ memory t=memory fin/\globals t=globals fin/\globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 64))).
Proof.
intros M Hp Bound E.
destruct(Ycce s t(strlit "buf") (Const(n2w 64))Yccf 64 hp ret M Hp Bound
ltac:(vm_compute;reflexivity)eq_refl E)as(b&out&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb).
assert(Buf:Ya b(strlit "buf")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(Dec(strlit "p")One(Op asm.Add[loc "buf";Const(n2w 9)])Yccb,b)=(Some(panSem.Return ret),out))in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&z&V&Run& ->).
cbn[eval OPT_MMAP]in V;rewrite Buf in V;injection V as<-.
set(entry:=set_var _ _ b)in Run.
assert(Be:Ya entry(strlit "buf")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Pe:Ya entry(strlit "p")(hp+n2w 9)%w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yccd entry z hp ret Mb Be Pe ltac:(change(w2n Yz)with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia)Run)as(u&fin&n&End&Mu&Bu&Nn&Pu&Gu&Frame&Last&Scope).
exists u,fin,n;split;[exact End|split;[exact Mu|split;[exact Bu|split;[exact Nn|split;[exact Pu|split]]]]].
- unfold Yo;rewrite Gu;exact Hb.
- split;[exact Room|split;[exact Limit|split;[intros a H;rewrite Frame by exact H;exact(f_equal(fun m=>m a)Mem)|split;[exact(eq_trans Mt Last)|split;[exact(eq_trans Gt Scope)|exact(eq_trans Gu Gb)]]]]].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS2 QaS5 Q20 Qad Qae.
Theorem Ycch {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->exists size,25<=size<=49/\ret=panSem.RStruct[ValWord hp;ValWord(n2w size)] /\
w2n hp+64<=w2n(Yab hp(n2w 64)) /\w2n(Yab hp(n2w 64))<=w2n Yz/\
globals t=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 64))) /\ YdH s t(w2n hp)64.
Proof.
intros M Hp Fit Run.
destruct(Yccg s t hp ret M Hp Fit Run)as(u&fin&n&End&Mu&Buf&Nn&P&Hu&Room&Limit&Frame&Mem&Gt&Gu).
destruct(Ybb _ _ _ _ _ _ _ _ End)as(vs&pc&ls&sh&value&z&last&Args&Look&Compact&Ret& ->).
change(OPT_MMAP(eval u)[loc "buf";loc "p"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Buf,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yi guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Compact with evaluate(_,?entry)=_=>destruct(Ycca entry z hp n value Mu eq_refl eq_refl ltac:(lia)ltac:(change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Compact)as(-> &G&Out)end.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval OPT_MMAP set_var set_locals locals]in Ret;rewrite !FLOOKUP_UPDATE in Ret;cbn in Ret;rewrite Buf in Ret;injection Ret as<- <-.
exists(1+n);split;[lia|split;[reflexivity|split;[exact Room|split;[exact Limit|split;[exact(eq_trans Gt(eq_trans G Gu))|]]]]].
intros a Outside;rewrite Mem;change(memory z a=memory s a);rewrite Out by exact Outside;apply Frame;lia.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qg3 QaRz QaS6 Qae Qad Qam QaC QaO.
Theorem Ycci {F}(s t:state 64 F)hp base i:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")i ->evaluate(YccV,s)=(None,t) ->let slot:=(base+i*n2w 16)%w in let next:=Yab hp(n2w 64)in
exists size,25<=size<=49/\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\
w2n hp+64<=w2n next/\w2n next<=w2n Yz/\Ya t(strlit "i")(i+n2w 1)%w/\
memory t slot=Word hp/\memory t(slot+n2w 8)%w=Word(n2w size) /\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr I E;cbn zeta.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yi guestFn_encode_withdrawal_rlp,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ycch en z hp val M H Cap Call)as(size&B& -> &Room&Limit&G&W)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Gr:FLOOKUP(globals entry)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Ir:Ya entry(strlit "i")i)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
destruct(YccX entry u base i hp(n2w size)Gr Ir eq_refl Body)as(Lu&Gu&Wa&Wb&Keep).
exists size;split;[exact B|split;[exact(eq_trans Gu G)|split;[exact Room|split;[exact Limit|split]]]].
- apply YcI;[discriminate|unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity].
- split;[exact Wa|split;[exact Wb|intros a Low X Y;exact(eq_trans(Keep a X Y)(W a(or_introl Low)))]].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qg3 QaRz QaS6 Qae Qad Qam QaC QaO.
Import QaS7.
Definition Yccj(base:word 64)(i:N):=(base+n2w(i*16))%w.
Definition Ycck {F}(s:state 64 F)(base:word 64)(n filled top:N):=forall k,k<filled ->exists buf size,w2n base+n*16<=w2n buf/\ w2n buf+64<=top/\ 25<=size<=49/\
memory s(Yccj base k)=Word buf/\memory s(Yccj base k+n2w 8)%w=Word(n2w size).
Lemma Yccl(base:word 64)n k:k<n ->w2n base+n*16<dimword 64 ->w2n(Yccj base k)=w2n base+k*16/\w2n(Yccj base k+n2w 8)%w=w2n base+k*16+8.
Proof.
intros K Fit;assert(P:w2n(Yccj base k)=w2n base+k*16)by(apply Yq;lia).
split;[exact P|rewrite Yq by lia;lia].
Qed.
Theorem Yccm {F}(s t:state 64 F)hp base j n:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n base+n*16<=w2n hp ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->j<n ->Ycck s base n j(w2n hp) ->evaluate(YccV,s)=(None,t) ->let next:=Yab hp(n2w 64)in
Ycck t base n(j+1)(w2n next) /\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\
w2n hp+64<=w2n next/\w2n next<=w2n Yz/\Ya t(strlit "i")(n2w(j+1)) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M H Cap Room Ar I Lt Prior Run;cbn zeta.
destruct(Ycci s t hp base(n2w j)M H Cap Ar I Run)as(size&B&G&Grow&Limit&It&Wa&Wb&Keep).
rewrite word_add_n2w in It;rewrite word_mul_n2w in Wa,Wb,Keep.
fold(Yccj base j)in Wa,Wb,Keep.
assert(Fit:w2n base+n*16<dimword 64)by(change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Yccl base n j Lt Fit)as(P&Q).
split.
- intros k K;destruct(N.eq_dec k j)as[->|Diff].
+exists hp,size;auto.
+assert(Kj:k<j)by lia;destruct(Prior k Kj)as(buf&len&Lo&Hi&Width&A&D).
destruct(Yccl base n k ltac:(lia)Fit)as(X&Y).
exists buf,len;split;[exact Lo|split;[lia|split;[exact Width|]]].
split;[rewrite Keep;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|rewrite Keep;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[exact G|split;[exact Grow|split;[exact Limit|split;[exact It|]]]].
intros a Low;apply Keep;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaO5 QaO4 QaO2 QaO3 QaS8 Qad Qae.
Definition Yccn {F}(s:state 64 F)(base:word 64)(filled top:N):=forall k,k<filled ->exists buf size,w2n base+80<=w2n buf/\ 1<=w2n size/\w2n buf+w2n size<=top/\
memory s(Yccj base k)=Word buf/\memory s(Yccj base k+n2w 8)%w=Word size.
Theorem Ycco {F}(s t:state 64 F)base hp n:mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->n<5 ->Yo s hp ->w2n hp<=w2n Yz ->w2n base+80<=w2n hp ->Yccn s base n(w2n hp) ->evaluate(YcUv,s)=(None,t) ->exists next count,n<=count<=n+1/\Ya t(strlit "n")(n2w count) /\Yccn t base count(w2n next) /\
Yo t next/\w2n hp<=w2n next<=w2n Yz/\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M Arr Nn Count H Cap Room Prefix Run.
destruct(YcV6 s t base(n2w n)M Arr Nn Run)as(b&v&Mb&Mem&G&Ab&Nb&If&Mt&Gt&Transfer).
destruct(Yqs _ _ _ _ If)as[(w&_&_&Blob)| ->].
2:{ exists hp,n;split;[lia|split;[exact(Transfer _ Nb)|split;[unfold Yccn;rewrite Mt,Mem;exact Prefix|]]].
split;[unfold Yo;rewrite Gt,G;exact H|split;[lia|rewrite Gt,G,Mt,Mem;auto]]. }
assert(Hb:Yo b hp)by(unfold Yo;rewrite G;exact H).
destruct(YcV3 b v hp base(n2w n)Mb Hb Cap Ab Nb Blob)as(len&next&Size&Limit&Gv&Nv&Wa&Wb&Keep).
rewrite word_add_n2w in Nv;rewrite word_mul_n2w in Wa,Wb,Keep;fold(Yccj base n)in Wa,Wb,Keep.
assert(Fit:w2n base+5*16<dimword 64)by(change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Yccl base 5 n Count Fit)as(P&Q).
exists next,(n+1);split;[lia|split;[exact(Transfer _ Nv)|split]].
- intros k K;rewrite Mt;destruct(N.eq_dec k n)as[->|Diff].
+exists hp,(len+n2w 1)%w;assert(S:w2n(len+n2w 1)%w=w2n len+1)by(apply Yq;change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
split;[exact Room|split;[lia|split;[lia|auto]]].
+destruct(Prefix k ltac:(lia))as(ptr&sz&Lo&One&End&A&D).
destruct(Yccl base 5 k ltac:(lia)Fit)as(X&Y).
exists ptr,sz;split;[exact Lo|split;[exact One|split;[lia|]]].
split;[rewrite Keep,Mem;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|rewrite Keep,Mem;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[unfold Yo;rewrite Gt,Gv,FLOOKUP_UPDATE;reflexivity|split;[lia|split]].
+intros key K;rewrite Gt,Gv,FLOOKUP_UPDATE,G;destruct(decide _);congruence||reflexivity.
+intros a L;rewrite Mt,Keep,Mem;[reflexivity|lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qtl QaP QeA QaHk Qi6 QcD.
Definition Yccp:list N:=[0;8;16;24;32;40;48;56].
Definition Yccq(block:bool):=Yi(if block then guestFn_sha256_block else guestFn_sha256_state_init).
Example sha_state_checked block:YbCg(strlit "stp")Yccp(Yccq block)=true/\
Qi6.globals_check no_reads(Yccq block)=true.
Proof. destruct block;vm_compute;auto. Qed.
Example sha_be32_checked:byte_output_check(strlit "p")4(Yi guestFn_st_be32)=true/\
Qi6.globals_check no_reads(Yi guestFn_st_be32)=true.
Proof. vm_compute;auto. Qed.
Lemma Yccr {F} block(s t:state 64 F)ptr ret:code s=Yh ->Ya s(strlit "stp")ptr ->w2n ptr+64<=dimword 64 ->evaluate(Yccq block,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YdH s t(w2n ptr)64.
Proof.
intros C P Fit E;destruct(sha_state_checked block)as(W&G).
split;[exact(Qi6.globals_check_sound no_reads(fun f(H:no_reads f=true)=>False_rect _ ltac:(discriminate))_ G s t _ C E)|].
intros a Sep;assert(Avoid:forall i,In i Yccp ->a<>(ptr+n2w i)%w).
{ intros off Inside Eq;assert(B:off<=56)by(unfold Yccp in Inside;cbn in Inside;intuition lia).
subst a;rewrite Yq in Sep by lia;lia. }
exact(proj2(YbCn _ _ _ W s t _ ptr a P Avoid(or_intror(ex_intro _ _ eq_refl))E)).
Qed.
Lemma Yccs {F}(s t:state 64 F)ptr r:code s=Yh ->Ya s(strlit "p")ptr ->w2n ptr+4<=dimword 64 ->evaluate(Yi guestFn_st_be32,s)=(r,t) ->globals t=globals s/\YdH s t(w2n ptr)4.
Proof.
intros C P Fit E;destruct sha_be32_checked as(W&G);split.
- exact(Qi6.globals_check_sound no_reads(fun f(H:no_reads f=true)=>False_rect _ ltac:(discriminate))_ G s t r C E).
- intros a Sep;exact(proj1(Yc3T _ _ _ W s t ptr r a P Fit Sep E)).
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaSA QsR QFV QaZ Qay Qa0 Qds.
Definition Ycct:exp 64:=Cmp asm.NotLower(loc "len")(increment(strlit "i")(n2w 64)).
Definition Yccu:=While Ycct YVN.
Lemma Yccv {F}(s t:state 64 F)src ptr:code s=Yh ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->evaluate(discard "sha256_block"[Var Global(strlit "sha_st");src],s)=(None,t) ->globals t=globals s/\YdH s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite P in Args;destruct(eval s src)as[w|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "sha256_block")=Some([(strlit "stp",One);(strlit "blk",One)],(Yi guestFn_sha256_block,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Yccr true en z ptr val C eq_refl Fit B)end.
Qed.
Lemma Yccw {F}(s:state 64 F)n i:Ya s(strlit "len")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->eval s Ycct=Some(ValWord(if i+64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;unfold Ycct;cbn[eval loc];rewrite(Ybe _ _ _ _ I),N,word_add_n2w.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+64)),(N.leb_spec(i+64)n);try lia;reflexivity.
Qed.
Theorem Yccx {F}(s t:state 64 F)ptr n i:code s=Yh ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->Ya s(strlit "len")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->evaluate(Yccu,s)=(None,t) ->exists j,Ya t(strlit "i")(n2w j) /\j<=n/\n-j<64/\globals t=globals s/\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\YdH s t(w2n ptr)64.
Proof.
remember(n-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i ->C P Fit N I Le Bound E;unfold Yccu in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yccw s n i N I Le Bound)in E.
destruct(N.leb_spec(i+64)n)as[More|Done].
2:{ injection E as<-;exists i;split;[exact I|split;[exact Le|split;[lia|split;[reflexivity|split;[auto|intros a _;reflexivity]]]]]. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YVN,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfT YVN eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya3 _ _ _ _ Row)as(v&Call&Inc).
destruct(Yccv(dec_clock s)v YFu ptr C P Fit Call)as(G&W).
pose proof(YhL _ _ _ _ Call)as L.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(YcY _ _ _ _ Inc)as(x&Add& ->);rewrite(Ybe _ _ _ _ Iv),word_add_n2w in Add;injection Add as<-.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaSA QaZ Qay QaL Qg5 Qa0 Qds QaY.
Definition Yccy:=match Yi guestFn_sha256_finish with Dec _ _ _(Seq p _)=>p|_=>Skip end.
Definition Yccz:=match Yccy with While _ p=>p|_=>Skip end.
Lemma Ycd0 {F}(s t:state 64 F)dest value ptr:code s=Yh ->eval s dest=Some(ValWord ptr) ->w2n ptr+4<=dimword 64 ->evaluate(discard "st_be32"[dest;value],s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdH s t(w2n ptr)4.
Proof.
intros C D Fit Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[dest;value]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value)as[w|]in Args;[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(Yi guestFn_st_be32,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split;[reflexivity|];lazymatch type of B with evaluate(_,?en)=_=>exact(Yccs en z ptr _ C eq_refl Fit B)end.
Qed.
Lemma Ycd1 {F}(s t:state 64 F)out j:code s=Yh ->Ya s(strlit "out")out ->Ya s(strlit "i")(n2w j) ->j<=8 ->w2n out+32<=dimword 64 ->evaluate(Yccy,s)=(None,t) ->globals t=globals s/\YdH s t(w2n out)32.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->j C Out I J Fit Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 8)):exp 64).
change(evaluate(While g Yccz,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run;destruct(negb _)eqn:On;[|injection Run as<-;split;[reflexivity|intros a _;reflexivity]].
assert(Lt:j<8)by(destruct(N.eq_dec j 8)as[->|Ne];[unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as<-;discriminate On|lia]).
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yccz,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfT Yccz eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ya3 _ _ _ _ Step)as(u&Call&Inc).
pose proof(YuA(dec_clock s)(strlit "out")(strlit "i")out(n2w j)4 Out I)as D.
unfold Ygr in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(out+n2w(j*4))%w=w2n out+j*4)by(apply Yq;lia).
lazymatch type of Call with evaluate(panLang.Call _ _[?de;?val],_)=_=>destruct(Ycd0(dec_clock s)u de val(out+n2w(j*4))%w C D ltac:(lia)Call)as(L&Gu&Frame)end.
destruct(YcY _ _ _ _ Inc)as(v&Add& ->);cbn[eval OPT_MMAP]in Add;rewrite L,I in Add;injection Add as<-.
set(next:=set_var _ _ u)in*.
assert(Iz:Ya next(strlit "i")(n2w(j+1)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0),word_add_n2w;reflexivity).
assert(Oz:Ya next(strlit "out")out)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Out).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock next<=clock s-1)in Spent.
destruct(IH(clock next)ltac:(lia)next eq_refl(j+1) (eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Oz Iz ltac:(lia)Fit Run)as(Gt&W).
split;[exact(eq_trans Gt Gu)|intros a Sep;rewrite W by exact Sep;apply Frame;lia].
Qed.
Theorem Ycd2 {F}(s t:state 64 F)out ret:code s=Yh ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yi guestFn_sha256_finish,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YdH s t(w2n out)32.
Proof.
intros C Out Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin& [= <-] &Run& ->).
set(head:=set_var _ _ s)in Run.
destruct(Qay.Ydv Yccy _ head fin ret(fun x y v X=>YfT Yccy eq_refl x y _ X)Run)as(u&Loop&End).
assert(O:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
destruct(Yl7 u fin(Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exact(Ycd1 head u out 0 C O eq_refl ltac:(lia)Fit Loop).
Qed.
End QaSC.
Module QAg.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaSA QaSC QaSB QhK QhN QaZ Qa0 Qay.
Definition Ycd3 k:exp 64:=Var Global(strlit k).
Definition Ycd4:exp 64:=Op asm.Sub[Op asm.Add[Ycd3 "sha_pad";loc "total"];Const(n2w 8)].
Definition Ycd5:exp 64:=panLang.Shift ast.Lsl(loc "len")(Const(n2w 3)).
Definition Ycd6 src:=discard "sha256_block"[Ycd3 "sha_st";src].
Definition Ycd7:=If(Cmp asm.Equal(loc "total")(Const(n2w 128)))
(Ycd6(Op asm.Add[Ycd3 "sha_pad";Const(n2w 64)]))Skip.
Definition Ycd8:=discard "sha256_finish"[Ycd3 "sha_st";loc "out"].
Definition Ycd9:=Seq(discard "st_be64"[Ycd4;Ycd5])
(Seq(Ycd6(Ycd3 "sha_pad"))(Seq Ycd7(Seq Ycd8(panLang.Return(Const(n2w 0)))))).
Definition outside_bytes(a p:word 64)n:=w2n a+8<=w2n p \/w2n p+n<=w2n a.
Definition YcdA a st pad out:=outside_bytes a st 64/\outside_bytes a pad 128/\outside_bytes a out 32.
Definition YJU {F}(s:state 64 F)(st pad:word 64):=FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "sha_pad")=Some(ValWord pad).
Lemma YcdB {F}(s t:state 64 F)out:code s=Yh ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Ycd8,s)=(None,t) ->globals t=globals s/\YdH s t(w2n out)32.
Proof.
intros C O Fit E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[Ycd3 "sha_st";loc "out"]=Some vs)in Args;cbn[OPT_MMAP eval loc Ycd3]in Args;rewrite O in Args;destruct(FLOOKUP(globals s)(strlit "sha_st"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "sha256_finish")=Some([(strlit "stp",One);(strlit "out",One)],(Yi guestFn_sha256_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Ycd2 en z out val C eq_refl Fit B)end.
Qed.
Lemma YcdC {F}(s t:state 64 F)st pad out total ret:code s=Yh ->YJU s st pad ->Ya s(strlit "total")(n2w total) ->Ya s(strlit "out")out ->
(total=64 \/total=128) ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ycd9,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,YcdA a st pad out ->memory t a=memory s a.
Proof.
intros C(St&Pad)Tot O Size StFit PadFit OutFit Run.
assert(D:eval s Ycd4=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold Ycd4;cbn[eval OPT_MMAP loc Ycd3];rewrite Pad,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply Yq;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(YaeV _ _ _ _ _ _ _ ret _(w2n pad)128 Yah6 C D(fun en last rv Ce Arg E=>st_be64_writes en last _ rv(w2n pad)128 Ce Arg ltac:(lia)ltac:(lia)ltac:(lia)E)Run)as(u&Lu&Cu& (Gu&Wu) &Rest).
destruct(YaD(Ycd6(Ycd3 "sha_pad"))_ u t ret eq_refl Rest)as(v&First&More).
destruct(Yccv u v _ st Cu ltac:(rewrite Gu;exact St)StFit First)as(Gv&Wv).
destruct(YaD Ycd7 _ v t ret eq_refl More)as(z&Second&Tail).
assert(Cv:code v=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
assert(Sv:FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord st))by(rewrite Gv,Gu;exact St).
assert(SecondFrame:locals z=locals v/\globals z=globals v/\YdH v z(w2n st)64).
{ destruct(Yqs _ _ _ _ Second)as[(w&_&_&Call)| ->];[split;[exact(YhL _ _ _ _ Call)|exact(Yccv _ _ _ st Cv Sv StFit Call)]|split;[reflexivity|split;[reflexivity|intros a _;reflexivity]]]. }
destruct SecondFrame as(Lz&Gz&Wz).
destruct(YaD Ycd8 _ z t ret eq_refl Tail)as(q&Finish&End).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite Lz,(YhL _ _ _ _ First),Lu;exact O).
destruct(YcdB z q out(eq_trans(evaluate_code_invariant _ _ _ _ Second)Cv)Oz OutFit Finish)as(Gq&Wq).
destruct(Yl7 q t(Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(globals q=globals s);congruence|intros a(A&B&Fout);change(memory q a=memory s a);rewrite Wq,Wz,Wv,Wu;assumption||reflexivity].
Qed.
End QAg.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QAg QaZ QeA QdI Qi6 Qnh QdS Qa0 QaY.
Definition YcdD:=Ycd3 "sha_pad".
Definition YcdE:=If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))
(Assign Local(strlit "total")(Const(n2w 128)))Skip.
Definition YcdF:exp 64:=Op asm.Add[YcdD;loc "rem"].
Definition YcdG:=Seq(discard "memzero"[YcdD;Const(n2w 128)])
(Seq(discard "memcpy"[YcdD;Op asm.Add[loc "p";loc "i"];loc "rem"])
(Seq(StoreByte YcdF(Const(n2w 128)))
(Dec(strlit "total")One(Const(n2w 64))(Seq YcdE Ycd9)))).
Theorem YcdH {F}(s t:state 64 F)st pad out n ret:mapped s ->YJU s st pad ->Ya s(strlit "rem")(n2w n) ->n<64 ->Ya s(strlit "out")out ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(YcdG,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,YcdA a st pad out ->memory t a=memory s a.
Proof.
intros M(St&Pad)Rem Small O StFit PadFit OutFit E.
destruct(YaD(discard "memzero" _)_ s t ret eq_refl E)as(u&Zero&R).
destruct(YPC s u YcdD(Const(n2w 128))pad 128(proj1 M)Pad eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Zero)as(Lu&Gu&Wu).
set(copy:=discard "memcpy"[YcdD;Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(YaD copy _ u t ret eq_refl R)as(v&Copy&R2).
assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact(proj1 M)).
assert(Pu:eval u YcdD=Some(ValWord pad))by(change(FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad));rewrite Gu;exact Pad).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w n)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w n)));rewrite Lu;exact Rem).
pose proof(QeA.copy_call_range u v YcdD(Op asm.Add[loc "p";loc "i"])(loc "rem")pad n Cu Pu Ru ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Wv.
assert(Gv:globals v=globals u)by(exact(Qi6.globals_check_sound _ YAP copy eq_refl u v _ Cu Copy)).
pose proof(YhL _ _ _ _ Copy)as Lv.
destruct(Yb90 _ _ _ _ _ _ R2)as(z&Tag&R3).
assert(TagAddr:eval v YcdF=Some(ValWord(pad+n2w n)%w)).
{ unfold YcdF;cbn[eval OPT_MMAP YcdD Ycd3 loc];rewrite Gv,Gu,Lv,Lu,Pad,Rem;change(Some(ValWord(pad+(n2w n+n2w 0))%w)=Some(ValWord(pad+n2w n)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w n)%w=w2n pad+n)by(apply Yq;lia).
destruct(YEV YcdF(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia)Tag)as(Lz&Gz&Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value&fin& [= <-] &R4& ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(YaD YcdE Ycd9 head fin ret eq_refl R4)as(q&Test&End).
assert(Tested:exists total,(total=64 \/total=128) /\Ya q(strlit "total")(n2w total) /\globals q=globals z/\memory q=memory z/\Ya q(strlit "out")out).
{ destruct(Yqs _ _ _ _ Test)as[(w&_&_&A)| ->].
- destruct(YcY _ _ _ _ A)as(x& [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total&Sz&Tq&Gq&Mq&Oq).
assert(Cq:code q=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Tag),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Sq:YJU q st pad)by(unfold YJU;rewrite Gq,Gz,Gv,Gu;auto).
destruct(YcdC q fin st pad out total ret Cq Sq Tq Oq Sz StFit PadFit OutFit End)as(Gf&Wf).
split;[change(globals fin=globals s);congruence|intros a Sep;change(memory fin a=memory s a);rewrite Wf by exact Sep;rewrite Mq].
destruct Sep as(_&PadSep&_);unfold outside_bytes in PadSep;rewrite Wz,Wv,Wu;lia||reflexivity.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaSA QaSB QAg QaSD QsR QaZ Qay QaY Qa0 Qds QaP QeA.
Definition YcdI:=discard "sha256_state_init"[Ycd3 "sha_st"].
Lemma YcdJ {F}(s t:state 64 F)ptr:code s=Yh ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->evaluate(YcdI,s)=(None,t) ->globals t=globals s/\YdH s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[Ycd3 "sha_st"]=Some vs)in Args;cbn[OPT_MMAP eval Ycd3]in Args;rewrite P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "sha256_state_init")=Some([(strlit "stp",One)],(Yi guestFn_sha256_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Yccr false en z ptr val C eq_refl Fit B)end.
Qed.
Theorem YcdK {F}(s t:state 64 F)st pad out n ret:mapped s ->YJU s st pad ->Ya s(strlit "out")out ->Ya s(strlit "len")(n2w n) ->n+64<dimword 64 ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yi guestFn_sha256,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,YcdA a st pad out ->memory t a=memory s a.
Proof.
intros M(St&Pad)O Len Small StFit PadFit OutFit E.
destruct(YaD YcdI _ s t ret eq_refl E)as(u&Init&Rest).
destruct(YcdJ s u st(proj1 M)St StFit Init)as(Gu&Wu);pose proof(YhL _ _ _ _ Init)as Lu.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qay.Ydv Yccu _ head fin ret(fun x y v X=>YfT Yccu eq_refl x y _ X)Phase)as(z&Blocks&After).
assert(Mh:mapped head)by(exact(YQ _ _ _ _ Init M)).
assert(LenH:Ya head(strlit "len")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Len).
assert(StH:FLOOKUP(globals head)(strlit "sha_st")=Some(ValWord st))by(change(FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st));rewrite Gu;exact St).
destruct(Yccx head z st n 0(proj1 Mh)StH StFit LenH eq_refl ltac:(lia)Small Blocks)as(j&Iz&Le&R&Gz&Keys&Wz).
assert(Nz:Ya z(strlit "len")(n2w n))by(unfold Ya;rewrite Keys by discriminate;exact LenH).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value&last&V&Body& ->).
cbn[eval OPT_MMAP]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;rewrite<-n2w_sub in V by lia;injection V as<-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Gb:YJU b st pad)by(unfold YJU;change(globals b)with(globals z);rewrite Gz;change(globals head)with(globals u);rewrite Gu;auto).
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact O).
destruct(YcdH b last st pad out(n-j)ret(YQ _ _ _ _ Blocks Mh)Gb eq_refl R Ob StFit PadFit OutFit Body)as(Gf&Wf).
split;[exact(eq_trans Gf(eq_trans Gz Gu))|intros a Sep;change(memory last a=memory s a);rewrite Wf by exact Sep].
change(memory z a=memory s a);rewrite Wz by exact(proj1 Sep);exact(Wu a(proj1 Sep)).
Qed.
End QaSE.
Module QAz.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag Qcd Qj1 QmV QbH Qau Qad QQ QT QaN QaB Qam QaZ Qay QU Qkc Qaw Qua Qfu QpB QaP Qbb QeA.
Local Opaque evaluate Yh.
Import QAg Qan Qae.
Lemma YcdL {F} (s t:state 64 F)hp:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->evaluate(Ymr,s)=(None,t) ->YJU t hp(Yab hp(n2w 64)).
Proof.
intros C Hp Hi E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
assert(Fn:FLOOKUP Yh(strlit "sha256_init")=Some([],(Yi guestFn_sha256_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e)in*end.
destruct(YaD(Yls(strlit "sha_st")64)_ entry z rv eq_refl B)as(a&A&E1).
destruct(YaD(Yls(strlit "sha_pad")128)_ a z rv eq_refl E1)as(b&P&End).
destruct(Ysx entry a _ 64 hp C Hp Hi eq_refl A)as(_&Hi1&_&G).
set(next:=Yab hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ysx a b _ 128 next(eq_trans(evaluate_code_invariant _ _ _ _ A)C)Ha Hi1 eq_refl P)as(_&_&_&G2).
destruct(Yl7 b z(panLang.Const(n2w 0))(n2w 0)rv eq_refl End)as(-> & ->).
unfold YJU;cbn[set_locals empty_locals globals];rewrite G2,G,!FLOOKUP_UPDATE;split;reflexivity.
Qed.
Definition YcdM(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "sha256_init")).
Definition YcdN:=Seq YmX YEk.
Example sha_runtime_checks:List.forallb(entry_ok(strlit "sha_st")YcdM)(functions guestAst)=true/\
List.forallb(entry_ok(strlit "sha_pad")YcdM)(functions guestAst)=true/\
keeps_key(strlit "sha_st")YcdM YcdN=true/\keeps_key(strlit "sha_pad")YcdM YcdN=true.
Proof. vm_compute;auto. Qed.
Definition YPc:word 64:=n2w sourceBase.
Definition YRC:=Yab YPc(n2w 64).
Example sha_buffers_before_sponge:w2n YPc+64<=w2n YG/\w2n YRC+128<=w2n YG.
Proof. vm_compute;split;discriminate. Qed.
Theorem YcdO {F}(s a b:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(Yf3,s)=(None,a) ->evaluate(Ymr,a)=(None,b) ->forall p u,reached YcdN b p u ->YJU u YPc YRC.
Proof.
intros M Base Mem Sha p u Path;pose proof(YQ _ _ _ _ Mem M)as Ma;pose proof(YQ _ _ _ _ Sha Ma)as Mb.
pose proof(YbKo s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
destruct(YcdL a b YPc(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as(St&Pad).
destruct sha_runtime_checks as(A&B&C&D).
unfold YJU;rewrite(proj2(Yal _ _ A YcdN b p u(proj1 Mb)C Path)),(proj2(Yal _ _ B YcdN b p u(proj1 Mb)D Path));auto.
Qed.
End QAz.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaSE QAg QAz Qan QaZ Qay.
Import Parameters.
Definition YcdP(floor:word 64)(a:word 64):=w2n YG<=w2n a/\w2n a+8<=w2n floor.
Lemma YcdQ {F}(s t:state 64 F)src len dest out floor:mapped s ->YJU s YPc YRC ->
(forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->globals t=globals s/\forall a,YcdP floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M S Len D Fit E.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
cbn[OPT_MMAP]in Args;destruct(eval s src)as[p|]in Args;[|discriminate Args];destruct(eval s len)as[v|]eqn:V in Args;[|discriminate Args];rewrite D in Args;injection Args as<-.
destruct(Len v V)as(n& -> &Bound).
assert(Fn:FLOOKUP Yh(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Yi guestFn_sha256,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YcdK en z YPc YRC out n val M S eq_refl eq_refl Bound ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Fit Run)as(G&Frame)end.
split;[exact G|intros a(Above&Before)Apart;apply Frame;unfold YcdA,outside_bytes;destruct sha_buffers_before_sponge as(A&B);repeat split;[right;lia|right;lia|exact Apart]].
Qed.
Lemma YcdR {F}(s t:state 64 F)src len dest out floor:mapped s ->YJU s YPc YRC ->
(forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->w2n floor<=w2n out ->w2n out+32<=dimword 64 ->evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->globals t=globals s/\forall a,YcdP floor a ->memory t a=memory s a.
Proof.
intros M S Len D Low Fit E;destruct(YcdQ s t src len dest out floor M S Len D Fit E)as(G&W).
split;[exact G|intros a R;apply W;[exact R|left;unfold YcdP in R;lia]].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad.
Definition request_hash_loop:=match Yi guestFn_compute_requests_hash with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq p _)))=>p|_=>Skip end.
Definition YcdS:=match request_hash_loop with While _ row=>row|_=>Skip end.
Definition YcdT:exp 64:=Op asm.Add[loc "arr";Panop Mul[loc "i";Const(n2w 16)];Const(n2w 8)].
Theorem YcdU {F}(s t:state 64 F)base cat n j:mapped s ->YJU s YPc YRC ->Ya s(strlit "arr")base ->Ya s(strlit "cat")cat ->Ya s(strlit "i")(n2w j) ->j<n<=5 ->w2n cat+n*32+8<=w2n Yz ->Yccn s base n(w2n cat) ->evaluate(YcdS,s)=(None,t) ->globals t=globals s/\(forall a,YcdP cat a ->memory t a=memory s a).
Proof.
intros M SG A C I(Lt&Small)Fit Prefix E.
destruct(Ya3 _ _ _ _ E)as(u&Run&Inc).
destruct(Prefix j Lt)as(buf&len&Lo&Nonempty&Bound&_&Ln).
assert(LAddr:eval s YcdT=Some(ValWord(Yccj base j+n2w 8)%w)).
{ unfold YcdT;cbn[eval OPT_MMAP loc];rewrite A,I.
change(Some(ValWord(base+(n2w j*n2w 16+n2w 8))%w)=Some(ValWord(Yccj base j+n2w 8)%w));unfold Yccj;rewrite WORD_ADD_ASSOC,word_mul_n2w;reflexivity. }
assert(Len:forall v,eval s(panLang.Load One YcdT)=Some v ->exists l,v=ValWord(n2w l) /\l+64<dimword 64).
{ intros v V;destruct(Yg4 s _ v V)as(w& ->);pose proof(Yme _ _ _ _ LAddr V)as Eq;rewrite Ln in Eq;injection Eq as<-.
exists(w2n len);rewrite n2w_w2n;split;[reflexivity|change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia]. }
pose proof(YuA s(strlit "cat")(strlit "i")cat(n2w j)32 C I)as D;unfold Ygr in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(cat+n2w(j*32))%w=w2n cat+j*32)by(apply Yq;change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Run with evaluate(panLang.Call _ _[?src;?le;?de],_)=_=>destruct(YcdR s u src le de(cat+n2w(j*32))%w cat M SG Len D ltac:(lia)ltac:(change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run)as(G&W)end.
destruct(YcY _ _ _ _ Inc)as(v&V& ->);split;[exact G|exact W].
Qed.
End QaSG.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import alignment.
Import Parameters SourceSemantics.
Import QaP Qzl QqC Qoi Qa8E Qw0.
Definition YtX(h ptr len:word64):=w2n len<=heapEnd/\
((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n YG<=w2n(byte_align ptr) /\w2n(byte_align ptr)+8<=w2n h).
Definition YS6(k:trie_block_kind):option N:=match k with leaf_block=>Some 48|branch_block=>Some 160|_=>None end.
Definition YcdV kinds(live:word64->Prop) (a:word64):=exists n off,live n/\YS6(kinds n)=Some off/\
(a=(n+n2w off)%w \/a=(n+n2w(off+8))%w).
Definition Y4D(h:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=YcdV kinds live;holds:=fun m=>forall n off,live n ->YS6(kinds n)=Some off ->ordinaryDomain(n+n2w off)%w/\ordinaryDomain(n+n2w(off+8))%w/\YtX h(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A&B&V);split;[exact A|split;[exact B|]].
rewrite(W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma YcdW {F}(s:state 64 F)h hp live kinds n:mapped s ->Yke(w2n hp)live kinds ->w2n h<=w2n hp ->holds(YlK kinds live)(memory s) ->holds(Y4D h kinds live)(memory s) ->live n ->kinds n=leaf_block ->YbI9 s hp n.
Proof.
intros M(Room&_)Before Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[Ydr]in Room.
destruct(Graph n In)as(Tag&_);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w/\ordinaryDomain(n+n2w 56)%w/\YtX h(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd&Ld&Bound&First);change(w2n len<=heapEnd)in Bound.
destruct(YbKC s ptr len)as(f&Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[intro Pos;exact(N.le_trans _ _ _(proj2(proj2(First Pos)))Before)|exact Bound]]]]]]].
Qed.
End QfD.
Module Qha.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qaw QaOJ QgG QaNn QaL QaOK QaOL Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA QaOS QaRu QgW QaRv Qg0 Qgs QfZ Qge QfB QdS QeC QaV.
Theorem YcdX input ctxt s0 k pre last hdr dst wd ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->YaJ(w2n hdr)(globals pre) ->YcA pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yz ->Ya pre(strlit "wr")wd ->lower<=clock last ->exists b,reached indexed_transactions pre YwQ b/\evaluate(YwQ,b)=(Some(panSem.Return ret),last) /\
Ya b(strlit "wr")wd/\YaJ(w2n hdr)(globals b) /\
(eval pre(Ykh(strlit "pl")40)=Some(ValWord(n2w 0)) ->YcA b hdr) /\
(YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->YcVp start h hdr en) ->YcA b hdr).
Proof.
intros D start At Run Floor Table Dest Low Fit W EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaD(Call(Some(None,None))(strlit "build_mpt_indexed")YcUh)YwQ pre last ret eq_refl Run)as(b&Call&Tail).
assert(Next:reached indexed_transactions pre YwQ b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(YhL _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(YccE pre b YcUh(w2n hdr)C Floor Call)|]]]].
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[Ykh(strlit "pl")32;Ykh(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
destruct(eval pre(Ykh(strlit "pl")32))as[arr|]eqn:Array;[|discriminate Args];destruct(eval pre(Ykh(strlit "pl")40))as[count|]eqn:Count;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- intros Zero;injection Zero as Z;subst count.
assert(N:Ya entry(strlit "n")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Floor as(mark&Heap&Before&Limit).
destruct(YcVn entry mid mark dst rv(path_mapped _ _ _ _ M Enter)Heap Limit N O ltac:(pose proof(w2n_lt Yz);lia)Body)as(_&Globals&Older).
apply(Yqk entry mid hdr hdr Table(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ Bound;apply Older;lia].
- intros Prior Saved Fill;exact(YccF input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved Fill Floor Table O Low ltac:(pose proof(w2n_lt Yz);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End Qha.
Module Qhl.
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
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB.
Import Qge QoM QgW QaNo QaN Qgs Qgm QdS Qab QfY Qhj Qg0.
Definition YcdY(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "wr" /\ f=strlit "alloc")|_=>false end.
Definition YcdZ:=match prefix_target YcdY[]byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition withdrawal_root_allocation:=DecCall(strlit "wr")One(strlit "alloc")[panLang.Const(n2w 32)]YcdZ.
Example withdrawal_root_steps:prefix_target YcdY[]byte_tail=Some withdrawal_root_allocation/\
prefix_target YccI[strlit "wr"]YcdZ=Some indexed_transactions/\
forallb(YaG YcdY writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycda {F}(s t:state 64 F)hdr ret:mapped s ->Yo s hdr ->w2n hdr<=w2n Yz ->evaluate(Yf6,s)=(Some(panSem.Return ret),t) ->exists pre last dst,reached Yf6 s indexed_transactions pre/\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(strlit "wr")dst/\
w2n hdr<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
intros M H Cap Run;destruct withdrawal_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb90 _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Yf6 s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Ynf Yf6 s(w2n hdr) (proj1 M)_ YcdY Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaU _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcU0 s entry z Yf6(strlit "wr")YcdZ 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&_&Room&Limit&Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre&last&Next&Slots&End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Ycdb {F}(s t pre:state 64 F)hdr ret:mapped s ->Yo s hdr ->w2n hdr<=w2n Yz ->evaluate(Yf6,s)=(Some(panSem.Return ret),t) ->reached Yf6 s indexed_transactions pre ->exists dst,Ya pre(strlit "wr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
intros M Hp Cap E Site.
destruct(Ycda s t hdr ret M Hp Cap E)as(p&last&dst&At&Tail&Facts).
assert(U:p=pre)by(eapply(YccK YccI YccL(proj1 header_trie_single_site)Yf6 s p pre indexed_transactions(proj2 header_trie_single_site)(proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qhl.
Module Qhn.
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
Import QaEo QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw QA3 QdS QJ QaHJ QaN QQ Qbc QoM Qaa Qak QaO QY QaL QaHM Qa4 Qc5 Qge Q4g Qbb QaZ Qcd QRm QaNm QaNn QaNo QcX Qae Qad QaS QaNp QaNq QaNr QcE Qan Qa7 Qc9 Qag Qab.
Example header_keeps_block_key:keeps_key(strlit "bs")Ydm Yf6=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycdc {F}(s t:state 64 F)ret hp st pad:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->YcA s hp ->Yb5 s st pad YG ->evaluate(Yf6,s)=(Some(panSem.Return ret),t) ->exists pre last,reached Yf6 s YOP pre/\evaluate(YOP,pre)=(Some(panSem.Return ret),last) /\
Ya pre(strlit "h")hp/\YcA pre hp/\(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
Proof.
intros M Hp Upper Table(St&Pad&Bounds)Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs&tab&_&_&_&_&Bound&_);lia).
change(evaluate(Dec(strlit "pl")One(Ykh(strlit "si")0)YcU7,s)=(Some(panSem.Return ret),t))in Run.
destruct(YDD _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&t1&Read&_&R1&E1).
destruct(YDD _ _ _ _ _ _ _ _ _ R1 E1)as(raw&t2&_&_&R2&E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YcU0 s entry t2 _(strlit "h")YcTu 248 hp ret M Hp Upper eq_refl R2 E2)as(b&lastb&Rb&Mb&Lb&Memb&Gb&First&Cap1&Eb).
set(oh:=Yab hp(n2w 248))in*.
assert(Hb:Ya b(strlit "h")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64)by(pose proof(w2n_lt oh);lia).
destruct(YcU4 F b lastb ret hp Mb Hb Lo Fit Eb)as(c&lastc&Rc&Mc&Lc&Gc&Memc&Ec).
assert(Hc:Yo c oh)by(unfold Yo;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]YcU8,c)=(Some(panSem.Return ret),lastc))in Ec.
destruct(YcU0 b c lastc _(strlit "oh")YcU8 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)as(d&lastd&Rd&Md&Ld&Memd&Gd&Second&Cap2&Ed).
set(tmp:=Yab oh(n2w 32))in*.
assert(Hd:Yo d tmp)by(unfold Yo;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YcU0 b d lastd _(strlit "tmp") (Seq Yb8w byte_tail)8 tmp ret Md Hd Cap2 eq_refl Rd Ed)as(e&laste&Re&Me&Le&Meme&Ge&Third&Cap3&Ee).
assert(He:Ya e(strlit "h")hp)by(unfold Ya;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb5 e st pad YG)by(unfold Yb5;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(YcU5 e laste ret hp tmp oh st pad YG Me He Te Oe Ke Fit ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Ee)as(pre&last&At&Pay&H&Mem).
assert(Visit:reached Yf6 s YOP pre)by(eapply Yn;[exact Rb|];eapply Yn;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
{ intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity. }
split;[|exact W];apply(Yqk s pre hp hp Table(N.le_refl _)).
- exact(proj2(Yal _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- exact W.
Qed.
End Qhn.
Module Qhg.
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
Import QaEo QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw QA3 QdS QJ QaHJ QaN QQ Qaa Qak QaO QY QaHM Qa4 Qge Q4g Qbb QaZ Qcd QRm QaNn QaNo QcX Qae Qad QaS QaNp QaNq QaNr QcE Qan Qa7 Qc9 Qag Qab.
Import Qnh QaL QoM Qc5 QaNm Qbc.
Import asm.
Import QaNs QaNx Qgm QgG QbB Qam QcH QiH QaNy.
Local Opaque guestAst Yh evaluate.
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
Theorem Ycdd {F}(s t:state 64 F)hp ret:mapped s ->Ya s(strlit "h")hp ->w2n hp<=w2n Yz ->YcA s hp ->YaJ(w2n hp)(globals s) ->evaluate(YOP,s)=(Some(panSem.Return ret),t) ->exists u fin size,reached YOP s indexed_transactions u/\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\
Ya u(strlit "bl")size/\w2n size<=8388608/\YaJ(w2n hp)(globals u) /\YcA u hp/\(forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
Proof.
intros M H Hi R Credit E.
destruct(YcUN F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Credit E)as(en&end_&Site&Body&Hh& (base&Hp&Floor&Fit) &Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")Ydm YOP=true)by(vm_compute;reflexivity).
assert(Re:YcA en hp).
{ apply(Yqk s en hp hp R(N.le_refl _));[exact(proj2(Yal _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(YKa _ _ _ _ _ _ _ _ _ _ Site Body)as(vs&p&ls&rt&v&mid&last&Args&L&In&Call&Post&Tail&Exit).
assert(Fn:FLOOKUP Yh(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yi guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(Yfh v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YcUd st mid base _ Me Hp Fit Call)as(Ptr&Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(K:Ya u(strlit "bl")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap&Step&Run).
exists u,last,size;split;[exact(Yn _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
split;[|intros a B;change(memory mid a=memory s a);rewrite(Same a ltac:(lia));exact(Keep a B)].
apply(Yqk en u hp hp Re(N.le_refl _)).
- rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ s _ u(proj1 M)Key Post)),(proj2(Yal _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End Qhg.
Module QSq.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaN QJ.
Definition Ycde(key:mlstring)(p:prog 64):=match p with|Call(Some(Some(Global,_),None))_ _=>true|_=>framed key p end.
Lemma Ycdf {F} k p(s t:state 64 F):Ycde k p=true ->evaluate(p,s)=(None,t) ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try solve[intros Q E;exact(Ybi k _ Q _ _ _ E Logic.I)].
destruct o as[[[[scope key]|]handler]|];try destruct scope;try destruct handler;try solve[intros Q E;exact(Ybi k _ Q _ _ _ E Logic.I)].
intros _ E;rewrite(Yauj _ _ _ _ _ E);reflexivity.
Qed.
Fixpoint spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=if mark p then true else match p with|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&spine_slot mark key b|Seq a b=>Ycde key a&&spine_slot mark key b|_=>false end.
Lemma YxA {F} mark target(u:state 64 F)p s key:caller_path mark target u p s ->spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep&Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply Ycdf;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
Qed.
End QSq.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaN QJ QSq QdS.
Definition Ycdg(key:mlstring)(p:prog 64):=match p with StoreByte _ _=>true|_=>Ycde key p end.
Lemma Ycdh {F} k p(s t:state 64 F):Ycdg k p=true ->evaluate(p,s)=(None,t) ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try exact(Ycdf _ _ s t);intros _ E;rewrite(Yb91 _ _ _ _ E);reflexivity.
Qed.
Fixpoint byte_spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=if mark p then true else match p with|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&byte_spine_slot mark key b|Seq a b=>Ycdg key a&&byte_spine_slot mark key b|_=>false end.
Lemma Ycdi {F} mark target(u:state 64 F)p s key:caller_path mark target u p s ->byte_spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[byte_spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep&Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply Ycdh;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO Qae Qah QtQ.
Lemma Ycdj {F}(s t:state 64 F)tail hp ret:mapped s ->Yo s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(strlit "mark",ValWord hp) /\Yy b=Yy s/\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\globals t=globals fin.
Proof.
intros M H E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yh(strlit "heap_mark")=Some([],(Yi guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YQ _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yo in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|split;reflexivity].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Theorem Ycdk {F}(s t:state 64 F)base cat n j:mapped s ->YJU s YPc YRC ->Ya s(strlit "arr")base ->Ya s(strlit "cat")cat ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w j) ->j<=n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n cat ->w2n cat+n*32+8<=w2n Yz ->Yccn s base n(w2n cat) ->evaluate(request_hash_loop,s)=(None,t) ->globals t=globals s/\forall a,YcdP cat a ->memory t a=memory s a.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->j M SG Arr Cat Nn I(Le&Small)Low Before Fit Prefix Run.
change(evaluate(While(Yc7m "n")YcdS,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Yc7m "n"))as[[[w]| |]|]eqn:Guard;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;split;[reflexivity|intros a _;reflexivity]].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(Yc7s s "n" j n w Le ltac:(change(2^32)with 4294967296;lia)I Nn Guard Nz)as Less.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YcdS,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfT YcdS eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(YcdU(dec_clock s)z base cat n j M SG Arr Cat I ltac:(lia)Fit Prefix Step)as(G&W).
assert(SGz:YJU z YPc YRC)by(unfold YJU;rewrite G;exact SG).
assert(Nz':Ya z(strlit "n")(n2w n))by(unfold Ya;rewrite(Ybi(strlit "n")YcdS eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Az:Ya z(strlit "arr")base)by(unfold Ya;rewrite(Ybi(strlit "arr")YcdS eq_refl _ _ _ Step Logic.I);exact Arr).
assert(Cz:Ya z(strlit "cat")cat)by(unfold Ya;rewrite(Ybi(strlit "cat")YcdS eq_refl _ _ _ Step Logic.I);exact Cat).
pose proof(Yo2(strlit "i")YcdS 1 eq_refl(dec_clock s)(n2w j)I)as Iz.
rewrite Step in Iz;change(Ya z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
assert(Pz:Yccn z base n(w2n cat)).
{ intros k K;destruct(Prefix k K)as(buf&size&Lo&One&B&A&D).
assert(Safe:w2n base+n*16<dimword 64)by(change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
destruct(Yccl base n k K Safe)as(P&Q).
exists buf,size;split;[exact Lo|split;[exact One|split;[exact B|]]].
split;rewrite W by(unfold YcdP;lia);assumption. }
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl(j+1)(YQ _ _ _ _ Step M)SGz Az Cz Nz' Iz ltac:(lia)Low Before Fit Pz Run)as(Gt&Wt).
split;[exact(eq_trans Gt G)|intros a Region;exact(eq_trans(Wt a Region)(W a Region))].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaSJ QlM Qay.
Definition Ycdl:exp 64:=Panop Mul[loc "n";Const(n2w 32)].
Definition concat_finish:prog 64:=Seq(discard "sha256"[loc "cat";Ycdl;loc "out"])
(Seq(discard "heap_release"[loc "mark"])(panLang.Return(Const(n2w 0)))).
Lemma Ycdm {F}(s:state 64 F)n:Ya s(strlit "n")(n2w n) ->eval s Ycdl=Some(ValWord(n2w(n*32))).
Proof. intro H;unfold Ycdl;cbn[loc eval OPT_MMAP];rewrite H;change(Some(@ValWord 64(n2w n*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Theorem Ycdn {F}(s t:state 64 F)mark n out floor ret:mapped s ->YJU s YPc YRC ->n<=5 ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "mark")mark ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->globals t=globals s|+(strlit "heap_ptr",ValWord mark) /\forall a,YcdP floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG Small Nn Mk Dst Fit E;unfold concat_finish in E.
Ltac take_call E u Call Tail:=lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(Ydv p _ _ _ _(fun x y v X=>YfT p eq_refl x y _ X)E)as(u&Call&Tail)end.
take_call E u Sha Tail;take_call Tail z Release End.
assert(Len:forall v,eval s Ycdl=Some v ->exists k,v=ValWord(n2w k) /\k+64<dimword 64).
{ intros v H;rewrite(Ycdm s n Nn)in H;injection H as<-;exists(n*32);split;[reflexivity|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YcdQ s u(loc "cat")Ycdl(loc "out")out floor M SG Len Dst Fit Sha)as(G&Frame).
assert(Mu:Ya u(strlit "mark")mark)by(unfold Ya;rewrite(Ybi(strlit "mark")(discard "sha256"[loc "cat";Ycdl;loc "out"])eq_refl _ _ _ Sha Logic.I);exact Mk).
destruct(YbVL u z mark(proj1(YQ _ _ _ _ Sha M))Mu Release)as(_&Mem&Gl).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(globals z=globals s|+(strlit "heap_ptr",ValWord mark) /\forall a,YcdP floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory z a=memory s a);rewrite Gl,G,Mem;auto.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaSI QaS4 QaSJ QaSK Qae QaY Qah Qay Qbc.
Definition Ycdo:exp 64:=Op asm.Add[Ycdl;Const(n2w 8)].
Definition Ycdp:prog 64:=Dec(strlit "i")One(Const(n2w 0))(Seq request_hash_loop concat_finish).
Theorem Ycdq {F}(s t:state 64 F)base hp n out floor ret:mapped s ->YJU s YPc YRC ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n out+32<=dimword 64 ->Yccn s base n(w2n hp) ->evaluate(Yi guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,YcdP floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E.
change(evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "cat")One(strlit "alloc")[Ycdo]Ycdp),s)=(Some(panSem.Return ret),t))in E.
destruct(Ycdj _ _ _ _ _ M H E)as(b&fin&Mb&Lb&Data&Alloc&Mt&Gt).
unfold Yy in Data;injection Data as MemB Gb.
Ltac Ycdr name L:=unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[|];first[reflexivity|assumption|congruence|exfalso;congruence].
assert(Nb:Ya b(strlit "n")(n2w n))by(Ycdr "n" Lb).
assert(Sz:eval b Ycdo=Some(ValWord(n2w(n*32+8)))).
{ unfold Ycdo;cbn[eval OPT_MMAP];rewrite(Ycdm b n Nb);change(Some(@ValWord 64(n2w(n*32)+n2w 8)%w)=Some(ValWord(n2w(n*32+8))));rewrite word_add_n2w;reflexivity. }
assert(Hb:Yo b hp)by(unfold Yo;rewrite Gb;exact H).
destruct(Ycce b fin(strlit "cat")Ycdo Ycdp(n*32+8)hp ret Mb Hb Cap ltac:(change(dimword 64)with 18446744073709551616;lia)Sz Alloc)as(c&last&Mc&Lc&MemC&Hc&Room&Limit&Phase&Mf&Gf&Gc).
destruct(returned_decl _ _ _ _ _ _ _ Phase)as(x&endst&V&Run& ->);injection V as<-.
set(head:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
destruct(Ydv request_hash_loop concat_finish head endst ret(fun a z v X=>YfT request_hash_loop eq_refl a z _ X)Run)as(u&Loop&Finish).
Ltac local_c lc lb:=unfold Ya in*;rewrite lc,FLOOKUP_UPDATE;destruct(decide _);[congruence|];rewrite lb,FLOOKUP_UPDATE;destruct(decide _);congruence.
assert(Ac:Ya c(strlit "arr")base)by(local_c Lc Lb).
assert(Nc:Ya c(strlit "n")(n2w n))by(local_c Lc Lb).
assert(Oc:Ya c(strlit "out")out)by(local_c Lc Lb).
assert(Kc:Ya c(strlit "mark")hp)by(local_c Lc Lb).
assert(Cc:Ya c(strlit "cat")hp)by(Ycdr "cat" Lc).
assert(SGc:YJU head YPc YRC).
{ change(YJU c YPc YRC);unfold YJU;rewrite Gc,Gb;destruct SG as(S1&S2);split;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Pc:Yccn head base n(w2n hp))by(change(Yccn c base n(w2n hp));unfold Yccn;rewrite MemC,MemB;exact Prefix).
Ltac YbLf:=apply Yat;[discriminate|assumption].
destruct(Ycdk head u base hp n 0 Mc SGc ltac:(YbLf)ltac:(YbLf)ltac:(YbLf)ltac:(apply YaS)ltac:(lia)Low Before ltac:(lia)Pc Loop)as(Gu&Wu).
assert(SGu:YJU u YPc YRC)by(unfold YJU;rewrite Gu;exact SGc).
Ltac YaPZ key loopE:=unfold Ya;rewrite(Ybi(strlit key)request_hash_loop eq_refl _ _ _ loopE Logic.I);apply Yat;[discriminate|assumption].
destruct(Ycdn u endst hp n out floor ret(YQ _ _ _ _ Loop Mc)SGu Small ltac:(YaPZ "n" Loop)ltac:(YaPZ "mark" Loop)ltac:(YaPZ "out" Loop)Fit Finish)as(Ge&We).
change(globals fin=globals endst)in Gf;change(memory fin=memory endst)in Mf.
change(globals u=globals c)in Gu.
split.
- rewrite Gt,Gf,Ge,Gu,Gc,Gb,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;symmetry;exact H|reflexivity].
- intros a Reg Apart;rewrite Mt,Mf,We by assumption;rewrite Wu by(unfold YcdP in*;lia);change(memory c a=memory s a);rewrite MemC,MemB;reflexivity.
Qed.
Theorem Ycds {F}(s t:state 64 F)base hp n out floor ret:mapped s ->YJU s YPc YRC ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n floor<=w2n out ->w2n out+32<=dimword 64 ->Yccn s base n(w2n hp) ->evaluate(Yi guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,YcdP floor a ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Dlow Fit Prefix E;destruct(Ycdq s t base hp n out floor ret M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E)as(G&W).
split;[exact G|intros a R;apply W;[exact R|left;unfold YcdP in R;lia]].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import list.
Import QaSL QcE Qae QaY Qay.
Definition header_request_args:list(exp 64):=[RField 0(loc "reqs");RField 1(loc "reqs");loc "rh"].
Theorem Ycdt {F}(s t:state 64 F)base hp n dst hdr:mapped s ->YJU s YPc YRC ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Yccn s base n(w2n hp) ->YcA s hdr ->evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\YcA t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Table E.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Before:w2n YG<=w2n base)by(destruct Table as(bs&tab&_&_&A&B&C&_);lia).
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(Ycds entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)Small Before Room ltac:(lia)Floor Fit Prefix Run)as(G&W).
split;[exact G|apply(Yqk entry z hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a A B;apply W;split;assumption]].
Qed.
End QaSM.
Module QaSN.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QoC.
Theorem Ycdu {F}(s t:state 64 F)fr node hp:code s=Yh ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->w2n hp<=w2n fr ->w2n fr+48<=dimword 64 ->evaluate(YbGg,s)=(None,t) ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Fr Node Hp Fit Low End Run.
destruct(Ya3 _ _ _ _ Run)as(x&A&R1).
destruct(Ya3 _ _ _ _ R1)as(y&B&R2).
destruct(Ya3 _ _ _ _ R2)as(u&D&Call).
destruct(header_store s x _ fr 0(panLang.Const(n2w 0)) (n2w 0)Fr eq_refl A)as(Lx&Gx&Mx).
assert(Fx:Ya x(strlit "fr")fr)by(unfold Ya;rewrite Lx;exact Fr).
assert(Nx:Ya x(strlit "node")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8(Var Local(strlit "node"))node Fx Nx B)as(Ly&Gy&My).
assert(Fy:Ya y(strlit "fr")fr)by(unfold Ya;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16(panLang.Const(n2w 0)) (n2w 0)Fy eq_refl D)as(Lu&Gu&Mu).
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z&Args&Look&Exec&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lu,Ly,Lx,Fr,Node in Args;injection Args as<-.
assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ D),(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord fr;ValWord node]=Some(p,(ls,sh)))in Look.
unfold lookup_code in Look;rewrite Cu,YbFa in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(FE:Ya entry(strlit "fr")fr)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(YbFd entry z hp fr ret Cu HE Fit FE Exec)as Rest.
intros a Small.
assert(Sep:forall off,off<=40 ->a<>(fr+n2w off)%w)by(intros off Bound Eq;subst a;rewrite Yq in Small by lia;lia).
change(memory z a=memory s a);rewrite Rest by(first[left;exact Small|apply Sep;lia]).
change(memory u a=memory s a);rewrite Mu,My,Mx;repeat destruct(decide _);first[reflexivity|exfalso;apply(Sep 0 ltac:(lia));congruence|exfalso;apply(Sep 8 ltac:(lia));congruence|exfalso;apply(Sep 16 ltac:(lia));congruence].
Qed.
End QaSN.
Module QaSO.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QoC.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qau QnL QaDb QaS QbH QQ QJ QaSN Qyk Qo2 Qxw Qds QaB Qfu.
Definition fill_encoding_loop:=match YGg with Seq p _=>p|_=>panLang.Skip end.
Theorem Ycdv {F}(s t:state 64 F)fr node hp ret:code s=Yh ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->evaluate(YbGp,s)=(Some(panSem.Return ret),t) ->exists entry post,reached YbGp s fill_encoding_loop entry/\evaluate(fill_encoding_loop,entry)=(None,post) /\Ymk entry fr[fr] /\
memory entry(fr+n2w 8)%w=Word node/\(forall a,w2n a+8<=w2n hp ->memory entry a=memory s a) /\memory t=memory post/\(mapped s ->Y8 s ->Y8 entry/\YaJ(w2n hp)(globals entry)).
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
destruct(YcO _ _ _ _ _ _ Run)as(x&A&R1).
destruct(YcO _ _ _ _ _ _ R1)as(y&B&R2).
destruct(YcO _ _ _ _ _ _ R2)as(u&D&R3).
lazymatch type of R3 with evaluate(Seq ?p _,_)=_=>destruct(Ydv p _ _ _ _(fun a b v R=>Yun p eq_refl a b(Some(panSem.Return v))R)R3)as(z&Call&Rest)end.
assert(Setup:evaluate(YbGg,s)=(None,z)).
{ eapply normal_sequence;[exact A|eapply normal_sequence;[exact B|eapply normal_sequence;[exact D|exact Call]]]. }
destruct(YbGh _ _ _ _ _ C Fr Node Sp Hp Fit Low Room Setup)as(Stack&Child&LocalFr).
lazymatch type of Rest with evaluate(?decl,_)=_=>assert(Site:reached YbGp s decl z)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact A]|apply seq_right_run;exact B]|apply seq_right_run;exact D]|apply seq_right_run;exact Call])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Rest)as(v&last&Read&_&Hit&Body& ->).
change(FLOOKUP(locals z)(strlit "fr")=Some v)in Read;rewrite LocalFr in Read;injection Read as<-.
set(head:=set_var YbL(ValWord fr)z)in*.
change(evaluate(Seq fill_encoding_loop(Seq(Y2f(strlit "scratch_release")(Var Local(strlit "mark")))(panLang.Return(panLang.Const(n2w 0)))),head)=(Some(panSem.Return ret),last))in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(fill_encoding_loop,head))as[[r|]post]eqn:Walk.
{ injection Body as ->_;pose proof(YfT fill_encoding_loop eq_refl _ _ _ Walk)as Bad;contradiction. }
destruct(YaD(Y2f(strlit "scratch_release")(Var Local(strlit "mark")))_ post last ret eq_refl Body)as(fin&Release&End).
assert(Cp:code post=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Walk);change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Setup);exact C).
destruct(Yb5K _ _ _ post fin scratch_release_decl Cp Release)as(mark&_&_&Mem&_).
destruct(Yl7 fin last(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exists head,post;split;[eapply reached_child;[exact Hit|apply seq_left_run]|split;[exact Walk|split;[exact Stack|split;[exact Child|split;[|split;[exact Mem|]]]]]].
- exact(Ycdu s z fr node hp C Fr Node Hp Fit ltac:(change(2952790016<=w2n fr)in Low;change(w2n hp<=2952790016)in Fit;lia)ltac:(pose proof(w2n_lt hp);unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia)Setup).
- intros Map Arena;split;[exact(YbGm s z None Map Arena Setup Logic.I)|].
destruct(Ybi0 YbGg s z hp None(proj2 walk_arenas_checked)Map Hp Fit Setup Logic.I)as(next&Ptr&Limits);exists next;exact(conj Ptr Limits).
Qed.
End QaSO.
Module QaSP.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QoC.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QaSN Qyk Qo2 Qxw Qds QaB Qfu QnL Qv9 QaS QQ Qaa QaSO Qau QH2 QG Qae.
Theorem Ycdw {F}(origin:prog 64)(start s t:state 64 F)node hp ret:mapped s ->Y8 s ->Yo s hp ->Ya s(strlit "node")node ->reached origin start(Yi guestFn__node_rlp_fill)s ->evaluate(Yi guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->exists fr head post,reached origin start fill_encoding_loop head/\evaluate(fill_encoding_loop,head)=(None,post) /\
Ymk head fr[fr] /\memory head(fr+n2w 8)%w=Word node/\
(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post/\Y8 head/\YaJ(w2n hp)(globals head).
Proof.
intros M Arena;pose proof(proj1 M)as C;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&_);intros H Node At E.
unfold Yo in H;rewrite H in Hp;injection Hp as<-.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&p&ls&sh&rv&u&fin& [= <-] &L&_&Mark&_&Site&Tail& ->).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark)as[-> ->].
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&pc&locals0&rt&v&z&fin' & [= <-] &Look&_&Alloc&_&Init&Run& ->).
unfold lookup_code in Look;change(code(set_var _ _ _))with(code s)in Look;rewrite C,YzS in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dom.
lazymatch type of Alloc with evaluate(_,?st)=_=>assert(Az:Y8 z)by(exact(YaBj st z(n2w 48)v Arena C eq_refl Alloc))end.
apply(YyZ(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p0&low&Gp&Gf&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=Yqi(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact H. }
destruct(Ycdv entry fin' q node hp ret(eq_trans Cz C)(proj1 Q)(proj2 Q)S H0 Fit ltac:(lia)ltac:(lia)Run)as(head&post&Hit&Walk&Packed&Child&Older&Exit&Layout).
assert(Me:mapped entry)by(split;[exact(eq_trans Cz C)|exact(eq_trans Dom(proj2 M))]).
exists q,head,post;split;[exact(Yn _ _ _ _ _ _ Init Hit)|split;[exact Walk|split;[exact Packed|split;[exact Child|split;[|split;[exact Exit|exact(Layout Me Az)]]]]]].
intros a Small;rewrite Older by exact Small;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaSP.
Module QaSQ.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy Qa8Z Qa83 Qau.
Import QN9 QJ Qan Qa8c QaP QaL.
Definition Ycdx floor(a:word 64):=w2n YG<=w2n a/\w2n a+8<=floor.
Theorem Ycdy {F} (s u t:state 64 F)hp fp sp q rest(floor:N):floor<=w2n hp ->code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->Ymk s sp(q::rest) ->Ya s(strlit "child")(n2w 0) ->evaluate(YwH,s)=(None,u) ->
(reached(If Yb6a YXO Y7s)u Y7s u ->evaluate(Y7s,u)=(None,t) ->forall mid,evaluate(YEZ,u)=(None,mid) ->forall p,In p(q::rest) \/Ycdx floor p ->memory mid p=memory u p) ->evaluate(If Yb6a YXO Y7s,u)=(None,t) ->exists next after,Ymk t next after/\YbFj sp next(q::rest)after/\forall a,Ycdx floor a ->memory t a=memory s a.
Proof.
intros Floor C(Hp&Fp&Sp) (_&Fit&Low&Order&High&_)Stack Init Scan Protect Choice.
pose proof(YbI4 s u sp q rest C Stack Scan)as Packed.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)as Cu.
assert(ScanMem:forall a,w2n a+8<=floor ->memory u a=memory s a).
{ destruct Stack as(_&Lsp&Top&Links).
destruct Links as(Base&Nz&Link&Tail).
pose proof(YbFf _ _ _ Tail)as Room.
assert(FitQ:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
intros a Small;apply(YbGd s u q a C Top);[intro Eq;subst a;rewrite Yq in Small by lia;change(2952790016<=w2n sp)in Lsp;change(w2n hp<=2952790016)in Fit;lia|exact Scan]. }
destruct(YbMT _ _ _ _ _ _ _(reached_root _ _)Choice)as[(_&Push)|(Hit&Pop)].
- destruct(YbFb s u YwH _ _ eq_refl Init Scan)as(node&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key K;exact(YbI _ _(Ybx _ 4)YwH(scan_preserves_pointer key K)s u None C Scan). }
destruct Packed as(Su&_&Top&Links).
destruct(YbFo u t sp fp hp node(q::rest)Cu Su ltac:(rewrite Keep by(cbn;auto);exact Fp)ltac:(unfold scratchStart in Low;lia)Top Links Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low Push)as(new&Above&Drop&_&New&_&Writes).
exists new,(new::q::rest);split;[exact New|split;[left;exists new;auto|intros a[_ Small];rewrite Writes by(left;lia);exact(ScanMem a Small)]].
- specialize(Protect Hit Pop);exists sp,rest;destruct(YbHy u t sp q rest Cu Packed ltac:(intros mid Done a In;apply(Protect mid Done a);left;exact In)Pop)as(StackT&Move).
split;[exact StackT|split;[exact Move|]].
destruct(Ya3 _ _ _ _ Pop)as(mid&Done&Step);destruct(YcY _ _ _ _ Step)as(v&_& ->).
intros a Small;change(memory mid a=memory s a);rewrite(Protect mid Done a(or_intror Small));apply ScanMem;exact(proj2 Small).
Qed.
End QaSQ.
Module QaSR.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy Qa8c Qa8Z Qa83 Qau Qa8d QaSQ QaS.
Definition Ycdz {F} root(start:state 64 F)floor:=forall u sp q rest,reached root start Y6N u ->Ymk u sp(q::rest) ->forall popped,reached Y6N u Y7s u ->evaluate(Y7s,u)=(None,popped) ->forall mid,evaluate(YEZ,u)=(None,mid) ->forall p,In p(q::rest) \/Ycdx floor p ->memory mid p=memory u p.
Theorem Yce0 {F} root(start s t:state 64 F)sp q rest floor:reached root start YiB s ->code s=Yh ->Y8 s ->Ymk s sp(q::rest) ->YaJ floor(globals s) ->Ycdz root start floor ->evaluate(YiB,s)=(None,t) ->exists next after,Ymk t next after/\YbFj sp next(q::rest)after/\forall a,Ycdx floor a ->memory t a=memory s a.
Proof.
intros Here C(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed(heap&Gp&Lower&Cap)Protect Run;rewrite Hp in Gp;injection Gp as<-.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(YdV _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(Yg4 _ _ _ Read)as(node& ->).
destruct(YdV _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(Yg4 _ _ _ Tag)as(k& ->).
destruct(YdV _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(YdV _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya3 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry YbL q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbL,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:Ymk entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
assert(Site:reached root start Y6N mid).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ Scan)].
unfold entry.
lazymatch type of A with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ Here(dec_run(strlit "nd")One _ p s _ Read eq_refl))as H1 end.
lazymatch type of B with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H1(dec_run(strlit "k")One _ p _ _ Tag eq_refl))as H2 end.
lazymatch type of D with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))p _(ValWord(n2w 0))eq_refl eq_refl))as H3 end.
eapply reached_child;[exact H3|apply dec_run;reflexivity]. }
pose proof(YbI4 entry mid sp q rest C Initial Scan)as Mid.
destruct(Ycdy entry mid last hp fp sp q rest floor Lower C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid last)Choice)as(next&after&Final&Move&Older).
exists next,after;split;[repeat(apply YbI7;[discriminate|]);exact Final|exact(conj Move Older)].
Qed.
End QaSR.
Module QaSS.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy Qa8c Qa8Z Qa83 Qau Qa8d QaSQ QaSR QaSO QnL QaDb Qds Qdk QaS.
Import panProps.
Theorem Yce1 {F} root(start s t:state 64 F)floor sp frames:reached root start fill_encoding_loop s ->mapped s ->Y8 s ->YaJ floor(globals s) ->Ymk s sp frames ->Ycdz root start floor ->evaluate(fill_encoding_loop,s)=(None,t) ->forall a,Ycdx floor a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames Same At M Arena Floor Packed Finish E.
change(evaluate(While(Cmp asm.NotEqual(Var Local YbL)(panLang.Const(n2w 0)))YiB,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as<-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Row:reached root start YiB(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption]).
destruct(evaluate(YiB,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(YfT YiB eq_refl _ _ _ Run)as Bad;destruct r;contradiction||discriminate E. }
destruct frames as[|q rest].
{ destruct Packed as(_&_&Top&_);cbn[eval]in G;rewrite Top in G;injection G as<-;contradiction Nz;reflexivity. }
destruct(Yce0 root start(dec_clock s)u sp q rest floor Row(proj1 M)Arena Packed Floor Finish Run)as(next&after&Live&Move&Old).
assert(U:mapped u)by(exact(YQ _(dec_clock s)_ _ Run M)).
assert(Au:Y8 u)by(exact(YbGl(dec_clock s)u None M Arena Run Logic.I)).
assert(Fu:YaJ floor(globals u))by(exact(YpQ _(YsP floor)_(Ybhz floor)YiB(proj1 walk_arenas_checked)(dec_clock s)u None M Floor Run Logic.I)).
assert(Next:reached root start fill_encoding_loop u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|exact Nz|exact Tick|exact Run|left;reflexivity]]).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in*;lia).
intros a Bound;rewrite(IH(clock u)Short u t next after eq_refl Next U Au Fu Live Finish E a Bound);apply Old;exact Bound.
Qed.
End QaSS.
Module QaST.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qae Qaw QaOJ QgG QaNn QaL QaOK QaOL QH2 Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT QRR.
Import QaOU QaDb QnL Qi3 Qdk Qam ProtectedGlobal Qa2.
Definition Yce2 f:=walk_helpers f||bool_decide(f=strlit "scratch_mark" \/f=strlit "scratch_release").
Lemma Yce3:arena_check Yce2(Yi guestFn__node_rlp_fill)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yce4 {F} low:@YsC(YaJ low)F Yce2.
Proof.
intros f Checked;unfold Yce2 in Checked;apply Bool.orb_true_iff in Checked;destruct Checked as[Walk|Scratch];[exact(Ybhz low f Walk)|].
apply bool_decide_spec in Scratch;destruct Scratch as[->| ->];intros vs pc ls rt L s t value M(hp&Hp&B)Run;exists hp;split;[|exact B| |exact B].
- assert(Fn:FLOOKUP Yh(strlit "scratch_mark")=Some([],(Yi guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(YbI _ _(Ybx(strlit "heap_ptr")1)(Yi guestFn_scratch_mark)eq_refl(set_locals ls s)t _(proj1 M)Run);exact Hp.
- assert(Fn:FLOOKUP Yh(strlit "scratch_release")=Some([(strlit "m",One)],(Yi guestFn_scratch_release,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(YbI _ _(Ybx(strlit "heap_ptr")1)(Yi guestFn_scratch_release)eq_refl(set_locals ls s)t _(proj1 M)Run);exact Hp.
Qed.
Theorem Yce5 {F}(s t:state 64 F)hdr ret:mapped s ->YcVj s hdr ->evaluate(Yi guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->YcA t hdr ->YcVj t hdr.
Proof.
intros M(hp&Hp&Low&Fit& (St&Pad&A&P&H&H2) &T)E Tab.
assert(Floor:YaJ(w2n hdr)(globals s))by(exists hp;auto).
destruct(YpQ _(YsP _)_(Yce4 _)_ Yce3 s t _ M Floor E Logic.I)as(next&Next&L&Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|split;[|exact Tab]]]].
split;[|split;[|auto]].
- rewrite(YbI _ _(Ybx(strlit "keccak_st")12)(Yi guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact St.
- rewrite(YbI _ _(Ybx(strlit "keccak_pad")12)(Yi guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact Pad.
Qed.
End QaST.
Module QaSU.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QPG Qzl QaDW Qa8q Qa8m Qoi QaSQ.
Lemma Yce6 {F}(s:state 64 F)live kinds node child:holds(YlK kinds live)(memory s) ->live node ->child<>n2w 0 ->Ybhh(memory s)node child ->live child.
Proof.
intros G In Nz[[T C]|(T&i&Bound&C)];destruct(G node In)as(Tag&Edges);rewrite T in Tag;destruct(kinds node);try discriminate Tag.
- cbn[YHS]in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
- specialize(Edges i Bound);unfold Ynn in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
Qed.
Theorem Yce7 {F}(s:state 64 F)h hp(hdr:word 64)live kinds node a value:Yd3 s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n Yz ->Yb5 s Yc9 Yc8 YG ->
(Ycdx(w2n hdr)a \/w2n Yz<=w2n a) ->Ybhi s node(YiE a value).
Proof.
intros(o&d&sec&Heap&_&_&Floor&_&_&High&_&Blocks&Graph&_)In Low Fit(St&Pad&Al&Ap&Rs&Rp)Region.
assert(Above:w2n YG<=w2n a)by(destruct Region as[[A B]|A];[exact A|change(2701132496<=w2n a);change(2952790016<=w2n a)in A;lia]).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds&_);specialize(Bounds n Member);specialize(High n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
unfold Ycdx in Region;subst a;rewrite Yq in Region by(pose proof(w2n_lt hp);lia).
destruct Region as[[_ Gap]|Gap];lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;rewrite Heap in P;injection P as<-;intros x Eq;change(x=a)in Eq;subst x;destruct Region as[[_ H]|H];[left;lia|right;exact H].
- intros _ st pad S P;rewrite St in S;injection S as<-;rewrite Pad in P;injection P as<-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold YnF in Over;lia.
- intros child C(Nz&_);intro Eq;apply(Away child(Yce6 s live kinds node child Graph In Nz C)24 ltac:(lia));symmetry;exact Eq.
Qed.
End QaSU.
Module QaSV.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QPG Qzl QaDW Qa8q Qa8m Qoi QaSQ QaSU Qay QlM Qmx Qa8d Qa8Z Qpl Qae.
Lemma Yce8 m low frames:packed_rlp_links m low frames ->forall p,In p frames ->low<=w2n p.
Proof.
revert low;induction frames as[|q rest IH];intros low Links p Inside;[contradiction|].
destruct Links as(Base&_&_&Tail);destruct Inside as[<-|In];[exact Base|pose proof(IH _ Tail p In);lia].
Qed.
Theorem Yce9 {F}(s t:state 64 F)h hp(hdr:word 64)live kinds node sp q rest:mapped s ->Ymk s sp(q::rest) ->Ya s(strlit "nd")node ->Yd3 s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n Yz ->Yb5 s Yc9 Yc8 YG ->YPH s q node ->evaluate(YEZ,s)=(None,t) ->forall a,In a(q::rest) \/Ycdx(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M(_&Low&Top&Links)Nd Pool InN Below Fit Scratch Data E a Region.
change(Ya s(strlit "top")q)in Top.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yi guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Fr:Ya en(strlit "fr")q)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya en(strlit "node")node)by reflexivity.
assert(P:Ybhi en node(YiE a(memory s a))).
{ apply(Yce7 en h hp hdr live kinds node a(memory s a)Pool InN Below Fit Scratch).
destruct Region as[Member|T];[right;pose proof(Yce8 _ _ _ Links a Member);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia|left;exact T]. }
exact(Ybhj en mid node q(YiE a(memory s a))rv M Fr N Data P eq_refl Run).
Qed.
End QaSV.
Module QaSW.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qae Qaw QaOJ QgG QaNn QaL QaOK QaOL QH2 Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT QRR.
Import QaOU QaDb QnL Qi3 Qdk Qam ProtectedGlobal Qa2.
Import QaSP QaSR QaSS QaSO QaST Qmx Qa8d Qqs Qau.
Theorem YceA {F}(start s t:state 64 F)hp node hdr ret:mapped start ->reached QG.entry_call start(Yi guestFn__node_rlp_fill)s ->Y8 s ->Yo s hp ->Ya s(strlit "node")node ->w2n hdr<=w2n hp ->YcVj s hdr ->evaluate(Yi guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
(forall head fr,reached(Yi guestFn__node_rlp_fill)s fill_encoding_loop head ->Ymk head fr[fr] ->memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->Ycdz fill_encoding_loop head(w2n hdr)) ->YcVj t hdr.
Proof.
intros M At A Hp Node Low Layout Run Finish.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ycdw(Yi guestFn__node_rlp_fill)s s t node hp ret Ms A Hp Node(reached_root _ _)Run)as(fr&head&post&Hit&Walk&Packed&Child&Older&Exit&Arenas& (next&Ptr&Floor&Cap)).
pose proof(Yce1 fill_encoding_loop head head post(w2n hdr)fr[fr] (reached_root _ _) (path_mapped _ _ _ _ Ms Hit)Arenas ltac:(exists next;split;[exact Ptr|lia])Packed(Finish head fr Hit Packed Child Older)Walk)as Keep.
apply(Yce5 s t hdr ret Ms Layout Run);destruct Layout as(base&_&_&_&_&Tab).
apply(Yqk s t hdr hdr Tab(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
- exact(YbI _ _(Ybx(strlit "bs")12)(Yi guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 Ms)Run).
- intros a Above Below;rewrite Exit,Keep by exact(conj Above Below);apply Older;lia.
Qed.
End QaSW.
Module QaSX.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qae Qaw QaOJ QgG QaNn QaL QaOK QaOL QH2 Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT QRR.
Import QaOU QaDb QnL Qi3 Qdk Qam ProtectedGlobal Qa2.
Import QaSP QaSR QaSS QaSO QaST Qmx Qa8d Qqs Qau Qnf Qcw Qai QaSV QaSW Qa8Z Qpl QaSQ.
Definition YceB {F}(start:state 64 F)h(hdr:word 64)lo:=forall s hp live kinds node,reached QG.entry_call start(Yi guestFn__node_rlp_fill)s ->lo<=clock s ->Yd3 s h hp live kinds ->live node ->Ya s(strlit "node")node ->memory s(node+n2w 8)%w=Word(n2w 0) ->YcVj s hdr ->forall z rv,evaluate(Yi guestFn__node_rlp_fill,s)=(Some(panSem.Return rv),z) ->forall head fr,reached(Yi guestFn__node_rlp_fill)s fill_encoding_loop head ->Ymk head fr[fr] ->memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->forall u sp q rest popped mid,reached fill_encoding_loop head Y6N u ->Ymk u sp(q::rest) ->reached Y6N u Y7s u ->evaluate(Y7s,u)=(None,popped) ->evaluate(YEZ,u)=(None,mid) ->exists hp' local_live local_kinds nd,Yd3 u h hp' local_live local_kinds/\local_live nd/\Ya u(strlit "nd")nd/\w2n hp'<=w2n Yz/\YPH u q nd.
Theorem YceC {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YceB start h hdr lower ->forall en,lower<=clock en ->YcVp start h hdr en.
Proof.
intros M Base Low Prior Saved Inputs en Time z hp live kinds node rv At Pool In Nd Miss Layout E.
assert(Heap:Yo en hp)by(destruct Pool as(o&d&sec&P&_);exact P).
assert(Floor:w2n hdr<=w2n hp)by(destruct Pool as(o&d&sec&_&_&_&R&_);lia).
apply(YceA start en z hp node hdr rv M At(Ymp start en(Yi guestFn__node_rlp_fill)lower M Base Prior Saved eq_refl At Time)Heap Nd Floor Layout E).
intros head fr Hit Packed Child Older u sp q rest Site Stack popped Actual Pop mid Run a Region.
destruct(Inputs en hp live kinds node At Time Pool In Nd Miss Layout z rv E head fr Hit Packed Child Older u sp q rest popped mid Site Stack Actual Pop Run)as(next&lv&kd&nd&Pu&Member&N&Fit&Data).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))as Global.
exact(Yce9 u mid h next hdr lv kd nd sp q rest(path_mapped _ _ _ _ M Global)Stack N Pu Member Low Fit(YbeC start u Y6N M Base eq_refl Global)Data Run a Region).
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qg3 QaRz QaS6 Qae Qad Qam QaC QaO.
Import QaS8 QaRx QaIm Qdf Qds.
Lemma YceD {F}(s:state 64 F)j n:j<=n ->n<=2^32 ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->eval s(Yc7m "nwd")=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I Nn;cbn[Yc7m loc eval];rewrite I,Nn;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold Yfa in*;change(INT_MIN 64)with 9223372036854775808 in*;change(2^32)with 4294967296 in Cap;rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in*by lia.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64))), (N.ltb_spec j n);try reflexivity;lia.
Qed.
Theorem YceE {F}(s t:state 64 F)base hp j n:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n base+n*16<=w2n hp ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->n<=2^32 ->Ycck s base n j(w2n hp) ->evaluate(YccR,s)=(None,t) ->exists top,Yo t top/\w2n hp<=w2n top<=w2n Yz/\Ycck t base n n(w2n top) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j M H Cap Room Arr I Nn Le Bound Prefix Run.
change(evaluate(While(Yc7m "nwd")YccV,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YceD s j n Le Bound I Nn)in Run.
destruct(j<?n)eqn:Cmp.
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;injection Run as<-;apply N.ltb_ge in Cmp;assert(j=n)by lia;subst j.
exists hp;split;[exact H|split;[lia|split;[exact Prefix|auto]]]. }
apply N.ltb_lt in Cmp;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YccV,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfT YccV eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Yccm(dec_clock s)z hp base j n M H Cap Room Arr I Cmp Prefix Step)as(Pz&G&Grow&Limit&Iz&Older).
set(next:=Yab hp(n2w 64))in*.
assert(Hz:Yo z next)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Nz:Ya z(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybi(strlit "nwd")YccV eq_refl _ _ _ Step Logic.I);exact Nn).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1) (YQ _ _ _ _ Step M)Hz Limit ltac:(lia)Az Iz Nz ltac:(lia)Bound Pz Run)as(top&Ht&Limits&Pt&Keys&Low).
exists top;split;[exact Ht|split;[lia|split;[exact Pt|split]]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a Old;exact(eq_trans(Low a Old)(Older a Old)).
Qed.
End QaSY.
Module QaSZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qg3 QaRz QaS6 Qae Qad Qam QaC QaO.
Import QaS7 QaS8 QaRx QaIm Qdf Qds.
Theorem YceF {F}(s t:state 64 F)base hp j:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n base<=w2n hp ->j<=w2n hp ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->evaluate(YccR,s)=(None,t) ->exists top,Yo t top/\w2n hp<=w2n top<=w2n Yz/\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j M H Cap Low J Arr I Run.
change(evaluate(While(Yc7m "nwd")YccV,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s(Yc7m "nwd"))as[[[w]| |]|];try discriminate Run.
destruct(negb _);[|injection Run as<-;exists hp;split;[exact H|split;[lia|auto]]].
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YccV,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfT YccV eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ycci(dec_clock s)z hp base(n2w j)M H Cap Arr I Step)as(size&Size&G&Grow&Limit&Iz&_&_&Older).
rewrite word_add_n2w in Iz;rewrite word_mul_n2w in Older;fold(Yccj base j)in Older.
assert(Fit:w2n base+(j+1)*16<dimword 64)by(change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Yccl base(j+1)j ltac:(lia)Fit)as(A&B).
set(next:=Yab hp(n2w 64))in*.
assert(Hz:Yo z next)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;exact Arr).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1) (YQ _ _ _ _ Step M)Hz Limit ltac:(lia)ltac:(lia)Az Iz Run)as(top&Ht&Limits&Keys&Before).
exists top;split;[exact Ht|split;[lia|split]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a Old;rewrite Before by exact Old;apply Older;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qg3 QaRz QaS6 Qae Qad Qam QaC QaO QaS8 QaSY QaRx QRm Qab Qgs QaS Qaf QbB Qaa QcE QJ Qds Qay QgW Qai QH2 QfB QcX QaNn QdA QaSZ.
Theorem YceG {F}(s t:state 64 F)hdr wd ret:mapped s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->evaluate(YwQ,s)=(Some(panSem.Return ret),t) ->exists base top count u last,reached YwQ s YLz u/\
evaluate(YLz,u)=(Some(panSem.Return ret),last) /\
eval s(Ykh(strlit "pl")56)=Some(ValWord count) /\
FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\Ya u(strlit "nwd")count/\Ya u(strlit "wr")wd/\
Yo u top/\w2n hdr<=w2n base<=w2n top/\w2n top<=w2n Yz/\
(YcA s hdr ->YcA u hdr).
Proof.
intros M Floor D Run.
destruct(YccT s t hdr wd ret M Floor D Run)as(n&base&hp&head&last&Hit&Phase&Val&I&Nn&W&Array&Hp&Low&Room&Cap&Table).
change(evaluate(Seq YccR YLz,head)=(Some(panSem.Return ret),last))in Phase.
destruct(Qay.Ydv YccR _ head last ret(fun x y v X=>YfT YccR eq_refl x y _ X)Phase)as(u&Loop&Tail).
destruct(YceF head u base hp 0(path_mapped _ _ _ _ M Hit)Hp Cap ltac:(lia)ltac:(lia)Array I Loop)as(top&Ht&TRange&Keys&Older).
exists base,top,n,u,last;split;[eapply reached_child;[exact Hit|apply seq_right_run;exact Loop]|split;[exact Tail|split;[exact Val|split]]].
- rewrite Keys by discriminate;exact Array.
- assert(Nu:Ya u(strlit "nwd")n)by(unfold Ya;rewrite(Ybi(strlit "nwd")YccR eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Wu:Ya u(strlit "wr")wd)by(unfold Ya;rewrite(Ybi(strlit "wr")YccR eq_refl _ _ _ Loop Logic.I);exact W).
split;[exact Nu|split;[exact Wu|split;[exact Ht|split;[lia|split;[lia|]]]]].
intro Tab;apply(Yqk head u hdr hdr(Table Tab)(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Loop))|intros a _ H;apply Older;lia].
Qed.
End QaSa.
Module QaSb.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI QaOJ QgG QaNn QaL QaOK QaOL Qmt Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA QaOS QaRu QgW QaRv Qg0 Qgs QfZ Qge QfB QdS QeC Qad Qaw QcX QaRw QaRx QaRy Qg3 QaSa QaSX QaV.
Theorem YceH input ctxt s0 k s t hdr wd ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YwQ s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->evaluate(YwQ,s)=(Some(panSem.Return ret),t) ->exists u last,reached YwQ s YJ7 u/\evaluate(YJ7,u)=(Some(panSem.Return ret),last) /\
YaJ(w2n hdr)(globals u) /\(YcA s hdr ->
(eval s(Ykh(strlit "pl")56)=Some(ValWord(n2w 0)) ->YcA u hdr) /\
(forall lower,lower<=clock t ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->YceB start h hdr lower) ->YcA u hdr)).
Proof.
intros D start At Floor W Low Fit E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YceG s t hdr wd ret(path_mapped _ _ _ _ M At)Floor W E)as(base&top&n&b&last&Hit&Phase&Count&Arr&Nn&Wb&Hp&Before&Limit&Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "build_mpt_indexed")args)YJ7 b last ret eq_refl Phase)as(u&Call&Tail).
assert(Next:reached YwQ s YJ7 u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(Ywm _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaJ(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(YccE b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
intro Tab;specialize(Table Tab);split.
- intro Empty;rewrite Empty in Count;injection Count as<-.
exact(YccU b u(Var Global(strlit "wd_rlp_slices"))(Var Local(strlit "nwd"))(Var Local(strlit "wr"))wd hdr Mb Credit Table Nn Wb Low Fit Call).
- intros lower Cut Prior Saved Fill.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
eapply(YccF input ctxt s0 k entry mid hdr wd lower rv D Enter Prior Saved(fun h L=>YceC start h hdr lower M(Yae _ _ _ D)L Prior Saved(Fill h L))Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaO5 QaO4 QaO3 QaS8 Qad Qae QaS9 Qds QaO2 QaO1.
Theorem YceI {F}(s t:state 64 F)base hp j n:mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->n<=j<=5 ->Yo s hp ->w2n hp<=w2n Yz ->w2n base+80<=w2n hp ->Yccn s base n(w2n hp) ->evaluate(YcUu,s)=(None,t) ->exists top count,count<=5/\Ya t(strlit "arr")base/\Ya t(strlit "n")(n2w count) /\Yo t top/\
w2n hp<=w2n top<=w2n Yz/\Yccn t base count(w2n top) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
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
{ pose proof(YfT YcUv eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ycco(dec_clock s)z base hp n M Arr Nn ltac:(lia)H Cap Room Prefix Step)as(next&c&Len&Nz&Pz&Hz&Lz&Keys&Older).
pose proof(Yo2(strlit "i")YcUv 1(proj2 request_counter_checks)(dec_clock s)(n2w j)I)as Iz.
rewrite Step in Iz;change(Ya z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
pose proof(Yo2(strlit "arr")YcUv 0 eq_refl(dec_clock s)base Arr)as Az.
rewrite Step in Az;change(Ya z(strlit "arr")(base+n2w 0)%w)in Az;rewrite(proj1 WORD_ADD_0)in Az.
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1)c(YQ _ _ _ _ Step M)Az Iz Nz ltac:(lia)Hz ltac:(lia)ltac:(lia)Pz Run)as(top&count&Bound&At_&Nt&Ht&Range&Pt&Kg&L).
exists top,count;split;[exact Bound|split;[exact At_|split;[exact Nt|split;[exact Ht|split;[lia|split;[exact Pt|split]]]]]].
- intros key K;exact(eq_trans(Kg key K)(Keys key K)).
- intros a Low;exact(eq_trans(L a Low)(Older a Low)).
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaO2 QaS4 Qad Qae QaY QaC QaO Qds Qay QaDb QnL QbH QaSc QaS9.
Theorem YceJ {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_encode_execution_requests,s)=(Some(panSem.Return ret),t) ->exists n top,n<=5/\ret=panSem.RStruct[ValWord hp;ValWord(n2w n)] /\Yo t top/\w2n hp+80<=w2n top<=w2n Yz/\ Yccn t hp n(w2n top) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap E.
destruct(Ycce s t(strlit "arr") (Panop Mul[Const(n2w 5);Const(n2w 16)])YcUt 80 hp ret M H Cap
ltac:(vm_compute;reflexivity)eq_refl E)as(b&last&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(z&f& [= <-] &Body2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body2)as(z&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qay.Ydv YcUu _ head fin ret(fun x y v X=>YfT YcUu eq_refl x y _ X)Phase)as(u&Loop&Ret).
assert(N0:Ya head(strlit "n")(n2w 0))by reflexivity.
assert(A0:Ya head(strlit "arr")hp).
{ unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;reflexivity. }
assert(Prefix:Yccn head hp 0(w2n(Yab hp(n2w 80))))by(intros a Lt;lia).
destruct(YceI head u hp(Yab hp(n2w 80))0 0 Mb A0 eq_refl N0 ltac:(lia)Hb Limit Room Prefix Loop)as(top&n&Bound&A&Nu&Hu&Bounds&Pu&Keys&Older).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval OPT_MMAP]in Ret;rewrite A,Nu in Ret;injection Ret as<- <-.
exists n,top;split;[exact Bound|split;[reflexivity|split;[unfold Yo;rewrite Gt;exact Hu|split;[lia|split]]]].
- unfold Yccn;rewrite Mt;exact Pu.
- split.
+intros key K;rewrite Gt;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Keys by exact K;change(FLOOKUP(globals b)key=FLOOKUP(globals s)key);rewrite Gb,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
+intros a Low;rewrite Mt;change(memory u a=memory s a);rewrite Older by exact Low;exact(f_equal(fun m=>m a)Mem).
Qed.
End QaSd.
Module QaSe.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qaw QaOJ QgG QaNn QaL QaOK QaOL Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA QaRu QgW QaRv Qg0 Qgs QfZ Qge QfB QdS QeC QaSX Qg3 QaSb QaV QaSd QaS9.
Definition after_request_encoding:=match YJ7 with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YceK {F}(s t:state 64 F)hdr ret:mapped s ->YaJ(w2n hdr)(globals s) ->evaluate(YJ7,s)=(Some(panSem.Return ret),t) ->exists base top n u last,reached YJ7 s after_request_encoding u/\
evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5/\
FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\
Yo u top/\w2n hdr<=w2n base/\w2n base+80<=w2n top<=w2n Yz/\Yccn u base n(w2n top) /\
(forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
(YcA s hdr ->YcA u hdr).
Proof.
intros M(base&Hp&Low&Limit)E.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yi guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YceJ en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros T;apply(Yqk s u hdr hdr T(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Call))|intros a _ B;apply Older;lia].
Qed.
End QaSe.
Module Qg4.
Import QRm QaSH.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QSq QaSM QaSe QgW QdS QaN QfY Qax QJ QaNr Qhj Qhl Qg0 QY Qhb.
Example header_payload_slot_checked:byte_spine_slot YccI(strlit "pl")YcU7=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YceL {F}(s pre:state 64 F)si pl:mapped s ->Ya s(strlit "si")si ->memory s si=Word pl ->reached Yf6 s indexed_transactions pre ->Ya pre(strlit "pl")pl.
Proof.
intros M Si Obj Site;destruct header_trie_single_site as(Closed&Spine).
pose proof(YUs YccI YccL Closed Yf6 Spine s pre indexed_transactions(proj1 M)Site eq_refl)as Path.
change(caller_path YccI indexed_transactions pre(Dec(strlit "pl")One(Ykh(strlit "si")0)YcU7)s)in Path.
inversion Path;subst.
lazymatch goal with Read:eval _ _=Some ?v,Tail:caller_path _ _ _ _ _|- _=>destruct(Yg4 _ _ _ Read)as(w& ->);destruct(YKZ _ _ _ _ Read)as(x&X&W);unfold Ya in X,Si;rewrite Si in X;injection X as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<-;unfold Ya;rewrite(Ycdi _ _ _ _ _ _ Tail header_payload_slot_checked);reflexivity end.
Qed.
End Qg4.
Module QgD.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import Parameters SourceSemantics.
Import Qav Qaj QdD QaKp QaO6 QcE Qj9 QJ QG QBz Qan.
Local Opaque guestAst.
Definition YxL {F}(start:state 64 F)(hdr arr:word64):=w2n hdr<=w2n arr \/forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Theorem YceM input ctxt s0 k row hdr arr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yiu row ->YcA row hdr ->YxL start hdr arr ->exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr.
Proof.
intros D start M Base At(bs&tab&Bs&_&_&B&T&_) [Before|Before].
- destruct(YcVD input ctxt s0 k row D At)as(key&b&K&G&Low);rewrite Bs in G;injection G as<-.
exists key;split;[exact K|lia].
- destruct(YcHX start row Yiu M Base eq_refl At)as(key&K&G&_).
exists key;split;[exact G|exact(Before key K)].
Qed.
End QgD.
Module QaSf.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QoC.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qau QnL QaDb QaS QbH QQ QJ QaSN Qyk Qo2 Qxw Qds QaB Qfu.
Definition fill_encoding_loop:=match YGg with Seq p _=>p|_=>panLang.Skip end.
Import Qpl.
End QaSf.
Module QaSg.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QoC.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QaSN Qyk Qo2 Qxw Qds QaB Qfu QnL Qv9 QaS QQ Qaa QaSO Qau QH2 QG Qae Qpl Qrp QaSf.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import alignment.
Import Parameters SourceSemantics.
Import QfD Qzl QaP Qoi QaKH QaCu Qcd QpC.
Definition YceN(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=fun a=>exists n,live n/\a=(n+n2w 16)%w;holds:=fun m=>forall n,live n ->aligned 3 n/\ordinaryDomain(n+n2w 16)%w/\w2n(theWord(m(n+n2w 16)%w))<=heapEnd|}.
intros m m' W H n In;destruct(H n In)as(Al&D&Size);split;[exact Al|split;[exact D|rewrite W;[exact Size|exists n;auto]]].
Defined.
Lemma YoY k:32<=Ydr k.
Proof. destruct k;cbn[Ydr];lia. Qed.
Theorem YceO {F}(s:state 64 F)h hp kinds live node:mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yz ->(forall n,live n ->w2n h+16<=w2n n) ->Yke(w2n hp)live kinds ->holds(YlK kinds live)(memory s) ->holds(Y4D h kinds live)(memory s) ->holds(YceN live)(memory s) ->live node ->kinds node=branch_block ->(forall i,i<16 ->Ynn(memory s)node i<>node) ->Yb5 s Yc9 Yc8 YG ->YbKD s node hp Yc9 Yc8.
Proof.
intros M Low Cap High(Fit&Apart)Graph Values Cache In K NotSelf(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edges);rewrite K in Tag,Edges;cbn[YHS]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w/\ordinaryDomain(node+n2w 168)%w/\YtX h(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_&_&Length&Value).
assert(Geo:forall c,live c ->32<=Ydr(kinds c) /\w2n c+Ydr(kinds c)<=w2n hp/\w2n h+16<=w2n c)by(intros c H;auto using YoY).
destruct(Geo node In)as(_&Size&Above);rewrite K in Size;cbn[Ydr]in Size.
pose proof(Cache node In)as(Al&_).
apply(YcDJ s(fun c=>live c/\c<>node)node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom&VL&VH);split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|left;lia]]].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+intros c(Ic&Ne);destruct(Geo c Ic)as(Min&FitC&Hi);destruct(Cache c Ic)as(_&Dom&Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_&_&VH);left;lia.
+intros c d(Ic&_) (Id&_);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold Ybe8;lia].
Qed.
End QaSh.
Module QaSi.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import alignment.
Import Parameters SourceSemantics.
Import QaSh QfD Qzl QaP Qa9E QaDQ Qcd QpC QCG.
Theorem YceP {F}(s:state 64 F)(h hp:word64)kinds live node child:mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yz ->(forall n,live n ->w2n h+16<=w2n n) ->Yke(w2n hp)live kinds ->holds(YlK kinds live)(memory s) ->holds(YceN live)(memory s) ->live node ->kinds node=extension_block ->memory s(node+n2w 48)%w=Word child ->child<>n2w 0 ->child<>node ->Yb5 s Yc9 Yc8 YG ->YbK6 s node hp Yc9 Yc8.
Proof.
intros M Low Cap High(Fit&Apart)Graph Cache In K Ptr Non Ne(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edge);rewrite K in Tag,Edge;cbn[YHS]in Edge;rewrite Ptr in Edge.
assert(Ic:live child)by(destruct Edge as[Z|I];[contradiction|exact I]).
destruct(Cache node In)as(Al&_);destruct(Cache child Ic)as(_&Dom&Len).
assert(T:memory s node=Word(n2w 2))by(destruct(memory s node)as[w];change(w=n2w 2)in Tag;rewrite Tag;reflexivity).
pose proof(Fit node In)as Fn;rewrite K in Fn;cbn[Ydr]in Fn.
pose proof(Fit child Ic)as Fc;pose proof(YoY(kinds child))as Min;pose proof(High node In)as N;pose proof(High child Ic)as Ch.
apply(YbhW s node child hp Yc9 Yc8).
- unfold YbhV;split;[exact Cap|split;[exact Fn|split;[lia|split]]].
+destruct(Apart child node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X].
+repeat split;try assumption;lia.
- exact T.
- exact Ptr.
- rewrite(proj2 M);apply Y7A.
+rewrite Yq by(pose proof(w2n_lt hp);lia);change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia.
+rewrite Yq by(pose proof(w2n_lt hp);lia);change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Cap;lia.
+apply aligned_iff;rewrite Yq by(pose proof(w2n_lt hp);lia);apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+48)mod 8=0);lia.
- exact Dom.
- exact Len.
Qed.
End QaSi.
