From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0024 ProofBatch0022 ProofBatch0026 ProofBatch0015 ProofBatch0005 ProofBatch0006 ProofBatch0023 ProofBatch0004 ProofBatch0009 ProofBatch0036 ProofBatch0030 ProofBatch0016 ProofBatch0037 ProofBatch0028 ProofBatch0034 ProofBatch0007 ProofBatch0033 ProofBatch0012 ProofBatch0038 ProofBatch0013 ProofBatch0001 ProofBatch0039 ProofBatch0035 ProofBatch0029 ProofBatch0019 ProofBatch0011 ProofBatch0025 ProofBatch0003 ProofBatch0008 ProofBatch0017 ProofBatch0020 ProofBatch0021 ProofBatch0010 ProofBatch0027.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.

Module QaId.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ Qkk.
Lemma YcZc {F}(P:state 64 F->Prop)g body:
ordinary_with_bytes body=true ->
(forall s t w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->evaluate(body,dec_clock s)=(None,t) ->P t) ->
forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t Inv E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact Inv].
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock s=?0)eqn:T;[discriminate E|apply N.eqb_neq in T].
destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ body Safe _ _ _ B)as Bad;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock s-1)in Time.
exact(IH(clock u)ltac:(lia)u eq_refl t(Step s u w Inv G Nz B)E).
Qed.
Definition YdGA k:=indexed_address(strlit "buf")(strlit "j")k.
Definition YjGc:=Op Add[loc "buf";Panop Mul[loc "j";panLang.Const(n2w 64)];panLang.Const(n2w 32)].
Definition YfGg:=discard "sha256_pair"[YdGA 64;YjGc;YdGA 32].
Definition Yd9c:prog 64:=Assign Local(strlit "j")(increment(strlit "j")(n2w 1)).
Definition YeEz:=While(Cmp Less(loc "j")(loc "half"))(Seq YfGg Yd9c).
Theorem YjF9 {F}(s t:state 64 F)buf half size:
code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w 0) ->Ya s(strlit "half")(n2w half) ->
half<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->
evaluate(YeEz,s)=(None,t) ->YdA s t(w2n buf)(size*32).
Proof.
intros C Buf J Half Small Cap Room E a Sep.
set(P:=fun u:state 64 F=>code u=Yi /\Ya u(strlit "buf")buf /\Ya u(strlit "half")(n2w half) /\
memory u a=memory s a /\exists i,i<=half /\Ya u(strlit "j")(n2w i)).
assert(Init:P s)by(unfold P;split;[exact C|];split;[exact Buf|];split;[exact Half|];split;[reflexivity|exists 0;split;[lia|exact J]]).
assert(R:P t).
{ refine(YcZc P(Cmp Less(loc "j")(loc "half")) (Seq YfGg Yd9c)eq_refl _ s t Init E).
intros st u w(Code & B & H & Cell & i & I & Ji)G Nz Step.
assert(Bi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia]).
assert(Bh:w2n(n2w half:word 64)=half)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia]).
pose proof(YdX8 st _ _ _ _ _ Ji H ltac:(rewrite Bi;change(INT_MIN 64)with 9223372036854775808;change(2^58)with 288230376151711744 in Cap;lia)ltac:(rewrite Bh;change(INT_MIN 64)with 9223372036854775808;change(2^58)with 288230376151711744 in Cap;lia)G Nz)as Less;rewrite Bi,Bh in Less.
destruct(Ya3 _ _ _ _ Step)as(z & Hash & Inc).
assert(D:eval(dec_clock st)(YdGA 32)=Some(ValWord(buf+n2w(i*32))%w)).
{ unfold YdGA;rewrite(Yud(dec_clock st)_ _ _ _ 32 B Ji);unfold Ygh;rewrite word_mul_n2w;reflexivity. }
assert(Offset:w2n(buf+n2w(i*32))%w=w2n buf+i*32)by(apply Yq;lia).
pose proof(Yc9s(dec_clock st)z _ _ _ _ Code D ltac:(rewrite Offset;lia)Hash)as W.
destruct(YbI _ _ _ _ _ Hash Logic.I)as(vs & pc & ls & sh & ret & mid & Args & Look & Run & _ & Eq).
assert(L:locals z=locals st)by(rewrite Eq;reflexivity).
assert(Jz:Ya z(strlit "j")(n2w i))by(unfold Ya;rewrite L;exact Ji).
rewrite evaluate_eqn in Inc;cbn[Yd9c evaluate_body]in Inc;rewrite(Ybc z _ _(n2w 1)Jz),word_add_n2w in Inc.
destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-|discriminate Inc].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code)|];split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact B|].
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact H|].
split;[exact(eq_trans(W a ltac:(rewrite Offset;lia))Cell)|exists(i+1);split;[lia|unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]. }
exact(proj1(proj2(proj2(proj2 R)))).
Qed.
End QaId.

Module QdiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ Qkk.
Import QaId.
Definition Yew7:exp 64:=panLang.Shift ast.Lsr(loc "cur")(panLang.Const(n2w 1)).
Definition Yf5l:prog 64:=Assign Local(strlit "cur")(loc "half").
Definition YdnQ:=Dec(strlit "half")One Yew7
(Dec(strlit "j")One(panLang.Const(n2w 0))(Seq YeEz Yf5l)).
Definition YciR:=While(Cmp Less(panLang.Const(n2w 1))(loc "cur"))YdnQ.
Lemma Yjqu {F}(s:state 64 F)n:Ya s(strlit "cur")(n2w n) ->n<dimword 64 ->
eval s Yew7=Some(ValWord(n2w(n/2))).
Proof.
intros Nw Small;cbn[Yew7 eval loc];rewrite Nw.
change(Some(ValWord(word_lsr(n2w n:word 64)1))=Some(ValWord(n2w(n/2)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Small;reflexivity.
Qed.
Lemma Yh6s {F}(s t:state 64 F)buf n size:
code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "cur")(n2w n) ->
n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(YdnQ,s)=(None,t) ->
Ya t(strlit "cur")(n2w(n/2)) /\YdA s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E;destruct(YdH _ _ _ _ _ _ E)as(val & fin & V & Body & ->).
rewrite(Yjqu s n Nw ltac:(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia))in V;injection V as <-.
destruct(YdH _ _ _ _ _ _ Body)as(val & z & [= <-] & SeqRun & ->).
destruct(Ya3 _ _ _ _ SeqRun)as(mid & Inner & Inc).
lazymatch type of Inner with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(Half:Ya b(strlit "half")(n2w(n/2)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:Ya b(strlit "buf")buf)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf).
assert(J:Ya b(strlit "j")(n2w 0))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YjF9 b mid buf(n/2)size C B J Half ltac:(lia)Cap Room Inner)as Mem.
assert(Hm:Ya mid(strlit "half")(n2w(n/2)))by(unfold Ya;rewrite(Ybl(strlit "half")YeEz eq_refl _ _ _ Inner Logic.I);exact Half).
rewrite evaluate_eqn in Inc;cbn[Yf5l evaluate_body eval loc]in Inc;rewrite Hm in Inc;destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-|discriminate Inc].
split;[apply YcI;[discriminate|];apply YcI;[discriminate|];apply YaS|exact Mem].
Qed.
Theorem Yh6r {F}(s t:state 64 F)buf n size:
code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "cur")(n2w n) ->
n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(YciR,s)=(None,t) ->
YdA s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E a Sep.
set(P:=fun x:state 64 F=>code x=Yi /\Ya x(strlit "buf")buf /\ memory x a=memory s a /\
exists i,i<=size /\Ya x(strlit "cur")(n2w i)).
assert(Init:P s)by(unfold P;repeat split;try assumption;exists n;auto).
assert(End:P t).
{ refine(YcZc P _ YdnQ eq_refl _ s t Init E).
intros x z w(Code & B & Mem & i & I & Curr)_ _ Run.
destruct(Yh6s(dec_clock x)z buf i size Code B Curr I Cap Room Run)as(K & W).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold Ya;rewrite(Ybl(strlit "buf")YdnQ eq_refl _ _ _ Run Logic.I);exact B|].
split;[exact(eq_trans(W a Sep)Mem)|exists(i/2);split;[lia|exact K]]. }
exact(proj1(proj2(proj2 End))).
Qed.
End QdiB.

Module QdiC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ Qkk.
Import QaId.
Definition Ygrw:exp 64:=Op Add[Var Global(strlit "zero_hashes");Panop Mul[loc "d";panLang.Const(n2w 32)]].
Definition Yesm:=discard "sha256_pair"[loc "buf";Ygrw;loc "buf"].
Definition Ydha:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition extend_loop:=While(Cmp Less(loc "d")(loc "target"))(Seq Yesm Ydha).
Lemma YjF3 {F}(s t:state 64 F)buf:code s=Yi ->Ya s(strlit "buf")buf ->
w2n buf+32<=dimword 64 ->evaluate(extend_loop,s)=(None,t) ->YdA s t(w2n buf)32.
Proof.
intros C Buf Fit E a Sep;set(P:=fun x:state 64 F=>code x=Yi /\Ya x(strlit "buf")buf /\memory x a=memory s a).
assert(R:P t).
{ refine(YcZc P _(Seq Yesm Ydha)eq_refl _ s t(conj C(conj Buf eq_refl))E).
intros x u w(Code & B & M)_ _ Run;destruct(Ya3 _ _ _ _ Run)as(z & Hash & D).
pose proof(Yc9s(dec_clock x)z(loc "buf")Ygrw(loc "buf")buf Code B Fit Hash)as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold Ya;rewrite(Ybl(strlit "buf") (Seq Yesm Ydha)eq_refl _ _ _ Run Logic.I);exact B|].
rewrite evaluate_eqn in D;cbn[Ydha evaluate_body]in D;destruct(eval z _);[destruct(is_valid_value _ _ _ _)|];try discriminate D;injection D as <-.
exact(eq_trans(W a Sep)M). }
exact(proj2(proj2 R)).
Qed.
Definition YfNU:=discard "memcpy"[loc "out";loc "buf";panLang.Const(n2w 32)].
Definition YgRX:=discard "heap_release"[loc "mark"].
Definition YfWP:=Seq extend_loop(Seq YfNU(Seq YgRX(panLang.Return(panLang.Const(n2w 0))))).
Theorem YjF4 {F}(s t:state 64 F)buf out ret:
code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "out")out ->
w2n buf+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(YfWP,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n buf \/ w2n buf+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B O Fit Room E;destruct(Ydl extend_loop _ _ _ _(fun x z v X=>YfQ extend_loop eq_refl x z _ X)E)as(u & Loop & Body).
destruct(YaB YfNU _ _ _ _ eq_refl Body)as(v & Copy & Rest).
destruct(YaB YgRX _ _ _ _ eq_refl Rest)as(z & Rel & R).
pose proof(YjF3 s u buf C B Fit Loop)as W.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite(Ybl(strlit "out")extend_loop eq_refl _ _ _ Loop Logic.I);exact O).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)as Cu.
pose proof(Qee.copy_call_range u v(loc "out")(loc "buf")(panLang.Const(n2w 32))out 32 Cu Ou eq_refl ltac:(vm_compute;reflexivity)Room Copy)as V.
destruct(YbI _ _ _ _ _ Rel Logic.I)as(vs & pc & ls & sh & rv & mid & Args & L & Run & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu)in L;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn L)as ->.
destruct(YaB(Assign Global(strlit "heap_ptr")(loc "m"))_ _ _ _ eq_refl Run)as(last & StorePtr & End).
rewrite(YoG _ _ _ End)in R;rewrite(YoG _ _ _ R).
rewrite evaluate_eqn in StorePtr;cbn[evaluate_body]in StorePtr;destruct(eval _ _)in StorePtr;[destruct(is_valid_value _ _ _ _)in StorePtr|];try discriminate StorePtr;injection StorePtr as <-.
intros a S D;change(memory v a=memory s a);rewrite(V a D);exact(W a S).
Qed.
End QdiC.

Module QbFx.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import Qkk.
Definition YeOB:exp 64:=panLang.Shift ast.Lsr(increment(strlit "n")(n2w 31))(panLang.Const(n2w 5)).
Definition Yc0F:exp 64:=Panop Mul[loc "count";panLang.Const(n2w 32)].
Definition Ygyd:=discard "memcpy"[loc "buf";loc "p";loc "n"].
Definition Ygyh:=YEx(Op Add[loc "buf";loc "n"])(Op Sub[Yc0F;loc "n"]).
Definition Ygyi:prog 64:=panLang.Return(panLang.RStruct[loc "buf";loc "count"]).
Lemma Yj0w {F}(s:state 64 F)n:Ya s(strlit "n")(n2w n) ->n+31<dimword 64 ->
eval s YeOB=Some(ValWord(n2w((n+31)/32))).
Proof.
intros Nw Fit;cbn[YeOB eval increment extra.OPT_MMAP];rewrite Nw.
change(Some(ValWord(word_lsr((n2w n:word 64)+n2w 31)%w 5))=Some(ValWord(n2w((n+31)/32)))).
rewrite word_add_n2w,word_lsr_n2w_div,w2n_n2w,N.mod_small by lia;reflexivity.
Qed.
Lemma Ygyj {F}(s:state 64 F)count:Ya s(strlit "count")(n2w count) ->
eval s Yc0F=Some(ValWord(n2w(count*32))).
Proof. intro Count;cbn[Yc0F eval loc extra.OPT_MMAP];rewrite Count;change(Some(ValWord((n2w count:word 64)*n2w 32)%w)=Some(ValWord(n2w(count*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition Ygyk:=Seq Ygyd(Seq Ygyh Ygyi).
Lemma Yj0E {F}(s t:state 64 F)buf n count ret:
code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "count")(n2w count) ->
n<=count*32 ->count*32+32<dimword 64 ->w2n buf+count*32<dimword 64 ->
evaluate(Ygyk,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord buf;ValWord(n2w count)] /\YdA s t(w2n buf)(count*32).
Proof.
intros C Buf Nw Count Low Fit Room E;destruct(YaB Ygyd _ _ _ _ eq_refl E)as(u & Copy & Rest).
destruct(YaB Ygyh _ _ _ _ eq_refl Rest)as(z & Pad & R).
pose proof(Qee.copy_call_range s u(loc "buf")(loc "p")(loc "n")buf n C Buf Nw ltac:(lia)ltac:(lia)Copy)as W.
destruct(YbI _ _ _ _ _ Copy Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Run & _ & Eq).
assert(L:locals u=locals s)by(rewrite Eq;reflexivity).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite L;exact Buf).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold Ya;rewrite L;exact Nw).
assert(Ku:Ya u(strlit "count")(n2w count))by(unfold Ya;rewrite L;exact Count).
assert(Addr:eval u(Op Add[loc "buf";loc "n"])=Some(ValWord(buf+n2w n)%w))by(exact(Y0D u "buf" "n" buf(n2w n)Bu Nu)).
assert(Size:eval u(Op Sub[Yc0F;loc "n"])=Some(ValWord(n2w(count*32-n)))).
{ cbn[eval extra.OPT_MMAP loc];rewrite(Ygyj u count Ku),Nu;rewrite n2w_sub by exact Low;reflexivity. }
assert(End:w2n(buf+n2w n)%w=w2n buf+n)by(apply Yq;lia).
destruct(YNX u z _ _(buf+n2w n)%w(count*32-n) (eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)Addr Size
ltac:(lia)ltac:(rewrite End;lia)Pad)as(Lz & _ & P).
assert(Bz:Ya z(strlit "buf")buf)by(unfold Ya;rewrite Lz;exact Bu).
assert(Kz:Ya z(strlit "count")(n2w count))by(unfold Ya;rewrite Lz;exact Ku).
rewrite evaluate_eqn in R;cbn[Ygyi evaluate_body eval loc extra.OPT_MMAP]in R;rewrite Bz,Kz in R.
injection R as <- <-.
split;[reflexivity|];intros a Sep;change(memory z a=memory s a);rewrite(P a)by(rewrite End;lia);apply W;lia.
Qed.
Theorem Yj0u {F}(s t:state 64 F)hp n ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")(n2w n) ->
n+63<dimword 64 ->evaluate(Yh guestFn_pack_bytes,s)=(Some(panSem.Return ret),t) ->
let count:=(n+31)/32 in ret=panSem.RStruct[ValWord hp;ValWord(n2w count)] /\
w2n hp+count*32<=w2n(Yaa hp(n2w(count*32))) /\w2n(Yaa hp(n2w(count*32)))<=w2n Yy /\
YdA s t(w2n hp)(count*32).
Proof.
intros C H Fit Nw Small E;set(count:=(n+31)/32);cbv zeta;fold count.
change(evaluate(Dec(strlit "count")One YeOB(DecCall(strlit "buf")One(strlit "alloc")[Yc0F]Ygyk),s)=(Some(panSem.Return ret),t))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & fin & V & Body & ->).
rewrite(Yj0w s n Nw ltac:(lia))in V;injection V as <-;fold count in Body|-*.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(Count:Ya b(strlit "count")(n2w count))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Ygyj b count Count)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(C:code b=Yi),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z(n2w(count*32))val C eq_refl Call)as(p & Hp & Room & Ceiling & -> & Mem & _)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Round:n<=count*32<=n+31)by(unfold count;lia).
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in * end.
assert(Bu:Ya u(strlit "buf")hp)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
assert(Ku:Ya u(strlit "count")(n2w count))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt(Yaa hp(n2w(count*32))))as Limit.
destruct(Yj0E u last hp n count ret(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Bu Nu Ku ltac:(lia)ltac:(lia)ltac:(lia)Tail)as(R & W).
split;[exact R|];split;[exact Room|];split;[exact Ceiling|];intros a Sep;change(memory last a=memory s a);rewrite(W a Sep);exact(f_equal(fun m=>m a)Mem).
Qed.
End QbFx.

Module QbRK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ Qkk.
Import QaId.
Import QdiB QdiC QbFx.
Definition YiK8:=Dec(strlit "d")One(loc "dn")YfWP.
Definition YfZA:=Dec(strlit "cur")One(loc "size")(Seq YciR YiK8).
Lemma YjF6 {F}(s t:state 64 F)buf out size ret:code s=Yi ->
Ya s(strlit "buf")buf ->Ya s(strlit "size")(n2w size) ->Ya s(strlit "out")out ->
1<=size<=2^58 ->w2n buf+size*32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(YfZA,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz O Cap Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val & fin & Val & Both & ->).
change(FLOOKUP(locals s)(strlit "size")=Some val)in Val;unfold Ya in Sz;rewrite Sz in Val;injection Val as <-.
destruct(Ydl YciR _ _ _ _(fun x z v X=>YfQ YciR eq_refl x z _ X)Both)as(u & Loop & Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(Bb:Ya b(strlit "buf")buf)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B).
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Cur:Ya b(strlit "cur")(n2w size))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yh6r b u buf size size C Bb Cur ltac:(lia)ltac:(lia)Fit Loop)as W.
destruct(returned_decl _ _ _ _ _ _ _ Finish)as(depth & z & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?x)=_=>set(e:=x)in * end.
assert(Be:Ya e(strlit "buf")buf)by(unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Ybl(strlit "buf")YciR eq_refl _ _ _ Loop Logic.I);exact Bb).
assert(Oe:Ya e(strlit "out")out)by(unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Ybl(strlit "out")YciR eq_refl _ _ _ Loop Logic.I);exact Ob).
pose proof(YjF4 e z buf out ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)Be Oe ltac:(lia)Room Tail)as Done.
intros a S D;change(memory z a=memory s a);exact(eq_trans(Done a ltac:(lia)D)(W a S)).
Qed.
Definition Ybkw(x:exp 64):=Panop Mul[x;panLang.Const(n2w 32)].
Lemma Ye4B {F}(s:state 64 F)x n:eval s x=Some(ValWord(n2w n)) ->
eval s(Ybkw x)=Some(ValWord(n2w(n*32))).
Proof. intro X;cbn[Ybkw eval extra.OPT_MMAP];rewrite X;change(Some(ValWord((n2w n:word 64)*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition Ygj9:=discard "memcpy"[loc "buf";loc "p";Ybkw(loc "n")].
Definition zero_tail:=YEx(Op Add[loc "buf";Ybkw(loc "n")])(Ybkw(Op Sub[loc "size";loc "n"])).
Definition YfXQ:=Seq Ygj9(Seq zero_tail YfZA).
Lemma YiKf {F}(s t:state 64 F)buf out n size ret:code s=Yi ->
Ya s(strlit "buf")buf ->Ya s(strlit "size")(n2w size) ->Ya s(strlit "n")(n2w n) ->
Ya s(strlit "out")out ->1<=size<=2^58 ->n<=size ->w2n buf+size*32<dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(YfXQ,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz Nw O Cap Small Fit Room E;destruct(YaB Ygj9 _ _ _ _ eq_refl E)as(u & Copy & Rest).
destruct(YaB zero_tail _ _ _ _ eq_refl Rest)as(z & Clear & Tail).
assert(Width:size*32+32<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia).
pose proof(Qee.copy_call_range s u(loc "buf")(loc "p")(Ybkw(loc "n"))buf(n*32)C B(Ye4B s(loc "n")n Nw)ltac:(lia)ltac:(lia)Copy)as W.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)as Cu.
destruct(YbI _ _ _ _ _ Copy Logic.I)as(vs & pc & ls & sh & rv & mid & Args & L & Run & _ & Eq).
assert(Lu:locals u=locals s)by(rewrite Eq;reflexivity).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite Lu;exact B).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold Ya;rewrite Lu;exact Nw).
assert(Su:Ya u(strlit "size")(n2w size))by(unfold Ya;rewrite Lu;exact Sz).
assert(A:eval u(Op Add[loc "buf";Ybkw(loc "n")])=Some(ValWord(buf+n2w(n*32))%w)).
{ change(eval u(indexed_address(strlit "buf")(strlit "n")32)=Some(ValWord(buf+n2w(n*32))%w));rewrite(Yud u _ _ _ _ 32 Bu Nu);unfold Ygh;rewrite word_mul_n2w;reflexivity. }
assert(Z:eval u(Ybkw(Op Sub[loc "size";loc "n"]))=Some(ValWord(n2w((size-n)*32)))).
{ apply Ye4B;cbn[eval loc extra.OPT_MMAP];rewrite Su,Nu,n2w_sub by lia;reflexivity. }
assert(Off:w2n(buf+n2w(n*32))%w=w2n buf+n*32)by(apply Yq;lia).
destruct(YNX u z _ _(buf+n2w(n*32))%w((size-n)*32)Cu A Z ltac:(lia)ltac:(rewrite Off;lia)Clear)as(Lz & _ & V).
assert(Bz:Ya z(strlit "buf")buf)by(unfold Ya;rewrite Lz,Lu;exact B).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite Lz,Lu;exact O).
assert(SzZ:Ya z(strlit "size")(n2w size))by(unfold Ya;rewrite Lz,Lu;exact Sz).
pose proof(YjF6 z t buf out size ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)Cu)Bz SzZ Oz Cap ltac:(lia)Room Tail)as Done.
intros a S D;rewrite(Done a S D),(V a)by(rewrite Off;lia);apply W;lia.
Qed.
End QbRK.

Module QaXE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Definition YffB:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "d").
Definition Yffy:=Cmp Lower YffB(loc "n").
Definition tree_step:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition Yddj:=While Yffy tree_step.
Lemma YlCO {F}(s:state 64 F)i:Ya s(strlit "d")(n2w i) ->i<64 ->
eval s YffB=Some(ValWord(n2w(2^i))).
Proof.
intros D Fit;cbn[YffB loc eval];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w i:word 64)))=Some(ValWord(n2w(2^i)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?i)=false)by(apply N.leb_gt;exact Fit).
rewrite B,Bool.andb_false_r;unfold word_lsl;assert(S:(dimindex 64-1 <? i)=false)by(apply N.ltb_ge;change(i<=63);lia);rewrite S;change(Some(ValWord(n2w(1*2^i):word 64))=Some(ValWord(n2w(2^i))));rewrite N.mul_1_l;reflexivity.
Qed.
Lemma YlCK {F}(s:state 64 F)n i:n<=2^58 ->i<=58 ->
Ya s(strlit "n")(n2w n) ->Ya s(strlit "d")(n2w i) ->
eval s Yffy=Some(ValWord(if 2^i <? n then n2w 1 else n2w 0)).
Proof.
intros Bound I Nw D;cbn[Yffy eval loc];rewrite(YlCO s i D ltac:(lia)),Nw.
cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w.
assert(P:2^i<=2^58)by(apply N.pow_le_mono_r;lia).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in *;lia);reflexivity.
Qed.
Lemma YlCS {F}(s t:state 64 F)n i:n<=2^58 ->i<=58 ->(i=0 \/ 2^(i-1)<n) ->
Ya s(strlit "n")(n2w n) ->Ya s(strlit "d")(n2w i) ->evaluate(Yddj,s)=(None,t) ->
exists d,Ya t(strlit "d")(n2w d) /\d<=58 /\n<=2^d /\(d=0 \/2^(d-1)<n).
Proof.
intros Bound;remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i -> I Min Nw D E;rewrite evaluate_eqn in E;cbn[Yddj evaluate_body]in E;rewrite(YlCK s n i Bound I Nw D)in E.
destruct(N.ltb_spec(2^i)n)as[Less|Done].
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;injection E as <-;exists i;auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E;destruct(clock s=?0)eqn:T;[discriminate E|apply N.eqb_neq in T];rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn tree_step)in E;cbn[tree_step evaluate_body]in E;rewrite(Ybc(dec_clock s)_ _(n2w 1)D),word_add_n2w in E.
destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
change(evaluate(Yddj,set_kvar Local(strlit "d")(ValWord(n2w(i+1)))(dec_clock s))=(None,t))in E.
lazymatch type of E with evaluate(_,?x)=_=>set(u:=x)in * end.
apply(IH(clock u)ltac:(change(clock s-1<clock s);lia)u t(i+1)eq_refl);[destruct(N.eq_dec i 58);subst;lia|right;replace(i+1-1)with i by lia;exact Less| | |exact E].
- unfold u,Ya;cbn[set_kvar set_var set_locals set_clock dec_clock locals];rewrite FLOOKUP_UPDATE;exact Nw.
- unfold u,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YgoS {F}(s t:state 64 F)n ret:n<=2^58 ->Ya s(strlit "n")(n2w n) ->
evaluate(Yh guestFn_ceil_log2,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord(n2w d) /\d<=58 /\n<=2^d /\(d=0 \/2^(d-1)<n).
Proof.
intros Fit Nw E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val & fin & [= <-] & Body & ->).
destruct(Ydl Yddj _ _ _ _(fun a b v X=>YfQ Yddj eq_refl a b _ X)Body)as(u & Loop & R).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "d")(n2w 0))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YlCS b u n 0 Fit ltac:(lia) (or_introl eq_refl)Nb Db Loop)as(d & Du & Top & Size & Min).
rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;rewrite Du in R;destruct(_<=?_)in R;[injection R as <- _|discriminate R].
exists d;auto.
Qed.
End QaXE.

Module QaD1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ Qkk.
Import QaId.
Import QbRK QaXE QbFx.
Definition YfiN:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "dn").
Definition YhAS:=DecCall(strlit "buf")One(strlit "alloc")[Ybkw(loc "size")]YfXQ.
Definition Ye0k:=Dec(strlit "size")One YfiN YhAS.
Definition Yakk {F}(s t:state 64 F)(hp out:word 64):=forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Lemma YkJM {F}(s t:state 64 F)hp out n d ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->
Ya s(strlit "n")(n2w n) ->Ya s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->
w2n out+32<=dimword 64 ->evaluate(Ye0k,s)=(Some(panSem.Return ret),t) ->Yakk s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & fin & Size & Body & ->).
assert(Pow:eval s YfiN=Some(ValWord(n2w(2^d)))).
{ cbn[YfiN eval loc];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w d:word 64)))=Some(ValWord(n2w(2^d)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?d)=false)by(apply N.leb_gt;change(d<64);lia).
rewrite B,Bool.andb_false_r,WORD_MUL_LSL,word_mul_n2w,N.mul_1_r;reflexivity. }
rewrite Pow in Size;injection Size as <-;set(size:=2^d)in *.
assert(Cap:1<=size<=2^58)by(unfold size;split;[pose proof(N.pow_nonzero 2 d ltac:(discriminate));lia|apply N.pow_le_mono_r;lia]).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(Sz:Ya b(strlit "size")(n2w size))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Ye4B b(loc "size")size Sz)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(C:code b=Yi),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z(n2w(size*32))val C eq_refl Call)as(base & Ptr & Space & Limit & -> & Mem & _)end.
change(Yo s base)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia).
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in * end.
assert(Bu:Ya u(strlit "buf")hp)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Su:Ya u(strlit "size")(n2w size))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ou:Ya u(strlit "out")out)by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
pose proof(w2n_lt(Yaa hp(n2w(size*32))))as Dim.
pose proof(YiKf u last hp out n size ret(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Bu Su Nu Ou Cap Nfit ltac:(lia)Room Tail)as Kept.
intros a P Q;change(memory last a=memory s a);rewrite(Kept a(or_introl P)Q);exact(f_equal(fun m=>m a)Mem).
Qed.
End QaD1.

Module QdiD.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ Qkk.
Import QaId.
Import QbRK QaXE QbFx.
Import QaD1.
Lemma YdS0 {F}(s t:state 64 F)k f args tail ret(post:panSem.v 64->Prop):
code s=Yi ->arithmetic_reader 2 f=true ->
(forall vs pc ls sh result z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->post result) ->
evaluate(DecCall k One f args tail,s)=(Some(panSem.Return ret),t) ->
exists val(b fin:state 64 F),post val /\code b=Yi /\locals b=locals s |+(k,val) /\
Yx b=Yx s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros C Read CallSpec E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & fin & Args & L & Call & Tail & ->).
rewrite C in L;pose proof(CallSpec vs pc ls sh val z Args L Call)as P.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbP 2 f Read vs pc ls sh L en z _ C Call)as Data end.
lazymatch type of Tail with evaluate(_,?b)=_=>exists val,b,fin end.
split;[exact P|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)|];split;[reflexivity|];split;[exact Data|];split;[exact Tail|reflexivity].
Qed.
Definition YjF8:=Cmp Equal(loc "n")(panLang.Const(n2w 0)).
Definition YfHw:=discard "memcpy"[loc "out";Op Add[Var Global(strlit "zero_hashes");Ybkw(loc "target")];panLang.Const(n2w 32)].
Definition Yhs2:=Seq YfHw(panLang.Return(panLang.Const(n2w 0))).
Definition YjCz:=DecCall(strlit "mark")One(strlit "heap_mark")[]Ye0k.
Definition YehR:=Seq(If YjF8 Yhs2 panLang.Skip)YjCz.
Lemma Yh1Q {F}(s t:state 64 F)hp out n d ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->
Ya s(strlit "n")(n2w n) ->Ya s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->
w2n out+32<=dimword 64 ->evaluate(YehR,s)=(Some(panSem.Return ret),t) ->Yakk s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(Y12 _ Yhs2 _ s t ret eq_refl E)as[Copy|Mark].
- destruct(YaB YfHw _ _ _ _ eq_refl Copy)as(u & W & R).
rewrite(YoG _ _ _ R);intros a _ Outside;refine(Qee.copy_call_range s u(loc "out")_(panLang.Const(n2w 32))out 32 C O eq_refl ltac:(vm_compute;reflexivity)Room W a Outside).
- destruct(YdS0 s t(strlit "mark")(strlit "heap_mark")[]Ye0k ret(fun _=>True)C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I)Mark)as(v & b & fin & _ & Cb & L & Data & Tail & End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "dn")(n2w d))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(YkJM b fin hp out n d ret Cb Hb Fit Ob Nb Db Nfit Top Room Tail)as W.
intros a Gap Outside;rewrite End,(W a Gap Outside),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End QdiD.

Module QaGQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ Qkk.
Import QaId.
Import QbRK QaXE QbFx.
Import QaD1.
Import QdiD.
Definition YehQ:=DecCall(strlit "target")One(strlit "max")[loc "dl";loc "dn"]YehR.
Definition Yghn:=DecCall(strlit "dn")One(strlit "ceil_log2")[loc "n"]YehQ.
Definition YfHL n(v:panSem.v 64):=exists d,v=ValWord(n2w d) /\d<=58 /\n<=2^d.
Lemma depth_call {F}(s:state 64 F)n vs pc ls sh ret z:code s=Yi ->
Ya s(strlit "n")(n2w n) ->n<=2^58 ->extra.OPT_MMAP(eval s)[loc "n"]=Some vs ->
lookup_code Yi(strlit "ceil_log2")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->YfHL n ret.
Proof.
intros C Nw Cap Args L Run;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Nw in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ceil_log2")=Some([(strlit "n",One)],(Yh guestFn_ceil_log2,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YgoS en z n ret Cap eq_refl Run)as(d & Val & Size & Low & _)end.
exists d;auto.
Qed.
Lemma YjF1 {F}(s t:state 64 F)hp out n d ret:code s=Yi ->Yo s hp ->
w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "dn")(n2w d) ->
n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(YehQ,s)=(Some(panSem.Return ret),t) ->Yakk s t hp out.
Proof.
intros C H Fit O Nw D Low Top Room E.
destruct(YdS0 s t(strlit "target")(strlit "max")[loc "dl";loc "dn"]YehR ret(fun _=>True)C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I)E)as(v & b & fin & _ & Cb & L & Data & Tail & End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "dn")(n2w d))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(Yh1Q b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail)as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Lemma YjF7 {F}(s t:state 64 F)hp out n ret:code s=Yi ->Yo s hp ->
w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->
n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(Yghn,s)=(Some(panSem.Return ret),t) ->Yakk s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(YdS0 s t(strlit "dn")(strlit "ceil_log2")[loc "n"]YehQ ret(YfHL n)C
ltac:(vm_compute;reflexivity) (fun vs pc ls sh v z=>depth_call s n vs pc ls sh v z C Nw Bound)E)as(v & b & fin & (d & -> & Top & Low) & Cb & L & Data & Tail & End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "dn")(n2w d))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YjF1 b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail)as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Theorem YjGe {F}(s t:state 64 F)hp out n ret:code s=Yi ->Yo s hp ->
w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->
n<=2^58 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_merkleize,s)=(Some(panSem.Return ret),t) ->Yakk s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(YdS0 s t(strlit "dl")(strlit "ceil_log2")[loc "limit"]Yghn ret(fun _=>True)C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I)E)as(v & b & fin & _ & Cb & L & Data & Tail & End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
pose proof(YjF7 b fin hp out n ret Cb Hb Fit Ob Nb Bound Room Tail)as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End QaGQ.

Module QaAb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Example post_decoder_floor_checks:
excludes_site YlV Yl9 Yns=true /\
YjK[]Yns=true /\YhO Yns=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_decoder_reservation {F}(c u:state 64 F)p low:code c=Yi ->
YaG low(globals c) ->reached Yns c p u ->transaction_array_mark p=true ->
YaG low(globals u).
Proof.
intros C Floor Path Mark;destruct post_decoder_floor_checks as(NoInit & Marks & Pure).
refine(Ym0 Yns c low C _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u Path Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)Yns c q y C NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
Theorem array_decoded_storage input ctxt s0 k p u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yo u array ->
exists d c base,reached QG.entry_call(set_clock k s0)Ygc d /\evaluate(Ygc,d)=(None,c) /\
reached Yns c p u /\ Yo d base /\ let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
Ya c(strlit "si")si /\memory c si=panSem.Word(Yaa si(n2w 96)) /\
memory c(Yaa si(n2w 96))=panSem.Word(base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n array /\
w2n si+96<=w2n array /\w2n(Yaa si(n2w 96))+136<=w2n array.
Proof.
intros D Path Mark Arr;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(main_crosses_decoder HostMemory _ start _ u p M Site Tail Mark)as(d & c & At & Run & Suffix).
destruct(YaOO input ctxt s0 k d c D At Run)as(base & Ptr & Local & Obj & Raw & Gap).
destruct(YaOP input ctxt s0 k d c D At Run)as(other & Ptr2 & Floor).
unfold Yo in Ptr2,Ptr;rewrite Ptr in Ptr2;injection Ptr2 as <-.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1(path_mapped _ _ _ _ M At)))as C.
destruct(post_decoder_reservation c u p _ C Floor Suffix Mark)as(hp & H & Bound & _).
unfold Yo in Arr;rewrite Arr in H;injection H as <-.
unfold YbFl in Bound;apply N.max_lub_iff in Bound as(B1 & B2);unfold YcpH in B2.
exists d,c,base;repeat split;assumption || lia.
Qed.
End QaAb.

Module QaHk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import Qav2 QawF QahC Qaon QaGP.
Import QaGQ QaD1 Qf9 Qct Qdy QaAb.
Definition YdGz:=invokes_name(strlit "merkleize").
Example merkle_outside_heap_writers:forallb(YaE YdGz Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdGw {F}(s t:state 64 F)data count limit dest hp out n:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->eval s dest=Some(ValWord out) ->
eval s count=Some(ValWord(n2w n)) ->n<=2^58 ->w2n out+32<=dimword 64 ->
evaluate(discard "merkleize"[data;count;limit;dest],s)=(None,t) ->Yakk s t hp out.
Proof.
intros C H Fit O Nw Bound Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s limit);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(Yh guestFn_merkleize,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(YjGe en z hp out n rv C H Fit _ _ Bound Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaHk.

Module QayH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Yazi.
Lemma transaction_runs_payload_hash {F}(c u:state 64 F)p si low:
mapped c ->Ya c(strlit "si")si ->YaG low(globals c) ->
reached Yns c p u ->transaction_array_mark p=true ->
exists h t root,Ya h(strlit "si")si /\Ya h(strlit "root")root /\memory h=memory c /\
low<=w2n root /\Yo h(Yaa root(n2w 32)) /\w2n root+32<=w2n(Yaa root(n2w 32)) /\
w2n(Yaa root(n2w 32))<=w2n Yy /\reached Yns c payload_hash_call h /\
evaluate(payload_hash_call,h)=(None,t) /\reached Yazi t p u.
Proof.
intros M Si(root & Ptr & Low & Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
unfold Yns in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaT _ _ array_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & Tick)end.
injection Args as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as B S T;rewrite <- B,<- S in *|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YdK st z(n2w 32)v C eq_refl Run)as(r & Hp & Room & Ceiling & -> & Mem & G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Fit);change(w2n root+32<=w2n(Yaa root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in * end.
assert(Here:reached Yns c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yi)by exact(YN _ _ C _ _ Here).
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & v & Step & More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+ lazymatch type of More with reached ?body ?st _ _=>pose proof(YaT _ _ array_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+ exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaS|];split;[exact Mem|];split;[exact Low|];split.
* unfold h,Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
* split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End QayH.

Module QaHQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ.
Import QaY Qaqf QaId Qkk.
Definition YaDa {F}(s:state 64 F)base n k x:=
fields s base(n2w k)(n2w(4^k)) /\Ya s off(n2w x) /\Ya s(strlit "n")(n2w n) /\
4^k=3*x+1 /\ k<=17 /\ x<=4*n+1.
Lemma YgHc n k x:n<=2^32 ->4^k=3*x+1 ->x<n -> k<17.
Proof.
intros Cap Eq X;destruct(N.lt_ge_cases k 17)as[L|H];[exact L|].
assert(P:4^17<=4^k)by(apply N.pow_le_mono_r;lia).
change(4^17)with 17179869184 in P;change(2^32)with 4294967296 in Cap;lia.
Qed.
Lemma YhRF {F}(s t:state 64 F)base n k x:n<=2^32 ->x<n ->YaDa s base n k x ->
evaluate(bump,s)=(None,t) ->YaDa t base n(k+1)(x+4^k).
Proof.
intros Cap Inside(Fields & Off & Nw & Rel & Top & Bound)E;pose proof(Yfya s t _ _ _ Fields E)as New.
assert(K:k<17)by(exact(YgHc n k x Cap Rel Inside)).
destruct Fields as(B & Key & Size).
assert(Sh:word_lsl(n2w(4^k):word 64)2=n2w(4^(k+1))).
{ rewrite WORD_MUL_LSL,word_mul_n2w,N.pow_add_r;change(2^2)with 4;change(4^1)with 4;rewrite N.mul_comm;reflexivity. }
rewrite word_add_n2w,Sh in New.
change(evaluate(Seq(Assign Local off(Op Add[Var Local off;Var Local szname]))(Seq(Assign Local szname(panLang.Shift ast.Lsl(Var Local szname)(panLang.Const(n2w 2))))(Assign Local kname(increment kname(n2w 1)))),s)=(None,t))in E.
destruct(Ya3 _ _ _ _ E)as(a & First & Tail);destruct(YanP _ _ _ _ First)as(val & V & L).
change(eval s(Y2D "off" "size")=Some val)in V;rewrite(Y0D s "off" "size" (n2w x)(n2w(4^k))Off Size),word_add_n2w in V;injection V as <-.
split;[exact New|];split.
- unfold Ya;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(Ybl off p eq_refl _ _ _ Tail Logic.I)end;rewrite L,FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(Ybl(strlit "n")p eq_refl _ _ _ Tail Logic.I)end;rewrite L,FLOOKUP_UPDATE;exact Nw|].
rewrite N.pow_add_r;change(4^1)with 4;repeat split;lia.
Qed.
Lemma YdNJ {F}(s t:state 64 F)base n k x:
(forall key,key<>cnt ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->
YaDa s base n k x ->YaDa t base n k x.
Proof.
intros L(Fs & X & Nw & Rest);split;[exact(Ydu4 _ _ _ _ _ L Fs)|];unfold Ya;rewrite !L by discriminate;auto.
Qed.
Lemma YibR {F}(s t:state 64 F)width rem:
Ya s szname(n2w width) ->Ya s cnt(n2w rem) ->width<dimword 64 ->rem<dimword 64 ->
evaluate(count_guard,s)=(None,t) ->exists take,Ya t cnt(n2w take) /\take<=rem.
Proof.
intros S C Fit Small E;change(evaluate(If(Cmp Lower(Var Local szname)(Var Local cnt))(Assign Local cnt(Var Local szname))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite S,C in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in E by lia.
destruct(N.ltb_spec width rem)as[L|H].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(YanP _ _ _ _ E)as(v & V & Bind);change(Ya s szname(n2w width))in S.
change(FLOOKUP(locals s)szname=Some v)in V;unfold Ya in S;rewrite S in V;injection V as <-.
exists width;split;[unfold Ya;rewrite Bind,FLOOKUP_UPDATE;reflexivity|lia].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;rewrite evaluate_eqn in E;injection E as <-;exists rem;split;[exact C|lia].
Qed.
End QaHQ.

Module QdiE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import Qav2 QawF QahC Qaon QaGP.
Import QaGQ QaD1 Qf9 Qct Qdy QaAb.
Import QaHk QayH.
Import QaHQ Qaqf.
Lemma YhQB {F}(s u:state 64 F)low:
code s=Yi ->YaG low(globals s) ->reached YKs s subtree u ->YaG low(globals u).
Proof.
intros C Floor Path;refine(Ym0 YKs s low C _ YdGz merkle_outside_heap_writers eq_refl eq_refl Floor subtree u Path eq_refl).
intros q z args Site Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)YKs s q z C eq_refl Site)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
Qed.
Lemma Ylqq {F}(origin s t:state 64 F)rootsbuf n k x a:
mapped origin ->YaG(w2n a+8)(globals origin) ->reached YKs origin YP8 s ->
n<=2^32 ->x<n ->YaDa s rootsbuf n k x ->
w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->
evaluate(YP8,s)=(None,t) ->
YaDa t rootsbuf n(k+1)(x+4^k) /\memory t a=memory s a.
Proof.
intros M Floor Site Cap Inside Pos Old Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct Pos as(Fs & X & Nw & Rel & Top & Bound);pose proof(YgHc n k x Cap Rel Inside)as Active.
assert(NatFit:n<dimword 64 /\x<dimword 64 /\4^k<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
rewrite build_shape in E,Site;destruct(YdH _ _ _ _ _ _ E)as(count & fin & Val & Run & ->).
assert(cntval:count=ValWord(n2w(n-x))).
{ change(eval s(Op Sub[loc "n";loc "off"])=Some count)in Val;cbn[eval loc extra.OPT_MMAP]in Val;unfold off in X;rewrite Nw,X in Val.
change(Some(ValWord((n2w n:word 64)-n2w x)%w)=Some count)in Val;rewrite <-n2w_sub in Val by lia;congruence. }
subst count;set(b:=set_var cnt(ValWord(n2w(n-x)))s)in *.
assert(At:reached YKs origin(Seq count_guard(Seq subtree bump))b)by(eapply reached_child;[exact Site|apply dec_run;[exact Val|reflexivity]]).
destruct(Ya3 _ _ _ _ Run)as(u & Guard & Pair);destruct(Ya3 _ _ _ _ Pair)as(v & Merkle & Bump).
assert(Bpos:YaDa b rootsbuf n k x).
{ apply(YdNJ s);[intros key Ne;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Fs(conj X(conj Nw(conj Rel(conj Top Bound)))))]. }
assert(Kc:Ya b cnt(n2w(n-x)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YehV b u Guard)as(sz & _ & Keep & _);pose proof(YdNJ b u _ _ _ _ Keep Bpos)as Upos.
destruct(YibR b u(4^k)(n-x) (proj2(proj2(proj1 Bpos)))Kc ltac:(lia)ltac:(lia)Guard)as(take & Take & Fits).
assert(Here:reached YKs origin subtree u)by(eapply reached_child;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Guard)]|apply seq_left_run]).
destruct(YhQB origin u _(proj1 M)Floor Here)as(hp & Heap & Low & High).
assert(Addr:eval u slot_expr=Some(ValWord(rootsbuf+n2w(k*32))%w)).
{ change(eval u(indexed_address roots kname 32)=Some(ValWord(rootsbuf+n2w(k*32))%w));rewrite(Yud u _ _ _ _ 32(proj1(proj1 Upos))(proj1(proj2(proj1 Upos))));unfold Ygh;rewrite word_mul_n2w;reflexivity. }
assert(Slot:w2n(rootsbuf+n2w(k*32))%w=w2n rootsbuf+k*32)by(apply Yq;lia).
pose proof(YdGw u v YdkX(Var Local cnt)(Var Local szname)slot_expr hp(rootsbuf+n2w(k*32))%w take(YN _ _(proj1 M)_ _ Here)
Heap High Addr Take ltac:(change(2^58)with 288230376151711744;change(2^32)with 4294967296 in Cap;lia)ltac:(rewrite Slot;lia)Merkle)as MerkleFrame.
pose proof(proj1(YxW _ _ _ _ Merkle))as Lu.
assert(Vpos:YaDa v rootsbuf n k x)by(apply(YdNJ u);[intros;rewrite Lu;reflexivity|exact Upos]).
pose proof(YhRF v fin rootsbuf n k x Cap Inside Vpos Bump)as Final.
split.
- eapply(YdNJ fin);[intros key Ne;apply YanL;congruence|exact Final].
- change(memory fin a=memory s a).
pose proof(Ydf _(YbP 2)bump eq_refl v fin _(eq_trans(evaluate_code_invariant _ _ _ _ Merkle)(YN _ _(proj1 M)_ _ Here))Bump)as Db.
pose proof(Ydf _(YbP 2)count_guard eq_refl b u _(proj1 Ms)Guard)as Dg.
assert(Below:w2n a+8<=w2n(rootsbuf+n2w(k*32))%w)by(rewrite Slot;lia).
rewrite(f_equal fst Db:memory fin=memory v),(MerkleFrame a Low(or_introl Below)),(f_equal fst Dg:memory u=memory b);reflexivity.
Qed.
End QdiE.

Module QdiF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import Qav2 QawF QahC Qaon QaGP.
Import QaGQ QaD1 Qf9 Qct Qdy QaAb.
Import QaHk QayH.
Import QaHQ Qaqf.
Import QdiE.
Theorem Ykii {F}(s t:state 64 F)rootsbuf n a:
mapped s ->YaG(w2n a+8)(globals s) ->n<=2^32 ->YaDa s rootsbuf n 0 0 ->
w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->evaluate(YKs,s)=(None,t) ->
memory t a=memory s a /\exists k x,YaDa t rootsbuf n k x.
Proof.
intros M Floor Bound Init Old Room Run.
assert(A:forall fuel st k x,clock st=fuel ->reached YKs s YKs st ->YaDa st rootsbuf n k x ->
evaluate(YKs,st)=(None,t) ->memory t a=memory st a /\exists k2 x2,YaDa t rootsbuf n k2 x2).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st k x <- Site Inv E.
change(evaluate(While outer_guard YP8,st)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st outer_guard)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:On.
2:{ injection E as <-;split;[reflexivity|exists k,x;exact Inv]. }
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock st=?0)eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(YP8,dec_clock st))as[[r|]z]eqn:Step in E.
- pose proof(YfQ YP8 eq_refl _ _ _ Step)as Dec;destruct r;try discriminate;contradiction.
- destruct(lower_true st off(loc "n")w G Nz)as(i & hi & X & Nw & Less).
destruct Inv as(Fs & Ix & Nn & Equation & K & B).
unfold Ya in X,Ix;rewrite Ix in X;injection X as <-.
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord hi))in Nw;unfold Ya in Nn;rewrite Nn in Nw;injection Nw as <-.
rewrite !w2n_n2w,!N.mod_small in Less by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
assert(BodyAt:reached YKs s YP8(dec_clock st))by(eapply reached_child;[exact Site|apply(while_body_run outer_guard YP8 st w G Nz Time)]).
assert(Pos:YaDa(dec_clock st)rootsbuf n k x)by(exact(conj Fs(conj Ix(conj Nn(conj Equation(conj K B)))))).
destruct(Ylqq s(dec_clock st)z rootsbuf n k x a M Floor BodyAt Bound Less Pos Old Room Step)as(Next & Cell).
assert(Back:reached YKs s YKs z)by(eapply reached_child;[exact Site|apply(while_next_run outer_guard YP8 st w None z G Nz Time Step(or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock st-1)in Spent.
destruct(IH(clock z)ltac:(lia)z(k+1)(x+4^k)eq_refl Back Next E)as(End & Final);split;[exact(eq_trans End Cell)|exact Final]. }
exact(A(clock s)s 0 0 eq_refl(reached_root _ _)Init Run).
Qed.
End QdiF.

Module Qavp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import Qav2 QawF QahC Qaon QaGP.
Import QaGQ QaD1 Qf9 Qct Qdy QaAb.
Import QaHk QayH.
Definition YeQC:=discard "merkleize"[loc "ch";panLang.Const(n2w 4);panLang.Const(n2w 4);loc "out"].
Definition Y8P:=discard "heap_release"[loc "mark"].
Definition YetG:=Seq YeQC(Seq Y8P(panLang.Return(panLang.Const(n2w 0)))).


Lemma YaQ2 {F}(s t:state 64 F):code s=Yi ->
evaluate(Y8P,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
rewrite C in L;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn L)as ->.
destruct(YaB(Assign Global(strlit "heap_ptr")(loc "m"))_ _ _ _ eq_refl Run)as(u & Store & Ret).
rewrite(YoG _ _ _ Ret);rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;destruct(eval _ _)in Store;[destruct(is_valid_value _ _ _ _)in Store|];try discriminate Store;injection Store as <-;reflexivity.
Qed.
End Qavp.

Module QdiG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import Qa9a QaAZ Qkk.

Import QbRK QaXE QbFx.
Import QaD1.
Import Qwi Qaqf QaEU QaId Qavp.
Definition Yhv3:=discard "sha256_pair"[slot_expr;loc "acc";loc "acc"].
Definition Yhv1:=YEx(loc "acc")(panLang.Const(n2w 32)).
Definition Yhv2:=discard "memcpy"[loc "out";loc "acc";panLang.Const(n2w 32)].
Lemma Yhv4 {F}(s t:state 64 F)acc:code s=Yi ->Ya s(strlit "acc")acc ->
w2n acc+32<=dimword 64 ->evaluate(YbeS,s)=(None,t) ->YdA s t(w2n acc)32.
Proof.
intros Code Ac Room E a Sep;set(P:=fun x:state 64 F=>code x=Yi /\Ya x(strlit "acc")acc /\memory x a=memory s a).
assert(R:P t).
{ refine(YcZc P YcQQ(Seq(Ywp kname)Yhv3)eq_refl _ s t(conj Code(conj Ac eq_refl))E).
intros x u w(C & A & M)_ _ Run;destruct(Ya3 _ _ _ _ Run)as(z & Dec & Hash).
assert(Az:Ya z(strlit "acc")acc)by(unfold Ya;rewrite(Ybl(strlit "acc")(Ywp kname)eq_refl _ _ _ Dec Logic.I);exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Dec)C)as Cz.
pose proof(Yc9s z u slot_expr(loc "acc")(loc "acc")acc Cz Az Room Hash)as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz)|].
split;[unfold Ya;rewrite(proj1(YxW _ _ _ _ Hash));exact Az|].
rewrite(W a Sep);pose proof(Ydf _(YbP 2)(Ywp kname)eq_refl(dec_clock x)z None C Dec)as Data;
exact(eq_trans(f_equal(fun m=>m a)(f_equal fst Data))M). }
exact(proj2(proj2 R)).
Qed.
Theorem Ykin {F}(s t:state 64 F)acc out ret:code s=Yi ->
Ya s(strlit "acc")acc ->Ya s(strlit "out")out ->w2n acc+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(YaHf,s)=(Some(panSem.Return ret),t) ->forall a,
(w2n a+8<=w2n acc \/w2n acc+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C A O Fit Room E.
destruct(YaB Yhv1 _ _ _ _ eq_refl E)as(u & Clear & R1).
destruct(Ydl YbeS _ _ _ _(fun x z v X=>YfQ YbeS eq_refl x z _ X)R1)as(v & Fold & R2).
destruct(YaB Yhv2 _ _ _ _ eq_refl R2)as(z & Copy & R3).
destruct(YaB Y8P _ _ _ _ eq_refl R3)as(end_ & Rel & R).
destruct(YNX s u(loc "acc")(panLang.Const(n2w 32))acc 32 C A eq_refl ltac:(vm_compute;reflexivity)Fit Clear)as(L & _ & W1).
assert(Au:Ya u(strlit "acc")acc)by(unfold Ya;rewrite L;exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Fold)Cu)as Cv.
pose proof(Yhv4 u v acc Cu Au Fit Fold)as W2.
assert(Ov:Ya v(strlit "out")out)by(unfold Ya;rewrite(Ybl(strlit "out")YbeS eq_refl _ _ _ Fold Logic.I),L;exact O).
pose proof(Qee.copy_call_range v z(loc "out")(loc "acc")(panLang.Const(n2w 32))out 32 Cv Ov eq_refl ltac:(vm_compute;reflexivity)Room Copy)as W3.
intros a S D;rewrite(YoG _ _ _ R);change(memory end_ a=memory s a);rewrite(YaQ2 z end_(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cv)Rel),(W3 a D),(W2 a S);exact(W1 a S).
Qed.
End QdiG.

Module QawG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ Qkk.
Import QaId.
Import QbRK QaXE QbFx.
Import QaD1.
Lemma Yexo {F}(s t:state 64 F)key e tail n hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
Yo b(Yaa hp(n2w n)) /\w2n hp+n<=w2n(Yaa hp(n2w n)) /\w2n(Yaa hp(n2w n))<=w2n Yy /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z(n2w n)val(proj1 M)eq_refl Call)as(p & Hp & Room & Limit & -> & Mem & Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YP _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma YcSv {F}(s t:state 64 F)tail hp ret:
mapped s ->Yo s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),mapped b /\locals b=locals s |+(strlit "mark",ValWord hp) /\Yx b=Yx s /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YP _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yo in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
Qed.
End QawG.

Module QaJC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import Qav2 QawF QahC Qaon QaGP.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QaHk QayH.
Import QaHQ Qaqf.
Import QdiF QdiG QawG QaD1.
Definition Yfab:=Dec kname One(panLang.Const(n2w 0))(Dec off One(panLang.Const(n2w 0))
(Dec szname One(panLang.Const(n2w 1))(Seq YKs YaHf))).
Lemma Ykio {F}(s t:state 64 F)rootsbuf acc out hp n ret:
mapped s ->Ya s roots rootsbuf ->Ya s(strlit "acc")acc ->Ya s(strlit "out")out ->
Ya s(strlit "n")(n2w n) ->Yo s hp ->w2n hp<=w2n Yy ->n<=2^32 ->
w2n rootsbuf+768<=w2n acc ->w2n acc+32<=w2n hp ->w2n out+32<=dimword 64 ->
evaluate(Yfab,s)=(Some(panSem.Return ret),t) ->Yakk s t rootsbuf out.
Proof.
intros M B A O Nw Heap Limit Cap Roots Acc Room E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v1 & f1 & [= <-] & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(v2 & f2 & [= <-] & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2)as(v3 & f3 & [= <-] & R3 & ->).
destruct(Ydl YKs _ _ _ _(fun x z v X=>YfQ YKs eq_refl x z _ X)R3)as(u & Loop & Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(Init:YaDa b rootsbuf n 0 0).
{ unfold YaDa,fields;repeat split;try lia;unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact B ||exact Nw ||reflexivity. }
assert(Au:Ya u(strlit "acc")acc)by(unfold Ya;rewrite(Ybl(strlit "acc")YKs eq_refl _ _ _ Loop Logic.I);unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A).
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite(Ybl(strlit "out")YKs eq_refl _ _ _ Loop Logic.I);unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
pose proof(w2n_lt hp)as Dim.
pose proof(Ykin u f3 acc out ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 M))Au Ou ltac:(lia)Room Finish)as Done.
intros a Old Outside.
assert(Floor:YaG(w2n a+8)(globals b))by(exists hp;split;[exact Heap|lia]).
destruct(Ykii b u rootsbuf n a M Floor Cap Init Old ltac:(lia)Loop)as(Keep & _).
assert(Below:w2n a+8<=w2n acc)by lia;change(memory f3 a=memory s a);rewrite(Done a(or_introl Below)Outside);exact Keep.
Qed.
Definition YfpD:=DecCall(strlit "acc")One(strlit "alloc")[panLang.Const(n2w 32)]Yfab.
Definition YgYL:exp 64:=Panop Mul[panLang.Const(n2w 24);panLang.Const(n2w 32)].
Definition YhAY:=DecCall roots One(strlit "alloc")[YgYL]YfpD.
Theorem Ykip {F}(s t:state 64 F)hp out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_merkleize_progressive,s)=(Some(panSem.Return ret),t) ->Yakk s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(YcSv s t YhAY hp ret M H E)as(b & fin & Mb & Lb & Db & B & End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Yexo b fin roots YgYL YfpD 768 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl B)
as(c & f & Mc & Lc & MemC & Hc & Size & Lim & Body & EndC).
set(acc:=Yaa hp(n2w 768))in *.
destruct(Yexo c f(strlit "acc")(panLang.Const(n2w 32))Yfab 32 acc ret Mc Hc Lim ltac:(vm_compute;reflexivity)eq_refl Body)
as(d & last & Md & Ld & MemD & Hd & AcRoom & Hi & Tail & EndD).
assert(Rd:Ya d roots hp)by(unfold Ya;rewrite Ld,Lc,!FLOOKUP_UPDATE;reflexivity).
assert(Ad:Ya d(strlit "acc")acc)by(unfold Ya;rewrite Ld,FLOOKUP_UPDATE;reflexivity).
assert(Od:Ya d(strlit "out")out)by(unfold Ya;rewrite Ld,Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Nd:Ya d(strlit "n")(n2w n))by(unfold Ya;rewrite Ld,Lc,Lb,!FLOOKUP_UPDATE;exact Nw).
pose proof(Ykio d last hp acc out(Yaa acc(n2w 32))n ret Md Rd Ad Od Nd Hd Hi Cap Size AcRoom Room Tail)as W.
intros a Old Outside;rewrite End,EndC,EndD,(W a Old Outside),MemD,MemC,(f_equal fst Db:memory b=memory s);reflexivity.
Qed.
End QaJC.

Module QcpJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import Qaon QaGP.
Import QaGQ QaD1 Qf9 Qct Qdy QaAb.
Import QaHk QayH.
Import QaHQ Qaqf.
Import QbFx Qa1I QawF Qav2 QahC.
Definition Yec2 tail:=DecCall(strlit "pk")(Comb[One;One])(strlit "pack_bytes")[loc "p";loc "n"]tail.
Lemma YkOp {F}(s t:state 64 F)tail hp n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "n")(n2w n) ->n<=2^32 ->evaluate(Yec2 tail,s)=(Some(panSem.Return ret),t) ->
let count:=(n+31)/32 in exists(b fin:state 64 F),mapped b /\
locals b=locals s |+(strlit "pk",panSem.RStruct[ValWord hp;ValWord(n2w count)]) /\
YaG(w2n hp)(globals b) /\FLOOKUP(globals b)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
YdA s b(w2n hp)(count*32) /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Nw Cap E;cbv zeta;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & fin & Args & L & Run & Tail & ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "n")=Some(ValWord(n2w n)))in Nw;rewrite Nw in Args;destruct(eval s(loc "p"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "pack_bytes")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_pack_bytes,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Ne:Ya en(strlit "n")(n2w n))by(unfold en,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yj0u en z hp n val(proj1 M)H Fit Ne ltac:(change(2^32)with 4294967296 in Cap;change(dimword 64)with 18446744073709551616;lia)Run)as(-> & _ & _ & W).
lazymatch type of Tail with evaluate(_,?x)=_=>exists x,fin end;split;[exact(YP _ _ _ _ Run M)|];split;[reflexivity|];split.
- refine(Yp8 _(Ytr _)YdqV(YfMY _) (Yh guestFn_pack_bytes)ltac:(vm_compute;reflexivity)en z _ M _ Run Logic.I).
exists hp;split;[exact H|lia].
- split;[|exact(conj W(conj Tail eq_refl))].
destruct length_path_checks as(_ & Entries & _);exact(Yao _ _ Entries(Yh guestFn_pack_bytes,en)(proj1 M)eq_refl _ _ Run).
Qed.
End QcpJ.

Module QcBY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import Qaon QaGP.
Import QaGQ QaD1 Qf9 Qct Qdy QaAb.
Import QaHk QayH.
Import QaHQ Qaqf.
Import QbFx Qa1I QawF Qav2 QahC.
Import QcpJ QawG.
Definition Ygnw tail:=DecCall(strlit "mark")One(strlit "heap_mark")[](Yec2 tail).
Definition Ya62 i:exp 64:=RField i(loc "pk").
Lemma Ygnx {F}(s t:state 64 F)tail hp out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->n<=2^32 ->
evaluate(Ygnw tail,s)=(Some(panSem.Return ret),t) ->
let count:=(n+31)/32 in exists(b fin:state 64 F)next,mapped b /\w2n hp<=w2n next<=w2n Yy /\Yo b next /\
eval b(Ya62 1)=Some(ValWord(n2w count)) /\Ya b(strlit "out")out /\Ya b(strlit "n")(n2w n) /\
FLOOKUP(globals b)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
YdA s b(w2n hp)(count*32) /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Nw O Cap E;cbv zeta.
destruct(YcSv s t(Yec2 tail)hp ret M H E)as(c & last & Mc & L & Data & Pack & End).
assert(Hc:Yo c hp)by(unfold Yo;rewrite(f_equal snd Data:globals c=globals s);exact H).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
destruct(YkOp c last tail hp n ret Mc Hc Fit Nc Cap Pack)as(b & fin & Mb & Lb & (next & Hn & Size) & Sc & W & Body & End2).
exists b,fin,next;split;[exact Mb|];split;[exact Size|];split;[exact Hn|];split.
- cbn[Ya62 eval loc];rewrite Lb,FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;rewrite Lb,L,!FLOOKUP_UPDATE;exact O|];split;[unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nc|].
split;[rewrite Sc,(f_equal snd Data:globals c=globals s);reflexivity|];split;[intros a Sep;rewrite(W a Sep),(f_equal fst Data:memory c=memory s);reflexivity|].
exact(conj Body(eq_trans End End2)).
Qed.
End QcBY.

Module QaKu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QaHk QayH.
Import QaHQ Qaqf.
Import QaJC QaD1 QaGP Qav2.
Import QaDG QcBY QcpJ QaEU Qavp.
Definition YeOL limit:=discard "merkleize"[Ya62 0;Ya62 1;limit;loc "out"].
Definition release_return:=Seq Y8P(panLang.Return(panLang.Const(n2w 0))).
Lemma Ygys {F}(s t:state 64 F)limit tail hp out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(Ygnw(Seq(YeOL limit)tail),s)=(Some(panSem.Return ret),t) ->
exists(u fin:state 64 F),mapped u /\Ya u(strlit "out")out /\Ya u(strlit "n")(n2w n) /\
FLOOKUP(globals u)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
Yakk s u hp out /\evaluate(tail,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit O Nw Cap Room E;destruct(Ygnx s t _ hp out n ret M H Fit Nw O Cap E)
as(b & fin & next & Mb & Range & Hn & Count & Ob & Nb & Sc & Tmp & Body & End).
destruct(YaB(YeOL limit)_ _ _ _ eq_refl Body)as(u & Merge & Tail).
pose proof(YdGw b u(Ya62 0)(Ya62 1)limit(loc "out")next out((n+31)/32)
(proj1 Mb)Hn(proj2 Range)Ob Count ltac:(change(2^32)with 4294967296 in Cap;change(2^58)with 288230376151711744;lia)Room Merge)as W.
pose proof(proj1(YxW _ _ _ _ Merge))as L.
exists u,fin;split;[exact(YP _ _ _ _ Merge Mb)|];split;[unfold Ya;rewrite L;exact Ob|];split;[unfold Ya;rewrite L;exact Nb|].
split;[destruct length_path_checks as(_ & Entries & _);rewrite(Yao _ _ Entries(YeOL limit,b)(proj1 Mb)eq_refl _ _ Merge);exact Sc|].
split;[intros a Old Outside;rewrite(W a ltac:(lia)Outside);apply Tmp;left;exact Old|exact(conj Tail End)].
Qed.
Theorem YhR9 {F}(s t:state 64 F)hp out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_htr_bytes_vector,s)=(Some(panSem.Return ret),t) ->Yakk s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(N.le_gt_cases n 32)as[Small|Large].
- intros a _ Outside;exact(YlbX s t n out ret(proj1 M)O Nw Small Room E a Outside).
- change(evaluate(Seq(If chunk_guard(YcuR(loc "n"))panLang.Skip)Yglp,s)=(Some(panSem.Return ret),t))in E.
assert(Test:eval s chunk_guard=Some(ValWord(n2w 0))).
{ cbn[chunk_guard eval loc];rewrite Nw;cbn[ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 32:word 64))with 32.
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
assert(B:(32 <? n)=true)by(apply N.ltb_lt;lia);rewrite B;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite Test in E;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
destruct(Ygys s t(Ya62 1)release_return hp out n ret M H Fit O Nw Cap Room E)as(u & fin & Mu & _ & _ & _ & W & Tail & End).
destruct(YaB Y8P _ _ _ _ eq_refl Tail)as(z & Rel & R).
intros a Old Outside;rewrite End,(YoG _ _ _ R);change(memory z a=memory s a);rewrite(YaQ2 u z(proj1 Mu)Rel);exact(W a Old Outside).
Qed.
End QaKu.

Module QaMF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QaHk QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaKu QaEU QaD1.
Lemma Yi0X {F}(s t:state 64 F)src dest out:code s=Yi ->eval s dest=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard "htr_u64_at"[src;dest],s)=(None,t) ->YdA s t(w2n out)32.
Proof.
intros C O Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite O in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_u64_at")=Some([(strlit "p",One);(strlit "out",One)],(Yh guestFn_htr_u64_at,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yi7s en z out rv C _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yi0Y {F}(s t:state 64 F)src YcJ6 dest hp out n:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->eval s dest=Some(ValWord out) ->eval s YcJ6=Some(ValWord(n2w n)) ->
n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(discard "htr_bytes_vector"[src;YcJ6;dest],s)=(None,t) ->Yakk s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_bytes_vector")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_bytes_vector,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(YhR9 en z hp out n rv M H Fit _ _ Cap Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Ydnc(width:N)(dst:exp 64):=match YyK(strlit "ch")dst with Some off=>off+32<=?width |None=>false end.
Lemma YehS {F}(s:state 64 F) (ptr a:word 64)width e:Ya s(strlit "ch")ptr ->w2n ptr+width<=dimword 64 ->
w2n a+8<=w2n ptr ->Ydnc width e=true ->exists dst,eval s e=Some(ValWord dst) /\w2n a+8<=w2n dst /\w2n dst+32<=dimword 64.
Proof.
intros Ch Room Old;unfold Ydnc;destruct(YyK _ _)as[k|]eqn:K;[|discriminate];intro Test;apply N.leb_le in Test.
exists(ptr+n2w k)%w;split;[exact(YamU _ _ _ _ _ K Ch)|rewrite Yq by lia;lia].
Qed.
End QaMF.

Module QaBS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Inductive hash_field:=WordField(src dst:exp 64)|VectorField(src:exp 64)(len:word 64)(dst:exp 64)|CopyField(src dst:exp 64).
Definition YbqU op:=match op with
|WordField src dst=>discard "htr_u64_at"[src;dst]
|VectorField src len dst=>discard "htr_bytes_vector"[src;panLang.Const len;dst]
|CopyField src dst=>discard "memcpy"[dst;src;panLang.Const(n2w 32)]end.
Definition field_fits width op:=match op with
|WordField _ dst|CopyField _ dst=>Ydnc width dst
|VectorField _ len dst=>(w2n len<=?2^32) &&Ydnc width dst end.
Definition YbGX p:=invokes_name(strlit "htr_u64_at")p || invokes_name(strlit "htr_bytes_vector")p ||
invokes_name(strlit "memcpy")p || YdGz p.
Example field_writers_excluded:forallb(YaE YbGX Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example field_observed op:YbGX(YbqU op)=true.
Proof. destruct op;reflexivity. Qed.
Lemma field_frame {F}(s t:state 64 F)hp ch a width op:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n a+8<=w2n hp ->
Ya s(strlit "ch")ch ->w2n ch+width<=dimword 64 ->w2n a+8<=w2n ch ->
field_fits width op=true ->evaluate(YbqU op,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M H Limit Heap Ch Room Old;destruct op as[src dst|src len dst|src dst];cbn[field_fits];intros Good E.
- destruct(YehS s ch a width dst Ch Room Old Good)as(p & D & Below & Fit);exact(Yi0X s t src dst p(proj1 M)D Fit E a(or_introl Below)).
- apply andb_true_iff in Good as(Cap & Offset);apply N.leb_le in Cap;destruct(YehS s ch a width dst Ch Room Old Offset)as(p & D & Below & Fit).
exact(Yi0Y s t src(panLang.Const len)dst hp p(w2n len)M H Limit D ltac:(rewrite n2w_w2n;reflexivity)Cap Fit E a Heap(or_introl Below)).
- destruct(YehS s ch a width dst Ch Room Old Good)as(p & D & Below & Fit).
exact(Qee.copy_call_range s t dst src(panLang.Const(n2w 32))p 32(proj1 M)D eq_refl ltac:(vm_compute;reflexivity)Fit E a(or_introl Below)).
Qed.
Definition Yet5 slots:=discard "merkleize"[loc "ch";panLang.Const(n2w slots);panLang.Const(n2w slots);loc "out"].
Fixpoint emit_fields slots(ops:list hash_field):prog 64:=match ops with
|[]=>Seq(Yet5 slots)release_return|op::xs=>Seq(YbqU op)(emit_fields slots xs)end.
Fixpoint quote_fields(p:prog 64):list hash_field:=match p with
|Seq(panLang.Call _ f args)q=>
if bool_decide(f=strlit "htr_u64_at")then match args with[src;dst]=>WordField src dst::quote_fields q|_=>[]end else
if bool_decide(f=strlit "htr_bytes_vector")then match args with[src;panLang.Const len;dst]=>VectorField src len dst::quote_fields q|_=>[]end else
if bool_decide(f=strlit "memcpy")then match args with[dst;src;_]=>CopyField src dst::quote_fields q|_=>[]end else[]
|_=>[]end.
Definition YfZk slots ops:=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w slots);panLang.Const(n2w 32)]](emit_fields slots ops)).
Definition Ygcf(p:prog 64):=match p with DecCall _ _ _ _(DecCall _ _ _ _ q)=>quote_fields q|_=>[]end.
Definition YiNS slots p:=let ops:=Ygcf p in
p=YfZk slots ops /\forallb(field_fits(slots*32))ops=true /\
YjK[]p=true /\YhO p=true /\excludes_site YlV Yl9 p=true.
End QaBS.

Module QaMG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ Qkk.
Import QaId.
Import QbRK QaXE QbFx.
Import QaD1.
Definition YaZd key(size:exp 64)(tail:prog 64):=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall key One(strlit "alloc")[size]tail).
Lemma YksA {F}(s t:state 64 F)key size tail hp out bytes ret:key<>strlit "out" ->
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->bytes<dimword 64 ->
(forall b:state 64 F,eval b size=Some(ValWord(n2w bytes))) ->
evaluate(YaZd key size tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),reached(YaZd key size tail)s tail b /\Ya b key hp /\Ya b(strlit "out")out /\
w2n hp+bytes<=dimword 64 /\memory b=memory s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros Ne M H Fit O Small Size E;set(p:=YaZd key size tail).
destruct(Yry _ _ _ _ _ p s s t ret(reached_root p s)E)as(vs & pc & ls & sh & val & z & f1 & Args & Look & _ & Mark & _ & At & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(Ydf _(YbP 2)(Yh guestFn_heap_mark)eq_refl(set_locals ls(dec_clock s))z _(proj1 M)Mark)as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(C:code c=Yi)by(exact(YN p s(proj1 M)_ _ At)).
destruct(Yry _ _ _ _ _ p s c f1 ret At Body)as(args & pc2 & ls2 & sh2 & r & y & fin & A & L & _ & Call & _ & Here & Tail & ->).
cbn[extra.OPT_MMAP]in A;rewrite(Size c)in A;injection A as <-.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en y(n2w bytes)r C eq_refl Call)as(base & Ptr & Room & Limit & -> & Mem & _)end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite(f_equal snd Data:globals z=globals s)in Ptr;unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(Yaa hp(n2w bytes)))as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply YaS|];split.
- unfold c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);congruence || exact O.
- split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End QaMG.

Module QaNM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Lemma YhZK {F} root(start:state 64 F)a ch out slots:
mapped start ->slots<=2^58 ->w2n ch+slots*32<=dimword 64 ->w2n a+8<=w2n ch ->
w2n out+32<=dimword 64 ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
(forall call s,reached root start call s ->YbGX call=true ->YaG(w2n a+8)(globals s)) ->
forall ops,forallb(field_fits(slots*32))ops=true ->forall s t ret,Ya s(strlit "ch")ch ->Ya s(strlit "out")out ->
reached root start(emit_fields slots ops)s ->evaluate(emit_fields slots ops,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Cap Room Old Fit Outside Floors ops;induction ops as[|op ops IH];intros Good s t ret Ch O Site E.
- destruct(YaB(Yet5 slots)_ _ _ _ eq_refl E)as(u & Merge & End).
destruct(YaB Y8P _ _ _ _ eq_refl End)as(z & Rel & R).
assert(Here:reached root start(Yet5 slots)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
destruct(Floors _ s Here eq_refl)as(hp & H & Low & Hi);pose proof(YN _ _(proj1 M)_ _ Here)as C.
pose proof(YdGw s u(loc "ch")(panLang.Const(n2w slots))(panLang.Const(n2w slots))(loc "out")hp out slots C H Hi O eq_refl Cap Fit Merge)as W.
rewrite(YoG _ _ _ R);change(memory z a=memory s a);rewrite(YaQ2 u z(eq_trans(evaluate_code_invariant _ _ _ _ Merge)C)Rel);exact(W a Low Outside).
- apply Bool.andb_true_iff in Good as(Test & Next).
assert(Fall:QcE.falls_through(YbqU op)=true)by(destruct op;reflexivity).
destruct(YaB(YbqU op)_ _ _ _ Fall E)as(u & Field & Tail).
assert(Here:reached root start(YbqU op)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
destruct(Floors _ _ Here(field_observed op))as(hp & H & Low & Hi).
pose proof(field_frame s u hp ch a(slots*32)op(path_mapped _ _ _ _ M Here)H Hi Low Ch Room Old Test Field)as W.
assert(L:locals u=locals s)by(destruct op;exact(proj1(YxW _ _ _ _ Field))).
assert(At:reached root start(emit_fields slots ops)u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Field]).
rewrite(IH Next u t ret ltac:(unfold Ya;rewrite L;exact Ch)ltac:(unfold Ya;rewrite L;exact O)At Tail);exact W.
Qed.
Definition YbNx(p:prog 64):=forall F(s t:state 64 F)hp out ret,mapped s ->Yo s hp ->
w2n hp<=w2n Yy ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->Yakk s t hp out.
Theorem YchY slots p:slots<=2^58 ->YiNS slots p ->YbNx p.
Proof.
intros Cap(Shape & Fields & Marks & Pure & NoInit)F s t hp out ret M H Fit O Room E;set(ops:=Ygcf p)in *.
assert(Size:forall b:state 64 F,eval b(Panop Mul[panLang.Const(n2w slots);panLang.Const(n2w 32)])=Some(ValWord(n2w(slots*32)))).
{ intro b;change(Some(ValWord((n2w slots:word 64)*n2w 32)%w)=Some(ValWord(n2w(slots*32))));rewrite word_mul_n2w;reflexivity. }
rewrite Shape in E;destruct(YksA s t(strlit "ch")_(emit_fields slots ops)hp out(slots*32)ret ltac:(discriminate)M H Fit O
ltac:(change(2^58)with 288230376151711744 in Cap;change(dimword 64)with 18446744073709551616;lia)Size E)as(b & fin & Site & Ch & Ob & CellsFit & Mem & Tail & End).
change(reached(YfZk slots ops)s(emit_fields slots ops)b)in Site;rewrite <-Shape in Site.
intros a Old Outside;assert(Floor:YaG(w2n a+8)(globals s))by(exists hp;split;[exact H|lia]).
assert(All:forall call st,reached p s call st ->YbGX call=true ->YaG(w2n a+8)(globals st)).
{ intros call st Path Mark;refine(Ym0 p s _(proj1 M)_ YbGX field_writers_excluded Marks Pure Floor call st Path Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)p s q y(proj1 M)NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
rewrite End,(YhZK p s a hp out slots M Cap CellsFit Old Room Outside All ops Fields b fin ret Ch Ob Site Tail),Mem;reflexivity.
Qed.
End QaNM.

Module QaOw.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Theorem YlNN:YbNx(Yh guestFn_htr_withdrawal).
Proof. apply(YchY 4);[change(4<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem YiqY:YbNx(Yh guestFn_htr_deposit).
Proof. apply(YchY 5);[change(5<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem YlLE:YbNx(Yh guestFn_htr_wdreq).
Proof. apply(YchY 3);[change(3<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem Yh73:YbNx(Yh guestFn_htr_cons).
Proof. apply(YchY 3);[change(3<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem YhHt:YbNx(Yh guestFn_htr_bdep).
Proof. apply(YchY 4);[change(4<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem YhJJ:YbNx(Yh guestFn_htr_bexit).
Proof. apply(YchY 2);[change(2<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
End QaOw.

Module QaEs.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Lemma YchX {F}(s t:state 64 F)f key body src dst hp out:
FLOOKUP Yi(strlit f)=Some([(key,One);(strlit "out",One)],(body,One)) ->
YbNx body ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard f[src;dst],s)=(None,t) ->Yakk s t hp out.
Proof.
intros Fn Frame M H Fit D Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Frame F en z hp out rv M H Fit _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ygcn {F}(s t:state 64 F)f src dst hp out:
List.In f["htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"] ->
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard f[src;dst],s)=(None,t) ->Yakk s t hp out.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- apply(YchX s t _(strlit "w") (Yh guestFn_htr_withdrawal)src dst hp out);[vm_compute;reflexivity|exact YlNN].
- apply(YchX s t _(strlit "e") (Yh guestFn_htr_deposit)src dst hp out);[vm_compute;reflexivity|exact YiqY].
- apply(YchX s t _(strlit "e") (Yh guestFn_htr_wdreq)src dst hp out);[vm_compute;reflexivity|exact YlLE].
- apply(YchX s t _(strlit "e") (Yh guestFn_htr_cons)src dst hp out);[vm_compute;reflexivity|exact Yh73].
- apply(YchX s t _(strlit "e") (Yh guestFn_htr_bdep)src dst hp out);[vm_compute;reflexivity|exact YhHt].
- apply(YchX s t _(strlit "e") (Yh guestFn_htr_bexit)src dst hp out);[vm_compute;reflexivity|exact YhJJ].
Qed.
End QaEs.

Module QaEt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Definition YgTx:exp 64:=Op Add[loc "p";Panop Mul[loc "i";loc "sz"]].
Definition Yc5C:=indexed_address(strlit "roots")(strlit "i")32.
Definition Yc5A(c:N*string):prog 64:=If(Cmp Equal(loc "kind")(panLang.Const(n2w(fst c))))
(discard(snd c)[YgTx;Yc5C])panLang.Skip.
Definition YbxI:list(N*string):=[(0,"htr_deposit");(1,"htr_wdreq");(2,"htr_cons");(3,"htr_bdep");(4,"htr_bexit")].
Definition YcyX:prog 64:=Assign Local(strlit "i")(Op Add[loc "i";panLang.Const(n2w 1)]).
Fixpoint request_dispatch cs:=match cs with[]=>YcyX|c::rest=>Seq(Yc5A c)(request_dispatch rest)end.
Definition YcyW:exp 64:=Cmp Less(loc "i")(loc "n").
Definition request_hash_loop:=While YcyW(request_dispatch YbxI).


Definition YdRR(p:prog 64):=existsb(fun c=>bool_decide(p=Yc5A c))YbxI.
Lemma YkIE c:In c YbxI ->YdRR(Yc5A c)=true.
Proof. intro H;apply existsb_exists;exists c;split;[exact H|apply bool_decide_spec;reflexivity]. Qed.
Lemma YkID {F}(s t:state 64 F)c roots i n hp a:
In c YbxI ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n a+8<=w2n hp ->
Ya s(strlit "roots")roots ->Ya s(strlit "i")i ->w2n i<n ->w2n roots+32*n<=dimword 64 ->
w2n a+8<=w2n roots ->evaluate(Yc5A c,s)=(None,t) ->locals t=locals s /\memory t a=memory s a.
Proof.
intros Member M H Hi Old R I Less Room Below E;destruct(YbfW _ _ _ _ _ E)as[Call|Skip].
- assert(Name:List.In(snd c)["htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"]).
{ destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto. }
assert(Addr:w2n(Ygh roots i 32)=w2n roots+32*w2n i).
{ unfold Ygh,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32;rewrite(N.mod_small(w2n i*32))by lia;rewrite N.mod_small by lia;lia. }
split;[exact(proj1(YxW _ _ _ _ Call))|].
apply(Ygcn s t(snd c)YgTx Yc5C hp(Ygh roots i 32)Name M H Hi
(Yud _ _ _ _ _ _ R I)ltac:(rewrite Addr;lia)Call a Old);left;rewrite Addr;lia.
- rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as <-;auto.
Qed.
Lemma YkIJ {F} root(start:state 64 F)a roots i n:
mapped start ->w2n i<n ->w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
(forall p s,reached root start p s ->YdRR p=true ->YaG(w2n a+8)(globals s)) ->
forall cs,incl cs YbxI ->forall s t,reached root start(request_dispatch cs)s ->
Ya s(strlit "roots")roots ->Ya s(strlit "i")i ->evaluate(request_dispatch cs,s)=(None,t) ->
exists u,reached root start YcyX u /\locals u=locals s /\memory u a=memory s a /\evaluate(YcyX,u)=(None,t).
Proof.
intros M Less Room Below Floors cs;induction cs as[|c rest IH];intros Sub s t Site R I E.
- exists s;auto.
- destruct(Ya3 _ _ _ _ E)as(u & Choice & Tail).
assert(At:reached root start(Yc5A c)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Member:In c YbxI)by(apply Sub;left;reflexivity).
destruct(Floors _ _ At(YkIE _ Member))as(hp & H & Old & Hi).
destruct(YkID s u c roots i n hp a Member(path_mapped _ _ _ _ M At)H Hi Old R I Less Room Below Choice)as(L & W).
destruct(IH ltac:(intros x X;apply Sub;right;exact X)u t ltac:(eapply reached_child;[exact Site|apply seq_right_run;exact Choice])
ltac:(unfold Ya;rewrite L;exact R)ltac:(unfold Ya;rewrite L;exact I)Tail)as(v & Last & Ls & Cell & Run).
exists v;split;[exact Last|rewrite Ls,L,Cell,W;auto].
Qed.
End QaEt.

Module QbcY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Lemma YkIP {F}(s:state 64 F)j n w:j<=n ->n<=2^32 ->
Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->eval s YcyW=Some(ValWord w) ->w<>n2w 0 ->j<n.
Proof.
intros Le Cap I N;cbn[YcyW loc eval];rewrite I,N;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64)));intros[= <-]NZ;[|contradiction].
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold YfG in *;
change(INT_MIN 64)with 9223372036854775808 in *;change(2^32)with 4294967296 in Cap;
rewrite !w2n_n2w in *;change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small in * by lia;lia.
Qed.
Theorem YkIR {F} root(start s t:state 64 F)roots n a:
mapped start ->reached root start request_hash_loop s ->n<=2^32 ->
Ya s(strlit "roots")roots ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")(n2w n) ->
w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
(forall p st,reached root start p st ->YdRR p=true ->YaG(w2n a+8)(globals st)) ->
evaluate(request_hash_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Map Site Bound R I Nw Room Old Floor Run.
assert(A:forall fuel st j,clock st=fuel ->j<=n ->reached root start request_hash_loop st ->
Ya st(strlit "roots")roots ->Ya st(strlit "i")(n2w j) ->Ya st(strlit "n")(n2w n) ->
evaluate(request_hash_loop,st)=(None,t) ->memory t a=memory st a).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st j <- Le At Rs Is Ns E.
unfold request_hash_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st YcyW)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:On;[|injection E as <-;reflexivity].
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock st=?0)eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
set(body:=request_dispatch YbxI)in *;destruct(evaluate(body,dec_clock st))as[[r|]z]eqn:Step in E.
- pose proof(YfQ body eq_refl _ _ _ Step)as Q;destruct r;try discriminate;contradiction.
- pose proof(YkIP st j n w Le Bound Is Ns G Nz)as Less.
assert(Here:reached root start body(dec_clock st))by(eapply reached_child;[exact At|apply(while_body_run YcyW body st w G Nz Time)]).
assert(Bits:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia]).
destruct(YkIJ root start a roots(n2w j)n Map ltac:(rewrite Bits;exact Less)Room Old Floor YbxI
(fun _ P=>P) (dec_clock st)z Here Rs Is Step)as(u & _ & _ & Cell & Bump).
destruct(YcU _ _ _ _ Bump)as(x & V & Z);assert(W:memory z a=memory st a)by(rewrite Z;exact Cell).
assert(Back:reached root start request_hash_loop z)by(eapply reached_child;[exact At|apply(while_next_run YcyW body st w None z G Nz Time Step(or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock st-1)in Spent.
pose proof(YhS(strlit "roots")body 0 eq_refl(dec_clock st)roots Rs)as R2;
pose proof(YhS(strlit "n")body 0 eq_refl(dec_clock st) (n2w n)Ns)as N2;
pose proof(YhS(strlit "i")body 1 eq_refl(dec_clock st) (n2w j)Is)as I2;
rewrite Step,(proj1 WORD_ADD_0)in R2,N2;rewrite Step,word_add_n2w in I2.
exact(eq_trans(IH(clock z)ltac:(lia)z(j+1)eq_refl ltac:(lia)Back R2 I2 N2 E)W). }
exact(A(clock s)s 0 eq_refl ltac:(lia)Site R I Nw Run).
Qed.
End QbcY.

Module QaRE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QbcY.
Definition Ydx2(p:prog 64):=match p with
|If _(panLang.Call _ f _)_=>existsb(fun c=>bool_decide(f=strlit(snd c)))YbxI
|_=>false end.
Lemma YiYS p:YdRR p=true ->Ydx2 p=true.
Proof. intros Check;apply existsb_exists in Check as(c & Member & Eq);apply bool_decide_spec in Eq;subst p;
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. Qed.
Example request_choice_writers:forallb(YaE Ydx2 Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yjhq {F}(s t:state 64 F)roots n a:
mapped s ->YaG(w2n a+8)(globals s) ->n<=2^32 ->
Ya s(strlit "roots")roots ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")(n2w n) ->
w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
evaluate(request_hash_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Floor Cap R I Nw Room Old E;refine(YkIR request_hash_loop s s t roots n a M(reached_root _ _)Cap R I Nw Room Old _ E).
intros p st Path Mark;refine(Ym0 request_hash_loop s _(proj1 M)_ Ydx2 request_choice_writers
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Floor p st Path(YiYS p Mark)).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)request_hash_loop s q y(proj1 M)
ltac:(vm_compute;reflexivity)Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End QaRE.

Module QaRF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaMG.
Definition Yc5z:exp 64:=Op Add[Panop Mul[loc "n";panLang.Const(n2w 32)];panLang.Const(n2w 32)].
Lemma YkIw {F}(s:state 64 F)n:
Ya s(strlit "n")(n2w n) ->eval s Yc5z=Some(ValWord(n2w(n*32+32))).
Proof. intro N;cbn[Yc5z eval loc extra.OPT_MMAP];rewrite N.
change(Some(ValWord(((n2w n*n2w 32)+(n2w 32+n2w 0))%w:word 64))=Some(ValWord(n2w(n*32+32)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. Qed.
Lemma Yktt {F}(s t:state 64 F)tail hp out n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->
evaluate(YaZd(strlit "roots")Yc5z tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),reached(YaZd(strlit "roots")Yc5z tail)s tail b /\
Ya b(strlit "roots")hp /\Ya b(strlit "out")out /\Ya b(strlit "n")(n2w n) /\
w2n hp+(n*32+32)<=dimword 64 /\memory b=memory s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit O Nw Cap E;set(p:=YaZd(strlit "roots")Yc5z tail).
assert(Small:n*32+32<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
destruct(Yry _ _ _ _ _ p s s t ret(reached_root p s)E)as(vs & pc & ls & sh & val & z & f1 & Args & Look & _ & Mark & _ & At & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(Ydf _(YbP 2)(Yh guestFn_heap_mark)eq_refl(set_locals ls(dec_clock s))z _(proj1 M)Mark)as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(C:code c=Yi)by(exact(YN p s(proj1 M)_ _ At)).
destruct(Yry _ _ _ _ _ p s c f1 ret At Body)as(args & pc2 & ls2 & sh2 & r & y & fin & A & L & _ & Call & _ & Here & Tail & ->).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
cbn[extra.OPT_MMAP]in A;rewrite(YkIw c n Nc)in A;injection A as <-.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en y(n2w(n*32+32))r C eq_refl Call)as(base & Ptr & Room & Limit & -> & Mem & _)end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite(f_equal snd Data:globals z=globals s)in Ptr;unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(Yaa hp(n2w(n*32+32))))as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply YaS|];split.
- unfold c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
- split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nc|];split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End QaRF.

Module Qat5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QaHk QayH.
Import QaHQ Qaqf.
Import QaJC QaD1 QaGP Qav2.
Lemma YgHd {F}(s t:state 64 F)data count dest hp out n:mapped s ->
Yo s hp ->w2n hp<=w2n Yy ->eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->
n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(discard "merkleize_progressive"[data;count;dest],s)=(None,t) ->Yakk s t hp out.
Proof.
intros M H Fit O Nw Bound Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s data);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "merkleize_progressive")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_merkleize_progressive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Ykip en z hp out n rv M H Fit _ _ Bound Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition YfxS:=discard "merkleize_progressive"[loc "roots";loc "n";loc "out"].
Definition YjIj:=discard "mix_in_length"[loc "out";loc "len";loc "out"].
Definition Yag7 {F}(s t:state 64 F) (hp scratch out:word 64):=forall a,
w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Theorem Yh1V {F}(s t:state 64 F)hp scratch out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_htr_plist_chunks,s)=(Some(panSem.Return ret),t) ->Yag7 s t hp scratch out.
Proof.
intros M H Fit Sc ScratchFit O Nw Bound Room E.
destruct(YaB YfxS _ _ _ _ eq_refl E)as(u & Build & Tail).
destruct(YaB YjIj _ _ _ _ eq_refl Tail)as(v & Mix & R).
pose proof(YgHd s u(loc "roots")(loc "n")(loc "out")hp out n M H Fit O Nw Bound Room Build)as W.
pose proof(proj1(YxW _ _ _ _ Build))as Lu.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite Lu;exact O).
assert(Su:FLOOKUP(globals u)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ destruct length_path_checks as(_ & Entries & _);rewrite(Yao _ _ Entries(YfxS,s)(proj1 M)eq_refl _ _ Build);exact Sc. }
destruct(YbI _ _ _ _ _ Mix Logic.I)as(args & pc & ls & sh & rv & last & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval u)[loc "out";loc "len";loc "out"]=Some args)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval u(loc "out")=Some(ValWord out))in Ou;rewrite Ou in Args;destruct(eval u(loc "len"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_mix_in_length,One)))by(vm_compute;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Build)(proj1 M))as Cu;unfold lookup_code in L;rewrite Cu,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YgpN en last scratch out rv Cu Su ltac:(unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ScratchFit Room Run)as Wm end.
intros a Old S D;rewrite(YoG _ _ _ R);change(memory last a=memory s a);exact(eq_trans(Wm a S D)(W a Old D)).
Qed.
End Qat5.

Module QaDH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QaHk QayH.
Import QaHQ Qaqf.
Import QaJC QaD1 QaGP Qav2.
Import Qat5 QcBY QcpJ Qavp QaKu.
Lemma Ydna {F}(s t:state 64 F)data count len dest hp scratch out n:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_plist_chunks"[data;count;len;dest],s)=(None,t) ->Yag7 s t hp scratch out.
Proof.
intros M H Fit Sc O Nw Cap Safe Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s len);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_htr_plist_chunks,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yh1V en z hp scratch out n rv M H Fit Sc Safe _ _ Cap Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition YgHf:=discard "htr_plist_chunks"[Ya62 0;Ya62 1;loc "n";loc "out"].
Theorem Ykij {F}(s t:state 64 F)hp scratch out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_htr_pbytes,s)=(Some(panSem.Return ret),t) ->Yag7 s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E.
destruct(Ygnx s t(Seq YgHf release_return)hp out n ret M H Fit Nw O Cap E)
as(b & fin & next & Mb & Range & Hn & Count & Ob & _ & Sb & Tmp & Body & End).
destruct(YaB YgHf _ _ _ _ eq_refl Body)as(u & ListRun & Rest).
destruct(YaB Y8P _ _ _ _ eq_refl Rest)as(z & Rel & R).
pose proof(Ydna b u(Ya62 0)(Ya62 1)(loc "n")(loc "out")next scratch out((n+31)/32)Mb Hn(proj2 Range)
(eq_trans Sb Sc)Ob Count ltac:(change(2^32)with 4294967296 in Cap|-*;lia)Safe Room ListRun)as W.
intros a Old S D;rewrite End,(YoG _ _ _ R);change(memory z a=memory s a);rewrite(YaQ2 u z(eq_trans(evaluate_code_invariant _ _ _ _ ListRun)(proj1 Mb))Rel).
rewrite(W a ltac:(lia)S D);apply Tmp;left;exact Old.
Qed.
End QaDH.

Module QaSi.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Definition YbjM:=Yh guestFn_htr_request_list.
Definition Yexy:=discard "htr_plist_chunks"[loc "roots";loc "n";loc "n";loc "out"].
Definition YgTt:=Seq request_hash_loop(Seq Yexy release_return).
Definition YeZ8(p:prog 64):=match p with While _(Seq h _)=>Ydx2 h
|_=>invokes_name(strlit "htr_plist_chunks")p end.
Example request_list_writers:forallb(YaE YeZ8 Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkIV {F}(s t:state 64 F)hp scratch out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(YbjM,s)=(Some(panSem.Return ret),t) ->Yag7 s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E.
destruct(Yktt s t(Dec(strlit "i")One(panLang.Const(n2w 0))YgTt)hp out n ret M H Fit O Nw Cap E)
as(b & fin & Site & Roots & Ob & Nb & Space & Before & Decl & End).
change(reached YbjM s(Dec(strlit "i")One(panLang.Const(n2w 0))YgTt)b)in Site.
destruct(YaAC _ _ _ _ YbjM s b fin ret Site Decl)as(v & f & Zero & Inside & Body & End2).
injection Zero as <-;lazymatch type of Body with evaluate(_,?st)=_=>set(c:=st)in * end.
destruct(Qav.Ydl request_hash_loop _ _ _ _(fun x z v X=>YfQ request_hash_loop eq_refl x z _ X)Body)as(u & Loop & Tail).
destruct(YaB Yexy _ _ _ _ eq_refl Tail)as(y & Hash & Close).
destruct(YaB Y8P _ _ _ _ eq_refl Close)as(z & Release & Done).
assert(At:reached YbjM s request_hash_loop c)by(eapply reached_child;[exact Inside|apply seq_left_run]).
assert(Final:reached YbjM s Yexy u)by(eapply reached_child;[eapply reached_child;[exact Inside|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(Rc:Ya c(strlit "roots")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Roots).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nb).
assert(Oc:Ya c(strlit "out")out)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ob).
pose proof(YhS(strlit "out")request_hash_loop 0 eq_refl c out Oc)as Ou;
pose proof(YhS(strlit "n")request_hash_loop 0 eq_refl c(n2w n)Nc)as Nu;rewrite Loop,(proj1 WORD_ADD_0)in Ou,Nu.
destruct length_path_checks as(_ & K & _);pose proof(proj2(Yam _ _ K YbjM s _ _(proj1 M)eq_refl Final))as Key.
intros a Old Sep D;assert(Floor:YaG(w2n a+8)(globals s))by(exists hp;split;[exact H|lia]).
assert(Floors:forall p st,reached YbjM s p st ->YeZ8 p=true ->YaG(w2n a+8)(globals st)).
{ intros p st Path Mark;refine(Ym0 YbjM s _(proj1 M)_ YeZ8 request_list_writers eq_refl eq_refl Floor p st Path Mark).
intros q y0 args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)YbjM s q y0(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
pose proof(Yjhq c u hp n a(path_mapped _ _ _ _ M At)(Floors _ _ At eq_refl)Cap Rc(YaS _ _ _)Nc ltac:(lia)Old Loop)as W.
destruct(Floors _ _ Final eq_refl)as(next & Hn & Low & Hi).
pose proof(Ydna u y(loc "roots")(loc "n")(loc "n")(loc "out")next scratch out n(path_mapped _ _ _ _ M Final)Hn Hi(eq_trans Key Sc)Ou Nu Cap Safe Room Hash a Low Sep D)as V.
rewrite End,End2,(YoG _ _ _ Done);change(memory z a=memory s a);
rewrite(YaQ2 y z(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(YN _ _(proj1 M)_ _ Final))Release),V,W;change(memory b a=memory s a);rewrite Before;reflexivity.
Qed.
End QaSi.

Module QcTj.
Import Base.
Import words.
Import lemmas.
Import QaBR.
Open Scope N_scope.

Import Q8R.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r :=
exists hi,q=hi*2^i /\ a/2^i=d*hi+r /\ r<d.
Lemma division_initial a : a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r : prefix_division a(N.succ j)q r ->
let v:=YagM a j r in
if v <? d then prefix_division a j q v
else prefix_division a j(N.lor q(2^j)) (v-d).
Proof.
intros(hi & -> & Prefix & Small)v.
pose proof(YeSu a j)as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v)by(unfold v,YagM;nia).
pose proof(N.mod_lt(a/2^j)2 ltac:(discriminate))as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v d)as[Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor(hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace(hi*(2*2^j))with((2*hi)*2^j)by ring.
replace(2^j)with(1*2^j)at 2 by ring.
rewrite <-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change(N.lor(2*hi)1*2^j=(2*hi+1)*2^j).
replace(2*hi)with(hi*2)by ring;change(N.lor(hi*2^1)1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change(2^1)with 2;ring. }
exists(2*hi+1);repeat split;try assumption;unfold v,YagM in *;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d /\r=a mod d.
Proof.
intros(hi & Q & A & R);change(2^0)with 1 in *;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End QcTj.

Module QdiH.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qjl Q8R QT QU Qwi QarD QbN QN QaBR QAq.
Open Scope N_scope.

Import QbBY QaY QaC.
Local Opaque evaluate.
Import QcTj.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=192.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,
Ya s(strlit "a")a /\Ya s(strlit "b") (n2w d) /\
Ya s(strlit "i")iw /\Ya s(strlit "q")q /\Ya s(strlit "r")r /\
w2n iw=i /\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in *;cbn[set_var set_locals locals]in *;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma division_iteration {F} (s t:state 64 F)a j :
j<64 -> division_state s a(N.succ j) ->evaluate(YaND,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw & q & r & A & B & I & Q & R & Index & Inv)Run.
destruct(Ya3 _ _ _ _ Run)as(u & Dec & Tail).
destruct(YcU _ _ _ _ Dec)as(iv & V & ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as <-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in *.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya3 _ _ _ _ Tail)as(z & Shift & Branch).
destruct(YcU _ _ _ _ Shift)as(rv & V & ->).
assert(Low:w2n r<d)by(destruct Inv as(? & _ & _ & L);exact L).
change(eval u Ya9z=Some rv)in V.
rewrite(Yg6H u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as <-;set(v:=YagM(w2n a)j(w2n r))in *.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in *.
assert(Fit:v<dimword 64)by(unfold v,YagM;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Ybxl,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Ybxl evaluate_body eval QAq.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as <-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya3 _ _ _ _ Branch)as(y & Sub & Write).
destruct(YcU _ _ _ _ Sub)as(rv & V & ->).
cbn[eval QAq.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as <-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in *.
destruct(YcU _ _ _ _ Write)as(val & V & ->).
change(eval y YbiU=Some val)in V.
rewrite(YdWA y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as <-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Ya6N;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.

End FixedWidth.
End QdiH.

Module QaSV.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qjl Q8R QT QU Qwi QarD QbN QN QaBR QAq.
Open Scope N_scope.

Import QbBY QaY QaC.
Import Qcps Qhj QaX.
Local Opaque evaluate.
Import Qaaq QcTj QdiH.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=192.
Lemma division_loop_exit {F} (s t:state 64 F)a i:
i<=64 ->division_state d s a i ->evaluate(YacE,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw & q & r & A & B & I & Q & R & Index & D).
rewrite evaluate_eqn in E;cbn[YacE evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[YaUg eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(YaND,dec_clock s))as[res u]eqn:Body.
destruct(YcHT YaND eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite <-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as <-;exists iw,q,r;repeat split;assumption || reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in *;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->
evaluate(YarA,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0 & t1 & Init & B1 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0 & t2 & Init & B2 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0 & t3 & Init & B3 & _);injection Init as <-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq YacE YbwE,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(YacE,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YK8(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)YacE eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw & q & r & _ & _ & _ & Q & R & _ & D).
destruct(division_answer d _ _ _ D)as(Qu & Re).
rewrite evaluate_eqn in B3;cbn[YbwE evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as <- _|discriminate].
unfold quotient_result;rewrite <-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.

Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->
evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yauo,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yauo Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=
Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn YaRL s)in E.
change YaRL with(If(Cmp Lower(local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with
|(None,u)=>evaluate(YarA,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as <- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with
|(None,u)=>evaluate(YarA,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.

End FixedWidth.
End QaSV.

Module QaHl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Definition Yg9J(p:prog 64):=match p with Seq g _=>g|_=>panLang.Skip end.
Definition Ylic(p:prog 64):=match p with Seq _ q=>q|_=>panLang.Skip end.
Lemma YfHM {F}(s t:state 64 F)g arg:evaluate(If g(discard "ssz_fail"[arg])panLang.Skip,s)=(None,t) ->locals t=locals s.
Proof. intro E;destruct(YbfW _ _ _ _ _ E)as[Call|Skip];[exact(proj1(YxW _ _ _ _ Call))|rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as <-;reflexivity]. Qed.
Theorem YdvM {F}(s t:state 64 F)bytes stride ret:
code s=Yi ->Ya s(strlit "len")bytes ->Ya s(strlit "sz")(n2w stride) ->0<stride<=192 ->
evaluate(Yh guestFn_ssz_fixed_list_count,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(w2n bytes/stride)).
Proof.
intros C Len Size Width E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Size,Len in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(guest_divide_fixed_width stride Width en z bytes val eq_refl eq_refl Body)as -> end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(YaB(Yg9J Yet2)_ _ _ _ eq_refl Tail)as(u & G1 & Suffix).
destruct(YaB(Yg9J(Ylic Yet2))_ _ _ _ eq_refl Suffix)as(y & G2 & End).
assert(L:locals y=locals b)by(exact(eq_trans(YfHM u y _ _ G2)(YfHM b u _ _ G1))).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End.
unfold b in End;cbn[set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End.
change((if size_of_sh_with_ctxt(structs y)One<=?32 then(Some(panSem.Return(ValWord(n2w(w2n bytes/stride):word 64))),empty_locals y)else(Some Error,y))=(Some(panSem.Return ret),last))in End;destruct(_<=?_)in End;[injection End as <- _;reflexivity|discriminate].
Qed.
End QaHl.

Module QaUj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Definition Yc2D:exp 64:=Op Sub[indexed_address(strlit "offs")(strlit "i")8;panLang.Const(n2w 8)].
Lemma YhZo {F}(s t:state 64 F)offs j:
code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "i")(n2w(j+1)) ->j<1073741824 ->
evaluate(Y3U,s)=(None,t) ->exists prev cur,
memory s(Ygh offs(n2w j)8)=panSem.Word prev /\memory s(Ygh offs(n2w(j+1))8)=panSem.Word cur /\w2n prev<=w2n cur.
Proof.
intros C O I Small E;change(evaluate(Dec(strlit "o")One(panLang.Load One(indexed_address(strlit "offs")(strlit "i")8))(Seq(If Ycxc(discard "ssz_fail"[panLang.Const(n2w 10)])panLang.Skip)YfoL),s)=(None,t))in E.
destruct(YdH _ _ _ _ _ _ E)as(v & last & Read & Run & _);destruct(Yhm _ _ _ Read)as(cur & ->).
destruct(Ya3 _ _ _ _ Run)as(u & Gate & Rest);set(en:=set_var(strlit "o")(ValWord cur)s)in *.
pose proof(YbKE en u Ycxc(n2w 10)C Gate)as Pass.
rewrite evaluate_eqn in Gate;cbn[evaluate_body]in Gate;rewrite Pass in Gate;change(evaluate(panLang.Skip,en)=(None,u))in Gate;
rewrite evaluate_eqn in Gate;cbn[evaluate_body]in Gate;injection Gate as <-.
destruct(Ya3 _ _ _ _ Rest)as(y & Guard & Bump).
assert(Id:Ya en(strlit "i")(n2w(j+1)))by(apply Yav;[discriminate|exact I]).
assert(Base:Ya en(strlit "offs")offs)by(apply Yav;[discriminate|exact O]).
assert(Positive:eval en(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 1))).
{ cbn[loc eval];rewrite Id;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs;change(Zs(n2w 0:word 64))with 0%Z;unfold Zs;
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);change(INT_MIN 64)with 9223372036854775808;
destruct(N.leb_spec 9223372036854775808(j+1));[lia|];destruct(Z.ltb_spec 0(Z.of_N(j+1)));[reflexivity|lia]. }
change(evaluate(If(Cmp Less(panLang.Const(n2w 0))(loc "i"))(If(Cmp Lower(loc "o")(panLang.Load One Yc2D))
(discard "ssz_fail"[panLang.Const(n2w 11)])panLang.Skip)panLang.Skip,en)=(None,y))in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Positive in Guard.
pose proof(YbKE en y _(n2w 11)C Guard)as Good.
assert(Cur:Ya en(strlit "o")cur)by apply YaS.
change(match eval en(loc "o"),eval en(panLang.Load One Yc2D)with
|Some(Val(Word x)),Some(Val(Word z))=>Some(ValWord(if(x<+z)%w then(n2w 1:word 64)else n2w 0))|_,_=>None end=Some(ValWord(n2w 0)))in Good.
change(eval en(loc "o")=Some(ValWord cur))in Cur;rewrite Cur in Good.
destruct(eval en(panLang.Load One Yc2D))as[[[prev]| | ]|]eqn:P;try discriminate Good.
cbn[ValWord]in Good.
rewrite word_lo_w2n in Good;destruct(N.ltb_spec(w2n cur)(w2n prev));[discriminate Good|].
assert(Addr:eval en Yc2D=Some(ValWord(Ygh offs(n2w j)8))).
{ unfold Yc2D;cbn[eval extra.OPT_MMAP];fold(eval en(indexed_address(strlit "offs")(strlit "i")8)).
rewrite(Yud _ _ _ _ _ _ Base Id);change(Some(ValWord(Ygh offs(n2w(j+1))8-n2w 8)%w)=Some(ValWord(Ygh offs(n2w j)8)));unfold Ygh;rewrite <-word_add_n2w;do 2 f_equal;stack_removeProof.wring. }
exists prev,cur;split;[exact(Ym5 en _ _ _ Addr P)|split;[exact(Ym5 s _ _ _(Yud _ _ _ _ _ _ O I)Read)|lia]].
Qed.
End QaUj.

Module QaJD.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Definition Ygve {F}(s:state 64 F)offs k:=exists prev cur,
memory s(Ygh offs(n2w k)8)=panSem.Word prev /\memory s(Ygh offs(n2w(k+1))8)=panSem.Word cur /\w2n prev<=w2n cur.
Theorem YjQf {F} offs fixed len n k:forall j(s t:state 64 F),code s=Yi ->
Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->
Ya s(strlit "i")(n2w j) ->j<=k+1<n ->n<1073741824 ->evaluate(YaTQ,s)=(None,t) ->Ygve s offs k.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s -> t C O Fix L N I Bounds Small Run.
unfold YaTQ in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ygto s j n I N ltac:(lia)Small),(proj2(N.ltb_lt j n)ltac:(lia))in Run.
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y3U,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(Ywh Y3U eq_refl _ _ _ Row)as Flow;destruct r;try discriminate Run;contradiction. }
destruct(N.eq_dec j(k+1))as[->|Later];[exact(YhZo(dec_clock s)u offs k C O I ltac:(lia)Row)|].
assert(Stay:forall key,QaP.framed key Y3U=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)by(intros key Q;exact(QaP.Ybl _ _ Q _ _ _ Row Logic.I)).
assert(Id:Ya u(strlit "i")(n2w(j+1)))by(pose proof(YhS(strlit "i")Y3U 1 eq_refl(dec_clock s)_ I)as Inc;rewrite Row,word_add_n2w in Inc;exact Inc).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)).
assert(Transfer:forall key w,QaP.framed key Y3U=true ->Ya s key w ->Ya u key w)by(intros key w Frame;unfold Ya;rewrite(Stay key Frame);auto).
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t Cu(Transfer(strlit "offs")_ eq_refl O) (Transfer(strlit "fixed")_ eq_refl Fix) (Transfer(strlit "len")_ eq_refl L) (Transfer(strlit "n")_ eq_refl N)Id ltac:(lia)Small Run)as(prev & cur & Prev & Cur & Order).
pose proof(Ydf _(YbP 3)Y3U eq_refl(dec_clock s)u _ C Row)as D;exists prev,cur;rewrite <-(f_equal fst D:memory u=memory s);auto.
Qed.
Theorem YcpR {F}(s t:state 64 F)offs fixed len n k ret:code s=Yi ->
Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->k+1<n ->n<1073741824 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->Ygve s offs k.
Proof.
intros C O Fix L N K Small E.
assert(NZ:(n2w n:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0)in Eq;lia).
change(evaluate(Seq YaXo(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YaTQ Ybu9)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(YaXo,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval loc];rewrite N;cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & Init & Run & _).
set(en:=set_var(strlit "i")v s)in Run.
assert(No:@Yabt F(fun _=>False)YaTQ)by(apply YaSJ;intros a b w R;exact(Ywh Y3U eq_refl _ _ _ R)).
destruct(Ydl _ _ _ _ _ No Run)as(u & Loop & Tail).
injection Init as <-.
assert(Pass:forall key w,key<>strlit "i" ->Ya s key w ->Ya(set_var(strlit "i")(ValWord(n2w 0))s)key w)by(intros key w Ne H;apply Yav;congruence).
exact(YjQf offs fixed len n k 0 en u C(Pass(strlit "offs")offs ltac:(discriminate)O) (Pass(strlit "fixed")fixed ltac:(discriminate)Fix) (Pass(strlit "len")len ltac:(discriminate)L) (Pass(strlit "n") (n2w n)ltac:(discriminate)N)ltac:(apply YaS)ltac:(lia)Small Loop).
Qed.
End QaJD.

Module QaWB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF QaHl.
Import Qkk QaF QaQW.
Definition request_keys:list(string*string):=[("o0","n0");("o1","n1");("o2","n2");("o3","n3");("o4","n4")].
Fixpoint emit_request_rows off(keys:list(string*string)):prog 64:=match keys with
|[]=>panLang.Return(loc "rq")
|(o,n)::xs=>Seq(panLang.Store(increment(strlit "rq")(n2w off))(Y2D "p" o))
(Seq(panLang.Store(increment(strlit "rq")(n2w(off+8)))(loc n))(emit_request_rows(off+16)xs))end.
Definition YeBA:=match find_binding(strlit "n4")(Yh guestFn_decode_requests)with
|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example installed_request_rows:YeBA=emit_request_rows 0 request_keys.
Proof. reflexivity. Qed.
Fixpoint request_rows_layout(mem:word 64->word_lab 64)rq base off(keys:list(string*string)) (v:string->word 64):Prop:=
match keys with[]=>True|(o,n)::xs=>mem(rq+n2w off)%w=panSem.Word(base+v o)%w /\
mem(rq+n2w(off+8))%w=panSem.Word(v n) /\request_rows_layout mem rq base(off+16)xs v end.
Lemma YizL {F} keys:forall off(s t:state 64 F)rq base v ret,
Ya s(strlit "rq")rq ->Ya s(strlit "p")base ->
(forall o n,In(o,n)keys ->Ya s(strlit o)(v o) /\Ya s(strlit n)(v n)) ->
w2n rq+off+16*N.of_nat(List.length keys)<dimword 64 ->
evaluate(emit_request_rows off keys,s)=(Some(panSem.Return ret),t) ->
ret=ValWord rq /\request_rows_layout(memory t)rq base off keys v /\
forall a,w2n a<w2n rq+off ->memory t a=memory s a.
Proof.
induction keys as[|[o n]rest IH];intros off s t rq base v ret R P Values Fit Run.
- rewrite evaluate_eqn in Run;cbn[emit_request_rows loc evaluate_body eval]in Run;rewrite R in Run;destruct(_<=?_)in Run;[injection Run as <- <-;repeat split;auto|discriminate].
- destruct(YcM _ _ _ _ _ _ Run)as(u & Ptr & Tail);destruct(YcM _ _ _ _ _ _ Tail)as(z & Count & Rest).
destruct(Values o n(or_introl eq_refl))as(O & Nw).
pose proof(proj1(Ybi _ _ _ _ Ptr))as L1;pose proof(proj1(Ybi _ _ _ _ Count))as L2.
assert(Ru:Ya u(strlit "rq")rq)by(unfold Ya;rewrite L1;exact R).
assert(Nu:Ya u(strlit n)(v n))by(unfold Ya;rewrite L1;exact Nw).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ R) (Y0D s "p" o base(v o)P O)Ptr)as(_ & A & Other1).
destruct(YbE u z _(loc n)_(v n) (Ybc _ _ _ _ Ru)Nu Count)as(_ & B & Other2).
cbn[List.length]in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+16)z t rq base v ret ltac:(unfold Ya;rewrite L2,L1;exact R)ltac:(unfold Ya;rewrite L2,L1;exact P)
ltac:(intros x y InTail;unfold Ya;rewrite L2,L1;apply Values;right;exact InTail)ltac:(lia)Rest)as(Ret & Layout & Prior).
assert(X:w2n(rq+n2w off)%w=w2n rq+off)by(apply Yq;lia).
assert(Y:w2n(rq+n2w(off+8))%w=w2n rq+(off+8))by(apply Yq;lia).
assert(D:(rq+n2w off)%w<>(rq+n2w(off+8))%w)by(intro Eq;apply(f_equal w2n)in Eq;lia).
split;[exact Ret|];split.
+ cbn[request_rows_layout];rewrite !Prior by lia;rewrite Other2 by exact D;auto.
+ intros a Lt;rewrite Prior by lia;rewrite Other2,Other1 by(intro Eq;apply(f_equal w2n)in Eq;lia);reflexivity.
Qed.
End QaWB.

Module QaXF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Record count_binding:={lower_key:string;upper_key:string;count_key:string;record_width:N}.
Definition Yc5B:=[Build_count_binding "o0" "o1" "n0" 192;Build_count_binding "o1" "o2" "n1" 76;
Build_count_binding "o2" "o3" "n2" 116;Build_count_binding "o3" "o4" "n3" 184;Build_count_binding "o4" "len" "n4" 68].
Definition YeBM op:exp 64:=Op Sub[loc(upper_key op);loc(lower_key op)].
Definition YhJL op tail:=DecCall(strlit(count_key op))One(strlit "ssz_fixed_list_count")
[YeBM op;panLang.Const(n2w(record_width op));panLang.Const(n2w 9223372036854775807)]tail.
Fixpoint bind_counts ops tail:=match ops with[]=>tail|op::xs=>YhJL op(bind_counts xs tail)end.
Definition YdRS:=match find_binding(strlit "n0")(Yh guestFn_decode_requests)with Some p=>p|None=>panLang.Skip end.
Example installed_request_counts:YdRS=bind_counts Yc5B YeBA.
Proof. reflexivity. Qed.
Definition YbpM {F}(s:state 64 F)ready(v:string->word 64):=forall key,In key ready ->Ya s(strlit key)(v key).
Definition count_value(v:string->word 64)op:word 64:=n2w(w2n(v(upper_key op)-v(lower_key op))%w/record_width op).
Fixpoint count_checks ready(v:string->word 64)ops:Prop:=match ops with[]=>True|op::xs=>
In(lower_key op)ready /\In(upper_key op)ready /\0<record_width op<=192 /\v(count_key op)=count_value v op /\
count_checks(count_key op::ready)v xs end.
Fixpoint bound_keys ready ops:=match ops with[]=>ready|op::xs=>bound_keys(count_key op::ready)xs end.
Theorem YhNR {F} ops:forall ready v tail(s t:state 64 F)ret,
code s=Yi ->YbpM s ready v ->count_checks ready v ops ->
evaluate(bind_counts ops tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),code b=Yi /\YbpM b(bound_keys ready ops)v /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
induction ops as[|op xs IH];intros ready v tail s t ret C Locals Tests E.
- exists s,t;auto.
- destruct Tests as(Lo & Hi & Width & Ans & Next).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(V:eval s(YeBM op)=Some(ValWord(v(upper_key op)-v(lower_key op))%w)).
{ cbn[YeBM loc eval extra.OPT_MMAP];rewrite(Locals _ Hi),(Locals _ Lo);reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YdvM en z _(record_width op)val C eq_refl eq_refl Width Call)as A end.
change(val=ValWord(count_value v op))in A;rewrite <-Ans in A;subst val.
lazymatch type of Run with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(L:YbpM b(count_key op::ready)v).
{ intros key[<-|K];[apply YaS|];destruct(decide(key=count_key op))as[->|Ne];[apply YaS|].
apply Yav;[intro Eq;injection Eq;congruence|exact(Locals _ K)]. }
exact(IH _ _ _ b last ret(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)L Next Run).
Qed.
End QaXF.

Module QaYw.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Definition Yctz:list string:=["rq";"p";"len";"o0";"o1";"o2";"o3";"o4"].
Definition YbpO(v:string->word 64)k:=match List.find(fun op=>bool_decide(k=count_key op))Yc5B with
|Some op=>count_value v op|None=>v k end.
Lemma Yibd v:count_checks Yctz(YbpO v)Yc5B.
Proof. cbn[count_checks Yc5B];repeat split;try reflexivity;try(cbn[Yctz lower_key upper_key count_key List.In];tauto);try(cbn[record_width];lia). Qed.
Lemma YkMC v k:In k Yctz ->YbpO v k=v k.
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];reflexivity. Qed.
Theorem Yjhs {F}(s t:state 64 F)v ret:
code s=Yi ->YbpM s Yctz v ->w2n(v "rq")+80<dimword 64 ->
evaluate(YdRS,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(v "rq") /\request_rows_layout(memory t)(v "rq")(v "p")0 request_keys(YbpO v).
Proof.
intros C L Room E;rewrite installed_request_counts in E.
destruct(YhNR Yc5B Yctz(YbpO v)YeBA s t ret C
ltac:(intros key K;rewrite(YkMC v key K);exact(L key K)) (Yibd v)E)
as(b & fin & _ & Loc & Stores & Mem);rewrite installed_request_rows in Stores.
assert(R:Ya b(strlit "rq")(v "rq"))by(apply(Loc "rq");cbn;tauto).
assert(P:Ya b(strlit "p")(v "p"))by(apply(Loc "p");cbn;tauto).
assert(Fields:forall o n,In(o,n)request_keys ->Ya b(strlit o)(YbpO v o) /\Ya b(strlit n)(YbpO v n)).
{ intros o n Member;destruct Member as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;split;apply Loc;cbn;tauto. }
destruct(YizL request_keys 0 b fin(v "rq") (v "p") (YbpO v)ret R P Fields
ltac:(change(w2n(v "rq")+0+80<dimword 64);lia)Stores)as(Answer & Table & _);rewrite <-Mem;exact(conj Answer Table).
Qed.
Lemma YcMx mem rq base off keys v:request_rows_layout mem rq base off keys v ->
forall k o n,List.nth_error keys k=Some(o,n) ->
mem(rq+n2w(off+16*N.of_nat k+8))%w=panSem.Word(v n).
Proof.
revert off;induction keys as[|[o0 n0]tail IH];intros off Table[|k]o n At;try discriminate At.
- injection At as <- <-;replace(off+16*N.of_nat O+8)with(off+8)by(change(N.of_nat O)with 0;lia);exact(proj1(proj2 Table)).
- rewrite Nat2N.inj_succ;replace(off+16*N.succ(N.of_nat k)+8)with(off+16+16*N.of_nat k+8)by lia;
exact(IH _(proj2(proj2 Table))_ _ _ At).
Qed.
End QaYw.

Module QaNN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Definition YcZs:list(string*N):=[("o0",0);("o1",8);("o2",16);("o3",24);("o4",32)].
Definition scratch_field off:exp 64:=if off=?0 then Var Global(strlit "ssz_offs")else
Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w off)].
Fixpoint bind_request_offsets rows tail:prog 64:=match rows with[]=>tail|(k,off)::xs=>
Dec(strlit k)One(panLang.Load One(scratch_field off))(bind_request_offsets xs tail)end.
Example installed_offset_bindings:Yc5G=bind_request_offsets YcZs YdRS.
Proof. reflexivity. Qed.
Lemma Ye5m {F}(s:state 64 F)scratch off:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
eval s(scratch_field off)=Some(ValWord(scratch+n2w off)%w).
Proof. intro G;unfold scratch_field;destruct(N.eqb_spec off 0)as[->|Ne].
- rewrite(proj1 WORD_ADD_0);exact G.
- cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Fixpoint offset_keys ready(rows:list(string*N)):=match rows with[]=>ready|(k,_)::xs=>offset_keys(k::ready)xs end.
Lemma YhJS {F} rows:forall ready v tail(s t:state 64 F)scratch ret,
code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->YbpM s ready v ->
(forall k off,In(k,off)rows ->memory s(scratch+n2w off)%w=panSem.Word(v k)) ->
evaluate(bind_request_offsets rows tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),code b=Yi /\YbpM b(offset_keys ready rows)v /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
induction rows as[|[k off]xs IH];intros ready v tail s t scratch ret C G L Cells E.
- exists s,t;auto.
- destruct(returned_decl _ _ _ _ _ _ _ E)as(val & z & Read & Tail & ->).
destruct(Yhm _ _ _ Read)as(w & ->);pose proof(Ym5 _ _ _ _(Ye5m s scratch off G)Read)as Cell.
rewrite(Cells k off(or_introl eq_refl))in Cell;injection Cell as <-.
set(b:=set_var(strlit k)(ValWord(v k))s).
assert(Lb:YbpM b(k::ready)v).
{ intros key[<-|K];[apply YaS|];destruct(decide(key=k))as[->|Ne];[apply YaS|apply Yav;[intro Eq;injection Eq;congruence|exact(L _ K)]]. }
exact(IH(k::ready)v tail b z scratch ret C G Lb(fun name d InTail=>Cells name d(or_intror InTail))Tail).
Qed.
Theorem YkOF {F}(s t:state 64 F)scratch v ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->YbpM s["rq";"p";"len"]v ->
(forall k off,In(k,off)YcZs ->memory s(scratch+n2w off)%w=panSem.Word(v k)) ->w2n(v "rq")+80<dimword 64 ->
evaluate(Yc5G,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(v "rq") /\request_rows_layout(memory t)(v "rq")(v "p")0 request_keys(YbpO v).
Proof.
intros C G L Cells Room E;rewrite installed_offset_bindings in E.
destruct(YhJS YcZs["rq";"p";"len"]v YdRS s t scratch ret C G L Cells E)as(b & fin & Cb & Vars & Body & End).
rewrite <-End;refine(Yjhs b fin v ret Cb _ Room Body).
intros k M;apply Vars;cbn[offset_keys YcZs Yctz List.In]in *;tauto.
Qed.
End QaNN.

Module QaZH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF QaHl.
Definition YbOg:list N:=[192;76;116;184;68].
Definition YgTr {F}(s:state 64 F)offs(len:word 64)k lo hi:=
memory s(Ygh offs(n2w k)8)=panSem.Word lo /\
(if k=?4 then hi=len else memory s(Ygh offs(n2w(k+1))8)=panSem.Word hi).
Theorem YlHd {F}(s t:state 64 F)offs len ret:
code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")(n2w 20) ->Ya s(strlit "len")len ->
Ya s(strlit "n")(n2w 5) ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->
forall k,k<5 ->exists lo hi,YgTr s offs len k lo hi /\w2n lo<=w2n hi<=w2n len /\
w2n(hi-lo)%w=w2n hi-w2n lo.
Proof.
intros C O X L N E k K.
destruct(Yb1H s t offs(n2w 20)len 5 k ret C O X L N K ltac:(lia)E)as(lo & Read & Lo).
destruct(N.eqb_spec k 4)as[->|NE].
- exists lo,len;split;[exact(conj Read eq_refl)|split;[lia|apply word_sub_w2n,WORD_LS;lia]].
- destruct(YcpR s t offs(n2w 20)len 5 k ret C O X L N ltac:(lia)ltac:(lia)E)as(prev & hi & P & H & Ordered).
rewrite Read in P;injection P as <-.
destruct(Yb1H s t offs(n2w 20)len 5(k+1)ret C O X L N ltac:(lia)ltac:(lia)E)as(last & R & Range);rewrite H in R;injection R as <-.
exists lo,hi;split;[unfold YgTr;rewrite(proj2(N.eqb_neq k 4)NE);auto|split;[lia|apply word_sub_w2n,WORD_LS;lia]].
Qed.
End QaZH.

Module QaZI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Definition Yatf(mem:word 64->word_lab 64)(scratch:word 64)k:=match mem(Ygh scratch(n2w k)8)with panSem.Word w=>w end.
Definition YeZ7 mem scratch(rq base len:word 64)(key:string):word 64:=
if bool_decide(key="rq")then rq else if bool_decide(key="p")then base else if bool_decide(key="len")then len else
if bool_decide(key="o0")then Yatf mem scratch 0 else if bool_decide(key="o1")then Yatf mem scratch 1 else
if bool_decide(key="o2")then Yatf mem scratch 2 else if bool_decide(key="o3")then Yatf mem scratch 3 else Yatf mem scratch 4.
Definition YddY(mem:word 64->word_lab 64)scratch(len:word 64):=forall k,k<5 ->
let lo:=Yatf mem scratch k in let hi:=if k=?4 then len else Yatf mem scratch(k+1)in
mem(Ygh scratch(n2w k)8)=panSem.Word lo /\w2n lo<=w2n hi<=w2n len.
Lemma Yh0l {F}(s t:state 64 F)scratch len ret:code s=Yi ->
Ya s(strlit "offs")scratch ->Ya s(strlit "fixed")(n2w 20) ->Ya s(strlit "len")len ->
Ya s(strlit "n")(n2w 5) ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->YddY(memory s)scratch len.
Proof.
intros C O X L N E k K;destruct(YlHd s t scratch len ret C O X L N E k K)as(lo & hi & (Read & Last) & Range & _).
unfold Yatf;rewrite Read;destruct(k=?4);[rewrite Last in Range|rewrite Last];auto.
Qed.
Lemma YlRv mem scratch rq base len:YddY mem scratch len ->
forall k off,In(k,off)YcZs ->mem(scratch+n2w off)%w=panSem.Word(YeZ7 mem scratch rq base len k).
Proof. intros Valid key off H;destruct H as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-.
- exact(proj1(Valid 0 ltac:(lia))).
- exact(proj1(Valid 1 ltac:(lia))).
- exact(proj1(Valid 2 ltac:(lia))).
- exact(proj1(Valid 3 ltac:(lia))).
- exact(proj1(Valid 4 ltac:(lia))).
Qed.
Definition YaiR(mem:word 64->word_lab 64)(rq:word 64):=forall k width,
List.nth_error YbOg k=Some width ->exists n,mem(rq+n2w(16*N.of_nat k+8))%w=panSem.Word(n2w n) /\n<=2^32/width.
Lemma Yc5F(lo hi len:word 64)width:w2n lo<=w2n hi<=w2n len ->w2n len<=2^32 ->
w2n(hi-lo)%w/width<=2^32/width.
Proof. intros B C;rewrite word_sub_w2n by(apply WORD_LS;lia);apply N.Div0.div_le_mono;lia. Qed.
Lemma YjqC mem scratch rq base len final:YddY mem scratch len ->w2n len<=2^32 ->
request_rows_layout final rq base 0 request_keys(YbpO(YeZ7 mem scratch rq base len)) ->YaiR final rq.
Proof.
intros Valid Cap Table[|[|[|[|[|k]]]]]width W;try(destruct k;discriminate W);injection W as <-.
- pose proof(YcMx final rq base 0 request_keys _ Table 0%nat "o0" "n0" eq_refl)as Cell.
exists(w2n(Yatf mem scratch 1-Yatf mem scratch 0)%w/192);split;[exact Cell|exact(Yc5F _ _ len 192(proj2(Valid 0 ltac:(lia)))Cap)].
- pose proof(YcMx final rq base 0 request_keys _ Table 1%nat "o1" "n1" eq_refl)as Cell.
exists(w2n(Yatf mem scratch 2-Yatf mem scratch 1)%w/76);split;[exact Cell|exact(Yc5F _ _ len 76(proj2(Valid 1 ltac:(lia)))Cap)].
- pose proof(YcMx final rq base 0 request_keys _ Table 2%nat "o2" "n2" eq_refl)as Cell.
exists(w2n(Yatf mem scratch 3-Yatf mem scratch 2)%w/116);split;[exact Cell|exact(Yc5F _ _ len 116(proj2(Valid 2 ltac:(lia)))Cap)].
- pose proof(YcMx final rq base 0 request_keys _ Table 3%nat "o3" "n3" eq_refl)as Cell.
exists(w2n(Yatf mem scratch 4-Yatf mem scratch 3)%w/184);split;[exact Cell|exact(Yc5F _ _ len 184(proj2(Valid 3 ltac:(lia)))Cap)].
- pose proof(YcMx final rq base 0 request_keys _ Table 4%nat "o4" "n4" eq_refl)as Cell.
exists(w2n(len-Yatf mem scratch 4)%w/68);split;[exact Cell|exact(Yc5F _ _ len 68(proj2(Valid 4 ltac:(lia)))Cap)].
Qed.
End QaZI.

Module Qa1K.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Lemma YkIB {F}(s t:state 64 F)scratch len:code s=Yi ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "len")len ->
evaluate(Yb8Y,s)=(None,t) ->YddY(memory s)scratch len.
Proof.
intros C G Len E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & z & Args & Look & Body & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Len,G in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>exact(Yh0l en z scratch len rv C eq_refl eq_refl eq_refl eq_refl Body)end.
Qed.
Lemma YhBj {F}(s t:state 64 F)scratch hp base len ret:mapped s ->Yo s hp ->
w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->YddY(memory s)scratch len ->
evaluate(YbTL,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\YaiR(memory t)hp.
Proof.
intros M Hp Fit Sc P Len Cap Valid E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & Look & Alloc & Tail & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 80)val(proj1 M)eq_refl Alloc)as(ptr & Ptr & Room & Limit & -> & Mem & G)end.
change(Yo s ptr)in Ptr;unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-;specialize(Room Fit);change(w2n hp+80<=w2n(Yaa hp(n2w 80)))in Room.
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en)in * end.
set(v:=YeZ7(memory s)scratch hp base len).
assert(B:memory b=memory s)by exact Mem.
assert(Sb:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch))by(unfold b;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;exact Sc).
assert(Vars:YbpM b["rq";"p";"len"]v).
{ intros k[<-|[<-|[<-|[]]]];unfold b;[apply YaS|apply Yav;[discriminate|exact P]|apply Yav;[discriminate|exact Len]]. }
destruct(YkOF b last scratch v ret(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))Sb Vars
ltac:(rewrite B;apply YlRv;exact Valid)ltac:(change(w2n hp+80<dimword 64);pose proof(w2n_lt(Yaa hp(n2w 80)));lia)Tail)as(Answer & Layout).
split;[exact Answer|exact(YjqC(memory s)scratch hp base len(memory last)Valid Cap Layout)].
Qed.
End Qa1K.

Module Qa2K.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Lemma YkIU {F}(s t:state 64 F)kind src count stride dest hp scratch out n:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_request_list"[kind;src;count;stride;dest],s)=(None,t) ->Yag7 s t hp scratch out.
Proof.
intros M H Fit Sc O Nw Cap Safe Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s kind),(eval s src),(eval s stride);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htr_request_list")=Some([(strlit "kind",One);(strlit "p",One);(strlit "n",One);(strlit "sz",One);(strlit "out",One)],(YbjM,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(YkIV en z hp scratch out n rv M H Fit _ _ Cap Sc Safe Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qa2K.

Module QdiI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ Qkk.
Import QaId.
Definition Yfm3:=Cmp Less(loc "i")(loc "n").
Definition Yd8v:=panLang.Shift ast.Lsr(loc "i")(panLang.Const(n2w 3)).
Definition YcGH:=Op Add[loc "act";Yd8v].
Definition Yfnm:=Op Or[LoadByte YcGH;panLang.Shift ast.Lsl(panLang.Const(n2w 1))(Op And[loc "i";panLang.Const(n2w 7)])].
Definition set_active:=StoreByte YcGH Yfnm.
Definition YeK7:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition YcGM:=While Yfm3(Seq set_active YeK7).
Lemma Yhwf {F}(s:state 64 F)base i:Ya s(strlit "act")base ->Ya s(strlit "i")(n2w i) ->
i<dimword 64 ->eval s YcGH=Some(ValWord(base+n2w(i/8))%w).
Proof.
intros A I Fit;assert(V:eval s Yd8v=Some(ValWord(n2w(i/8)))).
{ cbn[Yd8v eval loc];rewrite I;change(Some(ValWord(word_lsr(n2w i:word 64)3))=Some(ValWord(n2w(i/8)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
cbn[YcGH eval extra.OPT_MMAP loc];rewrite A,V;change(Some(ValWord(base+(n2w(i/8)+n2w 0))%w)=Some(ValWord(base+n2w(i/8))%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem Yhwy {F}(s t:state 64 F)base n:Ya s(strlit "act")base ->
Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")(n2w n) ->n<=256 ->
w2n base+32<=dimword 64 ->evaluate(YcGM,s)=(None,t) ->YdA s t(w2n base)32.
Proof.
intros A I Nw Cap Fit E a Sep;set(P:=fun x:state 64 F=>Ya x(strlit "act")base /\Ya x(strlit "n")(n2w n) /\
memory x a=memory s a /\exists i,i<=n /\Ya x(strlit "i")(n2w i)).
assert(S:P s)by(unfold P;split;[exact A|];split;[exact Nw|];split;[reflexivity|exists 0;split;[lia|exact I]]).
assert(T:P t).
{ refine(YcZc P Yfm3(Seq set_active YeK7)eq_refl _ s t S E).
intros x u w(Ax & Nx & Old & i & Small & Ix)G Nz Step.
assert(Bi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Bn:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
pose proof(YdX8 x _ _ _ _ _ Ix Nx ltac:(rewrite Bi;change(INT_MIN 64)with 9223372036854775808;lia)ltac:(rewrite Bn;change(INT_MIN 64)with 9223372036854775808;lia)G Nz)as Less;rewrite Bi,Bn in Less.
destruct(Ya3 _ _ _ _ Step)as(z & Store & Inc).
destruct(YDQ YcGH Yfnm(dec_clock x)z(base+n2w(i/8))%w(w2n base)32
(Yhwf(dec_clock x)base i Ax Ix ltac:(change(dimword 64)with 18446744073709551616;lia))
ltac:(rewrite Yq by lia;lia)Store)as(L & _ & W).
assert(Iz:Ya z(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact Ix).
rewrite evaluate_eqn in Inc;cbn[YeK7 evaluate_body]in Inc;rewrite(Ybc z _ _(n2w 1)Iz),word_add_n2w in Inc.
destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-|discriminate Inc].
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Ax|].
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Nx|].
split;[exact(eq_trans(W a Sep)Old)|exists(i+1);split;[lia|unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]. }
exact(proj1(proj2(proj2 T))).
Qed.
End QdiI.

Module Qa2L.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import Qa9a QaAZ Qkk.

Import QbRK QaXE QbFx.

Import Qwi Qaqf QaEU QaId Qavp.
Import QdiI QaJC Qat5 QawG QaD1 QaKu.
Definition YfFx:=discard "sha256_pair"[loc "tmp";loc "act";loc "out"].
Definition YlSw:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YcGM(Seq YfFx release_return)).
Definition Yfnk:=Dec(strlit "act")One(increment(strlit "tmp")(n2w 32))
(Seq(YEx(loc "act")(panLang.Const(n2w 32)))YlSw).
Lemma Yh8v {F}(s t:state 64 F)tmp out n ret:code s=Yi ->Ya s(strlit "tmp")tmp ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=256 ->w2n tmp+64<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(Yfnk,s)=(Some(panSem.Return ret),t) ->Yakk s t tmp out.
Proof.
intros C Tmp O Nw Cap Fit Room E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & fin & Val & Body & ->);rewrite(Ybc s _ _(n2w 32)Tmp)in Val;injection Val as <-.
set(act:=(tmp+n2w 32)%w)in *;assert(Off:w2n act=w2n tmp+32)by(unfold act;apply Yq;lia).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(Ab:Ya b(strlit "act")act)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaB(YEx(loc "act")(panLang.Const(n2w 32)))_ _ _ _ eq_refl Body)as(u & Clear & Next).
destruct(YNX b u(loc "act")(panLang.Const(n2w 32))act 32 C Ab eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(Lu & _ & W0).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(i & last & [= <-] & Runs & ->).
destruct(Ydl YcGM _ _ _ _(fun x z v X=>YfQ YcGM eq_refl x z _ X)Runs)as(z & Loop & Rest).
lazymatch type of Loop with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(Ae:Ya entry(strlit "act")act)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Ab).
assert(Ne:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Oe:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Ie:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yhwy entry z act n Ae Ie Ne Cap ltac:(lia)Loop)as W1.
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite(YfCO(strlit "out")YcGM eq_refl _ _ _ Loop Logic.I);exact Oe).
destruct(YaB YfFx _ _ _ _ eq_refl Rest)as(y & Hash & End).
destruct(YaB Y8P _ _ _ _ eq_refl End)as(v & Rel & R).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C))as Cz.
pose proof(Yc9s z y(loc "tmp")(loc "act")(loc "out")out Cz Oz Room Hash)as W2.
intros a Old D;assert(S:w2n a+8<=w2n act)by lia.
change(memory last a=memory s a);rewrite(YoG _ _ _ R);change(memory v a=memory s a).
rewrite(YaQ2 y v(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz)Rel),(W2 a D),(W1 a(or_introl S));exact(W0 a(or_introl S)).
Qed.
Definition YfGD:=discard "merkleize_progressive"[loc "ch";loc "n";loc "tmp"].
Definition Yh8w:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 64)](Seq YfGD Yfnk).
Theorem YgHe {F}(s t:state 64 F)hp out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=256 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_htr_pcontainer,s)=(Some(panSem.Return ret),t) ->Yakk s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(YcSv s t Yh8w hp ret M H E)as(b & fin & Mb & Lb & Db & B & End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Yexo b fin(strlit "tmp")(panLang.Const(n2w 64))_ 64 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl B)
as(c & last & Mc & Lc & Mem & Hc & TempRoom & Limit & Body & End2).
assert(Tc:Ya c(strlit "tmp")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Nw).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
destruct(YaB YfGD _ _ _ _ eq_refl Body)as(u & Chunks & Tail).
pose proof(w2n_lt(Yaa hp(n2w 64)))as Size.
pose proof(YgHd c u(loc "ch")(loc "n")(loc "tmp")_ hp n Mc Hc Limit Tc Nc ltac:(change(2^32)with 4294967296;lia)ltac:(lia)Chunks)as W.
pose proof(proj1(YxW _ _ _ _ Chunks))as L.
assert(Tu:Ya u(strlit "tmp")hp)by(unfold Ya;rewrite L;exact Tc).
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite L;exact Oc).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold Ya;rewrite L;exact Nc).
pose proof(Yh8v u last hp out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Chunks)(proj1 Mc))Tu Ou Nu Cap ltac:(lia)Room Tail)as Fm.
intros a Old D;rewrite End,End2,(Fm a Old D),(W a ltac:(lia) (or_introl Old)),Mem,(f_equal fst Db:memory b=memory s);reflexivity.
Qed.
End Qa2L.

Module Qa3Q.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Definition YdR0 off:=panLang.Load One(increment(strlit "rq")(n2w off)).
Definition Ye0b k:exp 64:=if k=?0 then loc "ch" else increment(strlit "ch")(n2w(32*k)).
Definition YeZ6 k width:=discard "htr_request_list"[panLang.Const(n2w k);YdR0(16*k);
YdR0(16*k+8);panLang.Const(n2w width);Ye0b k].
Fixpoint request_hash_rows k widths tail:=match widths with[]=>tail|w::ws=>Seq(YeZ6 k w)(request_hash_rows(k+1)ws tail)end.
Definition YbGT:=discard "htr_pcontainer"[loc "ch";panLang.Const(n2w 5);loc "out"].
Definition YbOf:=Yh guestFn_htr_requests.
Example request_hash_shape:YbOf=YaZd(strlit "ch")(Panop Mul[panLang.Const(n2w 5);panLang.Const(n2w 32)])
(request_hash_rows 0 YbOg(Seq YbGT release_return)).
Proof. reflexivity. Qed.
Lemma Ye0d k w:List.nth_error YbOg k=Some w ->N.of_nat k<5 /\0<w.
Proof. intros S;destruct k as[|[|[|[|[|k]]]]];try(destruct k;discriminate S);injection S as <-;vm_compute;auto. Qed.
Lemma YkJg {F}(s:state 64 F)k ch:Ya s(strlit "ch")ch ->
eval s(Ye0b k)=Some(ValWord(ch+n2w(32*k))%w).
Proof. intro H;unfold Ye0b;destruct(N.eqb_spec k 0)as[->|NZ];[change(32*0)with 0;rewrite(proj1 WORD_ADD_0);exact H|apply Ybc;exact H]. Qed.
Lemma YkIS {F}(s t:state 64 F)k width hp rq ch scratch:
List.nth_error YbOg k=Some width ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
Ya s(strlit "ch")ch ->Ya s(strlit "rq")rq ->w2n rq+80<=w2n ch ->w2n rq+80<=w2n hp ->
w2n ch+160<=dimword 64 ->YaiR(memory s)rq ->
evaluate(YeZ6(N.of_nat k)width,s)=(None,t) ->
YaiR(memory t)rq /\Yag7 s t hp scratch(ch+n2w(32*N.of_nat k))%w.
Proof.
intros Width M H Hi Sc Low Ch R Slots Heap Fit Table Run.
destruct(Ye0d k width Width)as(K & Pos);destruct(Table k width Width)as(n & Cell & Bound).
set(j:=N.of_nat k)in *;set(addr:=increment(strlit "rq")(n2w(16*j+8))).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & z & Args & _).
cbn[extra.OPT_MMAP]in Args;change(YdR0(16*j+8))with(panLang.Load One addr)in Args.
destruct(eval s(panLang.Const(n2w j))), (eval s(YdR0(16*j))), (eval s(panLang.Load One addr))as[val|]eqn:Read;try discriminate Args.
destruct(Yhm _ _ _ Read)as(w & ->);pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w(16*j+8))R)Read)as Actual.
rewrite Cell in Actual;injection Actual as <-.
assert(Dest:w2n(ch+n2w(32*j))%w=w2n ch+32*j)by(apply Yq;lia).
assert(Cap:n<=2^32)by(pose proof(N.div_le_upper_bound(2^32)width(2^32)ltac:(lia)ltac:(nia));lia).
pose proof(YkIU s t _ _ _ _ _ hp scratch(ch+n2w(32*j))%w n M H Hi Sc(YkJg s j ch Ch)Read Cap
ltac:(pose proof(w2n_lt rq);lia)ltac:(lia)Run)as Frame;split;[|exact Frame].
intros idx stride Sel;destruct(Table idx stride Sel)as(m & V & Small);destruct(Ye0d idx stride Sel)as(Ix & _).
assert(A:w2n(rq+n2w(16*N.of_nat idx+8))%w=w2n rq+(16*N.of_nat idx+8))by(apply Yq;lia).
exists m;rewrite(Frame(rq+n2w(16*N.of_nat idx+8))%w ltac:(lia)ltac:(right;lia)ltac:(left;lia));auto.
Qed.
End Qa3Q.

Module Qa47.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Definition YdRV p:=invokes_name(strlit "htr_request_list")p || invokes_name(strlit "htr_pcontainer")p.
Example request_digest_writers:forallb(YaE YdRV Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiLv {F}(s t:state 64 F)hp out:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(YbGT,s)=(None,t) ->Yakk s t hp out.
Proof.
intros M H Fit O Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & z & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s(loc "ch"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_pcontainer")=Some([(strlit "ch",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pcontainer,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(YgHe en z hp out 5 rv M H Fit _ _ ltac:(lia)Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YkJc {F} root(start:state 64 F)rq ch out scratch a:
mapped start ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n ch ->w2n ch+160<=dimword 64 ->w2n out+32<=dimword 64 ->
w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
(forall p st,reached root start p st ->YdRV p=true ->
YaG(N.max(w2n a+8)(w2n rq+80))(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)) ->
forall ws k,(forall i width,List.nth_error ws i=Some width ->List.nth_error YbOg(k+i)%nat=Some width) ->
forall s t ret,Ya s(strlit "rq")rq ->Ya s(strlit "ch")ch ->Ya s(strlit "out")out ->YaiR(memory s)rq ->
reached root start(request_hash_rows(N.of_nat k)ws(Seq YbGT release_return))s ->
evaluate(request_hash_rows(N.of_nat k)ws(Seq YbGT release_return),s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Scratch Layout Fit Room Old Sep Outside Observe ws;induction ws as[|width ws IH];intros k Sel s t ret R Ch O Table At E.
- destruct(YaB YbGT _ _ _ _ eq_refl E)as(u & Hash & End);
destruct(YaB Y8P _ _ _ _ eq_refl End)as(z & Release & Done).
assert(Here:reached root start YbGT s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Observe _ _ Here eq_refl)as((hp & H & Low & Hi) & Sc).
pose proof(YiLv s u hp out(path_mapped _ _ _ _ M Here)H Hi O Room Hash a ltac:(lia)Outside)as W.
rewrite(YoG _ _ _ Done);change(memory z a=memory s a);rewrite(YaQ2 u z(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(YN _ _(proj1 M)_ _ Here))Release);exact W.
- set(row:=YeZ6(N.of_nat k)width).
destruct(YaB row _ _ _ _ eq_refl E)as(u & Call & Tail).
assert(Here:reached root start row s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Observe _ _ Here eq_refl)as((hp & H & Low & Hi) & Sc).
assert(Wid:List.nth_error YbOg k=Some width)by(pose proof(Sel 0%nat width eq_refl)as W;rewrite Nat.add_0_r in W;exact W).
destruct(YkIS s u k width hp rq ch scratch Wid(path_mapped _ _ _ _ M Here)H Hi Sc Scratch Ch R Layout ltac:(lia)Fit Table Call)as(Tu & Frame).
pose proof(proj1(YxW _ _ _ _ Call))as L.
replace(N.of_nat k+1)with(N.of_nat(S k))in Tail by lia.
assert(Next:reached root start(request_hash_rows(N.of_nat(S k))ws(Seq YbGT release_return))u).
{ replace(N.of_nat(S k))with(N.of_nat k+1)by lia;eapply reached_child;[exact At|apply seq_right_run;exact Call]. }
rewrite(IH(S k)ltac:(intros i w W;replace(S k+i)%nat with(k+S i)%nat by lia;apply Sel;exact W)u t ret
ltac:(unfold Ya;rewrite L;exact R)ltac:(unfold Ya;rewrite L;exact Ch)ltac:(unfold Ya;rewrite L;exact O)Tu Next Tail).
apply(Frame a ltac:(lia)Sep);left;rewrite Yq;destruct(Ye0d k width Wid);lia.
Qed.
End Qa47.

Module Qa48.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ Qkk.
Import QaId.
Import QbRK QaXE QbFx.
Import QaD1.
Import QaMG.
Lemma YfpS {F}(s t:state 64 F)key size tail hp bytes ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->bytes<dimword 64 ->
(forall b:state 64 F,eval b size=Some(ValWord(n2w bytes))) ->
evaluate(YaZd key size tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),reached(YaZd key size tail)s tail b /\Ya b key hp /\(forall x w,key<>x ->strlit "mark"<>x ->Ya s x w ->Ya b x w) /\
w2n hp+bytes<=dimword 64 /\memory b=memory s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small Size E;set(p:=YaZd key size tail).
destruct(Yry _ _ _ _ _ p s s t ret(reached_root p s)E)as(vs & pc & ls & sh & val & z & f1 & Args & Look & _ & Mark & _ & At & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(Ydf _(YbP 2)(Yh guestFn_heap_mark)eq_refl(set_locals ls(dec_clock s))z _(proj1 M)Mark)as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(C:code c=Yi)by(exact(YN p s(proj1 M)_ _ At)).
destruct(Yry _ _ _ _ _ p s c f1 ret At Body)as(args & pc2 & ls2 & sh2 & r & y & fin & A & L & _ & Call & _ & Here & Tail & ->).
cbn[extra.OPT_MMAP]in A;rewrite(Size c)in A;injection A as <-.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en y(n2w bytes)r C eq_refl Call)as(base & Ptr & Room & Limit & -> & Mem & _)end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite(f_equal snd Data:globals z=globals s)in Ptr;unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(Yaa hp(n2w bytes)))as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply YaS|];split.
- intros x w Ne1 Ne2 X;unfold c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact X.
- split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End Qa48.

Module Qa6u.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Theorem Yjht {F}(s t:state 64 F)hp rq out scratch ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "rq")rq ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
w2n rq+80<=w2n hp ->w2n out+32<=dimword 64 ->YaiR(memory s)rq ->
evaluate(YbOf,s)=(Some(panSem.Return ret),t) ->Yag7 s t hp scratch out.
Proof.
intros M H Hi R O Sc Scratch Layout Room Table E;rewrite request_hash_shape in E.
destruct(YfpS s t(strlit "ch") (Panop Mul[panLang.Const(n2w 5);panLang.Const(n2w 32)]) (request_hash_rows 0 YbOg(Seq YbGT release_return))hp 160 ret M H Hi ltac:(vm_compute;reflexivity)
ltac:(intro;reflexivity)E)as(b & fin & At & Ch & Vars & Fit & Mem & Tail & End).
rewrite <-request_hash_shape in At;intros a Old Sep Outside.
assert(Floor:YaG(N.max(w2n a+8)(w2n rq+80))(globals s))by(exists hp;split;[exact H|lia]).
assert(Obs:forall p st,reached YbOf s p st ->YdRV p=true ->
YaG(N.max(w2n a+8)(w2n rq+80))(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ intros p st Path Mark;split.
- refine(Ym0 YbOf s _(proj1 M)_ YdRV request_digest_writers eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)YbOf s q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
- destruct length_path_checks as(_ & Keys & _);rewrite(proj2(Yam _ _ Keys YbOf s p st(proj1 M)eq_refl Path));exact Sc. }
rewrite End,(YkJc YbOf s rq hp out scratch a M Scratch Layout Fit Room Old Sep Outside Obs YbOg 0%nat
ltac:(intros;assumption)b fin ret(Vars(strlit "rq")rq ltac:(discriminate)ltac:(discriminate)R)Ch(Vars(strlit "out")out ltac:(discriminate)ltac:(discriminate)O)
ltac:(rewrite Mem;exact Table)At Tail),Mem;reflexivity.
Qed.
End Qa6u.

Module Qa6v.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Lemma YkJq {F}(s t:state 64 F)src dest hp rq out scratch:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->eval s src=Some(ValWord rq) ->eval s dest=Some(ValWord out) ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
w2n rq+80<=w2n hp ->w2n out+32<=dimword 64 ->YaiR(memory s)rq ->
evaluate(discard "htr_requests"[src;dest],s)=(None,t) ->Yag7 s t hp scratch out.
Proof.
intros M H Hi R O Sc Scratch Layout Room Table E;
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & z & Args & Look & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite R,O in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htr_requests")=Some([(strlit "rq",One);(strlit "out",One)],(YbOf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yjht en z hp rq out scratch rv M H Hi _ _ Sc Scratch Layout Room Table Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yeeq(m m':word 64->word_lab 64)rq:
YaiR m rq ->(forall off,In off[8;24;40;56;72] ->m'(rq+n2w off)%w=m(rq+n2w off)%w) ->
YaiR m' rq.
Proof.
intros T Cells k width W;destruct(T k width W)as(n & V & Bound);exists n;split;[|exact Bound];rewrite Cells;[exact V|].
destruct k as[|[|[|[|[|k]]]]];try(destruct k;discriminate W);cbn;tauto.
Qed.
Lemma YfPM {F}(s t:state 64 F)hp scratch out rq:
YaiR(memory s)rq ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->
(w2n rq+80<=w2n out \/w2n out+32<=w2n rq) ->Yag7 s t hp scratch out ->YaiR(memory t)rq.
Proof.
intros Table Low Hi Outside Frame;apply(Yeeq _ _ _ Table);intros off Row.
assert(Span:off+8<=80)by(destruct Row as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
assert(A:w2n(rq+n2w off)%w=w2n rq+off)by(apply Yq;pose proof(w2n_lt hp);lia).
apply Frame;[lia|right;lia|destruct Outside;[left|right];lia].
Qed.
End Qa6v.

Module Qa7W.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Definition YaOJ off:=panLang.Load One(increment(strlit "si")(n2w off)).
Definition Ybsj off:=increment(strlit "ch")(n2w off).
Definition Yd4f:=discard "htr_plist_chunks"[YaOJ 8;YaOJ 16;YaOJ 16;Ybsj 32].
Definition YePZ:=discard "memcpy"[Ybsj 64;YaOJ 24;panLang.Const(n2w 32)].
Definition YckD:=discard "htr_requests"[YaOJ 32;Ybsj 96].
Definition YbTz:=Seq Yd4f(Seq YePZ(Seq YckD YetG)).
Definition YbvT:=discard "htr_payload"[YaOJ 0;loc "ch"].
Definition Y5B:=Yh guestFn_htr_new_payload_request.
Example full_request_hash_shape:Y5B=YaZd(strlit "ch")(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])
(Seq YbvT YbTz).
Proof. reflexivity. Qed.
Lemma YdSL {F}(s:state 64 F)si off v w:
Ya s(strlit "si")si ->memory s(si+n2w off)%w=panSem.Word w ->eval s(YaOJ off)=Some v ->v=ValWord w.
Proof.
intros Si Mem Read;destruct(Yhm _ _ _ Read)as(x & ->);
pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w off)Si)Read)as Cell;rewrite Mem in Cell;injection Cell as <-;reflexivity.
Qed.
Lemma YlIG {F}(s t:state 64 F)si ch hp scratch n:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 16)%w=panSem.Word(n2w n) ->n<=2^32 ->
w2n scratch+32<=dimword 64 ->w2n ch+128<=dimword 64 ->evaluate(Yd4f,s)=(None,t) ->
Yag7 s t hp scratch(ch+n2w 32)%w.
Proof.
intros M H Hi Sc Si Ch Mem Cap Safe Fit Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & A & _).
cbn[extra.OPT_MMAP]in A;destruct(eval s(YaOJ 8)),(eval s(YaOJ 16))as[val|]eqn:Read;try discriminate A.
rewrite(YdSL s si 16 val _ Si Mem Read)in Read.
exact(Ydna s t _ _ _ _ hp scratch _ n M H Hi Sc(Ybc _ _ _(n2w 32)Ch)Read Cap Safe ltac:(rewrite Yq;lia)Run).
Qed.
Lemma YkIL {F}(s t:state 64 F)si ch hp rq scratch:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 32)%w=panSem.Word rq ->
w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->w2n ch+128<=dimword 64 ->YaiR(memory s)rq ->
evaluate(YckD,s)=(None,t) ->Yag7 s t hp scratch(ch+n2w 96)%w.
Proof.
intros M H Hi Sc Si Ch Mem Safe Layout Fit Table Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & A & _).
cbn[extra.OPT_MMAP]in A;destruct(eval s(YaOJ 32))as[val|]eqn:Read;[|discriminate A].
rewrite(YdSL s si 32 val _ Si Mem Read)in Read.
exact(YkJq s t _ _ hp rq _ scratch M H Hi Read(Ybc _ _ _(n2w 96)Ch)Sc Safe Layout ltac:(rewrite Yq;lia)Table Run).
Qed.
End Qa7W.

Module QbbM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Definition YwW:=Yh guestFn_htr_payload.
Definition YbLQ:=match YwW with Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Fixpoint skip_fields k(p:prog 64):prog 64:=match k,p with S j,Seq _ q=>skip_fields j q|_,_=>p end.
Fixpoint emit_field_prefix ops(tail:prog 64):prog 64:=match ops with[]=>tail|op::rest=>Seq(YbqU op)(emit_field_prefix rest tail)end.
Definition YdLz:=quote_fields YbLQ.
Definition YbvS:=skip_fields 10 YbLQ.
Example payload_static_checked:YbLQ=emit_field_prefix YdLz YbvS /\
forallb(field_fits 608)YdLz=true /\List.length YdLz=10%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yes5 {F} root(start:state 64 F)ch width:
mapped start ->w2n ch+width<=dimword 64 ->
(forall p st,reached root start p st ->YbGX p=true ->YaG(w2n ch)(globals st)) ->
forall ops,forallb(field_fits width)ops=true ->forall tail(s t:state 64 F)ret,Ya s(strlit "ch")ch ->
reached root start(emit_field_prefix ops tail)s ->evaluate(emit_field_prefix ops tail,s)=(Some(panSem.Return ret),t) ->
exists u,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\
forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Fit Obs ops;induction ops as[|op rest IH];intros Good tail s t ret Ch At E.
- exists s;repeat split;auto.
- apply Bool.andb_true_iff in Good as(G & Next);
destruct(YaB(YbqU op)_ _ _ _ ltac:(destruct op;reflexivity)E)as(b & Call & Tail).
assert(Site:reached root start(YbqU op)s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Obs _ _ Site(field_observed op))as(hp & H & Floor & High).
assert(L:locals b=locals s)by(destruct op;exact(proj1(YxW _ _ _ _ Call))).
destruct(IH Next tail b t ret ltac:(unfold Ya;rewrite L;exact Ch)
ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])Tail)as(u & Here & End & Lu & W).
exists u;split;[exact Here|];split;[exact End|];split;[exact(eq_trans Lu L)|].
intros a Old;rewrite(W a Old);exact(field_frame s b hp ch a width op(path_mapped _ _ _ _ M Site)H High ltac:(lia)Ch Fit Old G Call).
Qed.
Theorem Yj7n {F}(start s t:state 64 F)ch ret:
mapped start ->YaG(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->
Ya s(strlit "ch")ch ->reached YwW start YbLQ s ->evaluate(YbLQ,s)=(Some(panSem.Return ret),t) ->
exists u,reached YwW start YbvS u /\evaluate(YbvS,u)=(Some(panSem.Return ret),t) /\
locals u=locals s /\forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Floor Fit Ch At E;destruct payload_static_checked as(Shape & Fits & _);rewrite Shape in At,E.
refine(Yes5 YwW start ch 608 M Fit _ YdLz Fits YbvS s t ret Ch At E).
intros p st Path Mark;refine(Ym0 YwW start _(proj1 M)_ YbGX field_writers_excluded eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)YwW start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End QbbM.

Module QbbN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QaHk QayH.
Import QaHQ Qaqf.
Import QaJC QaD1 QaGP Qav2.
Import QaKu QcBY QcpJ Qavp Qat5.
Definition YgpM:=discard "mix_in_length"[loc "out";loc "n";loc "out"].
Lemma YjIh {F}(s t:state 64 F)src len dst scratch out:code s=Yi ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->eval s dst=Some(ValWord out) ->
w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "mix_in_length"[src;len;dst],s)=(None,t) ->forall a,
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C Sc O Fit Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite O in Args;destruct(eval s src),(eval s len);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_mix_in_length,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(YgpN en z scratch out rv C Sc _ Fit Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition YkFR:=Seq Y8P(Seq YgpM(panLang.Return(panLang.Const(n2w 0)))).
Theorem YhRW {F}(s t:state 64 F)hp out scratch n ret:mapped s ->Yo s hp ->
w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_htr_bytes_list,s)=(Some(panSem.Return ret),t) ->Yag7 s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E;destruct(Ygys s t(loc "limit_chunks")YkFR hp out n ret M H Fit O Nw Cap Room E)
as(u & fin & Mu & Ou & Nu & Su & W & Tail & End).
destruct(YaB Y8P _ _ _ _ eq_refl Tail)as(z & Rel & R2).
destruct(YaB YgpM _ _ _ _ eq_refl R2)as(v & Mix & R).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Rel));exact Ou).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ destruct length_path_checks as(_ & Entries & _);exact(eq_trans(Yao _ _ Entries(Y8P,u)(proj1 Mu)eq_refl _ _ Rel)(eq_trans Su Sc)). }
pose proof(YjIh z v(loc "out")(loc "n")(loc "out")scratch out(eq_trans(evaluate_code_invariant _ _ _ _ Rel)(proj1 Mu))Sz Oz Safe Room Mix)as MixFrame.
intros a Old S D;rewrite End,(YoG _ _ _ R);change(memory v a=memory s a);rewrite(MixFrame a S D),(YaQ2 u z(proj1 Mu)Rel);exact(W a Old D).
Qed.
End QbbN.

Module QbcZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Definition YaJf off:=panLang.Load One(increment(strlit "pl")(n2w off)).
Definition YduL:=discard "htr_bytes_list"[YaJf 16;YaJf 24;panLang.Const(n2w 1);Ybsj 320].
Definition YaJg:=skip_fields 3 YbvS.
Definition YdLr:=quote_fields(skip_fields 1 YbvS).
Example payload_extra_checked:YbvS=Seq YduL(emit_field_prefix YdLr YaJg) /\
forallb(field_fits 608)YdLr=true /\List.length YdLr=2%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ycvm p:=YbGX p || invokes_name(strlit "htr_bytes_list")p ||
invokes_name(strlit "htr_pbytes")p || invokes_name(strlit "htr_withdrawal")p || invokes_name(strlit "htr_plist_chunks")p ||
invokes_name(strlit "htr_pcontainer")p.
Example payload_dynamic_writers:forallb(YaE Ycvm Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc1u {F}(start:state 64 F)low:mapped start ->YaG low(globals start) ->
forall p st,reached YwW start p st ->Ycvm p=true ->YaG low(globals st).
Proof.
intros M Floor p st Path Mark;refine(Ym0 YwW start _(proj1 M)_ Ycvm payload_dynamic_writers eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)YwW start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
Lemma YiH8 {F}(s t:state 64 F)hp ch pl n scratch:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "ch")ch ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->evaluate(YduL,s)=(None,t) ->Yag7 s t hp scratch(ch+n2w 320)%w.
Proof.
intros M H Hi P Ch Len Cap Sc Safe Fit E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & z & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP]in Args;change(Ybsj 320)with(increment(strlit "ch")(n2w 320))in Args;rewrite(Ybc _ _ _(n2w 320)Ch)in Args;destruct(eval s(YaJf 16)),(eval s(YaJf 24))as[val|]eqn:Read;try discriminate Args.
destruct(Yhm _ _ _ Read)as(w & ->);pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w 24)P)Read)as C;rewrite Len in C;injection C as <-;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htr_bytes_list")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit_chunks",One);(strlit "out",One)],(Yh guestFn_htr_bytes_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>refine(YhRW en z hp(ch+n2w 320)%w scratch n rv M H Hi _ _ Cap Sc Safe ltac:(rewrite Yq;lia)Body)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yj62 {F}(start s t:state 64 F)ch pl scratch n ret:
mapped start ->YaG(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->reached YwW start YbvS s ->
evaluate(YbvS,s)=(Some(panSem.Return ret),t) ->
exists u,reached YwW start YaJg u /\evaluate(YaJg,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\
forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M Floor Sc Safe Fit Ch P Len Bound At E;destruct payload_extra_checked as(Shape & Good & _);rewrite Shape in At,E.
destruct(YaB YduL _ _ _ _ eq_refl E)as(z & Call & End).
assert(Here:reached YwW start YduL s)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(Yc1u start _ M Floor)as Obs;destruct(Obs _ _ Here eq_refl)as(hp & H & Low & Hi).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(Yam _ _ Keys YwW start _ _(proj1 M)eq_refl Here))as Key.
pose proof(YiH8 s z hp ch pl n scratch(path_mapped _ _ _ _ M Here)H Hi P Ch Len Bound(eq_trans Key Sc)Safe Fit Call)as W.
pose proof(proj1(YxW _ _ _ _ Call))as L.
destruct(Yes5 YwW start ch 608 M Fit ltac:(intros p st Path Mark;apply(Obs _ _ Path);unfold Ycvm;rewrite Mark;reflexivity)
YdLr Good YaJg z t ret ltac:(unfold Ya;rewrite L;exact Ch)ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])End)
as(u & Next & Body & Lu & Rest);exists u;split;[exact Next|];split;[exact Body|];split;[exact(eq_trans Lu L)|].
intros a Old Sep;rewrite(Rest a Old);apply(W a ltac:(lia)Sep);left;rewrite Yq;lia.
Qed.
End QbcZ.

Module Qabq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Inductive payload_list:=Transactions|Withdrawals.
Definition Ya7c which:=match which with Transactions=>"ntx"|Withdrawals=>"nwd" end.
Definition Yakz key:exp 64:=Cmp Less(loc "i")(loc key).
Definition YhkM:exp 64:=indexed_address(strlit "txs")(strlit "i")16.
Definition YcEq:exp 64:=Op Add[loc "txs";Panop Mul[loc "i";panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Definition Ycvn which:=match which with
|Transactions=>discard "htr_pbytes"[panLang.Load One YhkM;panLang.Load One YcEq;Yc5C]
|Withdrawals=>discard "htr_withdrawal"[indexed_address(strlit "wd")(strlit "i")44;Yc5C]end.
Definition YbvU which:=Seq(Ycvn which)YcyX.
Definition Yaxh which:=While(Yakz(Ya7c which))(YbvU which).
Fixpoint find_count_loop key(p:prog 64):option(prog 64):=match p with
|While(Cmp Less _(Var Local n))_=>if bool_decide(n=strlit key)then Some p else None
|Dec _ _ _ q|DecCall _ _ _ _ q=>find_count_loop key q
|Seq l r=>match find_count_loop key l with Some q=>Some q|None=>find_count_loop key r end
|_=>None end.


Lemma Yasq {F}(s:state 64 F)key j n w:j<=n ->n<=2^32 ->
Ya s(strlit "i")(n2w j) ->Ya s(strlit key)(n2w n) ->eval s(Yakz key)=Some(ValWord w) ->w<>n2w 0 ->j<n.
Proof.
intros Le Cap I N;cbn[Yakz loc eval];rewrite I,N;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64)));intros[= <-]NZ;[|contradiction].
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold YfG in *;
change(INT_MIN 64)with 9223372036854775808 in *;change(2^32)with 4294967296 in Cap;
rewrite !w2n_n2w in *;change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small in * by lia;lia.
Qed.
End Qabq.

Module Qfr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Definition YaQs {F}(s t:state 64 F)(roots scratch:word 64):=forall a,w2n a+8<=w2n roots ->
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory t a=memory s a.
Definition YpN(txs:word 64)j:=(txs+n2w(16*j+8))%w.
Definition YabT(mem:word 64->word_lab 64)txs n:=forall j,j<n ->exists bytes,bytes<=2^32 /\mem(YpN txs j)=panSem.Word(n2w bytes).
Lemma YhkW {F}(s:state 64 F)txs j:Ya s(strlit "txs")txs ->Ya s(strlit "i")(n2w j) ->
eval s YcEq=Some(ValWord(YpN txs j)).
Proof.
intros T I;cbn[YcEq loc eval extra.OPT_MMAP];rewrite T,I;
change(Some(ValWord(txs+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(YpN txs j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold YpN;rewrite N.mul_comm;reflexivity.
Qed.
Lemma YgCU {F}(s t:state 64 F)src len dest hp out n scratch:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->eval s dest=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_pbytes"[src;len;dest],s)=(None,t) ->Yag7 s t hp scratch out.
Proof.
intros M H Hi O Nw Cap Sc Safe Fit E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & z & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pbytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Ykij en z hp scratch out n rv M H Hi _ _ Cap Sc Safe Fit Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yj69 {F} which(s t:state 64 F)roots hp scratch j n:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n roots<=w2n hp ->
Ya s(strlit "roots")roots ->Ya s(strlit "i")(n2w j) ->j<n ->w2n roots+32*n<=dimword 64 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
(which=Transactions ->exists txs,Ya s(strlit "txs")txs /\YabT(memory s)txs n) ->
evaluate(Ycvn which,s)=(None,t) ->YaQs s t roots scratch.
Proof.
intros M H Hi Base R I Less Room Sc Safe Tx Run;set(dest:=Ygh roots(n2w j)32).
assert(D:w2n dest=w2n roots+32*j).
{ unfold dest,Ygh;rewrite word_mul_n2w,Yq by lia;lia. }
assert(De:eval s Yc5C=Some(ValWord dest))by(exact(Yud _ _ _ _ _ _ R I)).
intros a Old Sep;destruct which.
- destruct(Tx eq_refl)as(txs & T & Lengths);destruct(Lengths j Less)as(bytes & Bound & Cell).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & z & Args & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One YhkM)),(eval s(panLang.Load One YcEq))as[val|]eqn:Read;try discriminate Args.
destruct(Yhm _ _ _ Read)as(w & ->);pose proof(Ym5 _ _ _ _(YhkW s txs j T I)Read)as A;rewrite Cell in A;injection A as <-.
apply(YgCU s t _ _ _ hp dest bytes scratch M H Hi De Read Bound Sc Safe ltac:(lia)Run a ltac:(lia)Sep);left;lia.
- apply(Ygcn s t "htr_withdrawal" _ _ hp dest ltac:(left;reflexivity)M H Hi De ltac:(lia)Run a ltac:(lia));left;lia.
Qed.
End Qfr.

Module QbkV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Definition Yff8 {F} which(s:state 64 F) (roots scratch:word 64)n:=which=Transactions ->
exists txs,Ya s(strlit "txs")txs /\w2n scratch+32<=w2n txs /\w2n txs+16*n<=w2n roots /\YabT(memory s)txs n.
Lemma YhkX {F}(s t:state 64 F)roots scratch n txs:
w2n scratch+32<=w2n txs ->w2n txs+16*n<=w2n roots ->YabT(memory s)txs n ->
YaQs s t roots scratch ->YabT(memory t)txs n.
Proof.
intros Low High Sizes Frame j Less;destruct(Sizes j Less)as(bytes & Cap & Cell).
assert(A:w2n(YpN txs j)=w2n txs+(16*j+8))by(unfold YpN;apply Yq;pose proof(w2n_lt roots);lia).
exists bytes;split;[exact Cap|rewrite(Frame(YpN txs j)ltac:(lia)ltac:(right;lia));exact Cell].
Qed.
Theorem YgB2 {F} which(s t:state 64 F)roots scratch n:
mapped s ->YaG(w2n roots)(globals s) ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->n<=2^32 ->w2n roots+32*n<=dimword 64 ->
Ya s(strlit "roots")roots ->Ya s(strlit(Ya7c which))(n2w n) ->Ya s(strlit "i")(n2w 0) ->
Yff8 which s roots scratch n ->evaluate(Yaxh which,s)=(None,t) ->YaQs s t roots scratch.
Proof.
intros M Floor Sc Safe Cap Room R Nw I Tx Run;set(loop:=Yaxh which).
assert(Obs:forall st,reached loop s(Ycvn which)st ->YaG(w2n roots)(globals st) /\
FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ intros st Path;split.
- refine(Ym0 loop s _(proj1 M)_ Ycvm payload_dynamic_writers ltac:(destruct which;reflexivity)
ltac:(destruct which;reflexivity)Floor _ st Path ltac:(destruct which;reflexivity)).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)loop s q y(proj1 M)ltac:(destruct which;reflexivity)Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
- destruct length_path_checks as(_ & Entries & _);rewrite(proj2(Yam _ _ Entries loop s _ _(proj1 M)ltac:(destruct which;reflexivity)Path));exact Sc. }
assert(A:forall fuel st j,clock st=fuel ->reached loop s loop st ->j<=n ->
Ya st(strlit "roots")roots ->Ya st(strlit(Ya7c which))(n2w n) ->Ya st(strlit "i")(n2w j) ->
Yff8 which st roots scratch n ->evaluate(loop,st)=(None,t) ->YaQs st t roots scratch).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st j <- Site Le Rs Ns Is Ts E.
set(g:=Yakz(Ya7c which));set(body:=YbvU which);
change(evaluate(While g body,st)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st g)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:On;[|injection E as <-;intros a Old Sep;reflexivity].
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock st=?0)eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,dec_clock st))as[[r|]z]eqn:Step in E.
- pose proof(YfQ body ltac:(destruct which;reflexivity)_ _ _ Step)as Q;destruct r;try discriminate;contradiction.
- pose proof(Yasq st _ j n w Le Cap Is Ns G Nz)as Less.
destruct(Ya3 _ _ _ _ Step)as(u & Call & Increment).
assert(Here:reached loop s(Ycvn which)(dec_clock st))by(eapply reached_child;[eapply reached_child;[exact Site|apply(while_body_run g body st w G Nz Time)]|apply seq_left_run]).
destruct(Obs _ Here)as((hp & H & Low & High) & Scratch).
pose proof(Yj69 which(dec_clock st)u roots hp scratch j n(path_mapped _ _ _ _ M Here)H High Low Rs Is Less Room Scratch Safe
ltac:(intro T;destruct(Ts T)as(ts & K & _ & _ & Sizes);exists ts;exact(conj K Sizes))Call)as Frame.
destruct(YcU _ _ _ _ Increment)as(x & V & Z);assert(Fz:YaQs st z roots scratch)by(rewrite Z;exact Frame).
pose proof(YhS(strlit "i")body 1 ltac:(destruct which;reflexivity) (dec_clock st)(n2w j)Is)as Inc.
pose proof(YhS(strlit(Ya7c which))body 0 ltac:(destruct which;reflexivity) (dec_clock st)(n2w n)Ns)as Count.
pose proof(YhS(strlit "roots")body 0 ltac:(destruct which;reflexivity) (dec_clock st)roots Rs)as Roots.
rewrite Step,word_add_n2w in Inc;rewrite Step,(proj1 WORD_ADD_0)in Count,Roots.
assert(Tz:Yff8 which z roots scratch n).
{ intro T;destruct(Ts T)as(ts & K & Lo & Hi & Sizes);exists ts;split.
- pose proof(YhS(strlit "txs")body 0 ltac:(destruct which;reflexivity) (dec_clock st)ts K)as B;rewrite Step,(proj1 WORD_ADD_0)in B;exact B.
- split;[exact Lo|split;[exact Hi|exact(YhkX st z roots scratch n ts Lo Hi Sizes Fz)]]. }
assert(Back:reached loop s loop z)by(eapply reached_child;[exact Site|apply(while_next_run g body st w None z G Nz Time Step(or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock st-1)in Spent.
pose proof(IH(clock z)ltac:(lia)z(j+1)eq_refl Back ltac:(lia)Roots Count Inc Tz E)as Tail.
intros a Old Sep;exact(eq_trans(Tail a Old Sep)(Fz a Old Sep)). }
exact(A(clock s)s 0 eq_refl(reached_root _ _)ltac:(lia)R Nw I Tx Run).
Qed.
End QbkV.

Module QbkW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU Qa9a QaAZ Qkk.
Import QaId.
Import QbRK QaXE QbFx.
Import QaD1.
Lemma YdO7 {F}root(start s t:state 64 F)key e tail n hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
reached root start(DecCall key One(strlit "alloc")[e]tail)s ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),reached root start tail b /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
Yo b(Yaa hp(n2w n)) /\w2n hp+n<=w2n(Yaa hp(n2w n)) /\w2n(Yaa hp(n2w n))<=w2n Yy /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V At E;destruct(Yry _ _ _ _ _ root start s t ret At E)as(vs & pc & ls & sh & val & z & fin & Args & Look & _ & Call & _ & Here & Body & ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z(n2w n)val(proj1 M)eq_refl Call)as(p & Hp & Room & Limit & -> & Mem & Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end;split;[exact Here|].
split;[exact(YP _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma YdO8 {F}root(start s t:state 64 F)key tail hp ret:
mapped s ->Yo s hp ->reached root start(DecCall key One(strlit "heap_mark")[]tail)s ->evaluate(DecCall(key)One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),reached root start tail b /\mapped b /\locals b=locals s |+(key,ValWord hp) /\Yx b=Yx s /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H At E;destruct(Yry _ _ _ _ _ root start s t ret At E)as(vs & pc & ls & sh & val & z & fin & Args & Look & _ & Call & _ & Here & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YP _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yo in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
Qed.
End QbkW.

Module Qbjj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Definition Yb9K key:exp 64:=Op Add[Panop Mul[loc key;panLang.Const(n2w 32)];panLang.Const(n2w 32)].
Definition YbAs:=match YaJg with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq _ q)))))=>q|_=>panLang.Skip end.
Definition Yddx:=Seq(Yaxh Transactions)YbAs.
Definition Yff6:=Dec(strlit "i")One(panLang.Const(n2w 0))Yddx.
Definition YffU:=DecCall(strlit "roots")One(strlit "alloc")[Yb9K "ntx"]Yff6.
Definition Ycc6:=DecCall(strlit "m2")One(strlit "heap_mark")[]YffU.
Example installed_tx_stage:YaJg=Dec(strlit "txs")One(YaJf 32)(Dec(strlit "ntx")One(YaJf 40)Ycc6).
Proof. reflexivity. Qed.
Lemma Ye21 {F}(s:state 64 F)key n:Ya s(strlit key)(n2w n) ->eval s(Yb9K key)=Some(ValWord(n2w(n*32+32))).
Proof. intro N;cbn[Yb9K loc eval extra.OPT_MMAP];rewrite N;
change(Some(ValWord(((n2w n*n2w 32)+(n2w 32+n2w 0))%w:word 64))=Some(ValWord(n2w(n*32+32)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. Qed.
Lemma YdLu {F}(s:state 64 F)pl off w v:Ya s(strlit "pl")pl ->memory s(pl+n2w off)%w=panSem.Word w ->
eval s(YaJf off)=Some v ->v=ValWord w.
Proof. intros P M Read;destruct(Yhm _ _ _ Read)as(x & ->);pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w off)P)Read)as Cell;
rewrite M in Cell;injection Cell as <-;reflexivity. Qed.
Lemma YhkO {F} root(start s t:state 64 F)pl txs n ret:
reached root start YaJg s ->Ya s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
evaluate(YaJg,s)=(Some(panSem.Return ret),t) ->
exists b fin,reached root start Ycc6 b /\evaluate(Ycc6,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
Yx b=Yx s /\Ya b(strlit "txs")txs /\Ya b(strlit "ntx")(n2w n) /\
(forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;
destruct(YaAC _ _ _ _ root start s t ret Site E)as(v & z & Read & Here & Tail & End).
rewrite(YdLu s pl 32 txs v P Tx Read)in *.
set(c:=set_var(strlit "txs")(ValWord txs)s)in *.
assert(Pc:Ya c(strlit "pl")pl)by(apply Yav;[discriminate|exact P]).
destruct(YaAC _ _ _ _ root start c z ret Here Tail)as(v2 & fin & Read2 & Inside & Body & End2);
rewrite(YdLu c pl 40(n2w n)v2 Pc N Read2)in *.
eexists;exists fin;split;[exact Inside|];split;[exact Body|];split;[exact(eq_trans End End2)|];split;[reflexivity|].
split;[apply Yav;[discriminate|apply YaS]|];split;[apply YaS|].
intros k w A B H;apply Yav;[congruence|apply Yav;congruence].
Qed.
End Qbjj.

Module QbqI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Theorem Yj7p {F}(start s t:state 64 F)hp scratch txs n ret:
mapped start ->reached YwW start Ycc6 s ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->w2n txs+16*n<=w2n hp ->
Ya s(strlit "txs")txs ->Ya s(strlit "ntx")(n2w n) ->YabT(memory s)txs n ->n<=2^32 ->
evaluate(Ycc6,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached YwW start YbAs u /\evaluate(YbAs,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
Ya u(strlit "roots")hp /\Ya u(strlit "ntx")(n2w n) /\Ya u(strlit "m2")hp /\w2n hp+32*n+32<=dimword 64 /\
(forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya u k w) /\YaQs s u hp scratch.
Proof.
intros M Site H Hi Sc Safe Low Gap Tx Nw Sizes Cap E.
destruct(YdO8 YwW start s t(strlit "m2")YffU hp ret(path_mapped _ _ _ _ M Site)H Site E)
as(b & z & At & Mb & Lb & Db & Alloc & End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(YdO7 YwW start b z(strlit "roots")(Yb9K "ntx")Yff6(n*32+32)hp ret Mb Hb Hi
ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Ye21 b "ntx" n Nb)At Alloc)
as(c & z2 & AtC & Mc & Lc & Mem & Next & Room & Limit & Index & End2).
destruct(YaAC _ _ _ _ YwW start c z2 ret AtC Index)as(v & fin & Zero & Inside & Body & End3);injection Zero as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in *.
destruct(Qav.Ydl(Yaxh Transactions)YbAs en fin ret(fun x y v X=>YfQ(Yaxh Transactions)eq_refl x y _ X)Body)as(u & Loop & Tail).
assert(Here:reached YwW start(Yaxh Transactions)en)by(eapply reached_child;[exact Inside|apply seq_left_run]).
assert(Back:reached YwW start YbAs u)by(eapply reached_child;[exact Inside|apply seq_right_run;exact Loop]).
assert(R:Ya en(strlit "roots")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,!FLOOKUP_UPDATE;reflexivity).
assert(Mark:Ya en(strlit "m2")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;reflexivity).
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence || discriminate).
assert(Me:memory en=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Floor:YaG(w2n hp)(globals en))by(exists(Yaa hp(n2w(n*32+32)));split;[exact Next|lia]).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(Yam _ _ Keys YwW start _ _(proj1 M)eq_refl Here))as Key.
pose proof(w2n_lt(Yaa hp(n2w(n*32+32))))as Dim.
assert(Frame:YaQs en u hp scratch).
{ destruct(N.eq_dec n 0)as[Empty|Pos].
- rewrite Empty in Ne;pose proof Loop as ZeroLoop;unfold Yaxh in ZeroLoop;rewrite evaluate_eqn in ZeroLoop;cbn[evaluate_body]in ZeroLoop.
assert(I0:Ya en(strlit "i")(n2w 0))by apply YaS.
cbn[Yakz Ya7c loc eval]in ZeroLoop;rewrite I0,Ne in ZeroLoop;
injection ZeroLoop as <-;intros a Old Sep;reflexivity.
- specialize(Low ltac:(lia));exact(YgB2 Transactions en u hp scratch n Mc Floor(eq_trans Key Sc)ltac:(lia)Cap ltac:(lia)R Ne(YaS _ _ _)
ltac:(intros _;exists txs;split;[apply Kept;congruence || discriminate|rewrite Me;auto])Loop). }
assert(Save:forall k w,k<>strlit "i" ->Ya en k w ->Ya u k w).
{ intros k w Diff V;assert(Check:nested_stride k(Yaxh Transactions)=Some 0).
{ cbn[Yaxh YbvU Ycvn YcyX nested_stride break_free counter_effect];destruct(decide _);congruence || reflexivity. }
pose proof(YhS k _ 0 Check en w V)as B;rewrite Loop,(proj1 WORD_ADD_0)in B;exact B. }
exists u,fin;split;[exact Back|];split;[exact Tail|];split;[exact(eq_trans End(eq_trans End2 End3))|].
split;[apply Save;[discriminate|exact R]|];split;[apply Save;[discriminate|exact Ne]|];split;[apply Save;[discriminate|exact Mark]|];split;[lia|].
split;[intros k w Kr Km Ki V;apply Save;[exact Ki|exact(Kept k w Kr Km Ki V)]|intros a Old Sep;rewrite(Frame a Old Sep),Me;reflexivity].
Qed.
End QbqI.

Module Qbth.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Definition Ycor which:=discard "htr_plist_chunks"[loc "roots";loc(Ya7c which);loc(Ya7c which);
Ybsj(match which with Transactions=>416|Withdrawals=>448 end)].
Definition Ycyz:=discard "heap_release"[loc "m2"].
Definition YbSz:=skip_fields 2 YbAs.
Example installed_tx_finish:YbAs=Seq(Ycor Transactions)(Seq Ycyz YbSz).
Proof. reflexivity. Qed.
Lemma YkFP {F}(s t:state 64 F)mark:code s=Yi ->Ya s(strlit "m2")mark ->
evaluate(Ycyz,s)=(None,t) ->memory t=memory s /\Yo t mark.
Proof.
intros C Mark E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "m2")=Some(ValWord mark))in Mark;rewrite Mark in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(YaB(Assign Global(strlit "heap_ptr")(loc "m"))_ _ _ _ eq_refl Run)as(u & Store & Ret).
rewrite(YoG _ _ _ Ret);rewrite evaluate_eqn in Store;cbn[evaluate_body eval loc set_locals locals ZIP MAP List.map]in Store;rewrite FLOOKUP_FUPDATE_LIST in Store.
change(ALOOKUP(REVERSE[(strlit "m",ValWord mark)]) (strlit "m"))with(Some(ValWord mark))in Store;cbn iota in Store.
destruct(is_valid_value _ _ _ _)in Store;[injection Store as <-|discriminate];split;[reflexivity|change(FLOOKUP(globals s |+(strlit "heap_ptr",ValWord mark))(strlit "heap_ptr")=Some(ValWord mark));rewrite FLOOKUP_UPDATE;reflexivity].
Qed.
Lemma YgB1 {F} which(start s t:state 64 F)ch scratch n mark ret tail:
mapped start ->YaG(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached YwW start(Seq(Ycor which)(Seq Ycyz tail))s ->Ya s(strlit "ch")ch ->
Ya s(strlit "m2")mark ->Ya s(strlit(Ya7c which))(n2w n) ->n<=2^32 ->
w2n ch+608<=dimword 64 ->w2n scratch+32<=dimword 64 ->
evaluate(Seq(Ycor which)(Seq Ycyz tail),s)=(Some(panSem.Return ret),t) ->
exists u,reached YwW start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\
Yo u mark /\locals u=locals s /\YaQs s u ch scratch.
Proof.
intros M Floor Sc At Ch Mark Nw Cap Fit Safe E;
destruct(YaB(Ycor which)_ _ _ _ eq_refl E)as(b & Call & End).
destruct(YaB Ycyz _ _ _ _ eq_refl End)as(u & Rel & Body).
assert(Here:reached YwW start(Ycor which)s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Next:reached YwW start tail u)by(eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Call]|apply seq_right_run;exact Rel]).
destruct(Yc1u start _ M Floor _ _ Here ltac:(destruct which;reflexivity))as(hp & H & Low & Hi);destruct length_path_checks as(_ & Keys & _);
pose proof(proj2(Yam _ _ Keys YwW start _ _(proj1 M)eq_refl Here))as Key.
set(off:=match which with Transactions=>416|Withdrawals=>448 end).
assert(O:off+32<=608)by(destruct which;vm_compute;discriminate || congruence).
assert(D:w2n(ch+n2w off)%w=w2n ch+off)by(apply Yq;lia).
pose proof(Ydna s b(loc "roots")(loc(Ya7c which))(loc(Ya7c which))(Ybsj off)hp scratch(ch+n2w off)%w n(path_mapped _ _ _ _ M Here)H Hi(eq_trans Key Sc) (Ybc _ _ _(n2w off)Ch)Nw Cap Safe ltac:(lia)Call)as W.
pose proof(proj1(YxW _ _ _ _ Call))as L;destruct(YkFP b u mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)(YN _ _(proj1 M)_ _ Here))ltac:(unfold Ya;rewrite L;exact Mark)Rel)as(Mem & Hp).
exists u;split;[exact Next|];split;[exact Body|];split;[exact Hp|];split;[exact(eq_trans(proj1(YxW _ _ _ _ Rel))L)|].
intros a Old Sep;rewrite Mem;apply(W a ltac:(lia)Sep);left;lia.
Qed.
End Qbth.

Module QbvQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Definition YffW(p:prog 64):=match p with Dec k _ _(Dec k2 _ _ _)=>bool_decide(k=strlit "txs") && bool_decide(k2=strlit "ntx")|_=>false end.
Example tx_binding_writers:forallb(YaE YffW Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yj7h {F}(start s t:state 64 F)ch pl out txs n scratch ret:
mapped start ->YaG(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached YwW start YaJg s ->Ya s(strlit "ch")ch ->Ya s(strlit "out")out ->Ya s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->w2n txs+16*n<=w2n ch ->YabT(memory s)txs n ->n<=2^32 ->w2n ch+608<=dimword 64 ->
evaluate(YaJg,s)=(Some(panSem.Return ret),t) ->
exists u fin hp,reached YwW start YbSz u /\evaluate(YbSz,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
Yo u hp /\w2n ch<=w2n hp<=w2n Yy /\Ya u(strlit "ch")ch /\Ya u(strlit "out")out /\Ya u(strlit "pl")pl /\
Ya u(strlit "m2")hp /\YaQs s u ch scratch.
Proof.
intros M Floor Sc At Ch O P Tx Count Safe Low Fit Sizes Cap ChFit E.
assert(Heap:YaG(w2n ch)(globals s)).
{ refine(Ym0 YwW start _(proj1 M)_ YffW tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)YwW start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
destruct Heap as(hp & H & Gap & Hi).
destruct(YhkO YwW start s t pl txs n ret At P Tx Count E)as(b & z & Inside & Run & End & Data & Btx & Bn & Kb).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
destruct(Yj7p start b z hp scratch txs n ret M Inside Hb Hi Sc Safe Low ltac:(lia)Btx Bn
ltac:(rewrite(f_equal fst Data:memory b=memory s);exact Sizes)Cap Run)as(v & fin & Here & Body & End2 & _ & Nv & Mark & _ & Kv & W).
rewrite installed_tx_finish in Here,Body.
assert(Kept:forall k w,k<>strlit "m2" ->k<>strlit "roots" ->k<>strlit "i" ->k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya v k w)
by(intros;apply Kv;auto;apply Kb;auto).
assert(Cv:Ya v(strlit "ch")ch)by(apply Kept;congruence || discriminate).
destruct(YgB1 Transactions start v fin ch scratch n hp ret YbSz M Floor Sc Here Cv Mark Nv Cap ChFit Safe Body)
as(u & Next & Tail & Hp & L & W2).
exists u,fin,hp;split;[exact Next|];split;[exact Tail|];split;[exact(eq_trans End End2)|];split;[exact Hp|];split;[lia|].
split;[unfold Ya;rewrite L;exact Cv|];split;[unfold Ya;rewrite L;apply Kept;congruence || discriminate|];
split;[unfold Ya;rewrite L;apply Kept;congruence || discriminate|];split;[unfold Ya;rewrite L;exact Mark|].
intros a Old Sep;rewrite(W2 a Old Sep),(W a ltac:(lia)Sep),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End QbvQ.

Module Qbyz.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Definition YdeD:prog 64:=panLang.Call(Some(Some(Local,strlit "roots"),None))(strlit "alloc")[Yb9K "nwd"].
Definition YgTT:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Definition YdeC:=match YbSz with Dec _ _ _(Dec _ _ _(Seq _(Seq _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition YbA8:=skip_fields 2 YdeC.
Definition YlLp:=Seq YdeD(Seq YgTT(Seq(Yaxh Withdrawals)YdeC)).
Example installed_wd_stages:YbSz=Dec(strlit "wd")One(YaJf 48)(Dec(strlit "nwd")One(YaJf 56)YlLp) /\
YdeC=Seq(Ycor Withdrawals)(Seq Ycyz YbA8).
Proof. split;reflexivity. Qed.
Lemma YlLD {F}(s t:state 64 F):evaluate(YdeD,s)=(None,t) ->
exists vs pc ls sh v z,extra.OPT_MMAP(eval s)[Yb9K "nwd"]=Some vs /\lookup_code(code s)(strlit "alloc")vs=Some(pc,(ls,sh)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_var(strlit "roots")v(set_locals(locals s)z).
Proof. intro E;rewrite evaluate_eqn in E;cbn[YdeD evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
eexists _,_,_,_,_,_;repeat split;eassumption.
Qed.
Lemma YlLC {F}(s t:state 64 F)hp n:code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "nwd")(n2w n) ->n<=2^32 ->evaluate(YdeD,s)=(None,t) ->
locals t=locals s |+(strlit "roots",ValWord hp) /\memory t=memory s /\YaG(w2n hp)(globals t) /\w2n hp+32*n+32<=dimword 64.
Proof.
intros C H Fit Count Cap E;destruct(YlLD _ _ E)as(vs & pc & ls & sh & v & z & Args & L & Run & ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Ye21 s "nwd" n Count)in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?b)=_=>destruct(YdK b z(n2w(n*32+32))v C eq_refl Run)as(ptr & Ptr & Room & Hi & -> & Mem & G)end.
change(Yo s ptr)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;specialize(Room Fit).
rewrite w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
split;[reflexivity|split;[exact Mem|]];split.
- exists(Yaa hp(n2w(n*32+32)));split;[change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w(n*32+32)))));rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
- pose proof(w2n_lt(Yaa hp(n2w(n*32+32))));lia.
Qed.
End Qbyz.

Module QbB1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Import Qbyz.
Theorem Yj7s {F}(start s t:state 64 F)hp ch pl out scratch n ret:
mapped start ->YaG(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached YwW start YbSz s ->Yo s hp ->w2n ch<=w2n hp<=w2n Yy ->
Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->Ya s(strlit "m2")hp ->
memory s(pl+n2w 56)%w=panSem.Word(n2w n) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->
evaluate(YbSz,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached YwW start YbA8 u /\evaluate(YbA8,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
Ya u(strlit "ch")ch /\Ya u(strlit "pl")pl /\Ya u(strlit "out")out /\YaQs s u ch scratch.
Proof.
intros M Floor Sc Site H Range Ch P O Mark Len Cap Safe Fit E;destruct installed_wd_stages as(Shape & Last);rewrite Shape in Site,E.
destruct(YaAC _ _ _ _ YwW start s t ret Site E)as(v & z & _ & At & Tail & End).
set(b:=set_var(strlit "wd")v s)in *;assert(Pb:Ya b(strlit "pl")pl)by(apply Yav;[discriminate|exact P]).
destruct(YaAC _ _ _ _ YwW start b z ret At Tail)as(x & fin & Read & Here & Body & End2).
rewrite(YdLu b pl 56(n2w n)x Pb Len Read)in *.
set(c:=set_var(strlit "nwd")(ValWord(n2w n))b)in *.
destruct(YaB YdeD _ _ _ _ eq_refl Body)as(d & Alloc & Part).
destruct(YaB YgTT _ _ _ _ eq_refl Part)as(e & Zero & Part2).
destruct(Qav.Ydl(Yaxh Withdrawals)_ _ _ _(fun x y v X=>YfQ(Yaxh Withdrawals)eq_refl x y _ X)Part2)as(f & Loop & After).
destruct(YlLC c d hp n(YN _ _(proj1 M)_ _ Here)H(proj2 Range) (YaS _ _ _)Cap Alloc)as(L & Mem & ArenaFloor & Size).
destruct(YcU _ _ _ _ Zero)as(i0 & Ev & ->);injection Ev as <-;set(en:=set_var(strlit "i")(ValWord(n2w 0))d)in *.
assert(Al:reached YwW start(Seq(Yaxh Withdrawals)YdeC)en)
by(eapply reached_child;[eapply reached_child;[exact Here|apply seq_right_run;exact Alloc]|apply seq_right_run;exact Zero]).
assert(Alp:reached YwW start(Yaxh Withdrawals)en)by(eapply reached_child;[exact Al|apply seq_left_run]).
assert(Back:reached YwW start YdeC f)by(eapply reached_child;[exact Al|apply seq_right_run;exact Loop]).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(Yam _ _ Keys YwW start _ _(proj1 M)eq_refl Alp))as Key.
assert(Nen:Ya en(strlit "nwd")(n2w n))by(unfold en,c,b,Ya;cbn[set_var set_locals locals];rewrite L;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ren:Ya en(strlit "roots")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;reflexivity).
pose proof(YgB2 Withdrawals en f hp scratch n(path_mapped _ _ _ _ M Alp)ArenaFloor(eq_trans Key Sc)Safe Cap ltac:(lia)Ren Nen(YaS _ _ _)ltac:(discriminate)Loop)as W.
assert(Save:forall k w,k<>strlit "i" ->Ya en k w ->Ya f k w).
{ intros k w Diff V;assert(B:nested_stride k(Yaxh Withdrawals)=Some 0)by(cbn[Yaxh YbvU Ycvn YcyX nested_stride break_free counter_effect];destruct(decide _);congruence || reflexivity).
pose proof(YhS k _ 0 B en w V)as Fw;rewrite Loop,(proj1 WORD_ADD_0)in Fw;exact Fw. }
assert(K:forall k w,k<>strlit "i" ->k<>strlit "roots" ->k<>strlit "nwd" ->k<>strlit "wd" ->Ya s k w ->Ya f k w).
{ intros k w Ki Kr Kn Kw X;apply Save;[exact Ki|];unfold en,Ya;cbn[set_var set_locals locals];rewrite L;unfold c,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact X. }
rewrite Last in Back,After;destruct(YgB1 Withdrawals start f fin ch scratch n hp ret YbA8 M Floor Sc Back
ltac:(apply K;congruence || discriminate)ltac:(apply K;congruence || discriminate) (Save(strlit "nwd") (n2w n)ltac:(discriminate)Nen)Cap Fit Safe After)
as(u & Next & Body2 & _ & Lu & W2).
exists u,fin;split;[exact Next|];split;[exact Body2|];split;[exact(eq_trans End End2)|].
split;[unfold Ya;rewrite Lu;apply K;congruence || discriminate|];split;[unfold Ya;rewrite Lu;apply K;congruence || discriminate|];
split;[unfold Ya;rewrite Lu;apply K;congruence || discriminate|].
intros a Old Sep;rewrite(W2 a Old Sep),(W a ltac:(lia)Sep);change(memory d a=memory s a);rewrite Mem;reflexivity.
Qed.
End QbB1.

Module QbFy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Import Qbyz.
Import QbB1.
Definition YeQt:=discard "htr_pbytes"[YaJf 64;YaJf 72;Ybsj 544].
Definition Ydvp:=discard "htr_pcontainer"[loc "ch";panLang.Const(n2w 19);loc "out"].
Definition YeSb:=quote_fields YbA8.
Definition YeR8:=quote_fields(skip_fields 3 YbA8).
Definition YgB0:=emit_field_prefix YeR8(Seq Ydvp release_return).
Example payload_last_shape:YbA8=emit_field_prefix YeSb(Seq YeQt YgB0) /\
forallb(field_fits 608)YeSb=true /\forallb(field_fits 608)YeR8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YgBZ {F}(start s t:state 64 F)ch ops tail ret:
mapped start ->YaG(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->forallb(field_fits 608)ops=true ->
Ya s(strlit "ch")ch ->reached YwW start(emit_field_prefix ops tail)s ->evaluate(emit_field_prefix ops tail,s)=(Some(panSem.Return ret),t) ->
exists u,reached YwW start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\
forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M F0 Fit Test;refine(Yes5 _ _ _ _ M Fit _ ops Test tail s t ret);
intros p st Path Mark;apply(Yc1u start _ M F0 _ _ Path);unfold Ycvm;rewrite Mark;reflexivity.
Qed.
Lemma Yj6U {F}(s t:state 64 F)hp out:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Ydvp,s)=(None,t) ->Yakk s t hp out.
Proof.
intros M H Hi O Fit E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & z & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s(loc "ch"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_pcontainer")=Some([(strlit "ch",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pcontainer,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(YgHe en z hp out 19 rv M H Hi _ _ ltac:(lia)Fit Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yj63 {F}(start s t:state 64 F)ch pl out scratch n ret:
mapped start ->YaG(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached YwW start YbA8 s ->Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->
w2n pl+136<=w2n ch ->w2n ch+608<=dimword 64 ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
memory s(pl+n2w 72)%w=panSem.Word(n2w n) ->n<=2^32 ->
evaluate(YbA8,s)=(Some(panSem.Return ret),t) ->Yag7 s t ch scratch out.
Proof.
intros M Floor Sc At Ch P O Gap Fit Safe Room Len Cap E;destruct payload_last_shape as(Shape & Before & After);rewrite Shape in At,E.
destruct(YgBZ start s t ch YeSb _ ret M Floor Fit Before Ch At E)as(b & Sb & B & Lb & W1).
destruct(YaB YeQt _ _ _ _ eq_refl B)as(z & Bal & Tail).
assert(Here:reached YwW start YeQt b)by(eapply reached_child;[exact Sb|apply seq_left_run]).
assert(Next:reached YwW start YgB0 z)by(eapply reached_child;[exact Sb|apply seq_right_run;exact Bal]).
destruct(Yc1u start _ M Floor _ _ Here eq_refl)as(hp & H & Lo & Hi).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(Yam _ _ Keys YwW start _ _(proj1 M)eq_refl Here))as Key.
pose proof(proj1(YxW _ _ _ _ Bal))as Lz;assert(Cb:Ya b(strlit "ch")ch)by(unfold Ya;rewrite Lb;exact Ch).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
destruct(YbI _ _ _ _ _ Bal Logic.I)as(vs & pc & ls & rt & rv & zz & Args & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval b(YaJf 64)),(eval b(YaJf 72))as[val|]eqn:Read;try discriminate Args.
rewrite(YdLu b pl 72(n2w n)val Pb ltac:(rewrite(W1(pl+n2w 72)%w ltac:(rewrite Yq;lia));exact Len)Read)in Read.
assert(D:w2n(ch+n2w 544)%w=w2n ch+544)by(apply Yq;lia).
pose proof(YgCU b z _ _ _ hp(ch+n2w 544)%w n scratch(path_mapped _ _ _ _ M Here)H Hi(Ybc _ _ _(n2w 544)Cb)
Read Cap(eq_trans Key Sc)Safe ltac:(lia)Bal)as W2.
destruct(YgBZ start z t ch YeR8 _ ret M Floor Fit After ltac:(unfold Ya;rewrite Lz;exact Cb)Next Tail)as(f & Sf & Finish & Lf & W3).
destruct(YaB Ydvp _ _ _ _ eq_refl Finish)as(y & Hash & Close).
destruct(YaB Y8P _ _ _ _ eq_refl Close)as(last & Release & Done).
assert(EndSite:reached YwW start Ydvp f)by(eapply reached_child;[exact Sf|apply seq_left_run]).
destruct(Yc1u start _ M Floor _ _ EndSite eq_refl)as(hpf & Hf & Low & High).
pose proof(Yj6U f y hpf out(path_mapped _ _ _ _ M EndSite)Hf High ltac:(unfold Ya;rewrite Lf,Lz,Lb;exact O)Room Hash)as W4.
intros a Old Sep Outside;rewrite(YoG _ _ _ Done);change(memory last a=memory s a);
rewrite(YaQ2 y last(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(YN _ _(proj1 M)_ _ EndSite))Release).
rewrite(W4 a ltac:(lia)Outside),(W3 a Old),(W2 a ltac:(lia)Sep ltac:(left;lia));exact(W1 a Old).
Qed.
End QbFy.

Module QbFz.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Definition Yj66:=YaZd(strlit "ch")(Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)])YbLQ.


Theorem YgB4 {F}(s t:state 64 F)hp pl out scratch n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n pl+136<=w2n hp ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->evaluate(YwW,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached YwW s YaJg u /\evaluate(YaJg,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
Ya u(strlit "pl")pl /\Ya u(strlit "ch")hp /\Ya u(strlit "out")out /\w2n hp+608<=dimword 64 /\
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M H Hi P O Sc Safe Gap Len Bound Run.
destruct(YaAC(strlit "raw")One(YaJf 0)Yj66 YwW s s t ret(reached_root _ _)Run)
as(v & z & _ & Site & Alloc & End).
set(b:=set_var(strlit "raw")v s)in *.
destruct(YfpS b z(strlit "ch")(Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)])YbLQ hp 608 ret
M H Hi ltac:(vm_compute;reflexivity)ltac:(intro;reflexivity)Alloc)as(c & fin & Here & Ch & Vars & Fit & Mem & Body & End2).
assert(At:reached YwW s YbLQ c)by(exact(Qaa.Yn _ _ _ _ _ _ Site Here)).
assert(Floor:YaG(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(Yj7n s c fin hp ret M Floor Fit Ch At Body)as(x & AtX & Bx & Lx & Prefix).
assert(Pc:Ya c(strlit "pl")pl)by(apply(Vars(strlit "pl")pl ltac:(discriminate)ltac:(discriminate));apply Yav;[discriminate|exact P]).
assert(Oc:Ya c(strlit "out")out)by(apply(Vars(strlit "out")out ltac:(discriminate)ltac:(discriminate));apply Yav;[discriminate|exact O]).
assert(LenX:memory x(pl+n2w 24)%w=panSem.Word(n2w n)).
{ rewrite(Prefix(pl+n2w 24)%w ltac:(rewrite Yq;pose proof(w2n_lt hp);lia)),Mem;exact Len. }
destruct(Yj62 s x fin hp pl scratch n ret M Floor Sc Safe Fit ltac:(unfold Ya;rewrite Lx;exact Ch)
ltac:(unfold Ya;rewrite Lx;exact Pc)LenX Bound AtX Bx)as(u & Next & Tail & Lu & W).
exists u,fin;split;[exact Next|];split;[exact Tail|];split;[exact(eq_trans End End2)|].
split;[unfold Ya;rewrite Lu,Lx;exact Pc|];split;[unfold Ya;rewrite Lu,Lx;exact Ch|];split;[unfold Ya;rewrite Lu,Lx;exact Oc|].
split;[exact Fit|];intros a Old Sep;rewrite(W _ Old Sep),(Prefix _ Old),Mem;reflexivity.
Qed.
End QbFz.

Module QawY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Import Qbyz.
Import QbB1.
Import QbFy QbFz.
Definition YaXW(mem:word 64->word_lab 64)pl off:=exists n,n<=2^32 /\mem(pl+n2w off)%w=panSem.Word(n2w n).
Definition YaJd(mem:word 64->word_lab 64)(pl hp scratch:word 64):=
w2n scratch+32<=w2n pl /\w2n pl+136<=w2n hp /\YaXW mem pl 24 /\YaXW mem pl 56 /\YaXW mem pl 72 /\
exists txs ntx,mem(pl+n2w 32)%w=panSem.Word txs /\mem(pl+n2w 40)%w=panSem.Word(n2w ntx) /\ntx<=2^32 /\
(0<ntx ->w2n scratch+32<=w2n txs) /\w2n txs+16*ntx<=w2n hp /\YabT mem txs ntx.
Lemma Yds1 {F}(s t:state 64 F)hp scratch pl off:w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->off+8<=136 ->
YaQs s t hp scratch ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w.
Proof. intros Low Gap Off Frame;assert(A:w2n(pl+n2w off)%w=w2n pl+off)by(apply Yq;pose proof(w2n_lt hp);lia);apply Frame;[lia|right;lia]. Qed.
Theorem Yjhi {F}(s t:state 64 F)hp pl out scratch ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
YaJd(memory s)pl hp scratch ->evaluate(YwW,s)=(Some(panSem.Return ret),t) ->Yag7 s t hp scratch out.
Proof.
intros M H Hi P O Sc Room(Low & Gap & (extra & ExtraBound & Extra) & (nwd & WCap & WCount) & (bal & BCap & BCount) &
txs & ntx & Tx & TxCount & TCap & TLow & TFit & Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaG(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YgB4 s t hp pl out scratch extra ret M H Hi P O Sc Safe Gap Extra ExtraBound E)
as(b & t1 & At & Body & End & Pb & Ch & Ob & ChFit & W1).
pose proof(Yds1 s b hp scratch pl)as Cell1.
destruct(Yj7h s b t1 hp pl out txs ntx scratch ret M Floor Sc At Ch Ob Pb
ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)
Safe TLow TFit ltac:(destruct(N.eq_dec ntx 0)as[->|Pos];[intros j J;lia|exact(YhkX s b hp scratch ntx txs(TLow ltac:(lia))TFit Sizes W1)])TCap ChFit Body)
as(c & t2 & roots & Next & Withdraw & End2 & Hr & Range & Cc & Oc & Pc & Mark & W2).
assert(Wc:YaQs s c hp scratch)by(intros a Old Sep;exact(eq_trans(W2 a Old Sep)(W1 a Old Sep))).
destruct(Yj7s s c t2 roots hp pl out scratch nwd ret M Floor Sc Next Hr Range Cc Pc Oc Mark
ltac:(rewrite(Yds1 s c hp scratch pl 56 Low Gap ltac:(lia)Wc);exact WCount)WCap Safe ChFit Withdraw)
as(u & fin & Here & Tail & End3 & Cu & Pu & Ou & W3).
assert(Wu:YaQs s u hp scratch)by(intros a Old Sep;exact(eq_trans(W3 a Old Sep)(Wc a Old Sep))).
pose proof(Yj63 s u fin hp pl out scratch bal ret M Floor Sc Here Cu Pu Ou Gap ChFit Safe Room
ltac:(rewrite(Yds1 s u hp scratch pl 72 Low Gap ltac:(lia)Wu);exact BCount)BCap Tail)as Last.
intros a Old Sep D;rewrite End,End2,End3,(Last a Old Sep D);exact(Wu a Old Sep).
Qed.
End QawY.

Module QbMU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Definition YeQx p:=invokes_name(strlit "htr_plist_chunks")p || invokes_name(strlit "htr_requests")p || YdGz p.
Example payload_digest_writers:forallb(YaE YeQx Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yj60 {F}(start:state 64 F)ch scratch:
mapped start ->Yo start ch ->w2n ch<=w2n Yy ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
forall p st,reached Y5B start p st ->YeQx p=true ->
YaG(w2n ch)(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch).
Proof.
intros M H Hi Sc p st Path Mark;split.
- refine(Ym0 Y5B start _(proj1 M)_ YeQx payload_digest_writers eq_refl eq_refl _ p st Path Mark).
+ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)Y5B start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
+ exists ch;split;[exact H|lia].
- destruct length_path_checks as(_ & Keys & _);rewrite(proj2(Yam _ _ Keys Y5B start p st(proj1 M)eq_refl Path));exact Sc.
Qed.
Theorem Yj7i {F}(start s t:state 64 F)ch si rq out scratch n ret:
mapped start ->Yo start ch ->w2n ch<=w2n Yy ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached Y5B start YbTz s ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->Ya s(strlit "out")out ->
w2n scratch+32<=w2n si ->w2n scratch+32<=w2n rq ->w2n si+40<=w2n ch ->w2n rq+80<=w2n ch ->
w2n ch+128<=dimword 64 ->w2n out+32<=dimword 64 ->memory s(si+n2w 16)%w=panSem.Word(n2w n) ->n<=2^32 ->
memory s(si+n2w 32)%w=panSem.Word rq ->YaiR(memory s)rq ->
evaluate(YbTz,s)=(Some(panSem.Return ret),t) ->Yag7 s t ch scratch out.
Proof.
intros M Hp Hlim Sc Site Si Ch Out Ss Sr SiFit RqFit ChFit Safe Count Cap Ptr Table E.
destruct(YaB Yd4f _ _ _ _ eq_refl E)as(u & V & Rest).
destruct(YaB YePZ _ _ _ _ eq_refl Rest)as(b & Copy & End).
destruct(YaB YckD _ _ _ _ eq_refl End)as(y & Hash & Merge).
destruct(YaB YeQC _ _ _ _ eq_refl Merge)as(z & Root & Tail).
destruct(YaB Y8P _ _ _ _ eq_refl Tail)as(last & Release & Done).
assert(Av:reached Y5B start Yd4f s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Au:reached Y5B start(Seq YePZ(Seq YckD YetG))u)
by(eapply reached_child;[exact Site|apply seq_right_run;exact V]).
assert(Ab:reached Y5B start(Seq YckD YetG)b)
by(eapply reached_child;[exact Au|apply seq_right_run;exact Copy]).
assert(Ah:reached Y5B start YckD b)by(eapply reached_child;[exact Ab|apply seq_left_run]).
assert(Ar:reached Y5B start YeQC y)
by(eapply reached_child;[eapply reached_child;[exact Ab|apply seq_right_run;exact Hash]|apply seq_left_run]).
pose proof(Yj60 start ch scratch M Hp Hlim Sc)as Obs.
destruct(Obs _ _ Av eq_refl)as((hv & Hv & Lv & HighV) & Sv);
destruct(Obs _ _ Ah eq_refl)as((hh & Hh & Lh & HighH) & Sh);
destruct(Obs _ _ Ar eq_refl)as((hr & Hr & Lr & HighR) & _).
pose proof(YlIG s u si ch hv scratch n(path_mapped _ _ _ _ M Av)Hv HighV Sv Si Ch Count Cap ltac:(lia)ChFit V)as Fv.
assert(Slots:forall off,off<=96 ->w2n(ch+n2w off)%w=w2n ch+off)by(intros;apply Yq;lia).
assert(S32:w2n(si+n2w 32)%w=w2n si+32)by(apply Yq;lia).
pose proof(proj1(YxW _ _ _ _ V))as Lu;pose proof(proj1(YxW _ _ _ _ Copy))as Lb;pose proof(proj1(YxW _ _ _ _ Hash))as Ly.
assert(Chu:Ya u(strlit "ch")ch)by(unfold Ya;rewrite Lu;exact Ch).
pose proof(Qee.copy_call_range u b(Ybsj 64)(YaOJ 24)(panLang.Const(n2w 32)) (ch+n2w 64)%w 32
(YN _ _(proj1 M)_ _ Au)(Ybc _ _ _ _ Chu)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite Slots by lia;lia)Copy)as Fc.
assert(Tu:YaiR(memory u)rq)by(eapply(YfPM s u hv scratch(ch+n2w 32)%w rq Table Sr);[lia|left;rewrite Slots by lia;lia|exact Fv]).
assert(Tb:YaiR(memory b)rq).
{ apply(Yeeq _ _ _ Tu);intros off Sel;assert(K:off+8<=80)by(destruct Sel as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
apply Fc;left;rewrite Slots by lia;rewrite Yq;lia. }
assert(Pb:memory b(si+n2w 32)%w=panSem.Word rq).
{ rewrite(Fc(si+n2w 32)%w ltac:(left;rewrite Slots by lia;lia)),(Fv(si+n2w 32)%w ltac:(lia)ltac:(right;lia)ltac:(left;rewrite Slots by lia;lia));exact Ptr. }
pose proof(YkIL b y si ch hh rq scratch(path_mapped _ _ _ _ M Ah)Hh HighH Sh
ltac:(unfold Ya;rewrite Lb,Lu;exact Si)ltac:(unfold Ya;rewrite Lb;exact Chu)Pb Sr ltac:(lia)ChFit Tb Hash)as Fh.
assert(Oy:Ya y(strlit "out")out)by(unfold Ya;rewrite Ly,Lb,Lu;exact Out).
pose proof(YdGw y z(loc "ch")(panLang.Const(n2w 4))(panLang.Const(n2w 4))(loc "out")hr out 4
(YN _ _(proj1 M)_ _ Ar)Hr HighR Oy eq_refl ltac:(change(4<=288230376151711744);lia)Safe Root)as Fr.
intros a Old Sep Outside;rewrite(YoG _ _ _ Done);change(memory last a=memory s a);
rewrite(YaQ2 z last(eq_trans(evaluate_code_invariant _ _ _ _ Root)(YN _ _(proj1 M)_ _ Ar))Release).
rewrite(Fr a ltac:(lia)Outside),(Fh a ltac:(lia)Sep ltac:(left;rewrite Slots by lia;lia)),(Fc a ltac:(left;rewrite Slots by lia;lia)).
exact(Fv a ltac:(lia)Sep ltac:(left;rewrite Slots by lia;lia)).
Qed.
End QbMU.

Module QbqJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Import Qbyz.
Import QbB1.
Import QbFy QbFz.
Import QawY QbMU.
Import Qgk QUp QVt.
Definition Yg9g:exp 64:=Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Lower(loc "o")(loc "first");Cmp Lower(loc "len")(loc "o");Cmp Lower(loc "o")(loc "prev")]).
Lemma Ye9C {F}(s t:state 64 F)curr first len prev:
code s=Yi ->Ya s(strlit "o")curr ->Ya s(strlit "first")first ->Ya s(strlit "len")len ->Ya s(strlit "prev")prev ->
evaluate(Ybzl,s)=(None,t) ->w2n prev<=w2n curr<=w2n len /\t=s.
Proof.
intros C O A L P E;destruct(YUU s t Yg9g(n2w 23)C E)as(G & ->);split;[|reflexivity].
cbn[Yg9g loc eval extra.OPT_MMAP]in G;rewrite O,A,L,P in G;cbn[asm.word_cmp ValWord]in G;rewrite !word_lo_w2n in G.
destruct(N.ltb_spec(w2n curr)(w2n first)),(N.ltb_spec(w2n len)(w2n curr)),(N.ltb_spec(w2n curr)(w2n prev));try discriminate G;lia.
Qed.
Lemma Ykc8 arr j:((arr-n2w 8)+n2w((j+1)*16))%w=YpN arr j.
Proof. unfold YpN;rewrite <-!word_add_n2w,<-!word_mul_n2w;stack_removeProof.wring. Qed.
Lemma YdfA {F}(s t:state 64 F)key high low arr j hi lo:
Ya s(strlit "arr")arr ->Ya s key(n2w(j+1)) ->Ya s(strlit high)hi ->Ya s(strlit low)lo ->w2n lo<=w2n hi ->
evaluate(panLang.Store(YaYp key)(Op Sub[loc high;loc low]),s)=(None,t) ->
memory t(YpN arr j)=panSem.Word(n2w(w2n hi-w2n lo)) /\
forall x,x<>YpN arr j ->memory t x=memory s x.
Proof.
intros A I H L Mono E;pose proof(YdNu s key arr(j+1)A I)as Addr;rewrite Ykc8 in Addr.
assert(V:eval s(Op Sub[loc high;loc low])=Some(ValWord(hi-lo)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite H,L;reflexivity).
destruct(YbE _ _ _ _ _ _ Addr V E)as(_ & W & Frame);split;[rewrite <- (word_sub_w2n hi lo ltac:(apply WORD_LS;exact Mono)),n2w_w2n;exact W|exact Frame].
Qed.
Lemma Ye76 {F}(s:state 64 F)j:j<1073741824 ->Ya s(strlit "i")(n2w(j+1)) ->
eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 1)).
Proof.
intros Small I;cbn[eval loc];rewrite I;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs;change(Zs(n2w 0:word 64))with 0%Z;unfold Zs;
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);change(INT_MIN 64)with 9223372036854775808;
destruct(N.leb_spec 9223372036854775808(j+1));[lia|];destruct(Z.ltb_spec 0(Z.of_N(j+1)));[reflexivity|lia].
Qed.
Lemma YlgT {F}(s t:state 64 F)arr j prev curr(len:word 64):
Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "o")curr ->Ya s(strlit "prev")prev ->
w2n prev<=w2n curr<=w2n len ->w2n len<=2^32 ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->YabT(memory s)arr(j-1) ->
evaluate(YajS,s)=(None,t) ->YabT(memory t)arr j.
Proof.
intros A I O P Bounds Cap Small Fit Old E;destruct(N.eq_dec j 0)as[->|Pos];[intros k Lt;lia|].
set(k:=j-1);assert(J:j=k+1)by(unfold k;lia).
rewrite J in I;unfold YajS in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ye76 s k ltac:(lia)I)in E.
change(evaluate(YdNg,s)=(None,t))in E.
destruct(YdfA s t(strlit "i") "o" "prev" arr k curr prev A I O P(proj1 Bounds)E)as(W & Frame).
intros h H;destruct(N.eq_dec h k)as[->|Ne];[exists(w2n curr-w2n prev);split;[lia|exact W]|].
destruct(Old h ltac:(lia))as(b & B & Read);exists b;split;[exact B|rewrite Frame;[exact Read|]].
intro Eq;apply(f_equal w2n)in Eq;unfold YpN in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End QbqJ.

Module QbMV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Import Qbyz.
Import QbB1.
Import QbFy QbFz.
Import QawY QbMU.
Import Qgk QUp QVt.
Import QbqJ.
Theorem Ylhi {F}(s t:state 64 F)arr p len first prev j:
code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "prev")prev ->Ya s(strlit "i")(n2w j) ->
w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->YabT(memory s)arr(j-1) ->
evaluate(split_row,s)=(None,t) ->YabT(memory t)arr j /\exists curr,Ya t(strlit "prev")curr /\w2n curr<=w2n len.
Proof.
intros C A P L Fst Pr I Cap Limit Room Old E;rewrite YcB5 in E.
destruct(YdH _ _ _ _ _ _ E)as(v & last & Read & Body & ->);destruct(Yxb _ _ _ _ Read)as(curr & ->).
set(b:=set_var(strlit "o")(ValWord curr)s)in *.
assert(O:Ya b(strlit "o")curr)by apply YaS.
assert(K:forall key w,key<>strlit "o" ->Ya s key w ->Ya b key w)by(intros;apply Yav;congruence).
destruct(Ya3 _ _ _ _ Body)as(u & Check & Next).
destruct(Ye9C b u curr first len prev C O(K(strlit "first")_ ltac:(discriminate)Fst) (K(strlit "len")_ ltac:(discriminate)L)
(K(strlit "prev")_ ltac:(discriminate)Pr)Check)as(Range & Same);subst u.
destruct(Ya3 _ _ _ _ Next)as(z & Maybe & Rest).
pose proof(YlgT b z arr j prev curr len(K(strlit "arr")_ ltac:(discriminate)A) (K(strlit "i")_ ltac:(discriminate)I)O
(K(strlit "prev")_ ltac:(discriminate)Pr)Range Cap Limit ltac:(lia)Old Maybe)as Sizes.
assert(Kept:forall key w,QaP.framed key YajS=true ->Ya b key w ->Ya z key w)
by(intros key w Test V;unfold Ya;rewrite(QaP.Ybl _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(Ya3 _ _ _ _ Rest)as(y & Ptr & Bumps).
assert(Oz:Ya z(strlit "o")curr)by(exact(Kept _ _ eq_refl O)).
assert(Pz:Ya z(strlit "p")p)by(exact(Kept _ _ eq_refl(K(strlit "p")_ ltac:(discriminate)P))).
pose proof(Yud z(strlit "arr")(strlit "i")arr(n2w j)16
(Kept _ _ eq_refl(K(strlit "arr")_ ltac:(discriminate)A)) (Kept _ _ eq_refl(K(strlit "i")_ ltac:(discriminate)I)))as Addr.
destruct(YbE _ _ _ _ _ _ Addr(Y0D z "p" "o" p curr Pz Oz)Ptr)as(_ & _ & Frame).
destruct(Ya3 _ _ _ _ Bumps)as(f & Prev & Inc);destruct(YcU _ _ _ _ Prev)as(pv & V & ->).
change(eval y(loc "o")=Some pv)in V;assert(Oy:Ya y(strlit "o")curr)by(unfold Ya;rewrite(proj1(Ybi _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr))in Oy;rewrite Oy in V;injection V as <-.
destruct(YcU _ _ _ _ Inc)as(iv & _ & ->);split.
- intros k B;destruct(Sizes k B)as(n & Nc & Cell);exists n;split;[exact Nc|];change(memory y(YpN arr k)=panSem.Word(n2w n)).
rewrite Frame;[exact Cell|];intro Eq;apply(f_equal w2n)in Eq;unfold YpN,Ygh in Eq;rewrite word_mul_n2w,!Yq in Eq by lia;lia.
- exists curr;split;[apply YcI;[discriminate|apply Yav;[discriminate|apply YaS]]|lia].
Qed.
End QbMV.

Module QbFA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Import Qbyz.
Import QbB1.
Import QbFy QbFz.
Import QawY QbMU.
Import Qgk QUp QVt.
Import QbqJ.
Import QbMV.
Lemma Ye9z {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->
j<=n ->n<1073741824 ->eval s YSG=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I N Le Small;cbn[YSG loc eval];rewrite I,N;cbn[ValWord asm.word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem Ylg1 {F} arr p len first n:forall(s t:state 64 F)j prev,
code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->
Ya s(strlit "count")(n2w n) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "prev")prev ->
j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->YabT(memory s)arr(j-1) ->
evaluate(While YSG split_row,s)=(None,t) ->YabT(memory t)arr(n-1) /\exists last,Ya t(strlit "prev")last /\(0<n ->w2n last<=w2n len).
Proof.
intros s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ye9z s j n I Count Le Small)in E.
destruct(N.ltb_spec j n)as[Next|Stop].
2:{ injection E as <-;replace n with j by lia;split;[exact Old|exists prev;auto]. }
cbn[ValWord negb]in E;change(bool_decide((n2w 1:word 64)=n2w 0))with false in E;cbn[negb]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row.
- pose proof(YfQ split_row eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction.
- destruct(Ylhi(dec_clock s)u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia)ltac:(lia)Old Row)as(Sizes & last & Prev & Last).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(K:forall key w,QaP.framed key split_row=true ->Ya s key w ->Ya u key w)
by(intros key w Good V;unfold Ya;rewrite(QaP.Ybl _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(YhS(strlit "i")split_row 1 eq_refl(dec_clock s)(n2w j)I)as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u)ltac:(lia)u eq_refl t(j+1)last(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)
(K(strlit "arr")_ eq_refl A)(K(strlit "p")_ eq_refl P)(K(strlit "len")_ eq_refl L)(K(strlit "first")_ eq_refl Fst)(K(strlit "count")_ eq_refl Count)Inc Prev ltac:(lia)Small Cap Fit
(fun _=>Last)ltac:(replace(j+1-1)with j by lia;exact Sizes)E).
Qed.
End QbFA.

Module Qbti.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Import Qbyz.
Import QbB1.
Import QbFy QbFz.
Import QawY QbMU.
Import Qgk QUp QVt.
Import QbqJ.
Import QbMV.
Import QbFA Qbyy.
Definition Y9e arr n:=panSem.RStruct[ValWord arr;ValWord(n2w n:word 64)].
Theorem Ylhv {F}(s t:state 64 F)arr p len first n ret:
code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->
w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(Ya9R,s)=(Some(panSem.Return ret),t) ->
ret=Y9e arr n /\YabT(memory t)arr n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite YcBZ in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i & z & [= <-] & Init & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init)as(v & fin & Read & Body & ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first))by(apply Yav;[discriminate|exact Fst]).
rewrite V in Read;injection Read as <-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->Ya s key w ->Ya b key w)
by(intros;unfold b;apply Yav;[congruence|apply Yav;congruence]).
destruct(Qav.Ydl(While YSG split_row)_ _ _ _(fun st fin r X=>YfQ(While YSG split_row)eq_refl st fin _ X)Body)as(u & Loop & Tail).
assert(Ib:Ya b(strlit "i")(n2w 0))by(apply Yav;[discriminate|apply YaS]).
assert(Ab:Ya b(strlit "arr")arr)by(apply K;congruence || discriminate).
assert(Lb:Ya b(strlit "len")len)by(apply K;congruence || discriminate).
assert(Nb:Ya b(strlit "count")(n2w n))by(apply K;congruence || discriminate).
destruct(Ylg1 arr p len first n b u 0 first C Ab(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)
Lb(K(strlit "first")_ ltac:(discriminate)ltac:(discriminate)Fst)Nb Ib ltac:(apply YaS)
ltac:(lia)Small Cap Fit ltac:(lia)ltac:(intros j B;lia)Loop)as(Sizes & last & Prev & Bound).
assert(Ku:forall key w,QaP.framed key(While YSG split_row)=true ->Ya b key w ->Ya u key w)
by(intros key w Good H;unfold Ya;rewrite(QaP.Ybl _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku(strlit "arr")_ eq_refl Ab)as Au;pose proof(Ku(strlit "count")_ eq_refl Nb)as Nu;pose proof(Ku(strlit "len")_ eq_refl Lb)as Lu.
destruct(YcM _ _ _ _ _ _ Tail)as(y & Put & End).
pose proof(proj1(Ybi _ _ _ _ Put))as Ly.
assert(Ay:Ya y(strlit "arr")arr)by(unfold Ya;rewrite Ly;exact Au).
assert(Ny:Ya y(strlit "count")(n2w n))by(unfold Ya;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn[Ycbs evaluate_body eval loc extra.OPT_MMAP]in End;rewrite Ay,Ny in End;cbn[option.OPTION_BIND option_map]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[reflexivity|];change(YabT(memory y)arr n);destruct(N.eq_dec n 0)as[->|Pos];[intros j B;lia|].
set(k:=n-1);assert(Eq:n=k+1)by(unfold k;lia);rewrite Eq in Nu.
destruct(YdfA u y(strlit "count") "len" "prev" arr k len last Au Nu Lu Prev(Bound ltac:(lia))Put)as(W & Frame).
intros j J;destruct(N.eq_dec j k)as[->|Ne];[exists(w2n len-w2n last);split;[lia|exact W]|].
destruct(Sizes j ltac:(lia))as(bytes & SmallB & Read);exists bytes;split;[exact SmallB|rewrite Frame;[exact Read|]].
intro D;apply(f_equal w2n)in D;unfold YpN in D;rewrite !Yq in D by lia;lia.
Qed.
End Qbti.

Module QcBZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Import Qbyz.
Import QbB1.
Import QbFy QbFz.
Import QawY QbMU.
Import Qgk QUp QVt.
Import QbqJ.
Import QbMV.
Import QbFA Qbyy.
Import Qbti ProtectedGlobal.
Theorem YhBq {F}(s t:state 64 F)hp p len first n ret:mapped s ->
Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->
evaluate(YaEn,s)=(Some(panSem.Return ret),t) ->
ret=Y9e hp n /\YabT(memory t)hp n /\YaG(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & fin & Args & Look & Run & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nw in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdK en z _ val(proj1 M)eq_refl Run)as(arr & Ptr & Room & Limit & -> & _ & Gl)end.
change(Yo s arr)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(Yaa hp(n2w n*n2w 16)%w))in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end;pose proof(YP _ _ _ _ Run M)as Mb.
assert(C:code b=Yi)by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->Ya s k w ->Ya b k w)by(intros k w Ne V;unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact V).
pose proof(w2n_lt(Yaa hp(n2w n*n2w 16)%w))as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(Ylhv b fin hp p len first n ret C(YaS _ _ _) (K(strlit "p")_ ltac:(discriminate)P)
(K(strlit "len")_ ltac:(discriminate)L)(K(strlit "first")_ ltac:(discriminate)Fst)(K(strlit "count")_ ltac:(discriminate)Nw)Small Cap ltac:(lia)Tail)as(Answer & Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(Yaa hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound(strlit "heap_ptr")_(@Yvk F(strlit "heap_ptr")4)Ya9R eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
End QcBZ.

Module QbV7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Import Qbyz.
Import QbB1.
Import QbFy QbFz.
Import QawY QbMU.
Import Qgk QUp QVt.
Import QbqJ.
Import QbMV.
Import QbFA Qbyy.
Import Qbti ProtectedGlobal.
Import QcBZ.
Import ast.
Definition Ybzn(p:prog 64):=match p with Seq q _=>q|_=>panLang.Skip end.
Definition YcB6:=panLang.Shift Lsr(loc "first")(panLang.Const(n2w 2)):exp 64.
Lemma Ylg5 {F}(s t:state 64 F)hp p len ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->
evaluate(YabC,s)=(Some(panSem.Return ret),t) ->
exists n,n<1073741824 /\ret=Y9e hp n /\YabT(memory t)hp n /\YaG(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(YaB(Ybzn YabC)YcB2 _ _ _ eq_refl E)as(u & Low & Decl).
destruct(YUU s u _(n2w 20)(proj1 M)Low)as(_ & ->).
destruct(returned_decl(strlit "first")One YdYw YbQA _ _ _ Decl)as(v & z & R & Body & ->).
destruct(installed_split_first F s v R)as(first & -> & FirstFit);set(b:=set_var(strlit "first")(ValWord first)s)in *.
destruct(YaB(Ybzn YbQA) (Dec(strlit "count")One YcB6 Ycbm)_ _ _ eq_refl Body)as(w & Checked & Counted).
destruct(YUU b w _(n2w 21)(proj1 M)Checked)as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted)as(v & fin & Count & More & ->).
assert(Fb:Ya b(strlit "first")first)by apply YaS.
cbn[YcB6 loc eval]in Count;rewrite Fb in Count;injection Count as <-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b)in *.
destruct(YaB(Ybzn Ycbm)YaEn _ _ _ eq_refl More)as(y & Lim & Alloc).
destruct(YUU c y _(n2w 22)(proj1 M)Lim)as(_ & ->).
assert(Small:w2n cnt<1073741824)by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->Ya s k w ->Ya c k w)by(intros;unfold c,b;apply Yav;[congruence|apply Yav;congruence]).
exists(w2n cnt);split;[exact Small|];exact(YhBq c fin hp p len first(w2n cnt)ret M H Hi
(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)(K(strlit "len")_ ltac:(discriminate)ltac:(discriminate)L)
ltac:(apply Yav;[discriminate|exact Fb])ltac:(rewrite n2w_w2n;apply YaS)Small Cap Alloc).
Qed.
Theorem YeBB {F}(s t:state 64 F)hp p len ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->
evaluate(YahT,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=Y9e arr n /\n<1073741824 /\YabT(memory t)arr n /\(0<n ->arr=hp) /\YaG(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq YaEo YabC,s)=(Some(panSem.Return ret),t))in E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0)then n2w 1 else n2w 0)))by(cbn[loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn YaEo s)in E;change YaEo with(If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)with
|(None,u)=>evaluate(YabC,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as <- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[intros k B;lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n Yy);lia]].
- change(match evaluate(panLang.Skip,s)with |(None,u)=>evaluate(YabC,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;destruct(Ylg5 s t hp p len ret M H Hi P L Cap E)as(n & Small & Answer & Sizes & Heap).
exists hp,n;auto.
Qed.
End QbV7.

Module Qa49.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Import Qbyz.
Import QbB1.
Import QbFy QbFz.
Import QawY QbMU.
Import Qgk QUp QVt.
Import QbqJ.
Import QbMV.
Import QbFA Qbyy.
Import Qbti ProtectedGlobal.
Import QcBZ.
Import ast.
Import QbV7 Qa2J.
Definition Yb58:=match YakA with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yb6c:exp 64:=Op Add[loc "p";loc "o_txs"].
Definition Yb6b:exp 64:=Op Sub[loc "o_wd";loc "o_txs"].
Example payload_split_instruction:YakA=DecCall(strlit "txs")(Comb[One;One])(strlit "ssz_split_var_list")
[Yb6c;Yb6b;panLang.Const(n2w 9223372036854775807)]Yb58.
Proof. reflexivity. Qed.
Lemma YdLy(a l lim:word 64)pc ls rt:lookup_code Yi(strlit "ssz_split_var_list")[ValWord a;ValWord l;ValWord lim]=Some(pc,(ls,rt)) -> pc=YahT /\ ls=(FEMPTY |+ (strlit "p",ValWord a) |+ (strlit "len",ValWord l) |+ (strlit "lim",ValWord lim)).
Proof. assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(YahT,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
Theorem YgB8 {F}(s t:state 64 F)hp p lo hi out:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "p")p ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")hi ->
w2n lo<=w2n hi ->w2n hi<=2^32 ->
evaluate(YakA,s)=(Some(panSem.Return out),t) ->
exists arr n(b last:state 64 F),n<1073741824 /\YabT(memory b)arr n /\(0<n ->arr=hp) /\
YaG(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(Y9e arr n) /\
(forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b /\
(forall start,mapped start ->reached QG.entry_call start YakA s ->8<=w2n hp ->
YaFF s b hp) /\
evaluate(Yb58,b)=(Some(panSem.Return out),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap E;rewrite payload_split_instruction in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:QJ.entry_call s(strlit "ssz_split_var_list") [Yb6c;Yb6b;panLang.Const(n2w 9223372036854775807)]pc ls rt)by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Zero in E;discriminate E).
cbn[extra.OPT_MMAP Yb6c Yb6b loc eval]in Args;rewrite P,L,U in Args;injection Args as <-.
rewrite(proj1 M)in Look;destruct(YdLy _ _ _ _ _ _ Look)as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32)by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YeBB en z hp(p+(lo+n2w 0))%w(hi-lo)%w val M H Fit ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)B Call)as(arr & n & -> & Small & Sizes & Where & Heap)end.

lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact Sizes|];split;[exact Where|];split;[exact Heap|].
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(YP _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached QG.entry_call start YahT st)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);
exact(YcpQ start st z _ hp Ms M R H ltac:(lia)Call)end.
Qed.
End Qa49.

Module Qbav.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Import Qbyz.
Import QbB1.
Import QbFy QbFz.
Import QawY QbMU.
Import Qgk QUp QVt.
Import QbqJ.
Import QbMV.
Import QbFA Qbyy.
Import Qbti ProtectedGlobal.
Import QcBZ.
Import ast.
Import QbV7 Qa2J.
Import Qa49.
Definition Yc1v:=match Yb58 with Seq _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem YgCa {F}(s t:state 64 F)pl arr n out:Ya s(strlit "pl")pl ->
FLOOKUP(locals s)(strlit "txs")=Some(Y9e arr n) ->w2n pl+136<dimword 64 ->
(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=dimword 64 ->YabT(memory s)arr n ->
evaluate(Yb58,s)=(Some(panSem.Return out),t) ->
exists u,memory u(pl+n2w 32)%w=panSem.Word arr /\memory u(pl+n2w 40)%w=panSem.Word(n2w n) /\YabT(memory u)arr n /\
(forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) /\locals u=locals s /\globals u=globals s /\
evaluate(Yc1v,u)=(Some(panSem.Return out),t).
Proof.
intros P Tx Fit Apart Span Sizes E.
destruct(YcM _ _ _ _ _ _ E)as(b & Put & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(u & Save & End).
destruct(Ybi _ _ _ _ Put)as(Lb & Gb);destruct(Ybi _ _ _ _ Save)as(Lu & Gu).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(F0:eval s(panLang.RField 0(loc "txs"))=Some(ValWord arr))by(cbn[eval loc];rewrite Tx;reflexivity).
assert(F1:eval b(panLang.RField 1(loc "txs"))=Some(ValWord(n2w n)))by(cbn[eval loc];rewrite Lb,Tx;reflexivity).
destruct(YbE s b _ _ _ _(Ybc s(strlit "pl")pl(n2w 32)P)F0 Put)as(_ & W0 & R0).
destruct(YbE b u _ _ _ _(Ybc b(strlit "pl")pl(n2w 40)Pb)F1 Save)as(_ & W1 & R1).
assert(Frame:forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a)by(intros;rewrite R1,R0;auto).
exists u;split;[rewrite R1;[exact W0|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]|];split;[exact W1|].
split;[|split;[exact Frame|split;[congruence|split;[congruence|exact End]]]].
intros j J;destruct(Sizes j J)as(bytes & Bound & V);exists bytes;split;[exact Bound|rewrite Frame;[exact V| |]];
intro Eq;apply(f_equal w2n)in Eq;unfold YpN in Eq;rewrite !Yq in Eq by lia;specialize(Apart ltac:(lia));lia.
Qed.
End Qbav.

Module Qbtj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QaHl QVk Qbav Qa49.
Import QaX Qav Qcl.
Import QaJD QaIF Qg1 QaBP Q8l.
Theorem Yj7q {F}(s t:state 64 F)offs len extra tx wd bal ret:
code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")(n2w 540) ->Ya s(strlit "len")len ->
Ya s(strlit "n")(n2w 4) ->
memory s(Ygh offs(n2w 0)8)=panSem.Word extra ->memory s(Ygh offs(n2w 1)8)=panSem.Word tx ->
memory s(Ygh offs(n2w 2)8)=panSem.Word wd ->memory s(Ygh offs(n2w 3)8)=panSem.Word bal ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->
w2n extra<=w2n tx /\w2n tx<=w2n wd /\w2n wd<=w2n bal /\w2n bal<=w2n len.
Proof.
intros C O X L Count E0 E1 E2 E3 E.
assert(Next:forall k a b,k+1<4 ->memory s(Ygh offs(n2w k)8)=panSem.Word a ->
memory s(Ygh offs(n2w(k+1))8)=panSem.Word b ->w2n a<=w2n b).
{ intros k a b K A B;destruct(YcpR s t offs(n2w 540)len 4 k ret C O X L Count K ltac:(lia)E)
as(x & y & Rx & Ry & Bound);rewrite A in Rx;rewrite B in Ry;congruence. }
destruct(Yb1H s t offs(n2w 540)len 4 3 ret C O X L Count ltac:(lia)ltac:(lia)E)as(last & Read & Range).
rewrite E3 in Read;injection Read as <-;split;[exact(Next 0 extra tx ltac:(lia)E0 E1)|];split;[exact(Next 1 tx wd ltac:(lia)E1 E2)|];split;[exact(Next 2 wd bal ltac:(lia)E2 E3)|lia].
Qed.
Definition YdLw:prog 64:=panLang.Call(Some(None,None))(strlit "ssz_check_offsets")
[Var Global(strlit "ssz_offs");panLang.Const(n2w 4);panLang.Const(n2w 540);loc "len"].
Lemma Yj7f(scratch len:word 64)pc ls rt:
lookup_code Yi(strlit "ssz_check_offsets")[ValWord scratch;ValWord(n2w 4);ValWord(n2w 540);ValWord len]=Some(pc,(ls,rt)) ->
pc=offsets /\ls=(FEMPTY |+ (strlit "offs",ValWord scratch) |+ (strlit "n",ValWord(n2w 4)) |+ (strlit "fixed",ValWord(n2w 540)) |+ (strlit "len",ValWord len)).
Proof.
assert(Fn:FLOOKUP Yi(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros[= <- <- <-];auto|discriminate].
Qed.
Theorem Yj6S {F}(s t:state 64 F)scratch len extra tx wd bal:
code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "len")len ->
memory s(Ygh scratch(n2w 0)8)=panSem.Word extra ->memory s(Ygh scratch(n2w 1)8)=panSem.Word tx ->
memory s(Ygh scratch(n2w 2)8)=panSem.Word wd ->memory s(Ygh scratch(n2w 3)8)=panSem.Word bal ->
evaluate(YdLw,s)=(None,t) ->
w2n extra<=w2n tx /\w2n tx<=w2n wd /\w2n wd<=w2n bal /\w2n bal<=w2n len.
Proof.
intros C G L E0 E1 E2 E3 Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & z & Args & Look & Body & _).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite L,G in Args;injection Args as <-.
rewrite C in Look;destruct(Yj7f _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>exact(Yj7q en z scratch len extra tx wd bal rv C eq_refl eq_refl eq_refl eq_refl E0 E1 E2 E3 Body)end.
Qed.
End Qbtj.

Module QbqK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QaHl QVk Qbav Qa49.
Import QaX Qav Qcl.
Import QaJD QaIF Qg1 QaBP Q8l.
Import Qabo Qbtj QaNN QJ Qaa.
Fixpoint store_payload_offsets off(keys:list string)(tail:prog 64):prog 64:=
match keys with[]=>tail|k::ks=>Seq(panLang.Store(scratch_field off)(loc k))(store_payload_offsets(off+8)ks tail)end.
Fixpoint scratch_values(mem:word 64->word_lab 64)(scratch:word 64)(off:N)(values:list(word 64)):Prop:=
match values with[]=>True|x::xs=>mem(scratch+n2w off)%w=panSem.Word x /\scratch_values mem scratch(off+8)xs end.
Lemma Yhdx {F} keys:forall off tail(s t:state 64 F)scratch(v:string->word 64)ret,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
(forall k,In k keys ->Ya s(strlit k)(v k)) ->
w2n scratch+off+8*N.of_nat(List.length keys)<dimword 64 ->
evaluate(store_payload_offsets off keys tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\globals u=globals s /\scratch_values(memory u)scratch off(map v keys) /\
(forall a,w2n a<w2n scratch+off ->memory u a=memory s a) /\
(forall root start,reached root start(store_payload_offsets off keys tail)s ->reached root start tail u) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
induction keys as[|k ks IH];intros off tail s t scratch v ret G L Fit E.
- exists s;repeat split;auto.
- destruct(YcM _ _ _ _ _ _ E)as(b & Put & Run).
destruct(YbE s b _(loc k)_(v k) (Ye5m s scratch off G)(L k(or_introl eq_refl))Put)as(_ & W & Other).
destruct(Ybi _ _ _ _ Put)as(Loc & Gl).
cbn[List.length]in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+8)tail b t scratch v ret ltac:(rewrite Gl;exact G)ltac:(intros key K;unfold Ya;rewrite Loc;apply L;right;exact K)ltac:(lia)Run)
as(u & Lu & Gu & Fields & Prev & Site & Body).
assert(Addr:w2n(scratch+n2w off)%w=w2n scratch+off)by(apply Yq;lia).
exists u;split;[congruence|];split;[congruence|];split;[split;[rewrite Prev by lia;exact W|exact Fields]|].
split;[intros a B;rewrite Prev by lia;apply Other;intro Eq;apply(f_equal w2n)in Eq;lia|].
split;[intros root start At;apply Site;eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Put)]|exact Body].
Qed.
Definition YaXX:=["o_extra";"o_txs";"o_wd";"o_bal"].
Definition Yb57:=match YaFh with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _ q))))=>q|_=>panLang.Skip end.
Definition YaJc:=match Yb57 with Seq _(Seq _(Seq _(Seq _(Seq _ q))))=>q|_=>panLang.Skip end.
Example installed_offset_writes:Yb57=store_payload_offsets 0 YaXX(Seq YdLw YaJc).
Proof. reflexivity. Qed.
End QbqK.

Module QcTk.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qabp QaBP QaJD QaIF Qg1 Qav Qam Q8l Qkk Q76.
Lemma YkI1(scratch len:word 64)pc ls rt:
lookup_code Yi(strlit "ssz_check_offsets")[ValWord scratch;ValWord(n2w 3);ValWord(n2w 44);ValWord len]=Some(pc,(ls,rt)) ->
pc=offsets /\ls=(FEMPTY |+ (strlit "offs",ValWord scratch) |+ (strlit "n",ValWord(n2w 3)) |+ (strlit "fixed",ValWord(n2w 44)) |+ (strlit "len",ValWord len)).
Proof. assert(Fn:FLOOKUP Yi(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
Lemma YgTs {F}(s t:state 64 F)scratch lo vh rq len:
code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "nlen")len ->
memory s(scratch+n2w 0)%w=panSem.Word lo ->memory s(scratch+n2w 8)%w=panSem.Word vh ->memory s(scratch+n2w 16)%w=panSem.Word rq ->
evaluate(YbDY,s)=(None,t) ->w2n lo<=w2n vh /\w2n vh<=w2n rq /\w2n rq<=w2n len.
Proof.
intros C G L E0 E1 E2 E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & val & z & Args & Look & Body & _).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,G in Args;injection Args as <-.
rewrite C in Look;destruct(YkI1 _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
pose proof(YcpR entry z scratch(n2w 44)len 3 0 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Body)as(a & b & A & B & H).
pose proof(YcpR entry z scratch(n2w 44)len 3 1 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Body)as(c & d & C1 & D & I).
destruct(Yb1H entry z scratch(n2w 44)len 3 2 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Body)as(e & J & End).
change(memory s(scratch+n2w 0)%w=panSem.Word a)in A;change(memory s(scratch+n2w 8)%w=panSem.Word b)in B;
change(memory s(scratch+n2w 8)%w=panSem.Word c)in C1;change(memory s(scratch+n2w 16)%w=panSem.Word d)in D;change(memory s(scratch+n2w 16)%w=panSem.Word e)in J.
rewrite E0 in A;rewrite E1 in B,C1;rewrite E2 in D,J;injection A as <-;injection B as <-;injection C1 as <-;injection D as <-;injection J as <-;lia.
Qed.
End QcTk.

Module QaRG.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbqK QcTk Qabp QahB QaB QfI Qbe Qag Qab Qav.
Definition YcYM:=["o_pl";"o_vh";"o_rq"].
Lemma YgTv:Ya7d=store_payload_offsets 0 YcYM(Seq YbDY YUI).
Proof. reflexivity. Qed.
Theorem YfCv {F}(start s t:state 64 F)scratch lo vh rq len ret:
mapped start ->reached QG.entry_call start Ya7d s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+24<dimword 64 ->
Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")vh ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")len ->
evaluate(Ya7d,s)=(Some(panSem.Return ret),t) ->
exists b,reached QG.entry_call start YUI b /\evaluate(YUI,b)=(Some(panSem.Return ret),t) /\
locals b=locals s /\globals b=globals s /\w2n lo<=w2n vh /\w2n vh<=w2n rq /\w2n rq<=w2n len.
Proof.
intros M Site Sc Fit Lo Vh Rq Len E;rewrite YgTv in E,Site.
set(v:=fun k:string=>if bool_decide(k="o_pl")then lo else if bool_decide(k="o_vh")then vh else rq).
assert(V:forall k,In k YcYM ->Ya s(strlit k)(v k))by(intros k[<-|[<-|[<-|[]]]];[exact Lo|exact Vh|exact Rq]).
destruct(Yhdx YcYM 0 _ s t scratch v ret Sc V ltac:(change(w2n scratch+0+8*3<dimword 64);lia)E)
as(c & Lc & Gc & (E0 & E1 & E2 & _) & _ & Path & Run).
destruct(YaB YbDY YUI _ _ _ eq_refl Run)as(b & Check & Body).
pose proof(Path _ _ Site)as Rc;pose proof(proj1(path_mapped _ _ _ _ M Rc))as C.
assert(R:reached QG.entry_call start YUI b)by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ Check)]).
destruct(YgTs c b scratch lo vh rq len C ltac:(rewrite Gc;exact Sc)ltac:(unfold Ya;rewrite Lc;exact Len)E0 E1 E2 Check)as(A & B & D).
pose proof(Ydf _(YbP 5)YbDY eq_refl c b _ C Check)as Clean.
assert(Lb:locals b=locals c)by(destruct(YbI _ _ _ _ _ Check Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists b;split;[exact R|];split;[exact Body|];split;[congruence|];split;[exact(eq_trans(f_equal snd Clean)Gc)|auto].
Qed.
End QaRG.

Module QbFB.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qkx Qkq Qak QnN QaF.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QbvN Qaj QkY Qtk.
Import QNI QbFu Qi1 QbFw QbV6 QaRG QaJ Qae Qab.
Definition YdRU input(start final:state 64 HostMemory)base scratch:=
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yaa si(n2w 96)in let np:=(base+n2w 18)%w in
exists b z n ret,reached QG.entry_call start Y1X b /\
evaluate(Y1X,b)=(Some(panSem.Return ret),z) /\memory final=memory z /\
Ya b(strlit "np")np /\Ya b(strlit "nlen")n /\Ya b(strlit "si")si /\
FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\Yo b pl /\
w2n np+w2n n<=w2n si /\w2n scratch+32<=w2n np /\w2n si+96<=w2n pl /\w2n pl<=w2n Yy /\
YaBS b np input 18(w2n n).
Theorem YdqU input(start final:state 64 HostMemory)base scratch:
mapped start ->YcbH input start final base scratch ->YPD input=62 /\YdRU input start final base scratch.

Proof.
intros M(en & last & ret & Visit & Ev & Mem & P & Len & Sc & Hp & Bytes & Low & Room & Cap & Size).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *.
set(n:=n2w(LENGTH input):word 64)in *;change(Yyj input)with(w2n n)in *.
change(w2n si<=2952790016)in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n)by(unfold stop;rewrite <- (n2w_w2n n)at 1;apply Yq;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64)by(change(w2n scratch+16<18446744073709551616);lia).
destruct(Yeho input start en last scratch base n stop ret M Visit Sc ltac:(lia)P Len ltac:(lia)Bytes Ev)
as(First & outer & R1 & E1 & G1 & P1 & N1 & Fit1 & Cells1).
destruct(Ygwy start outer last scratch(base+n2w 2)%w(n-n2w 2)%w si stop ret M R1
ltac:(rewrite G1;exact Sc)ltac:(unfold Yo in *;rewrite G1;exact Hp)P1 N1 ltac:(lia)Cap Fit1 E1)
as(alloc & done1 & wit & R2 & E2 & M1 & G2 & P2 & O & W & Fit2 & Cells2).
destruct(YfpU start alloc done1 scratch(base+n2w 2)%w wit si ret M R2
ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yo in *;rewrite G2,G1;exact Hp)P2 O W ltac:(lia)Cap E2)
as(b & done2 & R3 & E3 & M2 & G3 & SiRoom & Hi & Si & Np & Nlen & Min & Cells3).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16)with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18)by(apply Yq;change(w2n base+18<18446744073709551616);lia).
assert(Window:YaBS b(base+n2w 18)%w input(Y1Y input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes(18+j)ltac:(lia))as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j))by(apply Yq;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j /\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j /\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yq;lia).
assert(Dom:memaddrs b=memaddrs en)by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en)by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by(try lia;intro Eq;apply(f_equal w2n)in Eq;lia);exact Original. }
pose proof(YfCq input start b done2 scratch(base+n2w 18)%w(wit-n2w 16)%w stop ret M R3
ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc)Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia)E3)as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem(eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold Yo;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
Qed.
Theorem YimS input(start final:state 64 HostMemory)base scratch:
mapped start ->YcbH input start final base scratch ->YPD input=62.
Proof. intros M View;exact(proj1(YdqU input start final base scratch M View)). Qed.
Local Opaque guestAst evaluate_decls YcbH.
Theorem Yjhl input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->evaluate(Ygc,s)=(None,t) ->
YPD input=62.
Proof.
intros D At Run;destruct(Yb1F input ctxt s0 k s t D At Run)as(base & scratch & _ & Bytes).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exact(YimS input(set_clock k s0)t base scratch M Bytes).
Qed.
End QbFB.

Module QMT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import QFQ.
Import Qe8 QNI QbvN Qkx QMd Qu1 Qa45 Qi1.
Definition attempt_mark(p:prog 64):=match p with
|Dec k _ _(Seq panLang.Skip(DecCall _ _ f _ _))=>bool_decide(k=strlit "pl") && bool_decide(f=strlit "validate_headers")
|_=>false end.
Example attempt_mark_body:attempt_mark(Yh guestFn_run_attempt)=true.
Proof. reflexivity. Qed.
Example attempt_excluded_callers:forallb(YaE attempt_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbCn(q:prog 64):=forall F root(start s u:state 64 F)p,
mapped start ->reached root start q s ->reached q s p u ->attempt_mark p=true ->
exists d c,reached root start Ygc d /\evaluate(Ygc,d)=(None,c) /\reached Yns c p u.
Lemma YhEM a b:excludes_site attempt_mark outside_array_callers a=true ->
YbCn b ->YbCn(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ attempt_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YhEK k sh e b:attempt_mark(Dec k sh e b)=false ->YbCn b ->YbCn(Dec k sh e b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YhEJ k sh args b:attempt_mark(DecCall k sh(strlit "alloc")args b)=false ->
YbCn b ->YbCn(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ attempt_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YhEL:YbCn(Seq Ygc Yns).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ attempt_excluded_callers Ygc _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem YjA9:YbCn(Yh guestFn_main).
Proof. repeat first[exact YhEL|apply YhEM;[reflexivity|]|apply YhEJ;[reflexivity|]|apply YhEK;[reflexivity|]]. Qed.
Import QbFB Qkq.
Definition YbxH input:= (Y1Y input =? 18) && (YPD input =? 62) && (Yyj input <=? 134217712).
Theorem YeBv input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_run_attempt)u ->YbxH input=true.
Proof.
intros D Path;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(YjA9 HostMemory _ start _ u _ M Site Tail attempt_mark_body)as(d & c & At & Run & Suffix).
unfold YbxH;apply andb_true_iff;split.
- apply andb_true_iff;split;apply N.eqb_eq;[exact(Yjhr input ctxt s0 k d c D At Run)|exact(Yjhl input ctxt s0 k d c D At Run)].
- apply N.leb_le;exact(YjgY input ctxt s0 k d c D At Run).
Qed.
Import Qtt.
End QMT.

Module Qwv.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Definition Ybkg:N:=124210561694904738394287987533624904424673504085473053728019226858.
Definition YepP:N:=10^83.
Definition YeJF(driver:N):=Yajo |+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",Ybkg) |+ (strlit "run_frames",driver).
Definition YeJu:=List.map strlit["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"sk_make";"destroy_storage";"mark_account_created";"set_code";"create_finish";"process_message";"process_create_message";"process_message_call"].
Definition YawR driver:=fold_left YNJ YeJu(YeJF driver).


Import QqD Qdt QbP Qml Qb6 QG3 Qbfw QaET QAb Qaw QU Qb3.
Import alignment.


Example startup_budget_checked:entry_quote YfwR=Some Ybkg.
Proof. vm_compute;reflexivity. Qed.


Definition Ygo8:=100000000000006633708566941265225960334252841913512099404139368265464129407674541329.


Local Opaque Yajo Ybkg YepP Yi Yh.
End Qwv.

Module QMj.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qwv Qa1 Qbj QsH QNH Qb3 QbP QG3 Qb6 QbFm Qay Qdt.
Definition YeuB:=List.map strlit[
"ws_storage_trie";"ws_get_storage";"get_storage";"op_sload";"get_storage_original";"op_sstore";
"start_child";"generic_create";"op_create";"generic_call";"op_call";"op_callcode";"op_delegatecall";
"op_create2";"op_staticcall";"op_dispatch";"rollback_child_access";"finish_child";"frame_epilogue"].




Definition YeuD:=89571714699644032633136825656356630775826095516828596769357053642407980.






Local Opaque Yajo Ybkg Yi Yh Yd5I YabR.
End QMj.

Module QLY.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qb1u Qb1n QpK Qdn Qb6 Qdt QqD Qay Qb3 QbP QT QN.
Open Scope N_scope.
Import Qml Qoy.
Import panSem.
Import QXA Qasr QJ.
Definition Yagb(builder merge:N)f :=
if decide(f=strlit "update_builder_from_tx")then Some builder else
if decide(f=strlit "merge_tx_into_block")then Some merge else None.
Definition Yi8l a b := YdL(Yagb a b) (Yh guestFn_incorporate_tx_into_block).
Definition Yav4 := 6+YbDm+Yaqf.
Example checked_incorporation_quote : Yi8l YbDm Yaqf=Some Yav4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi YbDm Yaqf.
End QLY.

Module Q2j.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QabE Q5z QLY Qbl QkM Qam Qb0 QeK QJ Qa8 Qa5 Qaa.






Lemma YcXa {F} root(start s u:state 64 F):
reached root start YeU s -> Yal tx_guard s=true -> evaluate(Yd1,dec_clock s)=(None,u) ->
reached root start Yd1(dec_clock s) /\ reached root start YeU u.
Proof.
intros R G B;unfold Yal in G;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in G as[W C];apply Bool.negb_true_iff in W,C.
assert(NZ:w<>n2w 0)by(intro Z;assert(K:bool_decide(w=n2w 0)=true)by(apply bool_decide_spec;exact Z);congruence).
apply N.eqb_neq in C;split;eapply reached_child;[exact R|eapply while_body_run;eassumption|exact R|eapply while_next_run;[exact E|exact NZ|exact C|exact B|auto]].
Qed.
End Q2j.

Module Qbc0.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Definition YjGh:N:=10^84.






Import Qaa QxP Qb6 Qa5 Qak Q2j.
Definition YiT6:=1000112028846695001929367370082075473716311182235668055207327392641676291952559524081.


Local Opaque YiT6 Yf2g YjGh YbfD Ya9m YXI.
End Qbc0.

Module Qx3.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qwv Qa1 Qbj QsH QNH Qb3 QbP QG3 Qb6 Qay Qdt.
Import QMj QEW QiV Qbc0 QbFm.
Definition YfMX decoder:=(Yajo |+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",Ybkg))
|+ (strlit "decode_witness_to_mpt",decoder) |+ (strlit "htab_truncate",8+YabR(2^64)).
Definition YemV decoder:=fold_left YNJ YeuB(YfMX decoder).
Definition YfMW decoder:=YdL(YaZ(YemV decoder))YU.
Definition Ybvh:=119469884980701789605477632950083535237207400645992190756097592688675.
Example ordered_row_checked:YfMW YaJw=Some Ybvh.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yajo Ybkg Yi Yh Yd5I YabR.
End Qx3.

Module QsZ.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qx3 Qbc0 QxP Q2j QLY.
Definition YhiR msg incorporation f:=if bool_decide(f=strlit "process_message_call")then Some msg
else if bool_decide(f=strlit "incorporate_tx_into_block")then Some incorporation
else YbfD Ya9m YXI f.
Definition Y4F msg inc:=YaN5(YhiR msg inc)2 Yar.
Local Opaque Yi YhC Yar YbfD Ya9m YXI Yh YaN5.
Theorem YfeQ {F} root(start:state 64 F)msg inc price:
Y4F msg inc=Some price ->
Ycj root start(Yh guestFn_process_message_call)msg ->
Ycj root start YhC inc ->Ycj root start Yar price.
Proof.
intros Q Msg Build;apply(Yc3O root start(YhiR msg inc)2);[|exact Q].
assert(Helpers:Ykr root start(YbfD Ya9m YXI)).
{ intros f ps p sh n D P;apply Yfu;exact(Yff5 _ _ _ _ _ D P). }
set(merge_calls:=fun f=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some inc else YbfD Ya9m YXI f).
assert(Merge:Ykr root start merge_calls).
{ unfold merge_calls;refine(Yb7L root start _(strlit "incorporate_tx_into_block") []YhC One _ Helpers _ _).
- vm_compute;reflexivity.
- intros n[= <-];exact Build. }
change(Ykr root start(fun f=>if bool_decide(f=strlit "process_message_call")then Some msg else merge_calls f)).
refine(Yb7L root start _(strlit "process_message_call") [(strlit "msg",One)] (Yh guestFn_process_message_call)One _ Merge _ _).
- vm_compute;reflexivity.
- intros n[= <-];exact Msg.
Qed.
End QsZ.

Module QMM.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Definition YbQr:=132929320797970262577678941402512095582802719571570566222120353650213929670336130.
End QMM.

Module QaVR.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Definition YglT p ticks cap :=(4+YlO p ticks)*cap.








Definition YdKq:=635392250123051364570218746521627260942264.
Definition Yeen:=1759453929110314608297175695559076690031691968793.




Local Opaque Y9t YlO Yi evaluate.








Definition YlVn:=4621034552770935630870110555890394588754577.
Definition YlVm:=1759453929110314609384625226431293441707975661135.
End QaVR.

Module QboH.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Section Prices.
Variables Ygo8 YcDZ:N.
Definition YlVk:=YgSf Ygo8 Yf2g YbQr YjqQ.







Local Opaque YbQr Yi.


End Prices.
End QboH.

Module QbqL.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt QUo Qay QaH Qam.
Definition YlAI:N:=18446744073709551615.
Definition counted_rows processing:=(row_fixed+processing)*YlAI.
End QbqL.

Module QdiJ.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import QaAZ Qdz QUo.
Import QbRJ Qib QaRD Qb3 QJ QQ Qay QaH QLl Qa5.
Definition Yg7g a b:exp 64:=Cmp Less(Var Local(strlit a))(Var Local(strlit b)).
Definition Yfd4(e:exp 64):=Cmp NotEqual(Const(n2w 0))e.
Definition Yfwn(p q:exp 64):=Op And[Yfd4 p;Yfd4 q].
Lemma YhNE {F} (s:state 64 F)p q w:
eval s(Yfwn p q)=Some(ValWord w) ->w<>n2w 0 ->
exists a b,eval s p=Some(ValWord a) /\ eval s q=Some(ValWord b) /\ a<>n2w 0 /\ b<>n2w 0.
Proof.
cbn[Yfwn Yfd4 eval extra.OPT_MMAP].
destruct(eval s p)as[[[a]| | ]|]eqn:P;try discriminate.
destruct(eval s q)as[[[b]| | ]|]eqn:Q;try discriminate.
intros E W;exists a,b;split;[reflexivity|split;[reflexivity|]].
split;intro Z;subst;apply W;clear W.
- cbn[ValWord word_cmp]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
destruct(bool_decide(n2w 0=b))in E;change(Some(ValWord(n2w 0))=Some(ValWord w))in E;injection E as <-;reflexivity.
- cbn[ValWord word_cmp]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
destruct(bool_decide(n2w 0=a))in E;change(Some(ValWord(n2w 0))=Some(ValWord w))in E;injection E as <-;reflexivity.
Qed.
Definition YcBw {F} (s:state 64 F):=
Yuf YfG s(strlit "i")+Yuf YfG s(strlit "j").
Definition Ycsy:=2*(dimword 64-1).
Lemma YjE5 {F} (s:state 64 F)w:eval s(fst YZO)=Some(ValWord w) ->w<>n2w 0 ->
exists a b,YaNm(strlit "i")(strlit "j")s a b /\ YfG a<dimword 64-1 /\ YfG b<dimword 64-1.
Proof.
intros G Nz;destruct(YhNE s(Yg7g "i" "mid")(Yg7g "j" "right")w G Nz)
as(x & y & X & Y & Nx & Ny).
destruct(Yape _ _ _ _ X Nx)as(a & A & I).
destruct(Yape _ _ _ _ Y Ny)as(b & B & J).
exists a,b;exact(conj(conj A B)(conj I J)).
Qed.

Lemma Ye75 {F} (s:state 64 F)a b:YaNm(strlit "i")(strlit "j")s a b ->
YcBw s=YfG a+YfG b.
Proof.
intros(A & B);unfold YcBw;rewrite(YvB _ _ _ _ A),(YvB _ _ _ _ B);reflexivity.
Qed.
Theorem YjFh {F} root(start:state 64 F)price:
Ycj root start(snd YZO)price ->
Ycj root start(Yz5 YZO) (row_cost YZO price Ycsy).
Proof.
intros Cost s r t k Site M E Good W;set(rank:=fun st:state 64 F=>Ycsy-YcBw st).
eapply N.le_trans with(m:=row_cost YZO price(rank s));[|unfold row_cost,rank;nia].
eapply(YnI YI(fst YZO)(snd YZO)
(fun st n=>reached root start(Yz5 YZO)st /\ mapped st /\ n=rank st)price);
[|exact(conj Site(conj M eq_refl))|exact E|exact Good|exact W].
intros st n v res u(Here & Map & ->)G NZ Fuel B Nt.
destruct(YjE5 st v G NZ)as(a & b & Slots & I & J).
assert(Room:YcBw st<Ycsy)by(rewrite(Ye75 _ _ _ Slots);unfold Ycsy;lia).
split.
- intros h H;refine(Cost(dec_clock st)res u h _ Map B Nt H);eapply reached_child;[exact Here|eapply while_body_run;eauto;lia].
- destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia|exfalso;exact(YFQ(snd YZO)eq_refl _ _ B)].
pose proof(YjER(dec_clock st)u a b Slots B)as Step.
assert(Grow:YcBw u=YcBw st+1).
{ rewrite(Ye75 _ _ _ Slots);destruct Step as[Step|Step];rewrite(Ye75 _ _ _ Step).
- rewrite(YTR a 1(dimword 64-1)I ltac:(vm_compute;reflexivity));lia.
- rewrite(YTR b 1(dimword 64-1)J ltac:(vm_compute;reflexivity));lia. }
exists(rank u);split;[unfold rank;lia|].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact NZ|lia|exact B|auto]]|].
exact(conj(YP _ _ _ _ B Map)eq_refl).
Qed.
End QdiJ.

Module QbFC.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import QaAZ Qdz QUo.
Import QbRJ Qib QaRD Qb3 QJ QQ Qay QaH QLl Qa5.
Import QdiJ QpT Qdn Qb6 Qdx Qkn.
Definition Yc1l g p:=match Ya0i p with
|Some k=>match g with Cmp Less _ _=>Ydwx g p k
|_=>Some((YI(While g p)+k)*Ycsy)end
|None=>None end.
Definition YgoI:=normal_quote_using Yc1l Yv9(snd YMj).
Lemma leaf_budget {F} root(start:state 64 F)p n:Ya0i p=Some n ->Ycj root start p n.
Proof. intro C;exact(YSo root start _ _(YgLi _ _)p n(YVN _)C). Qed.
Local Opaque Yv9 Ya0i.
Lemma YfHm {F} root(start:state 64 F)parts:
(parts=YbpE \/ parts=YbpF) ->
forall e,Yc1l(fst parts)(snd parts)=Some e ->
Ycj root start(Yz5 parts)(YI(Yz5 parts)+e).
Proof.
intros[Ei|Ej]e Q;subst parts;unfold Yc1l in Q;
destruct(Ya0i _)as[n|]eqn:C;[|discriminate| |discriminate].
all:lazymatch type of C with Ya0i(snd ?parts)=Some ?num => eapply(Yf0P(reached root start) (fst parts)(snd parts)num e)end;[intros;eapply reached_child;eassumption|exact Q|];
exact(leaf_budget root start _ _ C).
Qed.
Lemma YjFK {F} root(start:state 64 F):forall e,Yc1l(fst YZO)(snd YZO)=Some e ->
Ycj root start(Yz5 YZO)(YI(Yz5 YZO)+e).
Proof.
intros e Q;unfold Yc1l in Q;destruct(Ya0i(snd YZO))as[n|]eqn:C;[|discriminate].
change(Some((YI(Yz5 YZO)+n)*Ycsy)=Some e)in Q;injection Q as <-.
apply YjFh;exact(leaf_budget root start _ _ C).
Qed.
Theorem YjFu {F} n:YgoI=Some n ->
@Ycm F YI(snd YMj)n.
Proof.
intros Q s r t k M;refine(Y6m(snd YMj)s _ _(YgLi _ _)_ _ _ Q _ r t k(reached_root _ _)M).
cbn[snd YMj YcrY YuA outer_loops List.nth Yh guestFn_sort_elems body reached_loops List.app].
repeat split;try exact I.
- exact(YjFK(snd YMj)s).
- exact(YfHm(snd YMj)s YbpE(or_introl eq_refl)).
- exact(YfHm(snd YMj)s YbpF(or_intror eq_refl)).
Qed.
Definition YcXV:=21778071765242379273892757087213689503233.
Example merge_pass_checked:YgoI=Some YcXV.
Proof. vm_compute;reflexivity. Qed.
End QbFC.

Module QbMW.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import Qdz QUo.
Import QbRJ QaRD Qb3 QJ QQ Qay QaH QLl Qa5.
Import QaAZ.
Import QayZ Qib QbFC Qa9a Qrp Qdx Qu6 QpT Qb6.
Import QdG.
Definition Yd0H:=match Ya0i Yccn with Some cost=>cost|None=>0 end.
Example swap_checked:Ya0i Yccn=Some Yd0H.
Proof. vm_compute;reflexivity. Qed.
End QbMW.

Module QL7.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import Qdz QUo.
Import QbRJ QaRD Qb3 QJ QQ Qay QaH QLl Qa5.
Import QaAZ.
Import QayZ Qib QbFC Qa9a Qrp Qdx Qu6 QpT Qb6.
Import QdG.
Import QbMW QSI.
Definition Ybze:=Yh guestFn_sort_elems.
Definition Ycbg:=match Ybze with Seq _(DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q))))))=>q|_=>Skip end.
Definition Yhpw:=Seq(Yz5 YuA)Ycbg.
Definition YdYi {F} p cost:=forall(s:state 64 F)n,mapped s ->Ya s(strlit "n")n ->
w2n n<=4294967296 ->YbV s p cost.
Lemma input_decl {F} key sh e p price:key<>strlit "n" ->@YdYi F p price ->
@YdYi F(Dec key sh e p) ((1+operand_steps e)+price).
Proof.
intros Diff P s n M Nn Size r t k E Nt W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;apply(P(set_var key v s)n M);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Size].
Qed.







Definition Yg8T:=match Ybze with Seq a _=>a|_=>Skip end.
Definition YcZL(o:option N):=match o with Some n=>n|None=>0 end.


Lemma Yg8S:Ya0i Yg8T=Some(YcZL(Ya0i Yg8T)).
Proof. vm_compute;reflexivity. Qed.


Lemma input_prefix {F} a b k rest:Ya0i a=Some k ->framed(strlit "n")a=true ->
@YdYi F b rest ->@YdYi F(Seq a b)(1+(k+rest)).
Proof.
intros Quote Frame Tail s n M Nn Size;apply Ys3.
- intros r t h;exact(leaf_budget a s a k Quote s r t h(reached_root _ _)M).
- intros u Run;apply(Tail u n(YP a s u None Run M));[exact(kept_word _ _ _ _ _ Frame Run Nn)|exact Size].
Qed.
End QL7.

Module QwN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF QbP.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QUo QJ QZH Qq6 QaVR Qod.
Definition YaVE u d w:=YaN5(YaEs u d w)3(Yh guestFn_compute_state_root).
Lemma YiTB {F} root(start:state 64 F)u d w n:
Ycj root start(Yh guestFn_mpt_set)u ->
Ycj root start(Yh guestFn_mpt_root)d ->
Ycj root start(Yh guestFn_mpt_from_witness)w ->
YaVE u d w=Some n ->Ycj root start(Yh guestFn_compute_state_root)n.
Proof.
intros U D W Q;refine(Yc3O root start(YaEs u d w)3 _ _ _ Q).
intros f ps p sh n0 Decl;unfold YaEs;destruct(bool_decide(f=strlit "mpt_set"))eqn:S.
{ apply bool_decide_spec in S;subst;intros[= <-];use_decl Decl "mpt_set" guestFn_mpt_set[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)]One U. }
destruct(bool_decide(f=strlit "mpt_root"))eqn:T.
{ apply bool_decide_spec in T;subst;intros[= <-];use_decl Decl "mpt_root" guestFn_mpt_root[(strlit "m",One);(strlit "out",One)]One D. }
destruct(bool_decide(f=strlit "mpt_from_witness"))eqn:E.
{ apply bool_decide_spec in E;subst;intros[= <-];use_decl Decl "mpt_from_witness" guestFn_mpt_from_witness[(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)]One W. }
intros V;apply Yfu;exact(YgYy _ _ _ _ _ Decl V).
Qed.



Definition YiTC:=29006704011031018528665040110193145794765065317987071726534049814805143798427842450804086466637041602.
End QwN.

Module QbMX.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import QaAZ Qc2.
Definition normal_finish {F} p(s:state 64 F):=exists t,evaluate(p,s)=(None,t).
Lemma YfTP {F} key e body(s:state 64 F)w:eval s e=Some(ValWord w) ->
normal_finish body(set_var key(ValWord w)s) ->normal_finish(Dec key One e body)s.
Proof.
intros V(u & B);unfold normal_finish;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
match goal with |-context[if ?c then _ else _]=>assert(C:c=true)by(apply bool_decide_spec;reflexivity);rewrite C end;unfold set_var in B;rewrite B;eexists;reflexivity.
Qed.
Lemma skip_prefix {F} p q(s:state 64 F):evaluate(p,s)=(None,s) ->normal_finish q s ->normal_finish(Seq p q)s.
Proof. intros A(u & B);exists u;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Lemma Yhs5 {F} g p(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(While g p,s)=(None,s).
Proof. intro G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity. Qed.
Lemma Yhlr {F} key(s:state 64 F)n:
Ya s(strlit "n")n ->Ya s key(n2w 0) ->evaluate(Ycia key,s)=(None,s).
Proof.
intros Nn Zero;rewrite evaluate_eqn;cbn[Ycia evaluate_body eval loc];rewrite Nn,Zero;
cbn[ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64))with 0;replace(w2n n<?0)with false by(symmetry;apply N.ltb_ge;lia).
rewrite evaluate_eqn;reflexivity.
Qed.
Lemma YhEa {F} k e(s:state 64 F)old w:Ya s k old ->eval s e=Some(ValWord w) ->
normal_finish(Assign Local k e)s.
Proof.
intros L V;unfold normal_finish;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
unfold is_valid_value,lookup_kvar;rewrite L;match goal with |-context[if ?c then _ else _]=>assert(C:c=true)by(apply bool_decide_spec;reflexivity);rewrite C end;eexists;reflexivity.
Qed.
Ltac zero_slot:=unfold Ya in *;cbn[locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;first[assumption|reflexivity].
Lemma Yh9T {F} (s:state 64 F)i j:Ya s i(n2w 0) ->Ya s j(n2w 0) ->
eval s(Cmp Less(Var Local i)(Var Local j))=Some(ValWord(n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma YjE6 {F} (s:state 64 F):Ya s(strlit "i")(n2w 0) ->Ya s(strlit "mid")(n2w 0) ->
Ya s(strlit "j")(n2w 0) ->Ya s(strlit "right")(n2w 0) ->eval s(fst YZO)=Some(ValWord(n2w 0)).
Proof.
intros A B C D;change(fst YZO)with(Op And[Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "i")(loc "mid"));Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "j")(loc "right"))]).
cbn[eval loc extra.OPT_MMAP];rewrite A,B,C,D;reflexivity.
Qed.
Lemma YlUs {F} (s:state 64 F)n:Ya s(strlit "n")n ->
Ya s(strlit "left")(n2w 0) ->Ya s(strlit "width")(n2w 0) ->normal_finish(snd YMj)s.
Proof.
intros Nn Left Width;rewrite YdDs;unfold YceU.
Ltac YdgT:=apply(YfTP _ _ _ _(n2w 0));[cbn[eval extra.OPT_MMAP];unfold Ya in *;
cbn[locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;repeat match goal with H:FLOOKUP _ _=_ |- _=>rewrite H end;reflexivity|].
YdgT;apply skip_prefix;[eapply(Yhlr _ _ n);[zero_slot|zero_slot]|].
YdgT;apply skip_prefix;[eapply(Yhlr _ _ n);[zero_slot|zero_slot]|].
lazymatch goal with |-normal_finish _ ?st=>change(normal_finish(Dec(strlit "i")One(loc "left")(Dec(strlit "j")One(loc "mid")(Dec(strlit "k")One(loc "left")
(Seq(Yz5 YZO)(Seq(Yz5 YbpE)(Seq(Yz5 YbpF)YetE))))))st)end.
do 3(apply(YfTP _ _ _ _(n2w 0));[cbn[eval loc];zero_slot|]).
apply skip_prefix;[apply Yhs5;apply YjE6;zero_slot|].
do 2(apply skip_prefix;[apply Yhs5;apply Yh9T;zero_slot|]).
apply(YhEa _ _ _(n2w 0)(n2w 0));[zero_slot|cbn[eval loc];zero_slot].
Qed.
End QbMX.

Module QcpK.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import QaAZ Qc2.
Import QbMX.
Lemma Yh4B n:clipped n(n2w 0)(n2w 0)=n2w 0.
Proof. unfold clipped;rewrite(proj1 WORD_ADD_0);change(w2n(n2w 0:word 64))with 0;replace(w2n n<?0)with false by(symmetry;apply N.ltb_ge;lia);reflexivity. Qed.
Lemma YlT7 {F} (s:state 64 F)n:
Ya s(strlit "left")(n2w 0) ->Ya s(strlit "n")n ->
eval s(fst YMj)=Some(ValWord(if(n2w 0<n)%w then n2w 1 else n2w 0)).
Proof.
intros L Nn;change(fst YMj)with(Cmp Less(loc "left")(loc "n"));cbn[eval loc];rewrite L,Nn;reflexivity.
Qed.
Theorem YlUA {F} (s:state 64 F)n r t:
Ya s(strlit "left")(n2w 0) ->Ya s(strlit "width")(n2w 0) ->Ya s(strlit "n")n ->
(n2w 0<n)%w=true ->evaluate(Yz5 YMj,s)=(r,t) ->r=Some TimeOut.
Proof.
remember(clock s)as fuel;revert s r t Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s r t -> L Width Nn Pos E;unfold Yz5 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YlT7 s n L Nn),Pos in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E.
destruct(clock s=?0)eqn:C;[injection E as <- _;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E;destruct(YlUs(dec_clock s)n Nn L Width)as(u & B);rewrite B in E.
pose proof(evaluate_clock _ _ _ _ B)as Fuel;change(clock u<=clock s-1)in Fuel.
apply(IH(clock u)ltac:(lia)u r t eq_refl);try assumption.
- pose proof(Ye9q(dec_clock s)u _ _ _ L Width Nn B)as Next;rewrite !Yh4B in Next;exact Next.
- exact(kept_word(strlit "width")(snd YMj)(dec_clock s)u _ eq_refl B Width).
- exact(kept_word(strlit "n")(snd YMj)(dec_clock s)u _ eq_refl B Nn).
Qed.
End QcpK.

Module QbRL.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import Qdz QUo.
Import QbRJ QaRD Qb3 QJ QQ Qay QaH QLl Qa5.
Import QaAZ.
Import QayZ Qib QbFC Qa9a Qrp Qdx Qu6 QpT Qb6.
Import QcpK.
Definition halfword:N:=9223372036854775808.
Definition YcnK {F} (s:state 64 F)n w l:=
Ya s(strlit "n")n /\Ya s(strlit "width")w /\Ya s(strlit "left")l /\
w2n n<halfword /\0<w2n w<=halfword /\w2n l<=w2n n.
Lemma YiTt {F} (s t:state 64 F)n w l bit:
YcnK s n w l ->eval s(fst YMj)=Some(ValWord bit) ->bit<>n2w 0 ->
evaluate(snd YMj,dec_clock s)=(None,t) ->exists next,YcnK t n w next /\w2n l<w2n next.
Proof.
intros(Nn & W & L & Size & Width & Range)G Nz Run.
assert(Less:w2n l<w2n n)by(apply(YdX8 s _ _ l n bit L Nn);try assumption;change(INT_MIN 64)with halfword;lia).
set(mid:=clipped n l w);set(next:=clipped n mid w).
assert(Mid:w2n mid=N.min(w2n n)(w2n l+w2n w))by(apply Ycio;unfold halfword in *;lia).
assert(Next:w2n next=N.min(w2n n)(w2n mid+w2n w))by(apply Ycio;unfold halfword in *;lia).
exists next;split;[|lia];unfold YcnK;split;[exact(kept_word(strlit "n")(snd YMj)(dec_clock s)t n eq_refl Run Nn)|].
split;[exact(kept_word(strlit "width")(snd YMj)(dec_clock s)t w eq_refl Run W)|].
split;[exact(Ye9q(dec_clock s)t l w n L W Nn Run)|lia].
Qed.
Definition Ydw9:=row_cost YMj YcXV halfword.
Lemma YiTu {F} (s:state 64 F)n w l:mapped s ->YcnK s n w l ->
YbV s(Yz5 YMj)Ydw9.
Proof.
intros M H r t k E NT W;set(inv:=fun(st:state 64 F)d=>mapped st /\ exists left,YcnK st n w left /\ d=halfword-w2n left).
eapply N.le_trans with(m:=row_cost YMj YcXV(halfword-w2n l));[|unfold Ydw9,row_cost;nia].
eapply(YnI YI(fst YMj)(snd YMj)inv YcXV);
[|split;[exact M|exists l;auto]|exact E|exact NT|exact W].
intros st j bit result u(Map & old & Inputs & ->)G NZ Fuel Run Good.
split.
- intros h Grade;exact(YjFu YcXV merge_pass_checked(dec_clock st)result u h Map Run Good Grade).
- destruct Inputs as(Nn & Wh & L & Size & Width & Range).
assert(Less:w2n old<w2n n)by(eapply YdX8;[exact L|exact Nn|change(INT_MIN 64)with halfword;lia|change(INT_MIN 64)with halfword;lia|exact G|exact NZ]).
destruct result as[exit|];[destruct exit|];try solve[lia].
+ exfalso;assert(Free:YaAn(snd YMj))by(rewrite YdDs;unfold YceU;repeat first[apply YdqN|apply YdWq|solve[intros F0;apply YcFt]|solve[intros F0;apply YFQ;reflexivity]]).
exact(Free F _ _ Run).
+ destruct(YiTt st u n w old bit ltac:(repeat first[assumption|split])G NZ Run)as(next & Inputs & Grow).
exists(halfword-w2n next);split;[lia|split;[exact(YP _ _ _ _ Run Map)|exists next;auto]].
Qed.
End QbRL.

Module QbB2.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import Qdz QUo.
Import QbRJ QaRD Qb3 QJ QQ Qay QaH QLl Qa5.
Import QaAZ.
Import QayZ Qib QbFC Qa9a Qrp Qdx Qu6 QpT Qb6.
Import QcpK.
Import QbRL QbMW QbMX.
Definition YW0(e:N):word 64:=n2w(2^e).
Lemma Yd5e e:e<=63 ->0<w2n(YW0 e)<=halfword.
Proof.
intro Le;unfold YW0;rewrite w2n_n2w.
assert(B:2^e<=2^63)by(apply N.pow_le_mono_r;lia).
rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^63)with 9223372036854775808 in B;lia).
split;[apply N.neq_0_lt_0,N.pow_nonzero;discriminate|exact B].
Qed.
Lemma YdHt e:(YW0 e*n2w 2)%w=YW0(N.succ e).
Proof. unfold YW0;rewrite N.pow_succ_r' ,N.mul_comm;apply word_mul_n2w. Qed.
Definition YcRE:=2+(1+(Ydw9+Yd0H)).
Lemma Ykco {F} (s:state 64 F)n e:mapped s ->
Ya s(strlit "width")(YW0 e) ->Ya s(strlit "n")n ->w2n n<halfword ->e<=63 ->
YbV s(snd YuA)YcRE.
Proof.
intros M Wh Nn Size Exp;rewrite YdeL;intros r t k E NT W;
refine(Yqr _ _ _ _ _ _ _ _ _ _ E NT W);intros v V u o h;injection V as <-.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
apply(Ys3 st YdeK Yccn Ydw9 Yd0H).
- apply(YiTu st n(YW0 e)(n2w 0)M);unfold YcnK,Ya,st;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat first[assumption|reflexivity|apply Yd5e;assumption|apply N.le_0_l|split].
- intros z Run res fin cost;refine(leaf_budget Yccn z Yccn Yd0H swap_checked z res fin cost(reached_root _ _)_);exact(YP _ st _ _ Run M).
Qed.
Lemma YfiM {F} (s:state 64 F)n w:
Ya s(strlit "width")w ->Ya s(strlit "n")n ->eval s(fst YuA)=Some(ValWord(if(w<n)%w then n2w 1 else n2w 0)).
Proof. intros W Nn;change(fst YuA)with(Cmp Less(loc "width")(loc "n"));cbn[eval loc];rewrite W,Nn;reflexivity. Qed.
Lemma YdgH {F} (s t:state 64 F)n bit r:
Ya s(strlit "width")(n2w 0) ->Ya s(strlit "n")n ->
eval s(fst YuA)=Some(ValWord bit) ->bit<>n2w 0 ->
evaluate(snd YuA,s)=(r,t) ->r=Some TimeOut.
Proof.
intros W Nn G Nz E;rewrite(YfiM s n _ W Nn)in G;destruct((n2w 0<n)%w)eqn:Pos;[|injection G as <-;contradiction].
rewrite YdeL in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
match type of E with context[if ?c then _ else _]=>assert(C:c=true)by(apply bool_decide_spec;reflexivity);rewrite C in E end.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
change(set_locals(locals s |+ (strlit "left",ValWord(n2w 0)))s)with st in E.
destruct(evaluate(Seq YdeK Yccn,st))as[res mid]eqn:Seq;injection E as <- _.
rewrite evaluate_eqn in Seq;cbn[evaluate_body]in Seq;rewrite fix_clock_evaluate in Seq.
destruct(evaluate(YdeK,st))as[out fin]eqn:Pass.
assert(Stop:out=Some TimeOut).
{ eapply(YlUA st n out fin);[| | |exact Pos|exact Pass];
unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
subst;injection Seq as <- _;reflexivity.
Qed.
End QbB2.

Module Qb1K.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import Qdz QUo.
Import QbRJ QaRD Qb3 QJ QQ Qay QaH QLl Qa5.
Import QaAZ.
Import QayZ Qib QbFC Qa9a Qrp Qdx Qu6 QpT Qb6.
Import QcpK.
Import QbRL QbMW QbMX.
Import QbB2 QdG.
Definition YbSs:=row_cost YuA YcRE 65.
Theorem YjN6 {F} (s:state 64 F)n e:mapped s ->
Ya s(strlit "n")n ->Ya s(strlit "width")(YW0 e) ->w2n n<halfword ->e<=64 ->
YbV s(Yz5 YuA)YbSs.
Proof.
intros M Nn Wh Size Ex r t k E NT W.
set(inv:=fun(st:state 64 F)d=>mapped st /\ Ya st(strlit "n")n /\
exists exp,exp<=64 /\Ya st(strlit "width")(YW0 exp) /\d=65-exp).
eapply N.le_trans with(m:=row_cost YuA YcRE(65-e));[|unfold YbSs,row_cost;nia].
eapply(YnI YI(fst YuA)(snd YuA)inv YcRE);
[|split;[exact M|split;[exact Nn|exists e;auto]]|exact E|exact NT|exact W].
intros st d bit res u(Map & Nslot & exp & Bound & Width & ->)G Nz Fuel Run Good.
destruct(N.eq_dec exp 64)as[->|Ne].
{ change(YW0 64)with(n2w 0:word 64)in Width.
exfalso;apply Good;exact(YdgH(dec_clock st)u n bit res Width Nslot G Nz Run). }
split.
- intros h Grade;exact(Ykco(dec_clock st)n exp Map Width Nslot Size ltac:(lia)res u h Run Good Grade).
- destruct res as[exit|];[destruct exit|];try solve[lia].
+ exfalso;assert(Free:YaAn(snd YuA))by(rewrite YdeL;repeat first[apply YdqN|apply YdWq|solve[intros F0;apply YcFt]|solve[intros F0;apply YFQ;reflexivity]]).
exact(Free F _ _ Run).
+ exists(65-N.succ exp);split;[lia|split;[exact(YP _ _ _ _ Run Map)|]].
split;[exact(kept_word(strlit "n")(snd YuA)(dec_clock st)u n eq_refl Run Nslot)|].
exists(N.succ exp);split;[lia|split;[rewrite <-YdHt;exact(Yg8U(dec_clock st)u(YW0 exp)Width Run)|reflexivity]].
Qed.
Lemma Ygf4 n:halfword<=w2n n ->((n2w 1:word 64)<n)%w=false.
Proof.
intro High;rewrite word_lt_Zs;change(Zs(n2w 1:word 64))with 1%Z;unfold Zs.
destruct(N.leb_spec(INT_MIN 64)(w2n n))as[On|Off];[|change(INT_MIN 64)with halfword in Off;lia].
apply Z.ltb_ge;pose proof(w2n_lt n);lia.
Qed.
Theorem Yjbz {F} (s:state 64 F)n:mapped s ->Ya s(strlit "n")n ->
Ya s(strlit "width")(n2w 1) ->YbV s(Yz5 YuA)YbSs.
Proof.
intros M Nn Wh;destruct(N.lt_ge_cases(w2n n)halfword)as[Small|Large].
- exact(YjN6 s n 0 M Nn Wh Small ltac:(discriminate)).
- intros r t k E NT W;unfold Yz5 in W;rewrite Ybn in W;cbn[work_layer]in W.
unfold Yal in W;rewrite(YfiM s n _ Wh Nn),(Ygf4 n Large)in W.
change(Some(YI(Yz5 YuA)+0)=Some k)in W;injection W as <-;unfold YbSs,row_cost;lia.
Qed.
End Qb1K.

Module QMp.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import Qdz QUo.
Import QbRJ QaRD Qb3 QJ QQ Qay QaH QLl Qa5.
Import QaAZ.
Import QayZ Qib QbFC Qa9a Qrp Qdx Qu6 QpT Qb6.
Import QcpK.
Import QbRL QbMW QbMX.
Import QbB2 QdG.
Import Qb1K QL7 QSI.
Lemma YlMB {F} (s:state 64 F):mapped s ->Ya s(strlit "width")(n2w 1) ->
YbV s(Yz5 YuA)YbSs.
Proof.
intros M Wh;destruct(FLOOKUP(locals s)(strlit "n"))as[v|]eqn:Nn;[destruct v as[a|fs|nm fs];[destruct a as[n];exact(Yjbz s n M Nn Wh)| |]|].
all: assert(G:eval s(fst YuA)=None)by(change(fst YuA)with(Cmp Less(loc "width")(loc "n"));cbn[eval loc];rewrite Wh,Nn;reflexivity).
all: intros r t k E Nt W;unfold Yz5 in W;rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W;rewrite G in W;change(Some(YI(Yz5 YuA)+0)=Some k)in W;injection W as <-;unfold YbSs,row_cost;lia.
Qed.
Definition Ya0h {F} p k:=@Ycm F YI p k.
Lemma YlLX {F}:@Ya0h F(Dec(strlit "width")One(Const(n2w 1))Yhpw)
(2+(1+(YbSs+3825909825659))).
Proof.
intros s r t k M E Nt W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V z o h;injection V as <-;set(st:=set_var(strlit "width")(ValWord(n2w 1))s).
apply(Ys3 st(Yz5 YuA)Ycbg YbSs 3825909825659).
- apply YlMB;[exact M|unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros u Run out fin cost;refine(leaf_budget Ycbg u Ycbg 3825909825659 _ u out fin cost(reached_root _ _)_).
+ vm_compute;reflexivity.
+ exact(YP _ st _ _ Run M).
Qed.
Lemma Yho7 {F} key sh e p cost:@Ya0h F p cost ->
@Ya0h F(Dec key sh e p)((1+operand_steps e)+cost).
Proof.
intros P s r t k M E Nt W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;exact(P(set_var key v s)o u h M).
Qed.
Lemma Yd43 {F} key sh f args p a b:Yv9 f=Some a ->@Ya0h F p b ->
@Ya0h F(DecCall key sh f args p)(YI(DecCall key sh f args p)+(a+b)).
Proof.
intros Price P s r t k M;apply(Ye1p _ _ _ _ _ _ _ s(fun _ _=>True)M).
- intros ps pc rt ls D entry;split;[intros rr tt kk;exact(Ycf0 _ _ _ _ _ D Price entry rr tt kk M)|auto].
- intros u v Map _ rr tt kk;exact(P(set_var key v(set_locals(locals s)u))rr tt kk Map).
Qed.
Lemma Yho8 {F} a b k rest:Ya0i a=Some k ->@Ya0h F b rest ->@Ya0h F(Seq a b)(1+(k+rest)).
Proof.
intros Quote P s r t h M;apply Ys3.
- intros rr tt kk;exact(leaf_budget a s a k Quote s rr tt kk(reached_root _ _)M).
- intros u Run rr tt kk;exact(P u rr tt kk(YP a s u None Run M)).
Qed.
Definition YlLV:=normal_quote_using(fun(_:exp 64) (_:prog 64)=>Some((YI(Yz5 YuA)+YcRE)*65))Yv9 Ybze.
Definition YdeH:=YcZL YlLV.
Lemma Yhis {F} p x y:@Ya0h F p x ->x=y ->@Ya0h F p y.
Proof. intros S <-;exact S. Qed.
Theorem YlLW {F}:@Ya0h F Ybze YdeH.
Proof.
eapply Yhis.
- unfold Ybze,Yh;cbn[guestFn_sort_elems body].
eapply Yho8;[exact Yg8S|].
eapply Yd43;[exact(ltac:(vm_compute;reflexivity):Yv9(strlit "heap_mark")=Some 2)|].
eapply Yd43;[exact(ltac:(vm_compute;reflexivity):Yv9(strlit "alloc")=Some 84)|].
do 2 eapply Yho7;exact(@YlLX F).
- vm_compute;reflexivity.
Qed.
End QMp.

Module QdiK.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import QT QN QJ Q4G QEW QxP QG3 Qdn Qb6 QbP QqD Qdt.
Open Scope N_scope.
Definition Ylm1:=map strlit["ws_storage_trie";"ws_get_storage";"get_pre_tx_storage";"idx_start_storage"].
Definition storage_seed:=Yajo |+ (strlit "decode_witness_to_mpt",YaJw).
Definition Yfbn:=fold_left YNJ Ylm1 storage_seed.
Definition Ylm8:=YaZ Yfbn(strlit "idx_start_storage").
Definition Ye7y:=39574808182400116173612634384024733706045890666462087397481211332285.
Local Opaque Yi Yajo YaJw.
Lemma Ylm2 {F} root(s:state 64 F):
Ycj root s(Yh guestFn_decode_witness_to_mpt)YaJw ->
Ykr root s(YaZ Yfbn).
Proof.
intro Paid;unfold Yfbn;apply(YoB YNJ(fun m=>Ykr root s(YaZ m)) (Ya1P root s)).
unfold storage_seed;apply(Y8I root s Yajo(strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)] (Yh guestFn_decode_witness_to_mpt)One YaJw).
- intros f ps p sh n D Q;apply Yfu;exact(YcN6 _ _ _ _ _ D Q).
- vm_compute;reflexivity.
- exact Paid.
Qed.
Example shared_index_checked:Ylm8=Some Ye7y.
Proof. vm_compute;reflexivity. Qed.
Lemma YlaP {F} root(s:state 64 F):
Ycj root s(Yh guestFn_decode_witness_to_mpt)YaJw ->
Ycj root s(Yh guestFn_idx_start_storage)Ye7y.
Proof.
intro H;refine(Ylm2 root s H(strlit "idx_start_storage") [(strlit "addr",One);(strlit "key",One)]_(Comb[One;One;One;One])_ _ shared_index_checked).
vm_compute;reflexivity.
Qed.
End QdiK.

Module QM1.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import QT QN QJ Q4G QEW QxP QG3 Qdn Qb6 QbP QqD Qdt.
Open Scope N_scope.
Import Qay Qoy QdiK QaJz Qasr QLY QXA QLl Qml QQ.
Example shared_index_matches:Ye7y=Yda7.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YaZ Yh Yda7 builder_table YbDm Yaqf Yi Yav4.
Lemma YlO2 {F} root(s:state 64 F):
Ycj root s(Yh guestFn_decode_witness_to_mpt)YaJw ->
Ycj root s(Yh guestFn_update_builder_from_tx)YbDm.
Proof.
intro W;apply(@YQU F root s Ycg7 2);[|exact checked_builder_work].
intros f ps p sh n D Q;unfold Ycg7 in Q;destruct(decide _)as[->|Diff].
- apply(f_equal(fun x:option N=>match x with Some j=>j|None=>0 end))in Q;cbn beta iota in Q;subst n.
assert(L:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;rewrite <-shared_index_matches;exact(YlaP root s W).
- apply Yfu;exact(Yfx7 _ _ _ _ _ D Q).
Qed.
Lemma YlPJ {F} root(s:state 64 F):
Ycj root s(Yh guestFn_decode_witness_to_mpt)YaJw ->
Ycj root s(Yh guestFn_incorporate_tx_into_block)Yav4.
Proof.
intro H;apply(@YSo F root s(YaWW YI) (Yagb YbDm Yaqf));[|apply YVN|exact checked_incorporation_quote].
intros f ps p sh n L Q;unfold Yagb in Q;destruct(decide _)as[->|other].
- injection Q as <-.
assert(D:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(Yh guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;exact(YlO2 root s H).
- destruct(decide _)as[->|];[injection Q as <-|discriminate].
assert(D:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;apply Yfu,YfvE.
Qed.
End QM1.

Module QbqM.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import Q6b.
Definition YcKO:N:=23893983868788694823764331761306225789522062703017378811469364179338659918696.


Definition YlUO:N:=112052740678870718062193846407235022536971757730758224706204111040471291219442777.
End QbqM.

Module Qbtk.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QU QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import QbqM.
Definition YcKQ:N:=13466609398749234128129069342038318287457158846968368070622204846900532091749893852604045863598566883857167.
End Qbtk.

Module QMU.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QU QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Definition Ya3h:=YcZL(YdiF YdeH).
Example counted_access_checked:YdiF YdeH=Some Ya3h.
Proof. vm_compute;reflexivity. Qed.














Local Opaque YbQr YcKQ YiTC Ya3h YaVE Y4F Yav4 YcKO.
End QMU.

Module Qb8d.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QaI6 QQK Qek Qa1 Qca QaK QiV Qbj QFm Qrd QjL Qq1 QJ.
Definition YePt(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=
match YcZn leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>paid_body p|_=>None end|_=>None end.
Definition YbLH(b:word 8):=match YfR(w2w b)dispatcher with Some(_,Some leaf)=>YePt Yi leaf|_=>None end.
Lemma YgzV tab leaf w:YePt tab leaf=Some w ->
exists f p,leaf=YkV f /\lookup_code tab f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\paid_body p=Some w.
Proof.
unfold YePt;destruct(YcZn leaf)as[[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f)as[[args[p sh]]|]eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Yj4q {F} (s t:state 64 F)b w j n:
mapped s ->YaN2 s ->YbLH b=Some w ->Yfv s n ->
Ysm(dec_clock s)t(opcode_returned b j) ->exists m,Yfv t m /\m+w2n w<=n.
Proof.
intros M Layout Q Pot(pc & z & rv & Fetch & Byte & Grade & Run & End).
destruct(Ybis s n Pot)as(ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:YaK s ev rec tail)by(repeat split;assumption).
unfold YbLH in Q;destruct(YfR(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(YgzV _ _ _ Q)as(f & p & Leaf & L & Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Op:Ya entry(strlit "op")(w2w b))by reflexivity.
destruct(YkK _ _ _ R entry Op)as[_[route _]];rewrite route,Leaf in Run.
destruct(Yakn _ _ entry z rv(proj1 M)L Run)as(v & u & Body & Mem & G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(YrG s st _ _ _ eq_refl Ch)as(Cs & Before);
destruct(Yj2u p w Paid st u ev rec tail v M Cs(Layout _ _ _ Ch)Body)as(Cu & Debit)end.
assert(Eq:Yx z=Yx u)by(unfold Yx;rewrite Mem,G;reflexivity).
destruct(YrG u t _ _ _(eq_trans(f_equal(@Yx F)End)Eq)Cu)as((Et & Ct & Next) & After).
exists(Ygp t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Qb8d.

Module QKR.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz.
Import Qalo.
Import QaID QaHP Q8c QaIE.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QaI6 QQK Qek Qa1 Qca QaK QiV Qbj QFm Qrd QjL Qq1 QJ.
Import Qa2I Qb8d QJ5 QbK QeO Qbjh.
Lemma Ygs7 {F} f b(s t:state 64 F)tag val:
lookup_code(code s)f(@nil(panSem.v 64))=Some(b,(FEMPTY,One)) ->
evaluate(YkV f,s)=(Some(Exception tag val),t) ->
exists u,evaluate(b,set_locals FEMPTY(dec_clock s))=(Some(Exception tag val),u) /\Yx t=Yx u.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[YkV evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _))in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite L in E;destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:Run;[destruct res|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
- injection E as -> -> <-;exists u;auto.
Qed.
Lemma Yj2V {F} (s t:state 64 F)ev rec tail b w tag err:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->Ya s(strlit "op")(w2w b) ->
YbLH b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception tag err),t) ->
YbGx s t ev rec tail.
Proof.
intros M Ch Place Op Q Pos Run;unfold YbLH in Q.
destruct(YfR(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(YgzV _ _ _ Q)as(f & p & Leaf & L & Paid).
destruct(YkK _ _ _ R s Op)as(_ & Route & _);rewrite Route,Leaf in Run.
rewrite <-(proj1 M)in L;destruct(Ygs7 _ _ _ _ _ _ L Run)as(u & Body & Same).
set(en:=set_locals FEMPTY(dec_clock s))in Body.
destruct(YrG s en _ _ _ eq_refl Ch)as(Ce & W).
destruct(Yj4U p w Paid Pos en u ev rec tail tag err M Ce Place Body)as(Cu & Debit).
destruct(YbeE u t ev rec tail Same Cu)as(Ct & End).
change(YgO en ev rec)with(YgO s ev rec)in Debit;split;[exact Ct|lia].
Qed.
Theorem YhXH {F} (s t:state 64 F)b w n:
mapped s ->Ybd s ->YaN2 s ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YgO s ev rec=1) ->
YbLH b=Some w ->0<w2n w ->Yfv s n ->YbYS(dec_clock s)t b ->
exists m,Yfv t m /\m<n.
Proof.
intros M Em Layout Ready Q Pos Pot(pc & u & z & exn & Run & Handler & End).
destruct(Ybis s n Pot)as(ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:YaK s ev rec tail)by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YrG s en _ _ _ eq_refl Ch)as(Ce & Initial).
destruct(Yj2V en z ev rec tail b w _ exn M Ce Layout eq_refl Q Pos Run)as(Cz & Debit).
change(YgO en ev rec)with(YgO s ev rec)in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Mz:mapped z)by exact(YP _ _ _ _ Run(M:mapped en)).
assert(Emz:Ybd z)by exact(YsF _ _ _ _(strlit "evm_empty") (Em:Ybd en)Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yg9 caught u exn(proj1 Mz)Err Handler)as(err & ls & fin & rv & _ & Slot & Body & Out).
set(inner:=set_locals ls(dec_clock caught))in Body.
destruct(YrG z inner _ _ _ eq_refl Cz)as(Ci & Eq).
destruct(Ydyi inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body)as(Cf & Pay).
change(YgO inner ev rec)with(YgO z ev rec)in Pay.
destruct(YrG fin t _ _ _(f_equal(@Yx F)(eq_trans End Out))Cf)as((Et & Ct & Next) & Final).
exists(Ygp t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QKR.

Module QEv.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz.
Import Qalo.
Import QaID QaHP Q8c QaIE.
Import QB3 QeN QWu QaHi Qayg QwK QaFd QrR Qcv QgZ QcZ.
Import QaI6 QQK Qek Qa1 Qca QaK QiV Qbj QFm Qrd QjL Qq1 QJ.
Import Qa2I Qb8d QJ5 QbK QeO Qbjh.
Import Qay Qdi QKR QSU QFP Qbq QY9 QkS.
Import SourceSemantics.
Definition Yb6D b:=match YbLH b with Some w=>0 <? w2n w|None=>false end.
Definition YSd e:=match e with frame_cleanup _=>True|opcode_failed b _ _|opcode_returned b _=>Yb6D b=false end /\YcEJ e.
End QEv.

Module QcB0.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QAe Qkw QhY.
Import QcfI QzR Qap.
Definition YeUq {F} (s t:state 64 F)ev rec tail(r:option(result 64)):Prop:=
match r with
|None=>YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->Yx t=Yx s
|_=>True end.
Theorem YgI2 {F} (s t:state 64 F)ev rec tail es r:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push_word")es,s)=(r,t) ->YeUq s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP Yi(strlit "stack_push_word")=Some([(strlit "w",One)],(Yh guestFn_stack_push_word,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn[evaluate_body]in Outer;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection Outer as <- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_ && _)%bool in Outer;[|injection Outer as <- <-;exact I].
destruct(clock s=?0)in Outer;[injection Outer as <- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st)in Outer end.
rewrite(evaluate_eqn(Yh guestFn_stack_push_word))in Outer;cbn[Yh guestFn_stack_push_word body evaluate_body]in Outer;rewrite fix_clock_evaluate in Outer.
destruct(YrG s x ev rec tail eq_refl Ch)as(Cx & W).
lazymatch type of Outer with context[evaluate(Call _ _ ?args,x)]=>destruct(evaluate(Call(Some(None,None))(strlit "stack_push")args,x))as[[out|]u]eqn:Push;
pose proof(Yc1O x u ev rec tail args _ M Cx Place(Yaef s x _ _ _ eq_refl Layout)Push)as Eff end.
- destruct out;try solve[injection Outer as <- <-;exact I].
+ exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(YlT p eq_refl _ _ _ Push)end.
+ injection Outer as <- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _))in Outer;cbn[evaluate_body eval]in Outer;destruct(_<=?_)in Outer;[|injection Outer as <- <-;exact I].
destruct(negb _)in Outer;[injection Outer as <- <-;exact I|];injection Outer as <- <-;destruct Eff as(Cu & Bound).
split;[exact(proj1(YrG u(set_locals(locals s)(empty_locals u))ev rec tail eq_refl Cu))|change(Ygp u((ev,rec)::tail)<=Ygp s((ev,rec)::tail));lia].
Qed.
End QcB0.

Module QdiL.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QAe Qkw QhY.
Import QcfI QzR Qap.
Import QcB0.
Definition Ydm8 cond lhs rhs:prog 64:=If cond(Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs).
Lemma Yh1L {F} (s t:state 64 F)ev rec tail cond lhs rhs r:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
evaluate(Ydm8 cond lhs rhs,s)=(r,t) ->YeUq s t ev rec tail r.
Proof.
intros M Ch P Lay R;rewrite evaluate_eqn in R;cbn[Ydm8 evaluate_body]in R.
destruct(eval s cond)as[[[w]| | ]|];try solve[injection R as <- <-;exact I].
destruct(negb _)in R;[exact(Yc1O s t ev rec tail lhs r M Ch P Lay R)|exact(Yc1O s t ev rec tail rhs r M Ch P Lay R)].
Qed.
Theorem YgIw {F} (s t:state 64 F)ev rec tail es r:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push_bool")es,s)=(r,t) ->YeUq s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP Yi(strlit "stack_push_bool")=Some([(strlit "b",One)],(Yh guestFn_stack_push_bool,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn[evaluate_body]in Outer;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection Outer as <- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_ && _)%bool in Outer;[|injection Outer as <- <-;exact I].
destruct(clock s=?0)in Outer;[injection Outer as <- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st)in Outer end.
rewrite(evaluate_eqn(Yh guestFn_stack_push_bool))in Outer;cbn[Yh guestFn_stack_push_bool body evaluate_body]in Outer;rewrite fix_clock_evaluate in Outer.
destruct(YrG s x ev rec tail eq_refl Ch)as(Cx & W).
lazymatch type of Outer with context[evaluate(If ?g(Call _ _ ?lhs) (Call _ _ ?rhs),x)]=>destruct(evaluate(Ydm8 g lhs rhs,x))as[[out|]u]eqn:Push;
change(evaluate(Ydm8 g lhs rhs,x))with(evaluate(If g(Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs),x))in Push;
rewrite Push in Outer;pose proof(Yh1L x u ev rec tail g lhs rhs _ M Cx Place(Yaef s x _ _ _ eq_refl Layout)Push)as Eff end.
- destruct out;try solve[injection Outer as <- <-;exact I].
+ exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(Yih p eq_refl _ _ _ Push)end.
+ injection Outer as <- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _))in Outer;cbn[evaluate_body eval]in Outer;destruct(_<=?_)in Outer;[|injection Outer as <- <-;exact I].
destruct(negb _)in Outer;[injection Outer as <- <-;exact I|];injection Outer as <- <-;destruct Eff as(Cu & Bound).
split;[exact(proj1(YrG u(set_locals(locals s)(empty_locals u))ev rec tail eq_refl Cu))|change(Ygp u((ev,rec)::tail)<=Ygp s((ev,rec)::tail));lia].
Qed.
End QdiL.

Module Qad2.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import Qkw QhY.
Import QdiL QAe QcfI QcB0 QzR.
Definition YeUn f args q:=Seq(Call(Some(None,None))f args)q:prog 64.
Definition YdXu(p:prog 64):option {v:mlstring*(list(exp 64)*prog 64) | p=YeUn(fst v)(fst(snd v))(snd(snd v))}:=
match p as z return option {v | z=YeUn(fst v)(fst(snd v))(snd(snd v))} with
|Seq(Call(Some(None,None))f args)q=>Some(exist _(f,(args,q))eq_refl)
|_=>None end.
Definition YeB5 f:=(bool_decide(f=strlit "stack_push") ||(bool_decide(f=strlit "stack_push_word") ||bool_decide(f=strlit "stack_push_bool")))%bool.
Definition Yehq p:=match YdXu p with
|Some(exist _(f,(_,q))_)=>YeB5 f && cap_check YbvY[]YaT5 q|None=>false end.
Definition YdIi(r:option(result 64)):=match r with
|Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
Lemma Yehr {F} p(s t:state 64 F)ev rec tail r:
Yehq p=true ->mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->
YQK s ev rec tail ->evaluate(p,s)=(r,t) ->YdIi r ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof.
unfold Yehq;destruct(YdXu p)as[[[f[args q]]Eq]|];[|discriminate].
intros OK M Ch Place Layout Run Seen;apply Bool.andb_true_iff in OK as[PushOK Finish].
rewrite Eq in Run;rewrite evaluate_eqn in Run;cbn[YeUn evaluate_body fst snd]in Run;rewrite fix_clock_evaluate in Run.
set(c:=Call(Some(None,None))f args:prog 64)in *;destruct(evaluate(c,s))as[[out|]u]eqn:P.
- injection Run as <- <-;destruct out;cbn[YdIi]in Seen;try contradiction.
+ exfalso;exact(YlT c eq_refl _ _ _ P).
+ assert(Same:Yx u=Yx s).
{ unfold YeB5 in PushOK;apply Bool.orb_true_iff in PushOK as[A|A];[|apply Bool.orb_true_iff in A as[A|A]];apply bool_decide_spec in A;subst f.
- exact(Yc1O s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(YgI2 s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(YgIw s u ev rec tail args _ M Ch Place Layout P Seen). }
destruct(YrG _ _ _ _ _ Same Ch);split;[assumption|lia].
- assert(Bound:YaK u ev rec tail /\Ygp u((ev,rec)::tail)<=Ygp s((ev,rec)::tail)).
{ unfold YeB5 in PushOK;apply Bool.orb_true_iff in PushOK as[A|A];[|apply Bool.orb_true_iff in A as[A|A]];apply bool_decide_spec in A;subst f.
- exact(Yc1O s u ev rec tail args _ M Ch Place Layout P).
- exact(YgI2 s u ev rec tail args _ M Ch Place Layout P).
- exact(YgIw s u ev rec tail args _ M Ch Place Layout P). }
exact(YcKJ ev rec tail _ YbvY YaT5 Place YcLO(YeRm _ _ _ _ Place)
q[]Finish u t r(YP _ _ _ _ P M) (fun k In=>False_rect _ In)Bound Run).
Qed.
End Qad2.

Module QdiM.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import Qkw QhY.
Import QAe QcfI QcB0 QzR.
Import Qad2 Qbe.
Fixpoint computed_push_suffix(p:prog 64):bool:=match p with
|Dec _ _ _ q=>computed_push_suffix q
|DecCall _ _ f _ q=>arithmetic_reader 5 f && computed_push_suffix q
|_=>Yehq p end.
Lemma Yh7V {F} p:computed_push_suffix p=true ->forall(s t:state 64 F)ev rec tail r,
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
evaluate(p,s)=(r,t) ->YdIi r ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof.
induction p;cbn[computed_push_suffix];try solve[intros;eapply Yehr;eassumption].
- intros Q st t ev rec tail r M Ch Place Layout E Seen;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
lazymatch type of B with evaluate(_,?x)=_=>destruct(YrG st x _ _ _ eq_refl Ch)as(Cx & Before);
destruct(IHp Q x u ev rec tail _ M Cx Place(Yaef st x _ _ _ eq_refl Layout)B Seen)as(Cu & Bound)end.
lazymatch goal with |-YaK ?last _ _ _ /\ _=>destruct(YrG u last _ _ _ eq_refl Cu)as[Ct Eq];split;[exact Ct|lia]end.
- intros Q st t ev rec tail r M Ch Place Layout E Seen;apply Bool.andb_true_iff in Q as[Read Next].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;contradiction].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B.
assert(Mem:Yx u=Yx st)by(exact(YbP 5 _ Read _ _ _ _ L _ _ o(proj1 M:code(set_locals ls(dec_clock st))=Yi)B)).
destruct(YrG st u _ _ _ Mem Ch)as(Cu & Before).
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;contradiction].
+ destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[z y]eqn:Y;injection E as <- <-.
lazymatch type of Y with evaluate(_,?x)=_=>destruct(YrG u x _ _ _ eq_refl Cu)as(Cx & Enter);
destruct(IHp Next x y ev rec tail _(YP _ _ _ _ B M:mapped x)Cx Place(Yaef st x _ _ _ Mem Layout)Y Seen)as(Cy & Bound)end.
lazymatch goal with |-YaK ?last _ _ _ /\ _=>destruct(YrG y last _ _ _ eq_refl Cy)as(Ct & Eq);split;[exact Ct|lia]end.
+ injection E as <- <-;lazymatch goal with |-YaK ?last _ _ _ /\ _=>destruct(YrG u last _ _ _ eq_refl Cu)as(Ct & Eq);split;[exact Ct|lia]end.
Qed.
End QdiM.

Module QcpL.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb.
Import Qkw QhY.
Import QdiM Qad2 QzR QAe Qcpy Qa2I.
Definition Yc26 p:=match Ya4k p with
|Some(exist _(w,q)_)=>if computed_push_suffix q then Some w else None|None=>None end.
Lemma YgAv {F} q w(s paid t:state 64 F)ev rec tail rv r:
computed_push_suffix q=true ->mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
evaluate(Yh guestFn_charge_gas,set_locals(FEMPTY |+ (strlit "amount",ValWord w))(dec_clock s))=(Some(panSem.Return rv),paid) ->
evaluate(q,set_locals(locals s)paid)=(r,t) ->YdIi r ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)+w2n w<=Ygp s((ev,rec)::tail).
Proof.
intros Q M Ch Place Layout Pay Rest Seen.
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YrG s entry _ _ _ eq_refl Ch)as(Ce & Before).
destruct(YboS entry paid ev rec tail w rv M Ce Place eq_refl Pay)as(Cp & Debit).
pose proof(Yeg8 entry paid ev rec tail rv(proj1 Ce) (Yaef s entry _ _ _ eq_refl Layout)Pay)as Lp.
set(x:=set_locals(locals s)paid)in *.
destruct(YrG paid x _ _ _ eq_refl Cp)as(Cx & Wx).
destruct(Yh7V q Q x t ev rec tail r(YP _ _ _ _ Pay M:mapped x)Cx Place(Yaef paid x _ _ _ eq_refl Lp)Rest Seen)as(Ct & Bound);split;[exact Ct|lia].
Qed.
Theorem Ykll {F} p w(s t:state 64 F)ev rec tail ret:
Yc26 p=Some w ->mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)+w2n w<=Ygp s((ev,rec)::tail).
Proof.
unfold Yc26;destruct(Ya4k p)as[[[amount q]Eq]|];[|discriminate].
destruct(computed_push_suffix q)eqn:Q;[|discriminate];intros[= ->]M Ch Place Layout R;rewrite Eq in R.
destruct(Ya5V _ _ _ _ _ q s t ret(proj1 M) (Yagr w)R)as(v & paid & Pay & Rest).
exact(YgAv q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest I).
Qed.
Theorem Yklk {F} p w(s t:state 64 F)ev rec tail err:
Yc26 p=Some w ->0<w2n w ->mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->YbGx s t ev rec tail.
Proof.
unfold Yc26;destruct(Ya4k p)as[[[amount q]Eq]|];[|discriminate].
destruct(computed_push_suffix q)eqn:Q;[|discriminate];intros[= ->]Pos M Ch Place Layout R;rewrite Eq in R.
assert(L:=Yagr w);rewrite <-(proj1 M)in L.
destruct(YerD _ _ _ _ _ _ s t _ err L R)as[(u & Failed & End)|(v & paid & Pay & Rest)].
- lazymatch type of Failed with evaluate(_,?st)=_=>exact(YbeE s t _ _ _(eq_trans End(Yafp st u _ err(proj1 M)Failed))Ch)end.
- destruct(YgAv q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest eq_refl)as(Ct & Bound).
assert(B:YgO s ev rec<=1)by(unfold YgO;destruct(_ && _)%bool;lia);split;[exact Ct|lia].
Qed.
End QcpL.

Module QdiN.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QAe Qkw QhY.
Import QzR.
Lemma YkQI {F} (s t:state 64 F)sp ret:
eval s(Ya7(strlit "ev")16)=Some(ValWord sp) ->
evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->0<w2n sp.
Proof.
intros Stack Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & Read & Body & _).
change(eval s(Ya7(strlit "ev")16)=Some v)in Read;rewrite Stack in Read;injection Read as <-.
destruct(YK6 _ _ _ _ _ _ _ Body)as(Guard & _).
destruct(N.eq_dec(w2n sp)0)as[Zero|Pos];[|lia];apply lemmas.w2n_eq_0 in Zero;subst sp.
change(Some(ValWord(n2w 1))=Some(ValWord(n2w 0):panSem.v 64))in Guard;discriminate Guard.
Qed.
Theorem YgEc {F} (s t:state 64 F)ev rec tail v:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return v),t) ->YQK t ev rec tail.
Proof.
intros M Ch Place(base & sp & cap & Region & B & S & C & Height & Range & Arena)Run.
assert(D:memaddrs s(ev+n2w 16)%w)by(apply(Yca _ _ _ M(proj1 Place));vm_compute;congruence).
pose proof(YeC _ ev 16 sp(proj1 Ch)D S)as Read.
pose proof(YkQI s t sp v Read Run)as Pos.
destruct(YDF s t ev sp v(proj1 Ch)Read Run)as(Gl & New & Other).
exists base,(sp-n2w 1)%w,cap;split;[exact Region|split;[|split;[exact New|split]]].
- unfold Yj;rewrite Other;[exact B|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- unfold Yj;rewrite Other;[exact C|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- split;[rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n sp);lia);change(w2n sp-1<=w2n cap);lia|split;[exact Range|]].
unfold child_arena in *;rewrite Gl;exact Arena.
Qed.
End QdiN.

Module QcB1.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb.
Import QAe Qkw QhY.

Import QcpL Qad2 QdiN QzR Qcpy QiY Qa2I.
Fixpoint pop_push_charge p:=match p with
|DecCall _ _ f[]q=>if bool_decide(f=strlit "stack_pop")then pop_push_charge q else None
|Seq _ _=>Yc26 p|_=>None end.
Theorem Ykbz {F} p w:pop_push_charge p=Some w ->forall(s t:state 64 F)ev rec tail ret,
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->YaK t ev rec tail /\Ygp t((ev,rec)::tail)+w2n w<=Ygp s((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Layout Run;try discriminate Q.
- exact(Ykll _ _ _ _ _ _ _ _ Q M Ch Place Layout Run).
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then pop_push_charge p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & sh & v & z & u & _ & L & Pop & End & ->).
rewrite(proj1 M)in L;rewrite(lookup_body _ _ _ _ _ _ _ _ YEh L)in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(YrG start st _ _ _ eq_refl Ch)as(Cs & Initial);
destruct(YdSQ st z ev rec tail _ M Cs Place Pop)as(Cz & After);
pose proof(YgEc st z ev rec tail _ M Cs Place(Yaef start st _ _ _ eq_refl Layout)Pop)as Lz end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(YrG z st _ _ _ eq_refl Cz)as(Ce & Enter);
destruct(IHp Q st u ev rec tail _(YP _ _ _ _ Pop M)Ce Place(Yaef z st _ _ _ eq_refl Lz)End)as(Cu & Paid)end.
lazymatch goal with |-YaK ?last _ _ _ /\ _=>destruct(YrG u last _ _ _ eq_refl Cu)as(Cf & Final);split;[exact Cf|lia]end.
Qed.
Theorem Ykby {F} p w:pop_push_charge p=Some w ->0<w2n w ->forall(s t:state 64 F)ev rec tail err,
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->YbGx s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail err M Ch Place Layout Run;try discriminate Q.
- exact(Yklk _ _ _ _ _ _ _ _ Q Pos M Ch Place Layout Run).
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then pop_push_charge p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(Yh guestFn_stack_pop,(FEMPTY,YeRZ))).
{ unfold lookup_code;rewrite(proj1 M),YEh;match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(YfVe _ _ _[]_ _ _ _ start fin[] (strlit "EvmErr")err eq_refl L Run)as[(u & Bad & End)|(v & u & z & Pop & Body & End)].
+ lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(YNo st u(strlit "EvmErr")err(proj1 M)Bad)as Same end.
exact(YbeE start fin ev rec tail(eq_trans End Same)Ch).
+ lazymatch type of Pop with evaluate(_,?st)=_=>destruct(YrG start st _ _ _ eq_refl Ch)as(Cs & W);
destruct(YdSQ st u ev rec tail v M Cs Place Pop)as(Cu & EqW);
pose proof(YgD8 st u ev rec tail v M Cs Place Pop)as Bit;
pose proof(YgEc st u ev rec tail v M Cs Place(Yaef start st _ _ _ eq_refl Layout)Pop)as Lu;
change(YgO st ev rec)with(YgO start ev rec)in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(YrG u st _ _ _ eq_refl Cu)as(Ce & Enter);
destruct(IHp Q Pos st z ev rec tail err(YP _ _ _ _ Pop M)Ce Place(Yaef u st _ _ _ eq_refl Lu)Body)as(Cz & Paid);
change(YgO st ev rec)with(YgO u ev rec)in Paid end.
destruct(YbeE z fin ev rec tail End Cz)as(Cf & Final).
split;[exact Cf|lia].
Qed.
End QcB1.

Module Q8Z.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QaI6 QQK Qek Qa1 Qca QaK QiV Qbj QFm Qrd QjL Qq1 QJ.
Import QcB1 QcpL Qad2 QzR QAe.
Definition YbBQ {F} (s:state 64 F):=forall ev rec tail,YaK s ev rec tail ->YQK s ev rec tail.
Definition push_leaf(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=
match YcZn leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>pop_push_charge p|_=>None end|_=>None end.
Definition YbNI(b:word 8):=match YfR(w2w b)dispatcher with Some(_,Some leaf)=>push_leaf Yi leaf|_=>None end.
Lemma YgII tab leaf w:push_leaf tab leaf=Some w ->
exists f p,leaf=YkV f /\lookup_code tab f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\pop_push_charge p=Some w.
Proof.
unfold push_leaf;destruct(YcZn leaf)as[[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f)as[[args[p sh]]|]eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Ykln {F} (s t:state 64 F)b w j n:
mapped s ->YaN2 s ->YbBQ s ->YbNI b=Some w ->Yfv s n ->
Ysm(dec_clock s)t(opcode_returned b j) ->exists m,Yfv t m /\m+w2n w<=n.
Proof.
intros M Layout Operands Q Pot(pc & z & rv & Fetch & Byte & Grade & Run & End).
destruct(Ybis s n Pot)as(ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:YaK s ev rec tail)by(repeat split;assumption).
unfold YbNI in Q;destruct(YfR(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(YgII _ _ _ Q)as(f & p & Leaf & L & Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Op:Ya entry(strlit "op")(w2w b))by reflexivity.
destruct(YkK _ _ _ R entry Op)as[_[route _]];rewrite route,Leaf in Run.
destruct(Yakn _ _ entry z rv(proj1 M)L Run)as(v & u & Body & Mem & G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(YrG s st _ _ _ eq_refl Ch)as(Cs & Before);
destruct(Ykbz p w Paid st u ev rec tail v M Cs(Layout _ _ _ Ch) (Yaef s st _ _ _ eq_refl(Operands _ _ _ Ch))Body)as(Cu & Debit)end.
assert(Eq:Yx z=Yx u)by(unfold Yx;rewrite Mem,G;reflexivity).
destruct(YrG u t _ _ _(eq_trans(f_equal(@Yx F)End)Eq)Cu)as((Et & Ct & Next) & After).
exists(Ygp t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.

Import QKR Qbjh Qa2I QbK QJ5.
Lemma Ykk4 {F} (s t:state 64 F)ev rec tail b w err:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->Ya s(strlit "op")(w2w b) ->
YbNI b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")err),t) ->
YbGx s t ev rec tail.
Proof.
intros M Ch Place Operands Op Q Pos Run;unfold YbNI in Q.
destruct(YfR(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(YgII _ _ _ Q)as(f & p & Leaf & L & Paid).
destruct(YkK _ _ _ R s Op)as(_ & Route & _);rewrite Route,Leaf in Run.
rewrite <-(proj1 M)in L;destruct(Ygs7 _ _ _ _ _ _ L Run)as(u & Body & Same).
set(en:=set_locals FEMPTY(dec_clock s))in Body.
destruct(YrG s en _ _ _ eq_refl Ch)as(Ce & W).
destruct(Ykby p w Paid Pos en u ev rec tail err M Ce Place(Yaef s en _ _ _ eq_refl Operands)Body)as(Cu & Debit).
destruct(YbeE u t ev rec tail Same Cu)as(Ct & End).
change(YgO en ev rec)with(YgO s ev rec)in Debit;split;[exact Ct|lia].
Qed.
Theorem YhXI {F} (s t:state 64 F)b w n:
mapped s ->Ybd s ->YaN2 s ->YbBQ s ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YgO s ev rec=1) ->
YbNI b=Some w ->0<w2n w ->Yfv s n ->YbYS(dec_clock s)t b ->
exists m,Yfv t m /\m<n.
Proof.
intros M Em Layout Operands Ready Q Pos Pot(pc & u & z & exn & Run & Handler & End).
destruct(Ybis s n Pot)as(ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:YaK s ev rec tail)by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YrG s en _ _ _ eq_refl Ch)as(Ce & Initial).
destruct(Ykk4 en z ev rec tail b w exn M Ce Layout(Yaef s en _ _ _ eq_refl(Operands _ _ _ Ch))eq_refl Q Pos Run)as(Cz & Debit).
change(YgO en ev rec)with(YgO s ev rec)in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Mz:mapped z)by exact(YP _ _ _ _ Run(M:mapped en)).
assert(Emz:Ybd z)by exact(YsF _ _ _ _(strlit "evm_empty") (Em:Ybd en)Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yg9 caught u exn(proj1 Mz)Err Handler)as(err & ls & fin & rv & _ & Slot & Body & Out).
set(inner:=set_locals ls(dec_clock caught))in Body.
destruct(YrG z inner _ _ _ eq_refl Cz)as(Ci & Eq).
destruct(Ydyi inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body)as(Cf & Pay).
change(YgO inner ev rec)with(YgO z ev rec)in Pay.
destruct(YrG fin t _ _ _(f_equal(@Yx F)(eq_trans End Out))Cf)as((Et & Ct & Next) & Final).
exists(Ygp t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Q8Z.

Module QEA.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz.
Import Qalo.
Import QaID QaHP Q8c QaIE.
Import QB3 QeN QWu QaHi Qayg QwK QaFd QrR Qcv QgZ QcZ.
Import QaI6 QQK Qek Qa1 Qca QaK QiV Qbj QFm Qrd QjL Qq1 QJ.
Import Qa2I Qb8d QJ5 QbK QeO Qbjh.
Import Qay Qdi QKR QSU QFP Qbq QY9 QkS.
Import SourceSemantics.
Import QEv Q8Z.
Definition YbMJ b:=match YbNI b with Some w=>0 <? w2n w|None=>false end.
Definition YSm e:=match e with opcode_failed b _ _|opcode_returned b _=>YbMJ b|_=>false end.
End QEA.

Module QbIV.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QAe.
Import QGN Qdw Qae Qkw.
Import QlM QHm Qpl Qq7 Qad2 QzR.
Lemma Yflc {F} (s t:state 64 F)ev rec tail:
globals t=globals s ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)=Ygp s((ev,rec)::tail) /\YQK t ev rec tail.
Proof.
intros G W Ch Place Layout.
pose proof(YadK ev rec tail(w2n rec)Place(N.le_refl _))as Cells.
destruct Ch as(Ev & Cur & Chain);split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|].
- exact(YaEM s t ev rec _ _ Chain(fun f I=>proj2(Cells f I))W).
- split;[exact(Y4E s t _ _ Cells W)|apply(YeMG s t _ _ _ G);[|exact Layout]].
pose proof(proj1(Yag3 _ _ _ Place))as Room;destruct Place as(_ & Low & _);intros i In;unfold Yj;apply W;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
Qed.
Theorem Yi75 {F} (s t:state 64 F)ev rec tail hp n ret:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->
Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(YOc,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(Yi7R s t hp n ret M Hp Cap N Run)as(x & last & Mx & Mem & G & Mk & Tmp & Len & Fit & R & End).
destruct(Yi7T x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt Yy);lia)R)as(u & z & Mu & Gu & Outside & Push & Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a)by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(Yflc s u ev rec tail Globals Keep Ch Place Layout)as(Cu & Eq & Lu).
destruct(Yehr YPi u z ev rec tail _ ltac:(vm_compute;reflexivity)Mu Cu Place Lu Push I)as(Cz & Bound).
destruct(YrG z t _ _ _(eq_trans End Last)Cz)as(Ct & Final);split;[exact Ct|lia].
Qed.
End QbIV.
