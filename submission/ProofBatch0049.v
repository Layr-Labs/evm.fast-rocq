From Candidate Require Import ProofBatch0047 ProofBatch0044 ProofBatch0014 ProofBatch0000 ProofBatch0026 ProofBatch0037 ProofBatch0004 ProofBatch0001 ProofBatch0012 ProofBatch0028 ProofBatch0029 ProofBatch0041 ProofBatch0006 ProofBatch0008 ProofBatch0024 ProofBatch0038 ProofBatch0007 ProofBatch0035 ProofBatch0033 ProofBatch0030 ProofBatch0034 ProofBatch0005 ProofBatch0031 ProofBatch0043 ProofBatch0018 ProofBatch0003 ProofBatch0015 ProofBatch0045 ProofBatch0036 ProofBatch0039 ProofBatch0022 ProofBatch0023 ProofBatch0042 ProofBatch0048 ProofBatch0011 ProofBatch0013 ProofBatch0016 ProofBatch0009 ProofBatch0046 ProofBatch0010 ProofBatch0027 ProofBatch0020 ProofBatch0017 ProofBatch0025 ProofBatch0032 ProofBatch0019 ProofBatch0040.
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

Module Qcqk.
Import QaSn.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import QazZ QcF.
Import QaAd QKn QAg.
Import Q8n Q14 Qai QaCy QaCz QaAM QaAw QaBf QaB9 QaB8 QaqJ QfO.
Import QaCA QAW.
Import QaCa QaC0.
Import QaBT QaCb.

Import Qaxm QOW QaMK Qkk.

Import Qay0 Qmg QaO0 Qwe Qh2 QcE Qav Qkr Qak4.
Import Qa73 Qa9k QboN QbyJ QbvX Qkn.
Import QbFP QbfF Qbtw QafX QamR Qcgo.
Definition insertion_parent(live:word 64->Prop)(kinds:word 64->trie_block_kind)(root slot:word 64):=
slot=n2w 0 \/(live root /\Y7V live kinds slot).
Lemma Ygb0 live kinds more ks root slot:
(forall n,live n ->more n /\ks n=kinds n) ->insertion_parent live kinds root slot ->insertion_parent more ks root slot.
Proof. intros Grow[Z|(In & S)];[left;exact Z|right;split;[exact(proj1(Grow root In))|eapply YezS;eassumption]]. Qed.
Theorem Yeu6(track:bool) {F}(s t:state 64 F)h hp live kinds hdr root slot r:
code s=Yi ->YdT s h hp live kinds ->(YmN track)s hdr ->w2n hdr<=w2n h ->insertion_parent live kinds root slot ->
live r ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Ya s(strlit "r")r ->evaluate(YXN,s)=(None,t) ->
exists pub,live pub /\Ya t(strlit "result")pub /\YdT t h hp live kinds /\(YmN track)t hdr /\
(forall k l,YeN s h hp live kinds k l ->YeN t h hp live kinds k l) /\
(memory s slot=panSem.Word r \/slot=n2w 0 ->forall a,memory t a=memory s a) /\
forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next /\Ya t(strlit "node")child.
Proof.
intros C Pool T Low[->|(In & Par)]Live Sl R0 R E.
- destruct(YdTz s t r C Sl R E)as(Res & Mem & Gl & Sel);pose proof(evaluate_invariants _ _ _ _ E)as(D & _ & BE & _).
destruct(YTU s t h hp live kinds Mem Gl D BE)as(Pt & Bt).
exists r;split;[exact Live|split;[exact Res|split;[exact(Pt Pool)|split;[apply((YabQ track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Bt|split;[intros;rewrite Mem;reflexivity|exact Sel]]]]]].
- destruct((YdwF track)s t h hp live kinds hdr slot r C Pool T Low Par(or_intror Live)Sl R E)as(Pt & Tt & Buf & Root & Cell & Away & Sel).
exists root;split;[exact In|split;[exact(Root _ R0)|split;[exact Pt|split;[exact Tt|split;[exact Buf|split;[|exact Sel]]]]]].
intros[Before|Zero]a;[destruct(decide(a=slot))as[->|Ne];[congruence|exact(Away _ Ne)]|].
unfold Y2x in *;subst slot;pose proof E as Run;rewrite insertion_tail_shape in Run;destruct(Ya3 _ _ _ _ Run)as(u & Put & Rot).
unfold Y2x in Put;pose proof(branch_guard s _(n2w 0)(n2w 0)Sl)as G;rewrite(Yrz _ _ _ _ G)in Put;rewrite(YMQ _ _ _ _ _ R Put)in Rot;rewrite(YgYO _ _ Rot);reflexivity.
Qed.
Definition YhdL {F} := @Yeu6 true F.
End Qcqk.

Module QcUi.
Import QaSn.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd.
Import QazZ QcF.
Import QaAd QKn QAg.
Import Q8n Q14 Qai QaCy QaCz QaAM QaAw QaBf QaB9 QaB8 QaqJ QfO.
Import QaCA QAW.
Import QaCa QaC0.
Import QaBT QaCb.

Import Qaxm QOW QaMK Qkk.

Import Qay0 Qmg QaO0 Qwe Qh2 QcE Qav Qkr Qak4.
Import Qa73 Qa9k QboN QbyJ QbvX Qkn.
Import QaHm Qb8g Qa5d Qa0Q Qag Qcv QaAa QbfF.
Theorem Yf0W(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node:
code s=Yi ->YdT s h hp live kinds ->(YmN track)s hdr ->live node ->kinds node=extension_block ->
Ya s(strlit "node")node ->evaluate(Ybrt,s)=(None,t) ->
let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in
YdT t h hp live kinds /\(YmN track)t hdr /\(forall k l,YeN s h hp live kinds k l ->YeN t h hp live kinds k l) /\
Ya t(strlit "r")node /\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot /\Ya t(strlit "next_node")child /\
Ygq live child /\Y7V live kinds slot /\memory t=memory s /\globals t=globals s.
Proof.
intros C Pool T In Kind N E slot child.
pose proof E as Setup;rewrite(proj1 checked_child_setups)in Setup.
destruct(Yg53 false _ s t node slot N(Ybc s _ node(n2w 48)N)Setup)as(S & V).
destruct(Ydm1 false _ s t node N Setup)as(Mem & R & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj2(Graph node In))as Ch;rewrite Kind in Ch.
pose proof(Yf6 no_reads(@YgZ F)Ybrt eq_refl s t None C E)as Obs;pose proof(f_equal snd Obs:globals t=globals s)as Gl.
pose proof(evaluate_invariants _ _ _ _ E)as(D & _ & BE & _);destruct(YTU s t h hp live kinds Mem Gl D BE)as(P & Buf).
split;[exact(P Pool)|split;[apply((YabQ track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Buf|split;[exact R|split;[exact(YjDK s t E)|split;[exact S|split;[exact V|split;[exact Ch|split;[exists node;split;[exact In|left;auto]|exact(conj Mem Gl)]]]]]]]]].
Qed.
Definition Ylpc {F} := @Yf0W true F.
End QcUi.

Module Qb8u.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.

Import Qa0Q.
Import Qa6y Qa5d QzW Qak.
Import asm.
Import Qbax QEE Qwe QRd Qxy QTn.
Import Qbed QbNa QahE QaMe QcF Qdr QL0 QwB.
Definition YdSE {F}(start:state 64 F)h hdr:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,
reached QG.entry_call start YcB7 s ->YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ygq live child ->
YeN s h hp live kinds seg sl ->YeN s h hp live kinds rk rl ->Ycw s hdr ->
Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->
Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(YcB7,s)=(Some(panSem.Return ret),t) ->
ret=ValWord br /\YFy s t h hp live kinds br branch_block /\Ycw t hdr.
Theorem YkMr {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->YdSE start h hdr ->
reached QG.entry_call start Ycbo s ->YdT s h hp live kinds ->live node ->kinds node=extension_block ->
YeN s h hp live kinds rk rl ->Ycw s hdr ->w2n hdr<=w2n h ->
Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "pl")pl ->
memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->
evaluate(Ycbo,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\YFy s t h hp live kinds hp branch_block /\Ycw t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(x & last & Read & _ & At1 & Run1 & ->).
pose proof(Yyq s node 32 seg x N Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in *.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1)as(y & end2 & Read2 & _ & At2 & Run2 & ->).
pose proof(Yyq a node 40 sl y Na Size Read2)as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a)in *.
assert(Nb:Ya b(strlit "node")node)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2)as(z & end3 & Read3 & _ & At3 & Run3 & ->).
destruct(memory s(node+n2w 48)%w)as[child]eqn:Cell;pose proof(Yyq b node 48 child z Nb Cell Read3)as ->.
set(c:=set_var(strlit "child")(ValWord child)b)in *.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At3 Run3)as(vs & pc & ls & rt & val & u & fin & Args & Look & Enter & Alloc & Shape & Site & Tail & ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
pose proof(YN _ _(proj1 M)_ _ At3)as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof Pool as(_ & _ & _ & H0 & _ & _ & Room & _ & _ & _ & _ & Blocks & Graph & _).
destruct(YSf start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base & Ptr & _ & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
destruct(Yaqk en u hp val Code H0 Cap Al Alloc)as(_ & _ & _ & Gl & Away).
assert(Tu:Ycw u hdr)by(apply(Yqm en u hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(Ydac start en u h hp live kinds val M B Enter Pool Alloc)as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:Ya after(strlit "br")hp /\Ya after(strlit "child")child /\Ya after(strlit "seg")seg /\Ya after(strlit "sl")sl /\Ya after(strlit "rk")rk /\Ya after(strlit "rl")rl /\Ya after(strlit "pl")pl /\Ya after(strlit "vptr")ptr /\Ya after(strlit "vlen")size).
{ unfold after,c,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br & Ch & Se & Sl & K & L & Pf & Pt & Sz).
pose proof(Ybir s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(Ygq live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(Ygq live child)in Edge.
destruct(Yb9c en u h hp live kinds _ branch_block Pool New Keep)as(nh & more & ks & Pu & BrLive & BrKind & Grow & Preserve).
assert(NewChild:Ygq more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct(Suffix after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Tail)as(R & (endhp & finlive & finks & Pfin & Mem & Rkind & Grow2 & Last) & Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Mem|split;[exact Rkind|split]]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2 & K2);destruct(Grow2 n V2)as(V3 & K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End Qb8u.

Module QcUj.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.

Import Qa0Q.
Import Qa6y QaMe QbWj Qb8l QwB QL0 QcF.
Theorem YkMF {F}(start s t:state 64 F)h hp live kinds hdr seg pl br:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YbeB s ->
YdT s h hp live kinds ->YeN s h hp live kinds seg pl ->live br ->Ycw s hdr ->w2n hdr<=w2n h ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->
evaluate(YbeB,s)=(None,t) ->exists r k,Ya t(strlit "r")r /\YFy s t h hp live kinds r k /\Ycw t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br E.
let p:=eval hnf in YbeB in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no)end.
change(evaluate(If test alloc direct,s)=(None,t))in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s test)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G))as Side.
destruct(negb _)eqn:T in Choice,Side.
- destruct(YqM _ _ _ _ _ Choice)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Enter:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Se,Pl,Br in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(A:Ya en(strlit "nib")seg /\Ya en(strlit "nlen")pl /\Ya en(strlit "child")br).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N & L & C).
pose proof(Yg9f start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(Ydad start en z h hp live kinds seg pl br v M B Enter Pool Buf N L C(or_intror In)Run)as(-> & Pz & Keep).
exists hp,extension_block;split;[reflexivity|split;[apply(Yb9c s _ h hp live kinds _ extension_block Pool Pz);exact Keep|exact Tz]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t))in Choice.
rewrite(YMQ _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[exists hp,live,kinds;auto 8|exact Tab]].
Qed.
End QcUj.

Module QcUk.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.

Import Qa0Q.
Import Qa6y Qa5d QzW Qak.
Import asm.
Import Qbax Qb8u QcUj QaMe Qaj8 QbNa QL0 QcF QwB.
Theorem YkMq {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size:
mapped start ->base_addr start=n2w sourceBase ->YdSE start h hdr ->reached QG.entry_call start Ya38 s ->
YdT s h hp live kinds ->live node ->kinds node=extension_block ->YeN s h hp live kinds key len ->Ycw s hdr ->w2n hdr<=w2n h ->
Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "pl")pl ->
memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->
evaluate(Ya38,s)=(None,t) ->exists r tag,Ya t(strlit "r")r /\YFy s t h hp live kinds r tag /\Ycw t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining E.
let p:=eval hnf in Ya38 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es YbeB,s)=(None,t))in E.
pose proof(YIA _ _ _ _ _ s t E)as Tick.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & fin & Args & Look & Run & Wrap & ->).
assert(Call:QJ.entry_call s(strlit "_split_extension")es pc ls rt)by(exists vs;auto).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(Ycbo,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(A:Ya en(strlit "node")node /\Ya en(strlit "rk")(key+level)%w /\Ya en(strlit "rl")(len-level)%w /\Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")size /\Ya en(strlit "pl")pl).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd & Rk & Rl & Pt & Sz & Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct(YkMr start en z h hp live kinds hdr node(key+level)%w(len-level)%w seg sl pl ptr size v M B Suffix Site Pool In Kind(Yapi s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Run)as(-> & (nh & more & ks & Pz & BrIn & BrK & Grow & Keep) & Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(End:reached QG.entry_call start YbeB after)by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:Ya after(strlit "seg")seg /\Ya after(strlit "pl")pl /\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW & PlW & BrW);pose proof(Ybir s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct(YkMF start after fin h nh more ks hdr seg pl hp M B End Pz(Keep _ _(YcB0 s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Wrap)as(r & tag & R & (endhp & final & tags & Pfin & Mem & Kr & G2 & K2) & Tfin).
exists r,tag;split;[apply YcI;[discriminate|exact R]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Mem|split;[exact Kr|split]]]|exact Tfin]].
- intros n Hit;destruct(Grow n Hit)as(A1 & Eq);destruct(G2 n A1)as(A2 & Eq2);split;[exact A2|congruence].
- intros a l Data;exact(K2 _ _(Keep _ _ Data)).
Qed.
End QcUk.

Module QaiA.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.


Import QoG Qbs.
Import QdV QaB.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qn4 QWF Qs5.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
End QaiA.

Module QahR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QfL Qdk.
Theorem YcWr {F}(s t:state 64 F)owner hp src frontier dst stop size stride later name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->
88<=w2n owner -> w2n owner+72<=w2n src -> w2n frontier<=w2n dst ->
w2n stop<=w2n hp<=w2n Yy ->record_offset later+8<=72 ->
Yaj s owner 8 src ->YGA s frontier src size stride ->YkQ size ->w2n src+88<=w2n frontier ->YzJ s owner dst stop later ->
Ya s(strlit name)key ->evaluate(YdR 8 name,s)=(None,t) ->
YzJ t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff Slot Live Width Sh(Field & Dh & Later)Key Mark.
destruct(YkP s t _ _ owner src key(proj1 M)G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(YGA(Yl s)frontier src size stride)in Live;rewrite <-Entry in Live.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End).
pose proof Ready as((Lay & _) & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,YA base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(YatJ en fin src ks ns ord pos size stride cap next hp key
(n2w 1)rv base bytes Me Hp ltac:(lia) (proj2 Bound)ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- right;split;[exact Width|split;[exact Ready|repeat split;intros;lia]].
- unfold Ynz,YS;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
destruct Field as(D & WordAt);split.
- split;[rewrite Dom;exact D|]. unfold Yj;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+ exact WordAt.
+ unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(YMd s t stop stop dst _ _ _ Later(N.le_refl _)Dom).
intros off Small;unfold Yj;apply(Frame dst 88);try lia.
+ unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QahR.

Module Qui.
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
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg Qc9 QiA Qzl Qdk.
Local Lemma Ybpx {F}(s t:state 64 F)owner hp src frontier row name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->
88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp<=w2n Yy ->
record_offset row+8<=72 ->YzJ s owner src frontier row ->
Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
globals t=globals s /\Yaj t owner(record_offset row)src /\
YGA t frontier src(record_key_size row)(record_stride row).
Proof.
intros M G H Floor Before Lim Off(Slot & Bound & Initial)Key Mark.
destruct(YkP s t _ _ owner src key(proj1 M)G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(YyJ(Yl s)frontier src(record_key_size row)(record_stride row)YzC)in Initial;rewrite <-Entry in Initial.
destruct Initial as(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(YaGW en fin src(n2w 1) (record_key_size row)(record_stride row)ks ns ord
(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl & Ready).
split;[change(globals(Yl t)=globals(Yl s));rewrite Exit,<-Entry;exact Gl|split].
- destruct Slot as(D & Field);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Mark));exact D|].
unfold Yj in *;rewrite <-Field.
change(memory(Yl t)(owner+n2w(record_offset row))%w=memory(Yl s)(owner+n2w(record_offset row))%w);rewrite Exit,<-Entry.
refine(YatJ en fin src ks ns ord(n2w 0) (record_key_size row)(record_stride row)cap(n2w 1)hp key
(n2w 1)rv owner 72 Me Hp ltac:(lia) (proj2 Lim)ltac:(unfold cap;lia)T K V _ Floor ltac:(lia)ltac:(lia)_ Call _ _).
+ left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
+ unfold Ynz,YS;pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _);repeat split;lia.
+ unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split.
+ change(YxL(Yl t)src ks ns ord(record_key_size row)(record_stride row)cap(n2w 1)(n2w 2)).
rewrite Exit;exact(Yca0 fin src ks ns ord(record_key_size row)(record_stride row)cap ltac:(unfold cap;lia)Ready).
+ change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in *;repeat split;assumption||lia.
Qed.
Local Lemma YbcQ {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
exists owner hp src frontier,mapped after /\ 88<=w2n owner /\ w2n owner+72<=w2n src /\ w2n src+88<=w2n frontier /\ w2n hp<=w2n Yy /\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\Yo after hp /\
Yaj after owner 8 src /\YGA after frontier src 20 24 /\
forall later,List.In later(List.tl tx_rows) ->record_offset later+8<=72 ->
exists tab stop,YzJ after owner tab stop later /\w2n frontier<=w2n tab /\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YMe start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(YP _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yaa owner(n2w 72))hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(Ybpx mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl & SourceSlot & Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(YP _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold Yo;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(YaCE _ _ _ _ _ later Member More)as(tab & stop & Gap & Dst & Bound).
destruct(YfYY mark after owner hp src frontier tab stop(Build_record_table 8 20 24 32)later "addr" target
Map G H Low ltac:(lia)Gap(conj Bound(proj2 Limit))Off Src Dst Key Mark)as(_ & Later).
exists tab,stop;auto.
Qed.
End Qui.

Module QajQ.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.


Import QoG Qbs.
Import QdV QaB.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qn4 QWF Qs5.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
End QajQ.

Module QKr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qag Qh6 QkA Qdl Qbc.
Definition Ya6G {F}(s:state 64 F)owner tab stop:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\Yaj s owner 40 tab /\
YGA s stop tab 52 56.
Lemma YciI {F}(s t:state 64 F)owner tab stop:
YrV s owner tab stop ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->Yj t owner 40=Yj s owner 40 ->
(forall off,off<=80 ->Yj t tab off=Yj s tab off) ->YrV t owner tab stop.
Proof.
intros(Ts & (Dom & Field) & Fit & Table)Gl Addr Slot Header;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Addr;exact Dom|exact(eq_trans Slot Field)].
- split;[exact Fit|exact(YMd s t stop stop tab _ _ _ Table(N.le_refl _)Addr Header)].
Qed.
Lemma YciJ {F}(s t:state 64 F)owner tab stop:
YrV s owner tab stop ->Yx t=Yx s ->memaddrs t=memaddrs s ->YrV t owner tab stop.
Proof.
intros R Data Dom;injection Data as Mem Gl;apply(YciI s t _ _ _ R);unfold Yj;intros;congruence.
Qed.
Lemma YjPS {F}(s t:state 64 F)owner tab stop:
Ya6G s owner tab stop ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Ya6G t owner tab stop.
Proof.
intros(Ts & (D & Sl) & ks & ns & ord & half & pos & next & Ready & Bound & Count & Min & Ak & An & Ao & End)Data Dom Endian.
injection Data as Mem Gl;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Dom;exact D|unfold Yj in *;rewrite Mem;exact Sl].
- exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(YaHm s t tab ks ns ord 52 56 7(2*half)pos next Ready(proj2 Bound)Ak eq_refl ltac:(unfold YkQ;lia)Dom Endian);intros;rewrite Mem;reflexivity.
Qed.
Lemma YcLG {F}(s t:state 64 F)owner tab stop buf val:
mapped s ->YrV s owner tab stop ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n owner ->w2n owner+72<=w2n tab ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return val),t) ->YrV t owner tab stop.
Proof.
intros M R Buf Below Gap E;destruct(Yjn s t buf val(proj1 M)Buf ltac:(pose proof(w2n_lt owner);lia)E)as(G & Keep).
pose proof(proj1(proj2(proj2 R)))as Fit.
apply(YciI s t owner tab stop R);[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))| |].
- unfold Yj;apply Keep;right;rewrite Yq by(pose proof(w2n_lt tab);lia);lia.
- intros off Small;unfold Yj;apply Keep;right;rewrite Yq by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QKr.

Module QoD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qbd Qzq Qse Qfk Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qvc QCd Qc2 QbN QaB QdK QaS.
Definition YfY:=panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_empty")[]:prog 64.
Definition YpQ:=Cmp asm.Equal(loc "a")(Const(n2w 1)):exp 64.
Lemma Yvf:Yh guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If YpQ YfY panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Lemma Yavp {F}(s t:state 64 F)hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(YfY,s)=(None,t) ->
forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Lim Run;unfold YfY in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 Map),Fn in Run;destruct(_ && _)%bool in Run;[|discriminate Run].
cbn[list.LENGTH list.MAP list.ZIP]in Run;destruct(clock s=?0)in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?p,?en)]=>destruct(evaluate(p,en))as[[r|]z]eqn:E in Run end;try destruct r;try discriminate Run.
destruct(negb _)in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
lazymatch type of E with evaluate(_,?st)=_=>exact(YXs st z hp _ Map Hp Lim E)end.
Qed.
Theorem Yk6j {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\
lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall a,w2n a<w2n hp ->memory t a=memory z a.
Proof.
intros Map Hp Lim Run;rewrite Yvf in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
destruct(YapD(w2n hp)(strlit "get_account_optional")eq_refl args _ ls _ L(dec_clock s)z _ Map
ltac:(exists hp;split;[exact Hp|lia])Get)as(cur & H & Lo & Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(YaB(If YpQ YfY panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(YpI _ _ _ _ Test)as[(flag & _ & _ & Call)| ->];[|intros;reflexivity].
intros a Old;apply(Yavp b u cur(YP _ _ _ _ Get Map)H Hi Call);lia.
Qed.
End QoD.

Module QhV.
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
Import Qdj Qcs Qde Qbt QcG Qdg QcI Qaf.
Example nibble_key_checked:
List.forallb(entry_ok YaD YsQ)(functions guestAst)=true /\
keeps_key YaD YsQ YDO=true /\
keeps_key YaD YsQ Ybe=true /\
List.forallb(YaE YaPt YFF)(functions guestAst)=true /\
List.forallb(YaE YaPt Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YecQ {F} a b(s u:state 64 F):code s=Yi ->
YaPt(Seq a b)=false ->excludes_site YaPt YFF a=true ->
reached(Seq a b)s Ybe u ->exists t,evaluate(a,s)=(None,t) /\reached b t Ybe u.
Proof.
intros C Off Clean Path;assert(Mark:YaPt Ybe=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1(proj2(proj2(proj2 nibble_key_checked))))_ _ _ _ C Clean Rest);congruence|eauto].
Qed.
End QhV.

Module QamH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qcp Qx0 Qdy QaT.
Import QhN Qcv Qbe Qev QN5 QbU Qd1 Qbv Qao Qaf Qag Qbw Qah Qjb.
Import QoD QaM QiO QhV Qn4 Qir Qaa QJ.
Import extra.
Definition Yhu9:=Eval vm_compute in grow_preparation 18[strlit "get_account"].
Definition Yd7K f:=existsb(fun g=>bool_decide(f=g))Yhu9.
Example account_ts_frame:
forallb(Qah.entry_ok(strlit "ts")Yd7K)(functions guestAst)=true /\
keeps_key(strlit "ts")Yd7K(Yh guestFn_get_account)=true /\
keeps_key(strlit "ts")Yd7K(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YfFa {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args /\
lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
forall owner tab stop,w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->YrV z owner tab stop ->YrV t owner tab stop.
Proof.
intros M H Hi Run;destruct(Yk6j s t hp ret M H Hi Run)as(args & ls & val & z & A & L & Get & Frame).
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
intros owner tab stop O T(Ts & Slot & Fit & Table).
destruct account_ts_frame as(Closed & Full & Opt).
assert(Dom:memaddrs t=memaddrs z)by(rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj1(evaluate_invariants _ _ _ _ Get));reflexivity).
split.
- rewrite(Yao _ _ Closed(Yh guestFn_get_account,s) (proj1 M)Full _ _ Run).
rewrite(Yao _ _ Closed(Yh guestFn_get_account_optional,set_locals ls(dec_clock s)) (proj1 M)Opt _ _ Get)in Ts;exact Ts.
- split;[split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite Frame;[exact(proj2 Slot)|change(w2n(owner+n2w 40)%w<w2n hp);rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|split;[exact Fit|]].
apply(YMd z t stop stop tab _ _ _ Table(N.le_refl _)Dom).
intros off Small;unfold Yj;rewrite Frame;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QamH.

Module QanR.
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
Import Qnc Qi3 QdQ.
Import QaJ Qad Qbjg Qne QaX QaF Qdr Qae.
Local Opaque evaluate Yi.
Import QKr Qev Qd4 QfL Qh6 QfJ Qda Qf4 QaI Qco Qwl QaO QkX Qc9 Qah QZ Qdk QkA QU.
Theorem new_environment_heap_prefix {F}(s t:state 64 F)ret:code s=Yi ->
evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
exists m,Yo s m /\ret=ValWord m /\
(w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdK st u(n2w 200)val C eq_refl B)as(m & Hp & Space & Lim & -> & Mem & G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Body)as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as <-.
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as <-.
apply YLD in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YX1 in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(Ycin st z m 200 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.

Import QamH.
Local Definition ctor(env:bool):=(if env then Yh guestFn_te_new else Yh guestFn_msg_new).


Lemma YfFb {F}(s t:state 64 F) (hp owner tab stop:word 64):
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->w2n stop<=w2n hp ->
(YrV s owner tab stop \/Ya6G s owner tab stop) ->
YrV t owner tab stop \/Ya6G t owner tab stop.
Proof.
intros G Dom Byte Same O T S Row.
assert(Slot:Yj t owner 40=Yj s owner 40)by(unfold Yj;apply Same;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
destruct Row as[Empty|(Ts & (D & Field) & ks & ns & ord & half & pos & next & Ready & Bound & Count & Min & Ak & An & Ao & End)].
- left;apply(YciI s t owner tab stop Empty G Dom Slot);intros off Small.
unfold Yj;apply Same;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;split;[rewrite G;exact Ts|split;[split;[rewrite Dom;exact D|exact(eq_trans Slot Field)]|]].
exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(YaHm s t tab ks ns ord 52 56 7(2*half)pos next Ready(proj2 Bound)Ak eq_refl ltac:(unfold YkQ;lia)Dom Byte).
intros seg len a Member(Low & High);pose proof Ready as((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 52 56(2*half)stop Lay End seg len Member);apply Same;lia.
Qed.
End QanR.

Module QcUl.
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
Import QT QN QU QaUW QaaY.
Open Scope N_scope.
Import QaVM QaYp QaeZ Qdz QmE.
Local Opaque evaluate.
Import Qa6n.
Lemma YjOo {F} bs(s:state 64 F)p i n :
Ya s(strlit "p")p -> Ya s YBc i -> Ya s(strlit "n")n ->
w2n i+N.of_nat(List.length bs)<=w2n n -> length_bytes s p i bs ->Yait bs=n2w 0 ->
checks s(While(fst zero_parts) (snd zero_parts))
(fun _=>False) (fun v=>v=ValWord(n2w 0)).
Proof.
revert s i;induction bs as[|b rest IH];intros s i P I L Bound Bytes Nonzero r t E;
change(fst zero_parts)with(Cmp Lower(Var Local YBc) (Var Local(strlit "n")):exp 64)in E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
assert(G:eval s(Cmp Lower(Var Local YBc) (Var Local(strlit "n")))=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0)))by
(cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- discriminate Nonzero.
- change(w2n i+N.of_nat(Datatypes.S(List.length rest))<=w2n n)in Bound;rewrite Nat2N.inj_succ in Bound.
assert(D:(w2n i <? w2n n)=true)by(apply N.ltb_lt;lia).
rewrite D in E;cbn[ValWord]in E;destruct(clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as[Byte Rest];rewrite(Yhs3(dec_clock s)p i b P I Byte)in E.
destruct(decide(b=n2w 0))as[Z|NZ].
+ set(u:=set_var YBc(ValWord(YagL i)) (dec_clock s))in *.
eapply(IH u(YagL i));[| | | | | |exact E].
* unfold u,Ya,YBc;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
* unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* unfold u,Ya,YBc;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
* unfold YagL,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by(pose proof(w2n_lt n);lia);lia.
* eapply(Yagm s);[reflexivity|reflexivity|reflexivity|exact Rest].
* subst b;exact Nonzero.
+ injection E as <- <-;reflexivity.
Qed.
Theorem Yjjg {F} (s t:state 64 F)p n bs v :
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
N.of_nat(List.length bs)<=w2n n -> length_bytes s p(n2w 0)bs ->Yait bs=n2w 0 ->
evaluate(YbaX,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 0).
Proof.
intros P L Width Bytes Nonzero E.
assert(H:checks s YbaX(fun _=>False) (fun x=>x=ValWord(n2w 0))).
{ apply YauU;intros i[= <-];apply Yaqu.
set(st:=set_var YBc(ValWord(n2w 0))s).
assert(V:Ya st(strlit "p")p /\ Ya st YBc(n2w 0) /\ Ya st(strlit "n")n).
{ unfold st,Ya,YBc;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(P' & I & L');intros r u R;pose proof(YjOo bs st p(n2w 0)n P' I L' Width(Yagm s st _ _ _ eq_refl eq_refl eq_refl Bytes)Nonzero r u R)as Post.
destruct r as[res|];[destruct res;exact Post|];contradiction. }
exact(H _ _ E).
Qed.
End QcUl.

Module Qbtx.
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
Import QdW Qdu Qac Qs9 Qcc Qbq Qbh.
Lemma YcYR {F} (s t:state 64 F)msg r:
Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word(n2w 0) ->
evaluate(YjT,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Msg Zero Run.
pose proof(Ybc s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in Run;cbn[YjT prologue Yh guestFn_frame_prologue body evaluate_body]in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Ya44 s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in Run;injection Run as _ <-;reflexivity. }
pose proof(YNt s _ _ _ Addr Dom Zero)as Read;unfold QU.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st)in Run;rewrite(evaluate_eqn(Seq x y))in Run end.
cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord(n2w 0:word 64)))in Run.
cbn in Run.
repeat first[rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run
|rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run
|rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run].
destruct(_<=?_)in Run;injection Run as _ <-;reflexivity.
Qed.
End Qbtx.

Module Qa3Y.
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
Import QdW Qdu Qac Qs9 Qcc Qbq Qbh.
Import QaAK QVj QUz QeO.
Import Qa7V.
Definition Yagy:prog 64:=match YjT with Dec _ _ _(Seq(If _ b _)_)=>b|_=>panLang.Skip end.
Definition YbsJ {F} (s:state 64 F)addr:=forall(entry last:state 64 F)rv,
Yx entry=Yx s ->Ya entry(strlit "addr")addr ->
evaluate(Yh guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma YjIb {F} (s t:state 64 F)addr r:
mapped s ->Ya s(strlit "ca")addr ->YbsJ s addr ->
evaluate(Yagy,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn[Yagy YjT prologue Yh guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Ycpg in E.
destruct(_ && _)%bool in E;[|injection E as _ <-;reflexivity].
destruct(clock s=?0)in E;[injection E as _ <-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[out last]eqn:Run in E.
pose proof(Ydz8 entry last out(proj1 M)Run)as Safe.
destruct out as[res|];[destruct res|];try solve[injection E as _ <-;exact Safe].
rewrite(Miss entry last v eq_refl eq_refl Run)in E.
destruct(_ && _)%bool in E;[|injection E as _ <-;exact Safe].
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
lazymatch type of E with context[FLOOKUP(locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi"))with(Some(ValWord(n2w 0:word 64)))in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;injection E as _ <-;exact Safe.
Qed.
Import Qbtx Qcv.
Definition YaIm:prog 64:=match YjT with Dec _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Lemma YeHr {F}:@Y1L F YaIm.
Proof. apply(Yf6 no_reads YgZ);reflexivity. Qed.
Lemma YgpJ {F} (s t:state 64 F)msg addr r:
mapped s ->Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word addr ->
YbsJ s addr ->evaluate(YjT,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ exact(YcYR s t msg r Msg Ca E). }
pose proof(Ybc s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[YjT prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Ya44 s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as _ <-;reflexivity. }
pose proof(YNt s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with YaIm in E;rewrite(evaluate_eqn(Seq a YaIm))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Yagy in E end.
destruct(evaluate(Yagy,entry))as[o u]eqn:P in E.
pose proof(YjIb entry u addr o M eq_refl Miss P)as Keep.
destruct o;[injection E as _ <-;exact Keep|].
destruct(evaluate(YaIm,u))as[q v]eqn:Q in E;injection E as _ <-;rewrite ?Q.
exact(eq_trans(YeHr u v q(eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M))Q)Keep).
Qed.
End Qa3Y.

Module Q9k.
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
Import QdW Qdu Qac Qs9 Qcc Qbq Qbh.
Import QaAK QVj QUz QeO.
Import Qa7V.
Import Qa3Y QdB QPi QaNg.
Definition YeoQ:=Cmp Equal(YkL(strlit "msg")168)(Const(n2w 0)).
Definition Yclm:=match Yagy with DecCall _ _ _ _(If _(Seq a _)_)=>a|_=>Skip end.
Lemma Yiu2 {F}(s t:state 64 F)msg r:
Ya s(strlit "msg")msg ->Yj s msg 168=panSem.Word(n2w 1) ->
evaluate(Yclm,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Msg Flag E.
change(evaluate(If YeoQ(Call(Some(None,None))(strlit "run_precompile")[Var Local(strlit "pi")])Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YeoQ)as[[[w]| |]|]eqn:T;try solve[injection E as _ <-;reflexivity].
assert(w=n2w 0).
{ unfold YeoQ in T;cbn[eval]in T.
destruct(eval s(YkL(strlit "msg")168))as[[[v]| |]|]eqn:R;try discriminate T.
destruct(YJV s _ _ v R)as(p & P & Read);unfold Ya in P,Msg;rewrite Msg in P;injection P as <-.
rewrite Flag in Read;injection Read as <-;now injection T. }
subst w;cbn in E;rewrite(evaluate_eqn Skip)in E;injection E as _ <-;reflexivity.
Qed.

Definition Yc8C:=match Yagy with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma Yiu4 {F}(s t:state 64 F)msg r:
Ya s(strlit "msg")msg ->Yj s msg 168=panSem.Word(n2w 1) ->
evaluate(Yc8C,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Msg Flag E;change(evaluate(If(Cmp NotEqual(Var Local(strlit "pi"))(Const(n2w 0))) (Seq Yclm(Return(Const(n2w 1))))Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G in E;try solve[injection E as _ <-;reflexivity].
destruct(negb _)in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yclm,s))as[[exit|]u]eqn:A in E;pose proof(Yiu2 s u msg _ Msg Flag A)as Kept.
+ injection E as _ <-;exact Kept.
+ rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as _ <-;exact Kept.
- rewrite evaluate_eqn in E;injection E as _ <-;reflexivity.
Qed.

Import Qbtx Qcv.
Definition YPk {F}(s:state 64 F)addr:=forall(entry last:state 64 F)rv,
Yl entry=Yl s ->Ya entry(strlit "addr")addr ->
evaluate(Yh guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma YiYO {F} (s t:state 64 F)addr msg r:
mapped s ->Ya s(strlit "ca")addr ->Ya s(strlit "msg")msg ->(YPk s addr \/Yj s msg 168=panSem.Word(n2w 1)) ->
evaluate(Yagy,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Ca Msg Flag E;rewrite evaluate_eqn in E;cbn[Yagy YjT prologue Yh guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Ycpg in E.
destruct(_ && _)%bool in E;[|injection E as _ <-;reflexivity].
destruct(clock s=?0)in E;[injection E as _ <-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[out last]eqn:Run in E.
pose proof(Ydz8 entry last out(proj1 M)Run)as Safe.
destruct out as[res|];[destruct res|];try solve[injection E as _ <-;exact Safe].
destruct(_ && _)%bool in E;[|injection E as _ <-;exact Safe].
lazymatch type of E with context[evaluate(?b,?st)]=>change b with Yc8C in E;set(next:=st)in E end.
destruct(evaluate(Yc8C,next))as[q u]eqn:End in E;injection E as _ <-.
destruct Flag as[Miss|Flag].
{ pose proof(Miss entry last v eq_refl eq_refl Run)as Value.
unfold next in End;rewrite Value in End;rewrite evaluate_eqn in End;cbn[Yc8C Yagy YjT prologue Yh guestFn_frame_prologue body evaluate_body eval set_var set_locals locals]in End.
rewrite FLOOKUP_UPDATE in End;cbn in End;rewrite(evaluate_eqn Skip)in End;injection End as _ <-;exact Safe. }
refine(eq_trans(Yiu4 next u msg q _ _ End)Safe).
- unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
- unfold Yj;change(memory last(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite(f_equal fst Safe:memory last=memory s);exact Flag.
Qed.
Lemma YewV {F} (s t:state 64 F)msg addr r:
mapped s ->Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word addr ->
(YPk s addr \/Yj s msg 168=panSem.Word(n2w 1)) ->evaluate(YjT,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Msg Ca Flag E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ exact(YcYR s t msg r Msg Ca E). }
pose proof(Ybc s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[YjT prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Ya44 s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as _ <-;reflexivity. }
pose proof(YNt s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with YaIm in E;rewrite(evaluate_eqn(Seq a YaIm))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Yagy in E end.
destruct(evaluate(Yagy,entry))as[o u]eqn:P in E.
assert(Bind:Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
pose proof(YiYO entry u addr msg o M eq_refl Bind Flag P)as Keep.
destruct o;[injection E as _ <-;exact Keep|].
destruct(evaluate(YaIm,u))as[q v]eqn:Q in E;injection E as _ <-;rewrite ?Q.
exact(eq_trans(YeHr u v q(eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M))Q)Keep).
Qed.
End Q9k.

Module QcCI.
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
Import QT QN QU QaUW QaaY.
Open Scope N_scope.
Import QaVM QaYp QaeZ Qdz QmE.
Import Qbbz Qa6n Qg1 QhI Qag Qcv.
Local Opaque evaluate Yi.
Import QcUl Q9k QbbA Qac Qa6n QaVM QQ.
Theorem YjOk {F}(s:state 64 F)addr bs:
code s=Yi ->N.of_nat(List.length bs)<=18 ->length_bytes s addr(n2w 0)bs ->
Yait bs=n2w 0 ->YPk s addr.
Proof.
intros C W Bytes Zero entry last rv Eq A Run.
assert(Ce:code entry=Yi)by(change(code(Yl entry)=Yi);rewrite Eq;exact C).
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ rv eq_refl))Run)
as(args & pc & ls & sh & ret & u & fin & Args & Lookup & Call & Tail & End).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Ce,YdfO in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(b:=st)in Call end.
assert(B:length_bytes b addr(n2w 0)bs).
{ apply(Yagm s b);[exact(f_equal(@memory _ _)Eq)|exact(f_equal(@memaddrs _ _)Eq)|exact(f_equal(@be _ _)Eq)|exact Bytes]. }
assert(P:Ya b(strlit "p")addr /\Ya b(strlit "n")(n2w 18)).
{ split;unfold b,Ya;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "n",ValWord(n2w 18)));rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Yjjg b u addr(n2w 18)bs ret(proj1 P)(proj2 P)W B Zero Call)as V;subst ret.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;cbn in Tail.
rewrite evaluate_eqn in Tail;injection Tail as <- _;reflexivity.
Qed.
End QcCI.

Module Qcgp.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QpX Qa6n QaVM QcCI Q9k QN.
Open Scope N_scope.

Definition YaBy(hi:word 64):list(word 64):=
List.map(fun shift=>n2w((N.shiftr(w2n hi)shift)mod 256))[24;16;8;0].
End Qcgp.

Module QcCJ.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QhF QTn QdB Qjd Qac.
Definition YhR2 {F}(s t:state 64 F) (dst value:word 64):=forall a,
Yg7 t a=if decide(a=dst)then Some(w2w value)else Yg7 s a.
Lemma YdtC {F}(s t:state 64 F)p v off rhs value tail ret:
Ya s(strlit "p")p ->Ya s(strlit "v")v ->eval s rhs=Some(ValWord value) ->
evaluate(Seq(StoreByte(YbJs(strlit "p")off)rhs)tail,s)=(Some(panSem.Return ret),t) ->
exists u,Ya u(strlit "p")p /\Ya u(strlit "v")v /\YhR2 s u(p+n2w off)%w value /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros P V Val E;destruct(Ydl _ _ _ _ _(fun a b v R=>YY6(StoreByte(YbJs(strlit "p")off)rhs)eq_refl a b _ R)E)as(u & W & End).
pose proof(YaEA _ _ _ _ W)as L.
destruct(Yg04 s u _ _ _ value(YaWO s _ off p P)Val W)as[At Other].
exists u;split;[unfold Ya;rewrite L;exact P|split;[unfold Ya;rewrite L;exact V|split;[|exact End]]].
intros a;destruct(decide _)as[->|D];auto.
Qed.
Theorem YfTv {F}(s t:state 64 F)p v ret:
Ya s(strlit "p")p ->Ya s(strlit "v")v ->
evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->
forall a,Yg7 t a=
if decide(a=(p+n2w 3)%w)then Some(w2w v)else
if decide(a=(p+n2w 2)%w)then Some(w2w(word_lsr v 8))else
if decide(a=(p+n2w 1)%w)then Some(w2w(word_lsr v 16))else
if decide(a=(p+n2w 0)%w)then Some(w2w(word_lsr v 24))else
Yg7 s a.
Proof.
intros P0 V0 Run;set(s0:=s)in *.
destruct(YdtC s0 t p v 0(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 24))) (word_lsr v 24)_ ret P0 V0 ltac:(cbn[eval];rewrite V0;reflexivity)Run)as(s1 & P1 & V1 & B1 & Tail1).
destruct(YdtC s1 t p v 1(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 16))) (word_lsr v 16)_ ret P1 V1 ltac:(cbn[eval];rewrite V1;reflexivity)Tail1)as(s2 & P2 & V2 & B2 & Tail2).
destruct(YdtC s2 t p v 2(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 8))) (word_lsr v 8)_ ret P2 V2 ltac:(cbn[eval];rewrite V2;reflexivity)Tail2)as(s3 & P3 & V3 & B3 & Tail3).
destruct(YdtC s3 t p v 3(Var Local(strlit "v"))v _ ret P3 V3 V3 Tail3)as(s4 & P4 & V4 & B4 & Tail4).
rewrite evaluate_eqn in Tail4;cbn[evaluate_body eval]in Tail4;injection Tail4 as _ <-;intro a.
change(Yg7(empty_locals s4)a)with(Yg7 s4 a).
rewrite B4,B3,B2,B1;reflexivity.
Qed.

Import Qcgp QaVM QaYp.
Lemma Ye7M(v:word 64)n:
n2w((N.shiftr(w2n v)n)mod 256)=w2w(w2w(word_lsr v n):word 8):>word 64.
Proof. unfold w2w;rewrite w2n_n2w,w2n_lsr,N.shiftr_div_pow2;reflexivity. Qed.
Theorem YlQK {F}(s t:state 64 F)p v ret:
w2n p+4<=dimword 64 ->Ya s(strlit "p")p ->Ya s(strlit "v")v ->
evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->
length_bytes t p(n2w 0)(YaBy v).
Proof.
intros Fit P V Run;pose proof(YfTv s t p v ret P V Run)as Bytes.
cbn[YaBy List.map length_bytes YagL].
repeat rewrite word_add_n2w.
assert(D:forall i j,i<4 ->j<4 ->i<>j ->(p+n2w i)%w<>(p+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
repeat split.
- exists(w2w(word_lsr v 24):word 8);split.
+ change(Yg7 t(p+n2w 0)%w=Some(w2w(word_lsr v 24)));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ apply Ye7M.
- exists(w2w(word_lsr v 16):word 8);split.
+ change(Yg7 t(p+n2w 1)%w=Some(w2w(word_lsr v 16)));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ apply Ye7M.
- exists(w2w(word_lsr v 8):word 8);split.
+ change(Yg7 t(p+n2w 2)%w=Some(w2w(word_lsr v 8)));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ apply Ye7M.
- exists(w2w v:word 8);split.
+ change(Yg7 t(p+n2w 3)%w=Some(w2w v));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ unfold w2w;rewrite w2n_n2w;reflexivity.
Qed.
End QcCJ.

Module QcUm.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QcCJ QhF Qjd.
Lemma Ydfj {F} f body(s t:state 64 F)dst rhs tail ret p v:
FLOOKUP Yi f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->
code s=Yi ->eval s dst=Some(ValWord p) ->eval s rhs=Some(ValWord v) ->
evaluate(Seq(Call(Some(None,None))f[dst;rhs])tail,s)=(Some(panSem.Return ret),t) ->
exists en z rv,code en=Yi /\Ya en(strlit "p")p /\ Ya en(strlit "v")v /\
(forall a,Yg7 en a=Yg7 s a) /\evaluate(body,en)=(Some(panSem.Return rv),z) /\
evaluate(tail,set_locals(locals s)z)=(Some(panSem.Return ret),t).
Proof.
intros Fn C D V E;destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & Args & L & Call & End).
cbn[extra.OPT_MMAP]in Args;rewrite D,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,z,rv end;repeat split;auto.
Qed.
Lemma Yhc5 {F}(s t:state 64 F)p v rv:
Ya s(strlit "p")p ->Ya s(strlit "v")v ->w2n p+4<=dimword 64 ->
evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a<w2n p ->Yg7 t a=Yg7 s a.
Proof.
intros P V Fit Run a Earlier;rewrite(YfTv s t p v rv P V Run a).
repeat match goal with |- context[decide ?prop]=>let H:=fresh "Same" in destruct(decide prop)as[H|H];[subst a;rewrite Yq in Earlier by lia;lia|]end;reflexivity.
Qed.
Definition Yd9P:exp 64:=Cmp Equal(Op And[Var Local(strlit "p");Const(n2w 7)])(Const(n2w 0)).
Lemma YlE4 {F}(s:state 64 F)p:Ya s(strlit "p")p ->w2n p mod 8=4 ->
eval s Yd9P=Some(ValWord(n2w 0)).
Proof.
intros P Off;cbn[Yd9P eval extra.OPT_MMAP];rewrite P.
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
change(Some(ValWord(if bool_decide(word_and p(n2w 7)=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 0))).
unfold word_and;change(w2n(n2w 7:word 64))with(N.ones 3);rewrite N.land_ones.
change(w2n p mod 2^3)with(w2n p mod 8);rewrite Off;reflexivity.
Qed.
Theorem Yhc6 {F}(s t:state 64 F)p v ret:
code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "v")v ->
w2n p mod 8=4 ->w2n p+8<=dimword 64 ->
evaluate(Yh guestFn_st_be64,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n p ->Yg7 t a=Yg7 s a.
Proof.
intros C P V Off Fit Run a Early;cbv[Yh guestFn_st_be64 body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>change g with Yd9P in Run end.
rewrite(YlE4 s p P Off)in Run;cbn iota in Run;rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
destruct(Ydfj _ _ s t(Var Local(strlit "p")) (panLang.Shift ast.Lsr(Var Local(strlit "v"))(Const(n2w 32)))_ ret p(word_lsr v 32)YbQ4 C P ltac:(cbn[eval];rewrite V;reflexivity)ltac:(exact Run))
as(en & z & rv & Ce & Pe & Ve & Data & B & Tail).
set(u:=set_locals(locals s)z)in Tail.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)Ce).
destruct(Ydfj _ _ u t _(Var Local(strlit "v"))_ ret(p+n2w 4)%w v YbQ4 Cu(YaWO u _ 4 p P)V Tail)
as(en2 & last & rv2 & _ & P2 & V2 & Data2 & B2 & End).
rewrite evaluate_eqn in End;injection End as _ <-.
change(Yg7 last a=Yg7 s a).
assert(A:w2n(p+n2w 4)%w=w2n p+4)by(rewrite Yq by lia;reflexivity).
rewrite(Yhc5 _ _ _ _ _ P2 V2 ltac:(lia)B2 a ltac:(lia)),Data2.
change(Yg7 z a=Yg7 s a);rewrite(Yhc5 _ _ p(word_lsr v 32)rv Pe Ve ltac:(lia)B a Early);apply Data.
Qed.
End QcUm.

Module QcCK.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QcUm QcCJ QhF Qjd Qcgp QaVM QaYp.
Lemma Yeys {F}(s t:state 64 F)p hi:
(forall i,i<4 ->Yg7 t(p+n2w i)%w=Yg7 s(p+n2w i)%w) ->
length_bytes s p(n2w 0)(YaBy hi) ->length_bytes t p(n2w 0)(YaBy hi).
Proof.
intros Keep.
assert(One:forall i b,i<4 ->prefix_byte s(p+n2w i)%w b ->prefix_byte t(p+n2w i)%w b).
{ intros i b Small(w & R & ->);exists w;split;[change(Yg7 t(p+n2w i)%w=Some w);rewrite Keep by exact Small;exact R|reflexivity]. }
cbn[YaBy List.map length_bytes YagL];repeat rewrite word_add_n2w.
intros(B0 & B1 & B2 & B3 & _);repeat split.
- exact(One 0 _ ltac:(lia)B0).
- exact(One 1 _ ltac:(lia)B1).
- exact(One 2 _ ltac:(lia)B2).
- exact(One 3 _ ltac:(lia)B3).
Qed.
Theorem YhxY {F}(s t:state 64 F)p hi mid lo ret:
code s=Yi ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->
Ya s(strlit "out")p ->Ya s(strlit "hi4")hi ->Ya s(strlit "mid8")mid ->Ya s(strlit "lo8")lo ->
evaluate(Yh guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->
length_bytes t p(n2w 0)(YaBy hi).
Proof.
intros C Align Fit P H M L Run.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(Ydfj _ _ s t(Var Local(strlit "out"))(Var Local(strlit "hi4"))_ ret p hi YbQ4 C P H Run)as(e1 & z1 & r1 & C1 & P1 & V1 & _ & R1 & T1).
set(u1:=set_locals(locals s)z1)in T1.
assert(Cu1:code u1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R1)C1).
destruct(Ydfj _ _ u1 t _(Var Local(strlit "mid8"))_ ret(p+n2w 4)%w mid Fn Cu1(YaWO u1 _ 4 p P)M T1)
as(e2 & z2 & r2 & C2 & P2 & V2 & D2 & R2 & T2).
set(u2:=set_locals(locals u1)z2)in T2.
assert(Cu2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R2)C2).
destruct(Ydfj _ _ u2 t _(Var Local(strlit "lo8"))_ ret(p+n2w 12)%w lo Fn Cu2(YaWO u2 _ 12 p P)L T2)
as(e3 & z3 & r3 & C3 & P3 & V3 & D3 & R3 & T3).
rewrite evaluate_eqn in T3;injection T3 as _ <-.
apply(Yeys z1);[|exact(YlQK e1 z1 p hi r1 ltac:(clear -Fit;lia)P1 V1 R1)].
intros i Small;change(Yg7 z3(p+n2w i)%w=Yg7 z1(p+n2w i)%w).
assert(A:forall j,j<=12 ->w2n(p+n2w j)%w=w2n p+j)by(intros j J;apply Yq;clear -Fit J;lia).
rewrite(Yhc6 e3 z3 _ lo r3 C3 P3 V3 ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)R3(p+n2w i)%w ltac:(rewrite !A by(clear -Small;lia);clear -Small;lia)),D3.
change(Yg7 z2(p+n2w i)%w=Yg7 z1(p+n2w i)%w).
rewrite(Yhc6 e2 z2 _ mid r2 C2 P2 V2 ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)R2(p+n2w i)%w ltac:(rewrite !A by(clear -Small;lia);clear -Small;lia)),D2;reflexivity.
Qed.
End QcCK.

Module Qcgq.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QcUm QcCJ QhF Qjd Qcgp QaVM QaYp.
Import QcCK.
Definition YcmX key(hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma YfXM {F}(s:state 64 F)f ps body rt(vs:list(panSem.v 64))pc ls sh:
FLOOKUP(code s)f=Some(ps,(body,rt)) ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->
pc=body /\ls=FEMPTY |++ list.ZIP(list.MAP fst ps,vs).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;auto|discriminate].
Qed.
Theorem YiJ2 {F} (s t:state 64 F)key p hi mid lo:
code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->
evaluate(YcmX key hi mid lo,s)=(None,t) ->length_bytes t p(n2w 0)(YaBy hi).
Proof.
intros C Ptr Align Fit Write;unfold YcmX in Write.
destruct(YbI _ _ _ _ _ Write Logic.I)as(vs & b & ls & sh & val & z & Args & L & Call & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(Yh guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(YfXM s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YhxY en z p hi mid lo val C Align Fit eq_refl eq_refl eq_refl eq_refl Call)end.
Qed.
End Qcgq.

Module QcUn.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QhF QcE Qcgq.
Lemma YhxE {F}(s t:state 64 F)p ret:
code s=Yi ->Ya s(strlit "out")p ->w2n p+20<=dimword 64 ->
evaluate(Yh guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->
YML s t(w2n p)20.
Proof.
intros C P Fit Run.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(YaTG _ _ s t(Var Local(strlit "out"))_ _ ret p(w2n p)20 YbQ4 C P
(fun u z rv _ Pu B=>st_be32_writes u z p rv(w2n p)20 Pu ltac:(lia)ltac:(lia)ltac:(lia)B)Run)as(u & Lu & Cu & Wu & Tail).
assert(Pu:Ya u(strlit "out")p)by(unfold Ya;rewrite Lu;exact P).
assert(A4:w2n(p+n2w 4)%w=w2n p+4)by(apply Yq;lia).
destruct(YaTG _ _ u t _ _ _ ret(p+n2w 4)%w(w2n p)20 Fn Cu(YaWO u _ 4 p Pu)
(fun b z rv Code Pb B=>st_be64_writes b z _ rv(w2n p)20 Code Pb ltac:(lia)ltac:(lia)ltac:(lia)B)Tail)as(v & Lv & Cv & Wv & More).
assert(Pv:Ya v(strlit "out")p)by(unfold Ya;rewrite Lv,Lu;exact P).
assert(A12:w2n(p+n2w 12)%w=w2n p+12)by(apply Yq;lia).
destruct(YaTG _ _ v t _ _ _ ret(p+n2w 12)%w(w2n p)20 Fn Cv(YaWO v _ 12 p Pv)
(fun b z rv Code Pb B=>st_be64_writes b z _ rv(w2n p)20 Code Pb ltac:(lia)ltac:(lia)ltac:(lia)B)More)as(last & _ & _ & Wlast & End).
exact(Yais _ _ _ _ _ Wu(Yais _ _ _ _ _ Wv(Yais _ _ _ _ _ Wlast(YbxY _ _ _ _ _ _ End)))).
Qed.

Theorem YfnJ {F}(s t:state 64 F)key p hi mid lo:
code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+20<=dimword 64 ->
evaluate(YcmX key hi mid lo,s)=(None,t) ->YML s t(w2n p)20.
Proof.
intros C Ptr Fit W;unfold YcmX in W.
destruct(YbI _ _ _ _ _ W Logic.I)as(vs & b & ls & sh & val & z & Args & L & Call & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(Yh guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(YfXM s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YhxE en z p val C eq_refl Fit Call)end.
Qed.
End QcUn.

Module Qcql.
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
Import QaB QT QU QN Qae Qat QaM Qik.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbY QpX Qcgq.
Lemma YdhR {F}(s t:state 64 F)key size:
code s=Yi ->evaluate(Yk2 key size,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;unfold Yk2 in E;rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a)in * end.
assert(Bytes:Ya entry(strlit "n")(n2w size))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK entry z _ _ C Bytes B)as(base & At & Room & Lim & -> & Mem & G).
exact Mem.
Qed.
Definition Ylcb key off(v:word 64):prog 64:=
Call(Some(None,None))(strlit "st_be64")[Op asm.Add[Var Global key;Const(n2w off)];Const v].
Inductive signature_initialization(key:mlstring):prog 64->Prop:=
| signature_done:signature_initialization key(panLang.Return(Const(n2w 0)))
| signature_store off value tail:off<=24 ->signature_initialization key tail ->
signature_initialization key(Seq(Ylcb key off value)tail).
Inductive address_initializations:prog 64->Prop:=
| final_signature key tail:key<>strlit "heap_ptr" ->signature_initialization key tail ->
address_initializations(Seq(Yk2 key 32)tail)
| next_address key hi mid lo tail:key<>strlit "heap_ptr" ->address_initializations tail ->
address_initializations(Seq(Yk2 key 24)(Seq(YcmX key hi mid lo)tail)).
Definition after_address key:prog 64:=match YaeH key with Seq _ tail=>tail|_=>Skip end.
Lemma YjgO key:List.In key Ytp ->address_initializations(after_address key).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
repeat first[apply next_address;[discriminate|]|apply final_signature;[discriminate|]|
apply signature_store;[apply N.leb_le;reflexivity|]|apply signature_done].
Qed.
End Qcql.

Module Qdkh.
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
Import QaB QT QU QN Qae Qat QaM Qik.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbY.
Import Qad Qcgq QhF QcUn Qcql Qak QZ QaP Qav.
Lemma Ylb8 {F} key p plan:signature_initialization key plan ->
forall(s t:state 64 F)ret,code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->
w2n p+32<=dimword 64 ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->YML s t(w2n p)32.
Proof.
intros Shape;induction Shape as[|off value tail Small Steps IH];intros s t ret C Ptr Fit Run.
- exact(YbxY s t _ ret _ _ Run).
- assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
assert(Off:w2n(p+n2w off)%w=w2n p+off)by(apply Yq;lia).
destruct(YaTG _ _ s t _ _ _ ret(p+n2w off)%w(w2n p)32 Fn C(Ydy s key p off Ptr)
(fun en last rv Ce D E=>st_be64_writes en last _ rv(w2n p)32 Ce D ltac:(lia)ltac:(lia)ltac:(lia)E)Run)as(u & _ & Cu & B & E).
apply(Yais _ _ _ _ _ B);apply(IH u t ret Cu);[rewrite(proj1 B);exact Ptr|exact Fit|exact E].
Qed.

Theorem YlqH {F}plan:address_initializations plan ->
forall(s t:state 64 F)ret cursor cell,code s=Yi ->Yo s cursor ->
w2n cursor<=w2n Yy ->w2n cell+8<=w2n cursor ->
evaluate(plan,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros Shape;induction Shape as[key tail Ne Signature|key hi mid lo tail Ne Steps IH];intros s t ret hp cell C Heap Limit Earlier Run.
- destruct(YaB(Yk2 key 32)_ _ _ _ eq_refl Run)as(u & Alloc & End).
destruct(Yr6 s u key 32 hp C Heap Limit eq_refl Alloc)as(Room & _ & _ & G).
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(Ylb8 key hp tail Signature u t ret(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)Ptr ltac:(pose proof(w2n_lt(Yaa hp(n2w 32)));lia)End)as B.
rewrite(proj2 B cell(or_introl Earlier)),(YdhR _ _ _ _ C Alloc);reflexivity.
- destruct(YaB(Yk2 key 24)_ _ _ _ eq_refl Run)as(u & Alloc & T).
destruct(YaB(YcmX key hi mid lo)_ _ _ _ eq_refl T)as(z & Fill & End).
destruct(Yr6 s u key 24 hp C Heap Limit eq_refl Alloc)as(Room & Upper & _ & G).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)as Cu.
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(YfnJ u z key hp hi mid lo Cu Ptr ltac:(pose proof(w2n_lt(Yaa hp(n2w 24)));lia)Fill)as B.
assert(Next:Yo z(Yaa hp(n2w 24))).
{ unfold Yo;rewrite(proj1 B),G,!FLOOKUP_UPDATE;repeat match goal with |-context[decide ?D]=>destruct(decide D)end;congruence. }
rewrite(IH z t ret _ cell(eq_trans(evaluate_code_invariant _ _ _ _ Fill)Cu)Next Upper ltac:(lia)End),
(proj2 B cell(or_introl Earlier)),(YdhR _ _ _ _ C Alloc);reflexivity.
Qed.
End Qdkh.

Module Qdki.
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
Import QoM QcE Qq3 QpR QaS Qhp ProtectedGlobal QdK QxJ.
Import Qab Qaa QbFL Qa3O Qty Qct Qf9 QbY QaJE Qau QiB Qe7.
Import Qcgq Qav Qac QpX Qcgp QcCK Q9k QcCI Qa6n QaVM.
Definition YdgY key(hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma YjgN key:List.In key Ytp ->
exists hi mid lo tail,YaeH key=Seq(YdgY key hi mid lo)tail /\Yait(YaBy hi)=n2w 0.
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat eexists;reflexivity. Qed.
Theorem YiOZ {F}(start s t:state 64 F)key ret:
List.In key Ytp ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Yzv s ->evaluate(Yzv,s)=(Some(panSem.Return ret),t) ->
exists p hi mid lo tail before after final,
YaeH key=Seq(YdgY key hi mid lo)tail /\Yait(YaBy hi)=n2w 0 /\
reached QG.entry_call start(YaeH key)before /\FLOOKUP(globals before)key=Some(ValWord p) /\
evaluate(YdgY key hi mid lo,before)=(None,after) /\
reached QG.entry_call start tail after /\evaluate(tail,after)=(Some(panSem.Return ret),final) /\Yx t=Yx final /\(exists cursor,Yo before cursor /\ w2n p+24<=w2n cursor<=w2n Yy /\aligned 3 p) /\length_bytes after p(n2w 0)(YaBy hi).
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(Ya5p key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(Ya5j _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(YAX(Yaub key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(YaB(Yk2 key 24)_ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(Yr6 u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(YP _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(YjgN key Member)as(hi & mid & lo & tail & Shape & Z).
assert(Before:reached QG.entry_call start(YaeH key)v)by(eapply reached_child;[exact Reach|apply seq_right_run;exact Alloc]).
pose proof Before as Before';rewrite Shape in Tail,Before'.
destruct(YaB(YdgY key hi mid lo)tail v last _ eq_refl Tail)as(after & Write & Remaining).
exists hp,hi,mid,lo,tail,v,after,last;split;[exact Shape|split;[exact Z|split;[exact Before|split;[exact Ptr|split;[exact Write|split]]]]].
- eapply reached_child;[exact Before'|apply seq_right_run;exact Write].
- split;[exact Remaining|split;[exact Frame|]].
split.
+ exists(Yaa hp(n2w 24));split;[|split;[lia|exact Al]].
unfold Yo;rewrite G,!FLOOKUP_UPDATE;repeat match goal with |-context[decide ?D]=>destruct(decide D)end;congruence.
+ apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
exact(YiJ2 v after key hp hi mid lo(proj1 Mv)Ptr Al ltac:(pose proof(w2n_lt(Yaa hp(n2w 24)));lia)Write).
Qed.
End Qdki.

Module QbNc.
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
Import QoM QcE Qq3 QpR QaS Qhp ProtectedGlobal QdK QxJ.
Import Qab Qaa QbFL Qa3O Qty Qct Qf9 QbY QaJE Qau QiB Qe7.
Import Qcgq Qav Qac QpX Qcgp QcCK Q9k QcCI Qa6n QaVM.
Import QcUn Qcql Qdkh Qdki Qjd QNI Qad.
Import byte alignment.
Theorem YgWj {F}(start s t:state 64 F)key ret:
List.In key Ytp ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Yzv s ->evaluate(Yzv,s)=(Some(panSem.Return ret),t) ->
exists p hi,FLOOKUP(globals t)key=Some(ValWord p) /\aligned 3 p /\w2n p+4<=dimword 64 /\length_bytes t p(n2w 0)(YaBy hi) /\Yait(YaBy hi)=n2w 0.
Proof.
intros K M Base Enter Run;destruct(YiOZ start s t key ret K M Base Enter Run)
as(p & hi & mid & lo & tail & before & after & fin & Shape & Nonzero & Before & Ptr & Fill & At & End & Frame & (hp & H & (Floor & Limit) & Align) & Bytes).
pose proof(YN _ _(proj1 M)_ _ Before)as C.
pose proof(YfnJ before after key p hi mid lo C Ptr ltac:(pose proof(w2n_lt hp);lia)Fill)as Write.
assert(Cursor:Yo after hp)by(unfold Yo;rewrite(proj1 Write);exact H).
pose proof(YjgO key K)as ShapeTail;unfold after_address in ShapeTail;rewrite Shape in ShapeTail;cbn iota in ShapeTail.
assert(Eval:evaluate(YaeH key,before)=(Some(panSem.Return ret),fin)).
{ rewrite Shape,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Fill;exact End. }
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & Stable) & _) & _) & _).
exists p,hi;split.
- rewrite(f_equal snd Frame:globals t=globals fin),(Yao _ _ Closed(_,before)C Stable _ _ Eval);exact Ptr.
- split;[exact Align|split;[pose proof(w2n_lt hp);lia|]].
split;[|exact Nonzero];apply(Yeys after t p hi);[|exact Bytes].
intros i I;set(a:=(p+n2w i)%w).
assert(Low:w2n(byte_align a)+8<=w2n hp).
{ unfold byte_align;rewrite w2n_align;change(w2n a/8*8+8<=w2n hp);unfold a;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YlqH tail ShapeTail after fin ret hp(byte_align a) (YN _ _(proj1 M)_ _ At)Cursor Limit Low End)as Kept.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
assert(Dom:memaddrs t=memaddrs after)by(rewrite Dt,(YbN _ _ _ _ Enter),(YbN _ _ _ _ At);reflexivity).
assert(Be:be t=be after)by(rewrite Bt,(QNI.reached_byte_order _ _ _ _ Enter),(QNI.reached_byte_order _ _ _ _ At);reflexivity).
unfold Yg7,mem_load_byte;rewrite Dom,Be,(f_equal fst Frame:memory t=memory fin),Kept;reflexivity.
Qed.

Theorem YgFg {F}(s t:state 64 F)p hi:
aligned 3 p ->w2n p+4<=dimword 64 ->code t=Yi ->
memaddrs t=memaddrs s ->be t=be s ->memory t p=memory s p ->
length_bytes s p(n2w 0)(YaBy hi) ->Yait(YaBy hi)=n2w 0 ->
YPk t p.
Proof.
intros Align Fit C Dom Endian Keep Bytes Flag;apply(YjOk t p(YaBy hi)C ltac:(change(4<=18);lia));[|exact Flag].
apply(Yeys s t p hi);[|exact Bytes];intros i Small.
assert(A:byte_align(p+n2w i)%w=p).
{ apply word_eq_w2n;unfold byte_align;rewrite w2n_align;change(w2n(p+n2w i)%w/8*8=w2n p).
rewrite Yq by lia;apply aligned_w2n in Align;change(w2n p mod 8=0)in Align;lia. }
unfold Yg7,mem_load_byte;rewrite Dom,Endian,A,Keep;reflexivity.
Qed.
End QbNc.

Module QbvY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbi QoM QJ Qaf QT QN Qaa Qa3O QpR QbqH Qax QG Qau QQ Qam Qbs Qac QaQ QhZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU Qbl Qpr Qah ProtectedGlobal Qpo Qfa QpX QbNc Q9k QNI.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Definition YfcM {F}(start last:state 64 F):Prop :=
exists before,
evaluate(fst(split_sequence 13 YoD),set_locals FEMPTY(dec_clock start))=(None,before) /\
evaluate(Y3m,before)=(None,last).




Lemma Yhfw {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start sys s ->
exists u v ret last,reached QG.entry_call start Yzv u /\evaluate(Yzv,u)=(Some(panSem.Return ret),v) /\
Yl last=Yl v /\reached YBU last sys s /\code last=Yi /\
YfcM start last.
Proof.
intros C Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(YahO _ _ 13 YoD main sys s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(YaEp 13 YoD main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y3m YBU)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ From).
destruct(Ya5 _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _ Closed Y3m _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y3m,x)=(None,_) |- _=>destruct(YcW x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(Yzv,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact Frame|split;[exact Rest|split]]].
* exact(YN _ _ C _ _(reached_child _ _ _ _ _ _ From Edge)).
* exists x;split;[exact Prefix|assumption].
Qed.

Lemma Ydb6 {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start sys s ->
exists u v ret last,reached QG.entry_call start Yzv u /\evaluate(Yzv,u)=(Some(panSem.Return ret),v) /\
Yl last=Yl v /\reached YBU last sys s /\code last=Yi.
Proof.
intros Code At.
destruct(Yhfw start s Code At)as(u & v & ret & last & Visit & Run & Frame & Path & C & _).
exists u,v,ret,last;exact(conj Visit(conj Run(conj Frame(conj Path C)))).
Qed.
End QbvY.

Module QTv.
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
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Definition system_fields:=match Yah6 with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YKZ system_fields.
Import QaN Qq2 QpR Qbjr QbvY Q9k Qfa Qpr Qpo QpX Qir Qbz Qvm Qai QbG QvR Qaa Qab QbH.
Theorem Yh8e {F}(start last:state 64 F)msg ptr lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg0 last ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->Ya last(strlit "target")ptr ->
Yj last msg 104=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(Ye9 _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(Yd3 _ _ _ _ _ Steps)as Reach.
pose proof(YaH _ _ _ _ Reach)as Order.
pose proof(YQQ start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Yre _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 Yapt),(proj2 Yapt)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YP _ _ _ _ B Map)as Mu;
destruct(YbcR st _ _(proj1 Map)Arena B)as(m & -> & Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:Qbjr.target_fact ptr 104 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(YjgV ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as <-;exact(Cell eq_refl).
Qed.
End QTv.

Module QaoV.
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
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import Qev QiH.
Import QKr.

Import Qaa1 Qbz Qdb Qam.

Import QagT QnH QTv Qnc QaF QaJ QaP.
Fixpoint record_store_prefix(key:mlstring)(size:N)(steps:nat)(p:prog 64):option(prog 64):=
match steps with
| O=>Some p
| S n=>match p with Seq(Store addr _)b=>
match b,YyK key addr with
|Store _ _,_=>None
|_,Some off=>if off <? size then record_store_prefix key size n b else None
|_,_=>None end
| _=>None end end.
Lemma YgPj {F} key size n p q:
record_store_prefix key size n p=Some q ->forall(s last:state 64 F)base rest target,
mapped s ->Ya s key base ->w2n base+size<=dimword 64 ->
follows_route(List.repeat seq_second n++rest)p s target last ->
exists u,reached p s q u /\follows_route rest q u target last /\locals u=locals s /\globals u=globals s /\be u=be s /\
forall a,w2n a<w2n base ->memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p Check s last base rest target M K Fit Path.
- injection Check as <-;exists s;split;[apply reached_root|auto 8].
- destruct p;try discriminate Check;destruct p1;try discriminate Check.
lazymatch type of Check with context[YyK _ ?addr]=>idtac end || cbn[record_store_prefix]in Check.
lazymatch type of Check with context[YyK _ ?addr]=>destruct(YyK key addr)as[off|]eqn:Off end.
all:assert(Ne:forall a v,p2<>Store a v)by(destruct p2;intros;discriminate).
2:destruct p2;discriminate Check.
assert(Red: (if off <? size then record_store_prefix key size n p2 else None)=Some q)by(destruct p2;exact Check || discriminate).
destruct(off <? size)eqn:Sm in Red;[apply N.ltb_lt in Sm|discriminate].
destruct Path as(b & z & [= <-] & Edge & Tail);inversion Edge;subst;[exfalso;eapply Ne;reflexivity|].
lazymatch goal with E:evaluate(Store ?a ?e,s)=(None,z) |- _=>
pose proof(Ybi _ _ _ _ E)as(L & G);pose proof(evaluate_invariants _ _ _ _ E)as(_ & _ & Byte & _);
pose proof(record_store key size a e off Off Sm F s z None base)as Keep;
destruct(IH _ Red z last base rest target(YP _ _ _ _ E M)
ltac:(unfold Ya;rewrite L;exact K)Fit Tail)as(u & Here & End & Loc & Glob & Endian & Mem);
exists u;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact Here]|];
split;[exact End|split;[congruence|split;[congruence|split;[congruence|intros x Low;rewrite(Mem x Low);exact(proj1(Keep x M K Fit Low E))]]]]end.
Qed.
Example system_environment_store_check:record_store_prefix(strlit "te")200 5 Ydb5=Some Yah6.
Proof. reflexivity. Qed.
Definition YbRk:=match record_store_prefix(strlit "m")176 12 QTv.system_fields with Some q=>q|None=>Skip end.
Example system_message_store_check:record_store_prefix(strlit "m")176 12 QTv.system_fields=Some YbRk.
Proof. reflexivity. Qed.

Import QanR.
End QaoV.

Module QakN.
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
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import Qev QiH.
Import QKr.

Import QanR Qanv Qaa1 Qbz Qdb Qam.
Definition Yfox:=List.tl YFr.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Example environment_route_to_output:unique_route(binding_tail::Yfox)YKZ Yd0X Yg0.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QakN.

Module QapA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg Qc9 QiA Qzl Qdk.
Lemma Yj00 {F}(s:state 64 F)out sp fp tab ks ns ord pos size stride cap:
YdP s tab ks ns ord pos size stride cap ->w2n out+96<=w2n tab ->
Ybh0 out sp fp ks ns ord stride cap.
Proof.
intros((Lo & Ns & _) & Keys & Nodes & _)Before a Cell.
change(a=(out+n2w 80)%w \/a=(out+n2w 88)%w)in Cell.
destruct Cell as[->| ->];unfold Yu4;rewrite Yq by(pose proof(w2n_lt tab);lia);repeat split;left;lia.
Qed.

Lemma Yie3 {F}(s:state 64 F)out sp fp tab stop size stride:
Yyf s tab stop size stride ->w2n out+96<=w2n tab ->
YfOV s out sp fp stop tab.
Proof.
intros(_ & _ & Bounds & ks & ns & ord & half & Lay & Head & Empty & Min & _)Before.
exists ks,ns,ord,(n2w 0),size,stride,(2*half),(n2w 1).
split;[lia|split;[lia|split;[right;lia|split]]].
- exact(Yj00 s out sp fp tab ks ns ord(n2w 0)size stride(2*half)Lay Before).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact Lay]]]].
Qed.
End QapA.

Module Qao7.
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
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import extra.
Import QapA QbI Qda Qac Qbz.
Definition warm_tail:=let fix skip_stores(p:prog 64):prog 64:=match p with Seq(Store _ _)q=>skip_stores q|DecCall _ _ _ _ q=>q|_=>Skip end in skip_stores system_fields.
Definition Yd4L:=spine_route YKZ warm_tail.
Definition Yfh7 {F}(last:state 64 F)msg:=exists u tab stop,
mapped u /\Ya u(strlit "aa")tab /\sourceBase<=w2n tab /\w2n msg+176<=w2n tab /\Yyf u tab stop 20 24 /\
YfOV u(msg+n2w 48)%w(n2w 0)(n2w 0)stop tab /\follows_route Yd4L warm_tail u Yg0 last.
Definition Yd4I {F} ds p:=forall(s last:state 64 F)msg,mapped s ->Yra s msg ->
follows_route ds p s Yg0 last ->Yfh7 last msg.
Lemma YlKr {F} e v ds b:Store e v<>b ->@Yd4I F ds b ->
@Yd4I F(seq_second::ds)(Seq(Store e v)b).
Proof.
intros Ne More s last msg M A(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>exact(More _ _ msg(YP _ _ _ _ E M)(Yad4 _ _ _(proj2(Ybi _ _ _ _ E))A)Tail)end.
Qed.
Lemma warm_binding {F}:@Yd4I F(binding_tail::Yd4L)(DecCall(strlit "aa")One(strlit "htab_new")(YGh 20 4)warm_tail).
Proof.
intros s last msg Map(tab & fp & sp & Ptr & Ord & End)(q & u & [= <-] & Edge & Rest).
pose proof(proj1 Ptr)as Hp;destruct Ord as(Low & Hi & _ & _ & _ & Al & _).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),?fin) |- _=>
destruct E as(vs & Args & Look & _);cbn[YGh extra.OPT_MMAP eval]in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 Map),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];
lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y4k ent fin tab 20 24 4 _ Map Hp Low Hi Al eq_refl eq_refl eq_refl B)as(-> & stop & New)end;
lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,tab,stop;split;[exact(YP _ _ _ _ B Map)|];split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Low|];split;[exact End|split;[exact New|split;[apply Yie3 with(size:=20)(stride:=24);[exact New|rewrite Yq by(pose proof(w2n_lt tab);lia);lia]|exact Rest]]]]end end.
Qed.
Theorem Yltv {F}:@Yd4I F system_field_steps system_fields.
Proof. repeat(apply YlKr;[discriminate|]);apply warm_binding. Qed.

Import Q4U Qaj QbH QaN QbB QcCr Qau Qvm Qai QbG QaZ Qab QbO.
Import SourceSemantics.
Theorem YktQ input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yg0 last ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->Yfh7 last msg.
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(Ye9 _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Steps))as Order.
pose proof(YQQ start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
rewrite(proj1 Yapt),(proj2 Yapt)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YP _ _ _ _ B Map)as Mu;destruct(Yf1t st _ _(proj1 Map)Arena B)as(m & -> & Region & Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in * end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(Yre _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as <-.
exact(Yltv entry last m Mu Region Rest).
Qed.
Import Qq8 QaO QaI Qad Qat.
Definition YbA4:=match warm_tail with Seq _ q=>q|_=>Skip end.
Definition YcFo:=spine_route YKZ YbA4.
Lemma Yhn5:warm_tail=Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))YbA4 /\Yd4L=seq_second::YcFo.
Proof. split;reflexivity. Qed.
Example warm_publication_route:unique_route Yd4L YKZ warm_tail Yg0.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkkL {F}(last:state 64 F)msg:
Yfh7 last msg ->Ya last(strlit "m")msg ->
exists next tab stop,mapped next /\Ya next(strlit "m")msg /\Yaj next msg 152 tab /\sourceBase<=w2n tab /\w2n msg+176<=w2n tab /\
Yyf next tab stop 20 24 /\follows_route YcFo YbA4 next Yg0 last.
Proof.
intros(u & tab & stop & M & Aa & Base & Low & Created & Layout & Route)Bound.
assert(Msg:Ya u(strlit "m")msg).
{ unfold Ya in *;rewrite <-(Yre _ _ _ _(strlit "m")u last warm_publication_route ltac:(vm_compute;reflexivity) (proj1 M)Route);exact Bound. }
rewrite(proj1 Yhn5),(proj2 Yhn5)in Route.
destruct Route as(q & next & [= <-] & Edge & Tail);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Store _ _,u)=(None,_) |- _=>rename E into W end.
destruct(YaR4 u next _(Var Local(strlit "aa"))_(panSem.Word tab) (Ybc u _ msg(n2w 152)Msg)Aa W)as(Access & Store & Other).
pose proof(proj1(evaluate_invariants _ _ _ _ W))as Dom;destruct Created as(H & Al & Size & Empty).
exists next,tab,stop;split;[exact(YP _ _ _ _ W M)|split;[unfold Ya;rewrite(proj1(Ybi _ _ _ _ W));exact Msg|]]. split;[split;[rewrite Dom;exact Access|exact Store]|split;[exact Base|];split;[exact Low|split;[|exact Tail]]].
split;[unfold Yo;rewrite(proj2(Ybi _ _ _ _ W));exact H|split;[exact Al|split;[exact Size|]]].
apply(YMd u next stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Small;unfold Yj;apply Other;intro Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
End Qao7.

Module QT8.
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
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import extra.
Import QapA QbI Qda Qac Qbz.
Import alignment.
Import Qao7 Qq8 QaO QaI Qad Qat Qg7 Qco.
Definition warm_final_fields:=match YbA4 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route YKZ warm_final_fields.
Lemma storage_constructor_shape:YbA4=DecCall(strlit "ak")One(strlit "htab_new")(YGh 52 4)warm_final_fields /\YcFo=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.

Definition YbSn {F}(s:state 64 F)msg tab hp:=
mapped s /\Ya s(strlit "m")msg /\Yaj s msg 152 tab /\w2n msg+176<=w2n tab /\Yyf s tab hp 20 24.
Lemma YhnY {F}(s t:state 64 F)msg tab old stop:
YbSn s msg tab old ->mapped t ->Ya t(strlit "m")msg ->Yo t stop ->aligned 3 stop ->
w2n old<=w2n stop<=w2n Yy ->memaddrs t=memaddrs s ->
(forall a,w2n a+8<=w2n old ->(a=(msg+n2w 152)%w \/ w2n tab<=w2n a) ->memory t a=memory s a) ->
YbSn t msg tab stop.
Proof.
intros(_ & _ & (D & Field) & Low & _ & _ & Room & Empty)M Msg Heap Al Grow Dom Keep.
split;[exact M|split;[exact Msg|split;[split;[rewrite Dom;exact D|unfold Yj in *;rewrite Keep;[exact Field|rewrite Yq by(pose proof(w2n_lt old);lia);lia|auto]]|split;[exact Low|]]]].
split;[exact Heap|split;[exact Al|split;[lia|]]];apply(YMd s t old stop tab _ _ _ Empty ltac:(lia)Dom).
intros off O;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt old);lia);[lia|right;lia].
Qed.

Lemma YlKj {F}(s last:state 64 F)msg tab hp:
YbSn s msg tab hp ->sourceBase<=w2n tab ->
follows_route YcFo YbA4 s Yg0 last ->
exists u stop,YbSn u msg tab stop /\Ya u(strlit "ak")hp /\w2n hp+88<=w2n stop /\follows_route warm_final_steps warm_final_fields u Yg0 last.
Proof.
intros Own Low Route;pose proof Own as(M & Msg & Field & Before & Heap & Al & Room & Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q & u & [= <-] & Edge & Rest).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>
destruct E as(vs & Args & Look & _);cbn[YGh extra.OPT_MMAP eval]in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];
lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y4k ent fin hp 52 56 4 _ M Heap ltac:(lia) (proj2 Room)Al eq_refl eq_refl eq_refl B)as(-> & stop & H & Align & Range & New);
lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj(proj1 Range)Rest)]];
apply(YhnY s u msg tab hp stop Own(YP _ _ _ _ B M));[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact H|exact Align|lia|exact(proj1(evaluate_invariants _ _ _ _ B))|intros a Bound _;exact(Ybfa ent fin hp _ a M Heap(proj2 Room)Bound B)]end end end.
Qed.
Definition YhJc:=Seq Skip Yg0.
Lemma Yd4A:warm_final_fields=Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))YhJc /\warm_final_steps=[seq_second;seq_second].
Proof. split;reflexivity. Qed.
Lemma YlKk {F}(s last:state 64 F)msg tab hp ak:
YbSn s msg tab hp ->Ya s(strlit "ak")ak ->
follows_route warm_final_steps warm_final_fields s Yg0 last ->
YbSn last msg tab hp /\Yaj last msg 160 ak.
Proof.
intros Own Ak Route;pose proof Own as(M & Msg & _ & Low & H & Al & Room & _).
rewrite(proj1 Yd4A),(proj2 Yd4A)in Route.
destruct Route as(q & u & [= <-] & E & q2 & z & [= <-] & Sk & _ & <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as <- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(Ybi _ _ _ _ W)as(L & G).
destruct(YaR4 s _ _(Var Local(strlit "ak"))_(panSem.Word ak)(Ybc s _ msg(n2w 160)Msg)Ak W)as(Access & Written & Same).
split;[|split;[rewrite(proj1(evaluate_invariants _ _ _ _ W));exact Access|exact Written]].
eapply(YhnY s _ msg tab hp hp Own(YP _ _ _ _ W M));[unfold Ya;rewrite L;exact Msg|unfold Yo;rewrite G;exact H|exact Al|lia|exact(proj1(evaluate_invariants _ _ _ _ W))|].
intros a Bound Case;apply Same;intro Eq;subst a;destruct Case as[Eq|Above].
- apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- rewrite Yq in Above by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import Qai QbG QaN.
Import SourceSemantics.
End QT8.

Module Qdkj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Definition YjU0(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "m")&&bool_decide(f=strlit "msg_new")
|Seq panLang.Skip(DecCall k _ _ _ _)=>bool_decide(k=strlit "empty")
|Seq(panLang.Call _ f(Var Local k::_))_=>bool_decide(k=strlit "aa")&&bool_decide(f=strlit "htab_set")
|_=>false end.


Example ordinary_init_exclusion:forallb(YaE YjU0 Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qdkj.

Module QcCL.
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
Import Qnc Qi3 QdQ.
Import QaJ Qad Qbjg Qne QaX QaF Qdr Qae.
Local Opaque evaluate Yi.
Theorem YjMb {F}(s t:state 64 F)ret:code s=Yi ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists te,Yo s te /\ret=ValWord te /\Yo t(Yaa te(n2w 176)) /\
(w2n te<=w2n Yy ->w2n te+176<=w2n(Yaa te(n2w 176))).
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdK st u(n2w 176)val C eq_refl B)as(m & Hp & Space & Lim & -> & Mem & G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Body)as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as <-.
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as <-.
apply YLD in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YX1 in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YaW6 st z _ Ce Clear)as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa m(n2w 176))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yaa m(n2w 176))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Import Qbd Qdb Qbz Qd5 Qci QLm QvR Qdkj Q8S Qab.
End QcCL.

Module Qao8.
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
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import Qev QiH.
Import QKr.

Import QanR Qanv Qaa1 Qbz Qdb Qam.

Import QaoV QTv QakN QOb Qwl.
Import QaS Qlm.
Import QcCL QpF QaX.
Lemma YjGf {F}(s t:state 64 F)te ret:
code s=Yi ->Yo s te ->w2n te<=scratchStart ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
w2n te+176<=w2n(Yaa te(n2w 176))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdK st u(n2w 176)val C eq_refl B)as(p & Old & Space & Lim & _)end.
change(Yo s p)in Old;unfold Yo in Old,Hp;rewrite Hp in Old;injection Old as <-.
exact(conj(Space Hi)Lim).
Qed.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yce9:=List.skipn 12 QTv.system_field_steps.
End Qao8.

Module Qth.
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
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qtl.
Import Qev QiH.
Import QKr.

Import QanR Qanv Qaa1 Qbz Qdb Qam.

Import QaoV QTv QakN QOb Qwl.

Import Qg7 QCd QaS QagT QnH QaJ Qah QamH QaF Qao7 QT8 QaP QbB.
Import Qbt QaQ Qi9 Qaw Qao8.
Definition Yz1 f:=negb(existsb(fun n=>bool_decide(f=strlit n))["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";"verify_stateless_new_payload"]).
Example message_transaction_pointer:
forallb(Qah.entry_ok(strlit "ts")Yz1)(functions guestAst)=true /\
keeps_key(strlit "ts")Yz1 Ybe=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma reached_byte_order {F} root(start:state 64 F)p s:reached root start p s ->be s=be start.
Proof.
intros R;induction R;[reflexivity|rewrite <-IHR;destruct H;try reflexivity].
all:match goal with E:evaluate(_,?s)=(_,?t) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
End Qth.

Module QcUo.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import QazZ QcF.
Import QaAd QKn QAg.
Import Q8n Q14 Qai QaCy QaCz QaAM QaAw QaBf QaB9 QaB8 QaqJ QfO.
Import QaCA QAW.
Import QaCa QaC0.
Import QaBT QaCb.

Import Qaxm QOW QaMK Qkk.

Import Qay0 Qmg QaO0 Qwe Qh2 QcE Qav Qkr Qak4.
Import Qa73 Qa9k QboN QbyJ QbvX Qkn.
Import QcUi QcUk Qb8u QaPL Qa0Q Qa5d QbfF Qth Qbl QaMe QaAa.
Theorem Ylo3 {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->YdSE start h hdr ->reached QG.entry_call start Yanv s ->
YdT s h hp live kinds ->live node ->kinds node=extension_block ->YeN s h hp live kinds key len ->
Ya s(strlit "node")node ->YnW s key len level ptr size ->Ya s(strlit "go")(n2w 0) ->
w2n level<=w2n len ->w2n hdr<=w2n h ->Ycw s hdr ->evaluate(Yanv,s)=(None,t) ->
(exists r tag,Ya t(strlit "r")r /\Ya t(strlit "go")(n2w 0) /\YFy s t h hp live kinds r tag /\Ycw t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ya t(strlit "r")node /\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot /\Ya t(strlit "next_node")child /\Ygq live child /\memory t=memory s /\globals t=globals s).
Proof.
intros M B Suffix At Pool In Kind Buf N(K & Len & Lv & P & V)Off Bound Low T E.
destruct(YgLE start s t node key level len M At N K Lv Len Bound E)as(en & fin & seg & sl & pl & Site & Run & _ & Mem & Gl & RetMem & RetGl & Keep & Exit & Se & Sl & Pl & Seg & Size & A & Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(YbN _ _ _ _ Site),(YbN _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qth.reached_byte_order _ _ _ _ Site),(Qth.reached_byte_order _ _ _ _ At);reflexivity).
destruct(YTU s en h hp live kinds Mem Gl D BE)as(Pen & Ben).
assert(Te:Ycw en hdr)by(apply(Yqm s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:Ya en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt & _ & Bt & _);pose proof(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct(Ylpc en fin h hp live kinds hdr node(YN _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_ & _ & _ & R & On & Ns & Nc & Valid & _ & M1 & G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite <-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(YkMq start en fin h hp live kinds hdr node key len level seg sl pl ptr size M B Suffix Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne
(Keep(strlit "key")_ ltac:(repeat split;discriminate)K)(Keep(strlit "level")_ ltac:(repeat split;discriminate)Lv)(Keep(strlit "klen")_ ltac:(repeat split;discriminate)Len)
(Keep(strlit "vptr")_ ltac:(repeat split;discriminate)P)(Keep(strlit "vlen")_ ltac:(repeat split;discriminate)V)Se Sl Pl ltac:(rewrite Mem;exact Seg)ltac:(rewrite Mem;exact Size)Bound Short Blen Run)as(r & tag & R & (nh & more & ks & Pf & Hit & Kr & Grow & Buff) & Tf).
destruct(YTU fin t h nh more ks RetMem RetGl D2 B2)as(Pt & Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold Ya;rewrite(Ybl(strlit "go")Ya38 eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split]].
+ exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]].
+ apply(Yqm fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End QcUo.

Module QbWk.
Import QaSn.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import Qad3 Qdr.
Import QahE QahD Qaha QagU Qag9 Qadu.
Import Qajn QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import QazZ QcF.
Import QaAd QKn QAg.
Import Q8n Q14 Qai QaCy QaCz QaAM QaAw QaBf QaB9 QaB8 QaqJ QfO.
Import QaCA QAW.
Import QaCa QaC0.
Import QaBT QaCb.

Import Qaxm QOW QaMK Qkk.

Import Qay0 Qmg QaO0 Qwe Qh2 QcE Qav Qkr Qak4.
Import Qa73 Qa9k QboN QbyJ QbvX Qkn.
Import Qbee QahQ QL0 Qtq Qcgf Qbk1.
Lemma YcCZ {F}(s:state 64 F)h hp live kinds key len pl name:
YeN s h hp live kinds key len ->w2n pl<w2n len ->Ya s name key ->Ya s(strlit "pl")pl ->
exists i,i<16 /\eval s(Ya0C name)=Some(ValWord(n2w i)).
Proof.
intros Buf Less K L;pose proof(proj2(YcaE s h hp live kinds key len Buf)_ Less)as Byte;rewrite n2w_w2n in Byte.
destruct(Ybzd s(key+pl)%w Byte)as(i & Range & V);exists i;split;[exact Range|].
unfold Ya0C;rewrite(Ygkg _ _(key+pl)%w);[exact V|cbn[eval extra.OPT_MMAP];rewrite K,L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Theorem YdwG(track:bool) {F}(s t:state 64 F)h hp live kinds hdr br child i idx name:
YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ygq live child ->(YmN track)s hdr ->w2n hdr<=w2n h ->
i<16 ->eval s idx=Some(ValWord(n2w i)) ->Ya s(strlit "br")br ->Ya s name child ->evaluate(Ya0m idx name,s)=(None,t) ->
YdT t h hp live kinds /\(YmN track)t hdr /\(forall k l,YeN s h hp live kinds k l ->YeN t h hp live kinds k l) /\locals t=locals s.
Proof.
intros P In Kind V T Low Small I Br Ch E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(Yc1W s t h hp live kinds br i child addr(Var Local name)P In Kind Small V A Ch E)as(Pt & Buf).
destruct(YbE s t addr(Var Local name)(slot_address br i)child A Ch E)as(_ & _ & Away);destruct(Ybi _ _ _ _ E)as(Loc & Gl).
pose proof P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _);pose proof(proj1 Blocks br In)as Fit;rewrite Kind in Fit;cbn[Yde]in Fit;specialize(Above br In).
split;[exact Pt|split;[apply((YabQ track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Cap;apply Away;intros ->;unfold slot_address in Cap;rewrite Yq in Cap by(pose proof(w2n_lt hp);lia);lia]|exact(conj Buf Loc)]].
Qed.
Definition YfbI {F} := @YdwG true F.
End QbWk.

Module QcUp.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.

Import Qa0Q.
Import Qa6y Qa5d QzW Qak.
Import asm.
Import Qbax QEE Qwe QRd Qdr Qxy QTn.
Import Qbed Qtq Qc2.
Import Qbee.
Import QAg QbWk QbWj Qb8l Qaj8 QaMe QwB QL0 QcF.
Theorem YkMD {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcB4 s ->
YdT s h hp live kinds ->live br ->kinds br=branch_block ->Ygq live child ->YeN s h hp live kinds seg sl ->
w2n pl<w2n sl ->w2n hdr<=w2n h ->Ycw s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->
Ya s(strlit "seg")seg ->Ya s(strlit "sal")(sl-pl)%w ->Ya s(strlit "pl")pl ->
evaluate(YcB4,s)=(None,t) ->YFy s t h hp live kinds br branch_block /\Ycw t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Run.
let q:=eval hnf in YcB4 in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args(Ya0m(Ya0C(strlit "seg"))(strlit "ex")),s)=(None,t))in Run.
destruct(YA4 _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & val & u & fin & Args & Look & Enter & Alloc & _ & Site & Store & ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
set(off:=(pl+n2w 1)%w).
assert(Suf:YeN s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(Yapi _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yq by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':Ya en(strlit "nib")(seg+off)%w /\Ya en(strlit "nlen")(sl-off)%w /\Ya en(strlit "child")child).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N & L & C).
pose proof(Yg9f start en u h hp live kinds(seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(Ydad start en u h hp live kinds(seg+off)%w(sl-off)%w child val M B Enter Pool Suf N L C Valid Alloc)as(-> & Pu & Bu).
destruct(Yb9c en u h hp live kinds _ extension_block Pool Pu Bu)as(nh & more & ks & P2 & Fresh & _ & Grow & Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:Ya after(strlit "br")br /\Ya after(strlit "ex")hp /\Ya after(strlit "seg")seg /\Ya after(strlit "pl")pl)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2 & Ex & Seg2 & Pl2);destruct(Grow br Live)as(B2 & K2);rewrite Kind in K2.
destruct(YcCZ after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i & Small & Idx).
destruct(YfbI after fin h nh more ks hdr br hp i(Ya0C(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf & Tf & Last & _).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End QcUp.

Module Qdkk.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.

Import Qa0Q.
Import Qa6y Qa5d QzW Qak.
Import asm.
Import Qbax QEE Qwe QRd Qdr Qxy QTn.
Import Qbed Qtq Qc2.
Import Qbee.
Import QAg QbWk QbWj Qb8l Qaj8 QaMe QwB QL0 QcF.
Import QbWi QahE.
Theorem YkMA {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcB3 s ->
YdT s h hp live kinds ->live br ->kinds br=branch_block ->YeN s h hp live kinds rk rl ->
w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->Ycw s hdr ->Ya s(strlit "br")br ->Ya s(strlit "idx")(n2w i) ->
Ya s(strlit "rk")rk ->Ya s(strlit "kal")(rl-pl)%w ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
evaluate(YcB3,s)=(None,t) ->YFy s t h hp live kinds br branch_block /\Ycw t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Run.
let q:=eval hnf in YcB3 in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(Ya0m(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(YA4 _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & val & u & fin & Args & Look & Enter & Alloc & _ & Site & Store & ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
set(off:=(pl+n2w 1)%w).
assert(Suf:YeN s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(Yapi _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yq by(pose proof(w2n_lt rl);lia);lia).
assert(Args':Ya en(strlit "nib")(rk+off)%w /\Ya en(strlit "nlen")(rl-off)%w /\Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")size).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N & L & P & Len).
destruct(Ye1V start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_ & _ & Tu & _).
destruct(Ybzk start en u h hp live kinds(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf N L P Len Alloc)as(-> & Pu & Bu).
destruct(Yb9c en u h hp live kinds _ leaf_block Pool Pu Bu)as(nh & more & ks & P2 & Fresh & _ & Grow & Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:Ya after(strlit "br")br /\Ya after(strlit "lf")hp /\Ya after(strlit "idx")(n2w i))by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2 & Lf & Id);destruct(Grow br Live)as(B2 & K2);rewrite Kind in K2.
destruct(YfbI after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf & Tf & Last & _).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End Qdkk.

Module QcCM.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.

Import Qa0Q.
Import Qa6y Qa5d QzW Qak.
Import asm.
Import Qbax QEE Qwe QRd Qdr Qxy QTn.
Import Qbed Qtq Qc2.
Import QAg Qbee Q1f QaB QtR Qfk.
Import Qdkk QbWk Qajn Qcqa QL0 QaMe QcF QwB.
Theorem YkMz {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydag s ->YdT s h hp live kinds ->live br ->kinds br=branch_block ->
YeN s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->Ycw s hdr ->Ya s(strlit "br")br ->
Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->
evaluate(Ydag,s)=(Some(panSem.Return ret),t) ->ret=ValWord br /\YFy s t h hp live kinds br branch_block /\Ycw t hdr.
Proof.
intros M B At Pool In Kind Buf Fit Low Tab Br RK RL Pl P V E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(kal & fin & Read & Sh & SeqAt & Body & ->).
change(eval s(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])=Some kal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite RL,Pl in Read;injection Read as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl Body)as(u & Choice & Return)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as Site.
assert(L:Ya en(strlit "br")br /\Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct L as(BrE & Pe & Ve).
assert(BrU:Ya u(strlit "br")br).
{ unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybl(strlit "br")p eq_refl _ _ _ Choice I)end;exact BrE. }
destruct(Yly u _(Var Local(strlit "br"))br ret BrU Return)as(-> & ->);split;[reflexivity|].
assert(Args:Ya en(strlit "rk")rk /\Ya en(strlit "pl")pl /\Ya en(strlit "kal")(rl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K & PlE & Kal);pose proof(branch_guard en _(rl-pl)%w(n2w 0)Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(Yrz _ _ _ _ G)in Choice.
destruct(Yg9l en u h hp live kinds br(strlit "vptr")(strlit "vlen")ptr size Pool In Kind BrE Pe Ve Choice)as(nh & more & ks & Pf & Member & Kbr & _ & Grow & Keep).
split;[exists nh,more,ks;auto 7|exact(Ylhp en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(Yn1 _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite <-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(YxH _ _ _ _ _ _ _ _ AtDec Choice)as(iw & last & ReadI & AtSeq & Run & ->).
destruct(YcCZ en h hp live kinds rk rl pl(strlit "rk")Buf Less K PlE)as(i & Small & I);change(eval en(Ya0C(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as <-.
destruct(Ya3 _ _ _ _ Run)as(z & Check & Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in * end.
pose proof(YMq _ _ inner z(YN _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:Ya inner(strlit "br")br /\Ya inner(strlit "idx")(n2w i) /\Ya inner(strlit "rk")rk /\Ya inner(strlit "kal")(rl-pl)%w /\Ya inner(strlit "pl")pl /\Ya inner(strlit "vptr")ptr /\Ya inner(strlit "vlen")size)by(unfold inner,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI & Id & Ki & Ka & PlI & Pi & Vi);exact(YkMA start inner last h hp live kinds hdr br rk rl pl i ptr size M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Alloc).
Qed.
End QcCM.

Module QcUq.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QUO.

Import Qa0Q.
Import Qa6y Qa5d QzW Qak.
Import asm.
Import Qbax QEE Qwe QRd Qdr Qxy QTn.
Import Qbed Qtq Qc2.
Import QAg Qbee Q1f QaB QtR Qfk.
Import QbyG.
Import Qb8u QcUp QcCM QbWk QaMe QwB QL0 QcF.
Theorem YkMG {F}(start:state 64 F)h hdr:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YdSE start h hdr.
Proof.
intros M B Low s t hp live kinds br child rk rl seg sl pl ptr size ret At Pool Live Kind Valid Old Buf Tab Br Ch Se Sl Rk Rl Pl P V Short Rem E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(sal & fin & Read & Sh & SeqAt & Body & ->).
change(eval s(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])=Some sal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite Sl,Pl in Read;injection Read as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl Body)as(u & Direct & Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl Rest)as(z & Wrap & Last)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as DirAt.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_right_run _ _ _ _ Direct))as RestAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_left_run _ _ _))as WrapAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_right_run _ _ _ _ Wrap))as LastAt.
assert(L:Ya en(strlit "br")br /\Ya en(strlit "child")child /\Ya en(strlit "seg")seg /\Ya en(strlit "pl")pl /\Ya en(strlit "sal")(sl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6).
destruct L as(Be & Ce & Seg & PlE & Sal).
assert(First:YdT u h hp live kinds /\Ycw u hdr /\forall k l,YeN s h hp live kinds k l ->YeN u h hp live kinds k l).
{ destruct(YdVX start en u _ _ _ DirAt Direct)as[(_ & Put)|(_ & Skip)].
- destruct(YcCZ en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i & Small & Id).
destruct(YfbI en u h hp live kinds hdr br child i(Ya0C(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu & Tu & Keep & _);auto.
- rewrite evaluate_eqn in Skip;injection Skip as <-;auto. }
destruct First as(Pu & Tu & KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in * end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in * end.
assert(Ku:forall k w,framed k direct=true ->Ya en k w ->Ya u k w)by(intros k w Fd H;unfold Ya;rewrite(Ybl k direct Fd _ _ _ Direct I);exact H).
assert(Second:YFy u z h hp live kinds br branch_block /\Ycw z hdr).
{ destruct(YdVX start u z _ _ _ WrapAt Wrap)as[(Act & Alloc)|(_ & Skip)].
- exact(YkMD start u z h hp live kinds hdr br child seg sl pl M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku(strlit "br")_ eq_refl Be)(Ku(strlit "child")_ eq_refl Ce)(Ku(strlit "seg")_ eq_refl Seg)(Ku(strlit "sal")_ eq_refl Sal)(Ku(strlit "pl")_ eq_refl PlE)Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as <-;split;[exists hp,live,kinds;auto 8|exact Tu]. }
destruct Second as((nh & more & ks & Pz & Bz & Kz & Grow & KeepZ) & Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->Ya s k w ->Ya z k w).
{ intros k w Fd Fw Ne H;unfold Ya;rewrite(Ybl k wrap Fw _ _ _ Wrap I),(Ybl k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YkMz start z fin h nh more ks hdr br rk rl pl ptr size ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf))Rem Low Tz(K(strlit "br")_ eq_refl eq_refl ltac:(discriminate)Br)(K(strlit "rk")_ eq_refl eq_refl ltac:(discriminate)Rk)(K(strlit "rl")_ eq_refl eq_refl ltac:(discriminate)Rl)(K(strlit "pl")_ eq_refl eq_refl ltac:(discriminate)Pl)(K(strlit "vptr")_ eq_refl eq_refl ltac:(discriminate)P)(K(strlit "vlen")_ eq_refl eq_refl ltac:(discriminate)V)Last)as(R & (nh2 & final & tags & Pf & Bf & Kf & Grow2 & KeepF) & Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Bf|split;[exact Kf|split]]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1 & X);destruct(Grow2 n H1)as(H2 & Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.
End QcUq.

Module QcUr.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB QUO.
Import Qaae QOc Q8n Q14 Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd Qag.
Import Qak4 QaXH QbbQ Qwe QaUn Qq9.
Import Qbjn Qa5e QOW Qfe QadM QJ2 Qol QaZJ.
Import Qb8o QbvW QcF QaPL.
Import Qcgk Qtq QaAa QAJ.
Import QcUo QcUq QbFQ QbfF Qcf2 QaSW QaMe.
Theorem Ylo1 {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ysp s ->
YdT s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->
YeN s h hp live kinds key len ->YnW s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->
w2n hdr<=w2n h ->Ycw s hdr ->evaluate(Ysp,s)=(None,t) ->
(exists r tag,Ya t(strlit "r")r /\Ya t(strlit "go")(n2w 0) /\YFy s t h hp live kinds r tag /\Ycw t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in
YdT t h hp live kinds /\Ycw t hdr /\YeN t h hp live kinds key len /\Ya t(strlit "r")node /\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot /\Ya t(strlit "next_node")child /\Ygq live child /\
forall a,Y7V live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky & Ln & Le & V & VL)Bound Go Low Table E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Ysp in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Yn1 _ _ _ _ G)in E;destruct(YxH _ _ _ _ _ _ _ _ AtK E)as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yyq s node 0(n2w 2)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ya3 _ _ _ _ Run)as(x & Reject & Rest).
assert(K:Ya en(strlit "k")(n2w 2))by reflexivity.
destruct(YaJ2 en x(n2w 2)C K Reject)as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya3 _ _ _ _ Rest)as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y36;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof(YeBS en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(Ybgh en u h hp live kinds node C Pool In Ne W)as(Post & Loc & KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 2))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 2)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)Ku)as T2.
rewrite(Yn1 _ _ _ _ T1),(Yrz _ _ _ _ T2)in Choice.
assert(Args:YnW u key len level ptr size)by(unfold YnW,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _(If ?g ?yes(If ?f ?m ?n))_=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes(If f m n)u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
destruct(Ylo3 start u z h hp live kinds hdr node key len level ptr size M B(YkMG start h hdr M B Low)Ext Post In Kind(KeepBuf _ _ Buf)Nu Args Off Bound Low Tu Choice)as[(r & tag & R & Done & (nh & more & ks & Pf & Hit & Kr & Grow & Bf) & Tf)|(R & On & Ns & Nc & Valid & Mem & Gl)].
- left;exists r,tag;split;[apply YcI;[discriminate|exact R]|split;[apply YcI;[discriminate|exact Done]|split;[exists nh,more,ks;split;[exact Pf|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]|exact Tf]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D & _ & BE & _);destruct(YTU u z h hp live kinds Mem Gl D BE)as(Pz & Bz).
assert(Tz:Ycw z hdr)by(apply(Yqm u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
right;cbv zeta;change(memory(YcP s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply YcI;[discriminate|exact R]|split;[apply YcI;[discriminate|exact On]|split;[apply YcI;[discriminate|exact Ns]|split;[apply YcI;[discriminate|exact Nc]|split;[exact Valid|]]]]]]]].
intros a Hit;destruct(Yagg en u node C Ne W)as(_ & Away).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(YeF6(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(Yez4 _ _ _ Hit))as Out;apply Away;unfold Yaqm in Out;tauto.
Qed.
End QcUr.

Module QcCN.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QUO.
Import QOW.
Import QbfC Qbtu.
Import QbFO Qbtw QaPL QcF Qak4 QL0 QwB Qtq.
Import QbFP QbfF QbFQ.
Import Qcqk QcUr Q14 QaMe.
Theorem Yf9r {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeq s ->YdT s h hp live kinds ->live node ->kinds node=extension_block ->
node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->
insertion_parent live kinds root oldslot ->(oldslot=n2w 0 \/memory s oldslot=Word node) ->YeN s h hp live kinds key len ->
YnW s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->Ycw s hdr ->evaluate(Yeq,s)=(None,t) ->
(exists r,Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")r /\path_returned_root t h r /\Ycw t hdr) \/
(let next:=(node+n2w 48)%w in let child:=theWord(memory t next)in exists pub,live pub /\Ya t(strlit "result")pub /\
YdT t h hp live kinds /\Ycw t hdr /\YeN t h hp live kinds key len /\
Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")next /\Ya t(strlit "node")child /\Ygq live child).
Proof.
intros M Base At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(YxH _ _ _ _ _ _ _ _ At E)as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya3 _ _ _ _ E)as(mid & Reset & Rest);destruct(Ya3 _ _ _ _ Rest)as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcU _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in * end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YnW en key len level ptr size)by(unfold en,YnW,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(Ylo1 start en z h hp live kinds node key len level ptr size hdr M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as Act.
assert(Sz:Ya z(strlit "slot")oldslot /\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybl(strlit "slot")Ysp eq_refl _ _ _ Choice I)|rewrite(Ybl(strlit "result")Ysp eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybl(strlit "go")YXN eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r & tag & R & Off & (nh & more & ks & Pz & Hit & Kr & Grow & Bz) & Tz)|(Pz & Tz & Bz & R & On & Ns & Nc & Valid & OldCells)].
- destruct(YhdL z fin h nh more ks hdr root oldslot r C Pz Tz Low(Ygb0 _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub & Live & Res & Pf & Tf & _).
left;exists pub;split;[repeat(apply YcI;[discriminate|]);exact(Go _ Off)|split;[repeat(apply YcI;[discriminate|]);exact Res|split;[apply Y36;exists nh,more,ks;exact(conj Pf(or_intror Live))|exact Tf]]].
- destruct(YhdL z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub & Live & Res & Pf & Tf & Bf & Mem & Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_ & Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf & Cf).
right;cbv zeta;exists pub;change(memory _)with(memory fin);rewrite Same.
split;[exact Live|split;[repeat(apply YcI;[discriminate|]);exact Res|split;[exact Pf|split;[exact Tf|split;[exact(Bf _ _ Bz)|split;[repeat(apply YcI;[discriminate|]);exact(Go _ On)|split;[repeat(apply YcI;[discriminate|]);exact Sf|split;[repeat(apply YcI;[discriminate|]);exact Cf|exact Valid]]]]]]]].
Qed.
End QcCN.

Module Qcqm.
Import QaSn.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QUO.
Import QOW.
Import QbfC Qbtu.
Import QbFO Qbtw QaPL QcF Qak4 QL0 QwB Qtq.
Import QbFP QbfF QbFQ.
Import Qb8t QaMe QbfD Q14.
Import Qcgo Qcqj Qcgd Qaj8.
Import QcUh Qcgm QcCN QcCi QbNb.
Definition Yi92 {F}(s:state 64 F)h hdr:=exists r,Ya s(strlit "go")(n2w 0) /\Ya s(strlit "result")r /\path_returned_root s h r /\Ycw s hdr.
Definition Yf0N(track:bool) {F}(s:state 64 F)h hp live kinds hdr key len:=exists root slot child,
live root /\Ya s(strlit "result")root /\Y7V live kinds slot /\Ya s(strlit "slot")slot /\
Ygq live child /\Ya s(strlit "node")child /\memory s slot=Word child /\Ya s(strlit "go")(n2w 1) /\
YdT s h hp live kinds /\(YmN track)s hdr /\YeN s h hp live kinds key len.

Definition Yi93 {F} := @Yf0N true F.
Theorem Yi95 {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeq s ->YdT s h hp live kinds ->live root ->Ygq live node ->
Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Y7V live kinds slot ->memory s slot=Word node ->
YeN s h hp live kinds key len ->YnW s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->Ycw s hdr ->evaluate(Yeq,s)=(None,t) ->
Yi92 t h hdr \/Yi93 t h hp live kinds hdr key len.
Proof.
intros M B Site P Live Child N Sl R Parent Cell Buf Keys Bound Low T E.
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact(Yi97 start s t h hp live kinds hdr root slot key len level ptr size M B Site P Live N Sl R Parent Buf Keys Bound Low T E).
- destruct Child as[Z|In];[contradiction|];pose proof P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In))as Tag.
destruct(kinds node)eqn:Kind.
+ exfalso;apply(YgsI s t node(YN _ _(proj1 M)_ _ Site)N Nz E);exact Tag.
+ left;exists root;exact(Yi96 start s t h hp live kinds hdr root slot node key len level ptr size M B Site P Live In Kind Nz N Sl R Parent Buf Keys Bound Low T E).
+ destruct(Yf9r start s t h hp live kinds hdr root slot node key len level ptr size M B Site P In Kind Nz N Sl R(or_intror(conj Live Parent))(or_intror Cell)Buf Keys Bound Low T E)as[Done|(pub & V & Res & Pf & Tf & Bf & Go & Slot & Nd & Link)].
* left;exact Done.
* right;set(next:=(node+n2w 48)%w)in *;exists pub,next,(theWord(memory t next));split;[exact V|split;[exact Res|split;[exists node;split;[exact In|left;auto]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
+ destruct(Yi94 start s t h hp live kinds hdr root slot node key len level ptr size M Site P In Kind Nz N Sl R Parent Cell Buf Keys Bound Low T E)as(Pf & Tf & Bf & Res & [Off|(i & Small & Go & Slot & Nd & Link)]).
* left;exists root;split;[exact Off|split;[exact Res|split;[apply Y36;exists hp,live,kinds;exact(conj Pf(or_intror Live))|exact Tf]]].
* right;set(next:=slot_address node i)in *;exists root,next,(theWord(memory t next));split;[exact Live|split;[exact Res|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End Qcqm.

Module QcUs.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QaNL Qdf QtR QaX Qfk.
Import QUO.
Import QabW.

Import QbfC.
Import Qcgl QbfF QaPL QL0 QcF Qcqi Qb1Z Qtq Q14 QwB.
Import Qcgm Qcgn.
Import Qcqm.
Theorem Yf9A {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->Yf9z start h hdr lower.
Proof.
intros M B Low s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp live kinds root slot node key len level ptr size At Go Res Sl N Cell Pool Table Root Node Parent Buf Keys Bound E Time.
assert(G:eval s Yff=Some(ValWord(n2w 1)))by(cbn[Yff Yyv eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yeq,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Yeq eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yeq(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(Yi95 start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size M B Site Pool Root Node N Sl Res Parent Cell Buf Keys Bound Low Table Row)as[(r & Off & R & Pr & Tt)|(pub & next & child & Vpub & Result & Slot & Sl0 & Ch & Nd & Link & On & P & T & KeyB)].
+ assert(Stop:eval u Yff=Some(ValWord(n2w 0)))by(cbn[Yff Yyv eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists r;auto.
+ assert(Next:reached QG.entry_call start(While Yff Yeq)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YdOW start u M B Next On)as(k & l & lev & floor & v & n & K & Lv & L & V & Size & Slice & Fit).
assert(Keep:forall name w,framed name Yeq=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybl name Yeq Fr _ _ _ Row I);exact H).
destruct Keys as(K0 & L0 & _ & V0 & S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as <-;rewrite L in LU;injection LU as <-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
exact(IH(clock u)ltac:(lia)u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd Link P T Vpub Ch Slot KeyB(conj K(conj L(conj Lv(conj V Size))))Fit E Time).
Qed.
End QcUs.

Module QcCO.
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
Import Qey QgE QfQ Qgy Qgm Qan QfM.
Import QamS Qav QaB QPi.
Import QfV QHX Qaj7 Qdf.
Import QcCw QcCz Qai.
Import QaRI QbM9 QaVU QbfE QOc QapS.
Import QboM QcCG QaqJ Q14 Q8n QaS.
Definition YgcD {F}(start:state 64 F)h hdr lower:=forall s t old,
reached QG.entry_call start YCc s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->
old<>n2w 0 ->memory s h=Word old ->Y03 s h ->
(theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3) ->
YaG(w2n hdr)(globals s) ->Ycw s hdr ->evaluate(YCc,s)=(None,t) ->lower<=clock t ->
path_replacement t h /\Ycw t hdr.
End QcCO.

Module QcUt.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0 QwB.
Import QOc Qagr Qae2.
Import QO8 QYC QadO QWH Qafs QaaK QagE.
Import QL0 Qad3 Qdr.
Import QahE QahQ QahD Qaha QagU Qag9 Qadu.
Import Qajn QAg QTn QOh.
Import Qakv QEE QaB Qaed.
Import Qamj QabW QagV QcJ.
Import Qaj8 QamG Qajo Q89 QaaZ Qjd.
Import Qak4 QaXH QbbQ Qwe QaUn Qq9 Qtq.
Import Qbjn Qa5e QJ2 Qol QaZJ.
Import QaPL QbbP QaNL Qdf QtR QaX Qfk.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import Q28.
Import QaqJ QUO.
Import Qaae Q8n QbfD Qb1Q.
Import Qcf6 QbWg Qbk2 Q14.
Import QcTV QcF.
Import Qb1Z QcCO.
Theorem YjhR {F}(start:state 64 F)h hdr lower:
mapped start ->YgcC start h hdr lower ->YgcD start h hdr lower.
Proof.
intros M Body s t node At H Old Nz Cell Own Tag Floor Table E Time;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YE6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(Ya3W s h Own)as(key & len & Pair & hp & out & dst & root & sec & live & kinds & Layout & Data & Upper).
destruct Layout as(Ptr & Hash & Idx & Room & Low & KLow & Above & (Root & Secure) & Blocks & Graph & Valid & Paths & High).
rewrite Cell in Root;injection Root as <-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as V;destruct Tag as[Tag|Tag];rewrite Tag in V;destruct(kinds node);try discriminate V;auto).
assert(Pool:YdT s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:YeN s h hp live kinds key len)by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr"))as[p|],(FLOOKUP(locals s)(strlit "vlen"))as[l|];try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn[List.map]in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;subst;clear H | H:list.LIST_REL _[]_ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn[snd]in H end.
destruct(Ye4 p ltac:(congruence))as(ptr & ->);destruct(Ye4 l ltac:(congruence))as(size & ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YnW entry key len(n2w 0)ptr size)by(unfold entry,YnW,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(YjhQ start entry z h hp live kinds node key len ptr size v hdr lower Body Visit N Pool In Nz Kind Buf Keys Table Run Time)as(r & -> & GraphRoot & Tab).
split;[|exact Tab];eapply(Yb51 _ h r);[| |exact GraphRoot];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End QcUt.

Module Qdkl.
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
Import Qey QgE QfQ Qgy Qgm Qan QfM.
Import QamS Qav QaB QPi.
Import QfV QHX Qaj7 Qdf.
Import QcCw QcCz Qai.
Import QaRI QbM9 QaVU QbfE QOc QapS.
Import QboM QcCG QaqJ Q8n QaS.
Import QcCO Qcgn QcUt Qb1Z QaPL QwB Q14 QL0 QaAa QkC QhB.
Definition Yi9P {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds node key len ptr size,
reached QG.entry_call start(While Yff Yeq)s ->Ya s(strlit "node")node ->
Ya s(strlit "result")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->
YdT s h hp live kinds ->live node ->node<>n2w 0 ->kinds node=extension_block ->YeN s h hp live kinds key len ->
YnW s key len(n2w 0)ptr size ->Ycw s hdr ->evaluate(While Yff Yeq,s)=(None,t) ->lower<=clock t ->
exists r,Ya t(strlit "result")r /\path_returned_root t h r /\Ycw t hdr.
End Qdkl.

Module Qdkm.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import QaNL Qdf QtR QaX Qfk.
Import QUO.
Import QabW.

Import QbfC.
Import Qcgl QbfF QaPL QL0 QcF Qcqi Qb1Z Qtq Q14 QwB.
Import QcUs QcCN Qcgn Qdkl.
Theorem Yi9O {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->Yi9P start h hdr lower.
Proof.
intros M B Low s t hp live kinds node key len ptr size At N Res Slot Go Pool In Nz Kind Buf Keys Table E Time.
assert(G:eval s Yff=Some(ValWord(n2w 1)))by(cbn[Yff Yyv eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yeq,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Yeq eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yeq(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(Yf9r start(dec_clock s)u h hp live kinds hdr(n2w 0)(n2w 0)node key len(n2w 0)ptr size M B Site Pool In Kind Nz N Slot Res(or_introl eq_refl)(or_introl eq_refl)Buf Keys(N.le_0_l _)Low Table Row)as[(r & Off & R & Ready & Tab)|(pub & Member & R & P & T & KeyB & On & Sl & Nd & Ch)].
+ assert(Stop:eval u Yff=Some(ValWord(n2w 0)))by(cbn[Yff Yyv eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists r;auto.
+ assert(Next:reached QG.entry_call start(While Yff Yeq)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YdOW start u M B Next On)as(k & l & lev & floor & v & n & K & Lv & L & V & Size & Slice & Fit).
assert(Keep:forall name w,framed name Yeq=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybl name Yeq Fr _ _ _ Row I);exact H).
destruct Keys as(K0 & L0 & _ & V0 & S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as <-;rewrite L in LU;injection LU as <-.
set(slot:=(node+n2w 48)%w)in *;set(child:=theWord(memory u slot))in *.
apply(Yf9A start h hdr lower M B Low u t hp live kinds pub slot child k l lev v n Next On R Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact Member|exact Ch|exists node;split;[exact In|left;auto]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
Qed.
End Qdkm.

Module Qa3Z.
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
Import Qey QgE QfQ Qgy Qgm Qan QfM.
Import QamS Qav QaB QPi.
Import QfV QHX Qaj7 Qdf.
Import QcCw QcCz Qai.
Import QaRI QbM9 QaVU QbfE QOc QapS.
Import QboM QcCG QaqJ Q14 Q8n QaS.
Import Qdkm QcUs Qcgn QcUt QcCO Qb1Z QaPL QL0.
Theorem YeBK {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YdcI start h hdr lower.
Proof.
intros M B Low Prior Saved.
assert(Ins:YgcD start h hdr lower).
{ apply(YjhR start h hdr lower M).
intros s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz[Kind|Kind]Buf Args T Loop Bound.
- exact(Yi9O start h hdr lower M B Low s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz Kind Buf Args T Loop Bound).
- exact(Yi9k start s t h hp live kinds hdr node key len(n2w 0)ptr size lower M B Low(Yf9A start h hdr lower M B Low)Hit Go Slot N P T In Kind Nz Buf Args(N.le_0_l _)Loop Bound). }
intros del s t old;destruct del;cbv zeta;intros Hit H N Nz Cell Graph Tag Alloc Tab E Time.
- exact(YkYP start s t h old hdr lower M B Prior Saved Hit H N Graph Cell Low Tab E Time).
- apply(Ins s t old Hit H N Nz Cell Graph);tauto.
Qed.
Theorem YdAL input ctxt s0 k head t hdr h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n hdr<=w2n h ->
reached QG.entry_call start Yur head ->YayV head hdr h ->
evaluate(Yur,head)=(None,t) ->lower<=clock t ->YayV t hdr h.
Proof.
intros D start Prior Saved Low Hit Inv E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exact(Ylyn input ctxt s0 k head t hdr h lower D Prior Saved(YeBK start h hdr lower M(Yad _ _ _ D)Low Prior Saved)Low Hit Inv E Time).
Qed.
End Qa3Z.

Module QbmU.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import Qav QlM.
Theorem Yf9h {F}(s t:state 64 F)mark ret:
code s=Yi ->Yo s mark ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->Yo t mark.
Proof.
intros C Hp E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & _ & Look & Run & Tail & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 Look)as ->.
destruct(Yly(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(av & body & ps & sh & h & fin & end_ & _ & _ & New & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & final & _ & Phase & ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in * end.
assert(Mk:Ya head(strlit "mark")mark)by(unfold head,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq Yur index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Yur,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(YfQ Yur eq_refl _ _ _ Loop)as Bad;contradiction. }
assert(Mp:Ya post(strlit "mark")mark)by(unfold Ya;rewrite(Ybl(strlit "mark")Yur eq_refl head post None Loop Logic.I);exact Mk).
destruct(YaB(Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ post final ret eq_refl Phase)as(after & Root & Rest).
destruct(YaB(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ after final ret eq_refl Rest)as(released & Release & End).
assert(Ma:Ya after(strlit "mark")mark)by(unfold Ya;rewrite(Yhv _ _ _ _ Root);exact Mp).
assert(Ca:code after=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Root),(evaluate_code_invariant _ _ _ _ Loop);change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact C).
destruct(Yabp after released mark Ca Ma Release)as(_ & _ & Gr).
destruct(Yly released final(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
change(Yo released mark);unfold Yo;rewrite Gr,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yb05 {F}(s t:state 64 F)args low:
code s=Yi ->YaG low(globals s) ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")args,s)=(None,t) ->YaG low(globals t).
Proof.
intros C(mark & Hp & B)E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & _ & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->;exists mark;split;[exact(Yf9h(set_locals ls(dec_clock s))mid mark rv C Hp Body)|exact B].
Qed.
End QbmU.

Module QboO.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Theorem Yhh2 input ctxt s0 k s t hdr dst lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->YdAf start h hdr en) ->
YaG(w2n hdr)(globals s) ->Ycw s hdr ->Ya s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycw t hdr.
Proof.
intros D start At Prior Saved Fill(mark & Hp & Low & Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & X & Site & Tail & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 Look)as ->.
destruct(Yly(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Yry _ _ _ _ _ _ _ _ _ _ Site Tail)as(av & body & ps & sh & h & fin & end_ & A & L & Ent & New & _ & Init & Body & ->).
cbn in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YaXg inside fin mark _ _ h C Hp Fit R S New)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(Yb7H start u M B Init)as(h & Key & Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as <-.
assert(Tu:Ycw u hdr).
{ apply(Yqm s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v & final & Read & _ & To & Phase & ->).
set(head:=set_var(strlit "i")v u)in *.
change(evaluate(Seq Yur index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Yur,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(YfQ Yur eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YayV head hdr mark).
{ split;[exact(YbYk u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(Head:reached QG.entry_call start Yur head)by(eapply reached_child;[exact To|apply seq_left_run]).
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(YdAL input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph & Tpost & Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
apply(YlyC start post final mark hdr dst mark ret lower M B Low(Fill mark Low)Post Graph Handle);try assumption.
- unfold Ya;rewrite(Ybl(strlit "out")Yur eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybl(strlit "mark")Yur eq_refl head post None Loop Logic.I);exact Mark.
Qed.
End QboO.

Module QgO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.

Import QfM QnH.
Import Qgm Qbk3 QaM QfV QfQ QdB Qab.
Definition YddA(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "txr" /\ f=strlit "alloc")|_=>false end.
Definition Yfgb:=match prefix_target YddA[]byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition tx_root_allocation:=DecCall(strlit "txr")One(strlit "alloc")[panLang.Const(n2w 32)]Yfgb.
Definition YaMk(p:prog 64):=match p with Seq(panLang.Call _ f[_;_;Var Local k])_=>bool_decide(f=strlit "build_mpt_indexed" /\ k=strlit "txr")|_=>false end.
Example tx_root_steps:prefix_target YddA[]byte_tail=Some tx_root_allocation /\
prefix_target YaMk[strlit "txr"]Yfgb=Some indexed_transactions /\
forallb(YaE YddA writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yi2L {F}(s t:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yy ->
evaluate(YfU,s)=(Some(panSem.Return ret),t) ->
exists pre last dst,reached YfU s indexed_transactions pre /\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(strlit "txr")dst /\
w2n hdr<=w2n dst /\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run;destruct tx_root_steps as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first & lastb & Rb & _ & Byte).
destruct(Y9I _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached YfU s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:YaG(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(Ym0 YfU s(w2n hdr) (proj1 M)_ YddA Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaT _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(YaQF s entry z YfU(strlit "txr")Yfgb 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound & fin & Site & Mb & L & _ & _ & Room & Limit & Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre & last & Next & Slots & End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
End QgO.

Module Qfs.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qbz QbB Qax QN QT Q0w Qbi.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_spine(p:prog 64):bool:=
if mark p then match p with Seq a b=>excludes_site mark allowed a &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_spine b
|Dec _ _ _ b=>checked_spine b|DecCall _ _ f _ b=>allowed f &&checked_spine b|_=>false end.
Hypothesis closed:forallb(YaE mark allowed)(functions guestAst)=true.
Lemma YSE {F} p:checked_spine p=true ->forall(s t:state 64 F)goal,
code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(Ye5 _ _ _ _ C Edge)as Cu;
cbn[checked_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso;
first[pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence|pose proof(YaT mark allowed closed _ _ _ _ Cu R Tail);congruence].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem Yble {F} p(s u v:state 64 F)goal:checked_spine p=true ->code s=Yi ->mark goal=true ->
reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply YdlM;[exact(YSE p Q s u goal C A Mark)|exact(YSE p Q s v goal C B Mark)].
Qed.
End Spine.
End Qfs.

Module Qgo.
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
Import Qey QgE QfQ Qgy Qgm Qan QfM.
Import QgO Qfs.
Definition Yane f:=negb(bool_decide(f=strlit "payload_header" \/ f=strlit "run_attempt" \/ f=strlit "verify_stateless_new_payload" \/ f=strlit "main" \/ f=strlit "attempt_l1" \/ f=strlit "attempt_l2" \/ f=strlit "attempt_l3" \/ f=strlit "attempt_l4" \/ f=strlit "attempt_l5" \/ f=strlit "attempt_l6" \/ f=strlit "attempt_l7")).
Example header_trie_single_site:
forallb(YaE YaMk Yane)(functions guestAst)=true /\
checked_spine YaMk Yane YfU=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yd2r {F}(s t pre:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yy ->
evaluate(YfU,s)=(Some(panSem.Return ret),t) ->reached YfU s indexed_transactions pre ->
exists dst,Ya pre(strlit "txr")dst /\w2n hdr<=w2n dst /\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run At.
destruct(Yi2L s t hdr ret M H Cap Run)as(p & last & dst & Site & _ & Facts).
assert(U:p=pre)by(eapply(Yble YaMk Yane(proj1 header_trie_single_site)YfU s p pre indexed_transactions(proj2 header_trie_single_site) (proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qgo.

Module QbWl.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import Qae Qat.
Definition Yfi9:exp 64:=Op asm.Add[Panop Mul[Var Local(strlit "nwd");panLang.Const(n2w 16)];panLang.Const(n2w 16)].
Definition Yead:=Call(Some(Some(Global,strlit "wd_rlp_slices"),None))(strlit "alloc")[Yfi9].
Theorem YhpP {F}(s t:state 64 F)hp n:
code s=Yi ->Yo s hp ->Ya s(strlit "nwd")n ->evaluate(Yead,s)=(None,t) ->
let bytes:=((n*n2w 16)+n2w 16)%w in let next:=Yaa hp bytes in
globals t=(globals s |+ (strlit "heap_ptr",ValWord next)) |+ (strlit "wd_rlp_slices",ValWord hp) /\
locals t=locals s /\memory t=memory s /\w2n next<=w2n Yy /\(w2n hp<=w2n Yy ->w2n hp+w2n bytes<=w2n next).
Proof.
intros C Hp N E;cbn zeta.
assert(A:eval s Yfi9=Some(ValWord((n*n2w 16)+n2w 16)%w)).
{ unfold Yfi9;cbn[eval extra.OPT_MMAP];rewrite N;reflexivity. }
unfold Yead in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Bytes:Ya entry(strlit "n")((n*n2w 16)+n2w 16)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK entry z _ _ C Bytes B)as(base & At & Room & Lim & -> & Mem & G).
change(Yo s base)in At;unfold Yo in Hp,At;rewrite Hp in At;injection At as <-.
split;[change((globals z |+ (strlit "wd_rlp_slices",ValWord hp))=(globals s |+ (strlit "heap_ptr",ValWord(Yaa hp((n*n2w 16)+n2w 16)%w))) |+ (strlit "wd_rlp_slices",ValWord hp));rewrite G;reflexivity|split;[reflexivity|split;[exact Mem|auto]]].
Qed.
End QbWl.

Module QaNP.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import Qae Qat.
Import QcJ QbWl.
Definition YcFE:=match Yv8 with Dec _ _ _(Seq _(Dec _ _ _ q))=>q|_=>panLang.Skip end.
Definition YaeR:=match YcFE with Seq p _=>p|_=>panLang.Skip end.
Definition YKl:=match YcFE with Seq _ q=>q|_=>panLang.Skip end.
Theorem YgMn {F}(s t:state 64 F)hdr dst ret:
mapped s ->YaG(w2n hdr)(globals s) ->Ya s(strlit "wr")dst ->
evaluate(Yv8,s)=(Some(panSem.Return ret),t) ->
exists n base next head last,reached Yv8 s YcFE head /\evaluate(YcFE,head)=(Some(panSem.Return ret),last) /\
eval s(YkL(strlit "pl")56)=Some(ValWord n) /\Ya head(strlit "i")(n2w 0) /\Ya head(strlit "nwd")n /\Ya head(strlit "wr")dst /\
FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\Yo head next /\
w2n hdr<=w2n base /\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next /\w2n next<=w2n Yy /\
memory head=memory s /\(Ycw s hdr ->Ycw head hdr).
Proof.
intros M(base & Hp & Low & Cap)Dest E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(v & z & Read & _ & Site & Body & ->).
destruct(Yhm _ _ _ Read)as(n & ->).
set(en:=set_var(strlit "nwd")(ValWord n)s)in *.
destruct(YaB Yead _ en z ret eq_refl Body)as(u & Alloc & Tail).
assert(N:Ya en(strlit "nwd")n)by reflexivity.
destruct(YhpP en u base n(proj1 M)Hp N Alloc)as(Gu & Lu & Mem & Limit & Room).
set(next:=Yaa base((n*n2w 16)+n2w 16)%w)in *.
lazymatch type of Tail with evaluate(?p,_)=_=>assert(At:reached Yv8 s p u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Alloc])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At Tail)as(i & last & [= <-] & _ & Hit & Run & ->).
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
exists n,base,next,head,last;refine(conj Hit(conj Run(conj Read(conj eq_refl(conj _(conj _(conj _(conj _(conj Low(conj(Room Cap) (conj Limit _))))))))))).
- unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N.
- unfold head,en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dest.
- change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(Yo u next);unfold Yo;rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- split;[exact Mem|].
intro T;apply(Yqm s head hdr hdr T(N.le_refl _));[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ _;change(memory u a=memory s a);rewrite Mem;reflexivity].
Qed.

Theorem YktZ {F}(s t:state 64 F)hdr dst ret:
mapped s ->YaG(w2n hdr)(globals s) ->Ya s(strlit "wr")dst ->
evaluate(Yv8,s)=(Some(panSem.Return ret),t) ->
exists n base next head last,reached Yv8 s YcFE head /\evaluate(YcFE,head)=(Some(panSem.Return ret),last) /\
eval s(YkL(strlit "pl")56)=Some(ValWord n) /\Ya head(strlit "i")(n2w 0) /\Ya head(strlit "nwd")n /\Ya head(strlit "wr")dst /\
FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\Yo head next /\
w2n hdr<=w2n base /\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next /\w2n next<=w2n Yy /\
(Ycw s hdr ->Ycw head hdr).
Proof.
intros M Floor D E;destruct(YgMn s t hdr dst ret M Floor D E)
as(n & base & next & head & last & Hit & Run & Read & I0 & Count & W & Slots & Hp & Lo & Size & Cap & _ & Tab).
exists n,base,next,head,last;repeat first[assumption|split].
Qed.
End QaNP.

Module Qb8v.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Lemma YiAs {F}(s t:state 64 F)array count out dst hdr:
mapped s ->YaG(w2n hdr)(globals s) ->Ycw s hdr ->
eval s count=Some(ValWord(n2w 0)) ->eval s out=Some(ValWord dst) ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")[array;count;out],s)=(None,t) ->Ycw t hdr.
Proof.
intros M(mark & Hp & Low & Fit)Tab N O Dlow Dfit E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,O in Args;destruct(eval s array);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Nz:Ya en(strlit "n")(n2w 0))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(D:Ya en(strlit "out")dst)by reflexivity.
destruct(YfS4 en mid mark dst rv M Hp Fit Nz D Dfit Body)as(_ & Globals & Older).
apply(Yqm en mid hdr hdr Tab(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros;apply Older;lia].
Qed.
End Qb8v.

Module Qgu.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import Qae Qat.
Import QcJ QbWl.
Import QaNP Qb8v.
Definition YaEZ:=match YaeR with While _ row=>row|_=>panLang.Skip end.
Definition YI2:=match YKl with Seq _ p=>p|_=>panLang.Skip end.
End Qgu.

Module QbNd.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgu QaJ QaF QaY.
Definition Ykku := match YaEZ with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem Ykkv {F}(s t:state 64 F)base i buf size:
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->
Ya s(strlit "i")i -> FLOOKUP(locals s)(strlit "e")=Some(panSem.RStruct[ValWord buf;ValWord size]) ->
evaluate(Ykku,s)=(None,t) ->
let slot:=(base+i*n2w 16)%w in
locals t=locals s |+ (strlit "i",ValWord(i+n2w 1)%w) /\ globals t=globals s /\
memory t slot=Word buf /\ memory t(slot+n2w 8)%w=Word size /\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base I Pair Run;cbn zeta.
destruct(Ya3 _ _ _ _ Run)as(u & A & Rest).
destruct(Ya3 _ _ _ _ Rest)as(v & B & Adv).
destruct(Ybi _ _ _ _ A)as(Lu & Gu).
destruct(Ybi _ _ _ _ B)as(Lv & Gv).
set(slot:=(base+i*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de ?val,s)=_ =>
assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity);
assert(V:eval s val=Some(ValWord buf))by(cbn[eval];rewrite Pair;reflexivity)end.
destruct(YbE _ _ _ _ _ _ D V A)as(_ & Wa & Fa).
lazymatch type of B with evaluate(Store ?de ?val,u)=_ =>
assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Gu,Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity);
assert(V':eval u val=Some(ValWord size))by(cbn[eval];rewrite Lu,Pair;reflexivity)end.
destruct(YbE _ _ _ _ _ _ D' V' B)as(_ & Wb & Fb).
assert(Ne:slot<>(slot+n2w 8)%w).
{ intro Eq;apply(f_equal(fun x=>(x-slot)%w))in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate. }
destruct(YcU _ _ _ _ Adv)as(val & Inc & ->).
cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,I in Inc;injection Inc as <-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End QbNd.

Module QcUu.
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
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qb76 Qa6o Qm0 QbL Qaeb QnR QfI.
Theorem Ygn2 {F} (s t:state 64 F)payload tail ret:
mapped s ->Ya s(strlit "payload")payload ->evaluate(DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"]tail,s)=(Some(panSem.Return ret),t) ->
exists entry fin:state 64 F,evaluate(tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\ globals t=globals fin /\
locals entry=locals s |+ (strlit "hl",ValWord(n2w(Yj4 payload))) /\mapped entry /\
globals entry=globals s /\memory entry=memory s /\be entry=be s.
Proof.
intros Map Pay E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & rv & z & fin & A & L & Measure & Run & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Pay in A;injection A as <-;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn L)as(w & [= <-] & Arg & ->).
assert(Pure:@Y1L F(Yh guestFn_rlp_list_header_len)).
{ apply(YRz(arithmetic_function 4) (YsA 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals ls(dec_clock s))z _(proj1 Map)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YcPH(set_locals ls(dec_clock s))z payload rv(proj1 Map)Arg Measure)as ->.
pose proof(YP _ _ _ _ Measure Map)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(D & _ & BE & _).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]]];auto.
Qed.
End QcUu.

Module Qdkn.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Definition finish_list_tail :=
match Yh guestFn_rlp_finish_list with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Theorem YiLa {F}(s t:state 64 F)dst n ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "hl")(n2w 1) ->
Ya s(strlit "payload")(n2w n) ->n<=48 ->w2n dst+64<dimword 64 ->
evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+n)) /\globals t=globals s /\YdA s t(w2n dst)64.
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaB copy _ _ _ _ eq_refl E)as(u & Copy & R).
destruct(YaB header _ _ _ _ eq_refl R)as(v & Header & End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w 1)%w))by
(unfold finish_copy_dst;cbn[eval OPT_MMAP loc];rewrite D,H;reflexivity).
assert(Pos:w2n(dst+n2w 1)%w=w2n dst+1)by(apply Yq;lia).
destruct(QfZ.copy_call_range s u finish_copy_dst finish_copy_source(loc "payload")_ n(proj1 M)A P
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as(Lu & W).
assert(Gu:globals u=globals s)by(exact(globals_check_sound _ YzT copy eq_refl s u _(proj1 M)Copy)).
pose proof(YP _ _ _ _ Copy M)as Mu.
destruct(YbI _ _ _ _ _ Header Logic.I)as(vs & pc & ls & rt & val & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Lu,D,P in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_ =>
destruct(Ybx2 entry z dst val(proj1 Mu)eq_refl ltac:(lia)Call)as(k & K & _ & Gz & Z)end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(1+n)))).
{ cbn[eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64(n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(Yly _ _ _ _ _ Rv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by(cbn[set_locals dec_clock]in *;lia);apply W;lia]].
Qed.
End Qdkn.

Module Qdko.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcUu Qdkn QaX Qaeb.
Theorem YiLz {F}(s t:state 64 F)dst n ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_end")(dst+n2w(9+n))%w ->
n<=48 ->w2n dst+64<dimword 64 ->evaluate(Yh guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+n)) /\globals t=globals s /\YdA s t(w2n dst)64.
Proof.
intros M D P Bound Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & V & E & ->).
cbn[eval OPT_MMAP]in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v)in V.
rewrite <-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as <-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s)in E.
assert(Pay:Ya st(strlit "payload")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ygn2 st z(n2w n)finish_list_tail ret M Pay E)
as(entry & fin & Tail & Mem & Gl & L & Me & Ge & We & _).
assert(W:Yj4(n2w n)=1).
{ unfold Yj4;cbn[asm.word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 55:word 64))with 55;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(55 <? n)eqn:C;[apply N.ltb_lt in C;lia|reflexivity]. }
rewrite W in L.
assert(Ds:Ya entry(strlit "dst")dst)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:Ya entry(strlit "hl")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:Ya entry(strlit "payload")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(YiLa entry fin dst n ret Me Ds H Pn Bound Fit Tail)as(R & G & Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End Qdko.

Module Qdkp.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yfjn :=
match Yh guestFn_encode_withdrawal_rlp with
| DecCall _ _ _ _(Dec _ _ _ rest) => rest | _ => Skip end.
Definition Yfjo :=
match Yfjn with
| DecCall _ _ _[_;v]_ => v | _ => Const(n2w 0)end.

Theorem YlOm {F} (s t:state 64 F)buf ret:
mapped s -> Ya s(strlit "buf")buf ->
Ya s(strlit "p")(buf+n2w 9)%w -> w2n buf+180<dimword 64 ->
evaluate(Yfjn,s)=(Some(panSem.Return ret),t) ->
exists u fin n,evaluate(Yfjk,u)=(Some(panSem.Return ret),fin) /\
mapped u /\ Ya u(strlit "buf")buf /\ 24<=n<=48 /\
Ya u(strlit "p")(buf+n2w(9+n))%w /\ globals u=globals s /\
YdA s u(w2n buf+9)n /\ memory t=memory fin /\globals t=globals fin.
Proof.
intros M Buf P Fit E;set(p:=(buf+n2w 9)%w)in *.
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yq;lia).
change(evaluate(DecCall(strlit "w")One(strlit "rlp_encode_word")[loc "p";Yfjo]
(Seq cursor_advance Yd5q),s)=(Some(panSem.Return ret),t))in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Tail & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s Yfjo)as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
destruct(Yfj1 Yfjo s v eq_refl V)as(w & ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_ =>
destruct(YaZw entry z p w val(proj1 M)eq_refl eq_refl ltac:(lia)Call)as(k & K & -> & G & Mem)end.
destruct(YaB cursor_advance _ _ _ _ eq_refl Tail)as(next & Adv & Rest).
destruct(YaS8 _ _ _ _ _ P Adv)as(Pn & Gn & Mn).
assert(Mnxt:mapped next)by(eapply YP;[exact Adv|exact(YP _ _ _ _ Call M)]).
assert(Bn:Ya next(strlit "buf")buf).
{ destruct(YcU _ _ _ _ Adv)as(v & A & ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(Pos':w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
destruct(YlOs next fin _ ret Mnxt Pn ltac:(lia)Rest)
as(u & j & Finish & Mu & Bu & J & Pu & Gu & Wu).
exists u,fin,(k+j);split;[exact Finish|split;[exact Mu|split;[unfold Ya in *;rewrite Bu;exact Bn|split;[lia|split]]]].
- unfold p in Pu;rewrite <- !word_add_n2w,!WORD_ADD_ASSOC;exact Pu.
- split;[change(globals z=globals s)in G;congruence|split;[|split;reflexivity]].
intros a H;rewrite Wu by lia;rewrite Mn;apply Mem;lia.
Qed.
End Qdkp.

Module QaGs.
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
Import QN QQ Qat Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yber {F}(s t:state 64 F)key e tail n hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
Yo b(Yaa hp(n2w n)) /\w2n hp+n<=w2n(Yaa hp(n2w n)) /\w2n(Yaa hp(n2w n))<=w2n Yy /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\globals t=globals fin /\globals b=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w n))).
Proof.
intros M H Fit Small V E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z(n2w n)val(proj1 M)eq_refl Call)as(p & Hp & Room & Limit & -> & Mem & Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YP _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body(conj eq_refl(conj eq_refl Gl))))).
Qed.
End QaGs.

Module Qdkq.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdkp QXD QaGs QaX Qae QbL Qad.
Definition YlNp :=
match Yh guestFn_encode_withdrawal_rlp with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YhBx {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->
exists u fin n,evaluate(Yfjk,u)=(Some(panSem.Return ret),fin) /\
mapped u /\ Ya u(strlit "buf")hp /\ 24<=n<=48 /\ Ya u(strlit "p")(hp+n2w(9+n))%w /\
Yo u(Yaa hp(n2w 64)) /\ w2n hp+64<=w2n(Yaa hp(n2w 64)) /\
w2n(Yaa hp(n2w 64))<=w2n Yy /\ YdA s u(w2n hp+9)n /\ memory t=memory fin /\globals t=globals fin /\globals u=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 64))).
Proof.
intros M Hp Bound E.
destruct(Yber s t(strlit "buf") (Const(n2w 64))YlNp 64 hp ret M Hp Bound
ltac:(vm_compute;reflexivity)eq_refl E)as(b & out & Mb & Lb & Mem & Hb & Room & Limit & Body & Mt & Gt & Gb).
assert(Buf:Ya b(strlit "buf")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(Dec(strlit "p")One(Op asm.Add[loc "buf";Const(n2w 9)])Yfjn,b)=(Some(panSem.Return ret),out))in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & z & V & Run & ->).
cbn[eval OPT_MMAP]in V;rewrite Buf in V;injection V as <-.
set(entry:=set_var _ _ b)in Run.
assert(Be:Ya entry(strlit "buf")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Pe:Ya entry(strlit "p")(hp+n2w 9)%w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YlOm entry z hp ret Mb Be Pe ltac:(change(w2n Yy)with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia)Run)
as(u & fin & n & End & Mu & Bu & Nn & Pu & Gu & Frame & Last & Scope).
exists u,fin,n;split;[exact End|split;[exact Mu|split;[exact Bu|split;[exact Nn|split;[exact Pu|split]]]]].
- unfold Yo;rewrite Gu;exact Hb.
- split;[exact Room|split;[exact Limit|split;[intros a H;rewrite Frame by exact H;exact(f_equal(fun m=>m a)Mem)|split;[exact(eq_trans Mt Last)|split;[exact(eq_trans Gt Scope)|exact(eq_trans Gu Gb)]]]]].
Qed.
End Qdkq.

Module QbNe.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdko Qdkq QXD Qae Qad.
Theorem YgXm {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->
exists size,25<=size<=49 /\ret=panSem.RStruct[ValWord hp;ValWord(n2w size)] /\
w2n hp+64<=w2n(Yaa hp(n2w 64)) /\w2n(Yaa hp(n2w 64))<=w2n Yy /\
globals t=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 64))) /\ YdA s t(w2n hp)64.
Proof.
intros M Hp Fit Run.
destruct(YhBx s t hp ret M Hp Fit Run)
as(u & fin & n & End & Mu & Buf & Nn & P & Hu & Room & Limit & Frame & Mem & Gt & Gu).
destruct(Ya8 _ _ _ _ _ _ _ _ End)
as(vs & pc & ls & sh & value & z & last & Args & Look & Compact & Ret & ->).
change(OPT_MMAP(eval u)[loc "buf";loc "p"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Buf,P in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Compact with evaluate(_,?entry)=_ =>
destruct(YiLz entry z hp n value Mu eq_refl eq_refl ltac:(lia)
ltac:(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Compact)as(-> & G & Out)end.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval OPT_MMAP set_var set_locals locals]in Ret;
rewrite !FLOOKUP_UPDATE in Ret;cbn in Ret;rewrite Buf in Ret;injection Ret as <- <-.
exists(1+n);split;[lia|split;[reflexivity|split;[exact Room|split;[exact Limit|split;[exact(eq_trans Gt(eq_trans G Gu))|]]]]].
intros a Outside;rewrite Mem;change(memory z a=memory s a);rewrite Out by exact Outside;apply Frame;lia.
Qed.
End QbNe.

Module QcUv.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgu QbNd QbNe Qad Qae Qam QaC QaP.
Theorem Yhp3 {F}(s t:state 64 F)hp base i:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")i ->
evaluate(YaEZ,s)=(None,t) ->
let slot:=(base+i*n2w 16)%w in let next:=Yaa hp(n2w 64)in
exists size,25<=size<=49 /\globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\
w2n hp+64<=w2n next /\w2n next<=w2n Yy /\Ya t(strlit "i")(i+n2w 1)%w /\
memory t slot=Word hp /\memory t(slot+n2w 8)%w=Word(n2w size) /\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr I E;cbn zeta.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & u & Args & Look & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_ =>
destruct(YgXm en z hp val M H Cap Call)as(size & B & -> & Room & Limit & G & W)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Gr:FLOOKUP(globals entry)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Ir:Ya entry(strlit "i")i)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
destruct(Ykkv entry u base i hp(n2w size)Gr Ir eq_refl Body)as(Lu & Gu & Wa & Wb & Keep).
exists size;split;[exact B|split;[exact(eq_trans Gu G)|split;[exact Room|split;[exact Limit|split]]]].
- apply YcI;[discriminate|unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity].
- split;[exact Wa|split;[exact Wb|intros a Low X Y;exact(eq_trans(Keep a X Y)(W a(or_introl Low)))]].
Qed.
End QcUv.

Module Qal2.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgu QbNd QbNe Qad Qae Qam QaC QaP.

Import QcUv.
Definition Yazq(base:word 64)(i:N):=(base+n2w(i*16))%w.
Definition YbmG {F}(s:state 64 F)(base:word 64)(n filled top:N):=
forall k,k<filled ->exists buf size,
w2n base+n*16<=w2n buf /\ w2n buf+64<=top /\ 25<=size<=49 /\
memory s(Yazq base k)=Word buf /\memory s(Yazq base k+n2w 8)%w=Word(n2w size).

Lemma YcFI(base:word 64)n k:
k<n ->w2n base+n*16<dimword 64 ->
w2n(Yazq base k)=w2n base+k*16 /\w2n(Yazq base k+n2w 8)%w=w2n base+k*16+8.
Proof.
intros K Fit;assert(P:w2n(Yazq base k)=w2n base+k*16)by(apply Yq;lia).
split;[exact P|rewrite Yq by lia;lia].
Qed.

Theorem YlOq {F}(s t:state 64 F)hp base j n:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n base+n*16<=w2n hp ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->j<n ->
YbmG s base n j(w2n hp) ->evaluate(YaEZ,s)=(None,t) ->
let next:=Yaa hp(n2w 64)in
YbmG t base n(j+1)(w2n next) /\globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\
w2n hp+64<=w2n next /\w2n next<=w2n Yy /\Ya t(strlit "i")(n2w(j+1)) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M H Cap Room Ar I Lt Prior Run;cbn zeta.
destruct(Yhp3 s t hp base(n2w j)M H Cap Ar I Run)
as(size & B & G & Grow & Limit & It & Wa & Wb & Keep).
rewrite word_add_n2w in It;rewrite word_mul_n2w in Wa,Wb,Keep.
fold(Yazq base j)in Wa,Wb,Keep.
assert(Fit:w2n base+n*16<dimword 64)by(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(YcFI base n j Lt Fit)as(P & Q).
split.
- intros k K;destruct(N.eq_dec k j)as[->|Diff].
+ exists hp,size;auto.
+ assert(Kj:k<j)by lia;destruct(Prior k Kj)as(buf & len & Lo & Hi & Width & A & D).
destruct(YcFI base n k ltac:(lia)Fit)as(X & Y).
exists buf,len;split;[exact Lo|split;[lia|split;[exact Width|]]].
split;[rewrite Keep;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|
rewrite Keep;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[exact G|split;[exact Grow|split;[exact Limit|split;[exact It|]]]].
intros a Low;apply Keep;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End Qal2.

Module Qanw.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcTR QcCt Qb8k Qa6B Qal2 Qae Qad.
Definition Y8Q {F}(s:state 64 F)(base:word 64)(filled top:N):=
forall k,k<filled ->exists buf size,w2n base+80<=w2n buf /\ 1<=w2n size /\w2n buf+w2n size<=top /\
memory s(Yazq base k)=Word buf /\memory s(Yazq base k+n2w 8)%w=Word size.
Theorem YkJb {F}(s t:state 64 F)base hp n:
mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->n<5 ->
Yo s hp ->w2n hp<=w2n Yy ->w2n base+80<=w2n hp ->Y8Q s base n(w2n hp) ->
evaluate(Ya8l,s)=(None,t) ->
exists next count,n<=count<=n+1 /\Ya t(strlit "n")(n2w count) /\Y8Q t base count(w2n next) /\
Yo t next /\w2n hp<=w2n next<=w2n Yy /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M Arr Nn Count H Cap Room Prefix Run.
destruct(YkJa s t base(n2w n)M Arr Nn Run)as(b & v & Mb & Mem & G & Ab & Nb & If & Mt & Gt & Transfer).
destruct(YpI _ _ _ _ If)as[(w & _ & _ & Blob)| ->].
2:{ exists hp,n;split;[lia|split;[exact(Transfer _ Nb)|split;[unfold Y8Q;rewrite Mt,Mem;exact Prefix|]]].
split;[unfold Yo;rewrite Gt,G;exact H|split;[lia|rewrite Gt,G,Mt,Mem;auto]]. }
assert(Hb:Yo b hp)by(unfold Yo;rewrite G;exact H).
destruct(YhwE b v hp base(n2w n)Mb Hb Cap Ab Nb Blob)as(len & next & Size & Limit & Gv & Nv & Wa & Wb & Keep).
rewrite word_add_n2w in Nv;rewrite word_mul_n2w in Wa,Wb,Keep;fold(Yazq base n)in Wa,Wb,Keep.
assert(Fit:w2n base+5*16<dimword 64)by(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(YcFI base 5 n Count Fit)as(P & Q).
exists next,(n+1);split;[lia|split;[exact(Transfer _ Nv)|split]].
- intros k K;rewrite Mt;destruct(N.eq_dec k n)as[->|Diff].
+ exists hp,(len+n2w 1)%w;assert(S:w2n(len+n2w 1)%w=w2n len+1)by(apply Yq;change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
split;[exact Room|split;[lia|split;[lia|auto]]].
+ destruct(Prefix k ltac:(lia))as(ptr & sz & Lo & One & End & A & D).
destruct(YcFI base 5 k ltac:(lia)Fit)as(X & Y).
exists ptr,sz;split;[exact Lo|split;[exact One|split;[lia|]]].
split;[rewrite Keep,Mem;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|
rewrite Keep,Mem;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[unfold Yo;rewrite Gt,Gv,FLOOKUP_UPDATE;reflexivity|split;[lia|split]].
+ intros key K;rewrite Gt,Gv,FLOOKUP_UPDATE,G;destruct(decide _);congruence || reflexivity.
+ intros a L;rewrite Mt,Keep,Mem;[reflexivity|lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End Qanw.

Module Qcgr.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqR QaL Qee QbkU Qik Qcv.
Definition Ye7s:list N:=[0;8;16;24;32;40;48;56].
Definition Ye7r(block:bool):=Yh(if block then guestFn_sha256_block else guestFn_sha256_state_init).
Example sha_state_checked block:YaSS(strlit "stp")Ye7s(Ye7r block)=true /\
Qik.globals_check no_reads(Ye7r block)=true.
Proof. destruct block;vm_compute;auto. Qed.
Example sha_be32_checked:byte_output_check(strlit "p")4(Yh guestFn_st_be32)=true /\
Qik.globals_check no_reads(Yh guestFn_st_be32)=true.
Proof. vm_compute;auto. Qed.
Lemma Yg6i {F} block(s t:state 64 F)ptr ret:
code s=Yi ->Ya s(strlit "stp")ptr ->w2n ptr+64<=dimword 64 ->
evaluate(Ye7r block,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\YdA s t(w2n ptr)64.
Proof.
intros C P Fit E;destruct(sha_state_checked block)as(W & G).
split;[exact(Qik.globals_check_sound no_reads(fun f(H:no_reads f=true)=>False_rect _ ltac:(discriminate))_ G s t _ C E)|].
intros a Sep;assert(Avoid:forall i,In i Ye7s ->a<>(ptr+n2w i)%w).
{ intros off Inside Eq;assert(B:off<=56)by(unfold Ye7s in Inside;cbn in Inside;intuition lia).
subst a;rewrite Yq in Sep by lia;lia. }
exact(proj2(YaId _ _ _ W s t _ ptr a P Avoid(or_intror(ex_intro _ _ eq_refl))E)).
Qed.


Lemma Ylan {F}(s t:state 64 F)ptr r:
code s=Yi ->Ya s(strlit "p")ptr ->w2n ptr+4<=dimword 64 ->
evaluate(Yh guestFn_st_be32,s)=(r,t) ->globals t=globals s /\YdA s t(w2n ptr)4.
Proof.
intros C P Fit E;destruct sha_be32_checked as(W & G);split.
- exact(Qik.globals_check_sound no_reads(fun f(H:no_reads f=true)=>False_rect _ ltac:(discriminate))_ G s t r C E).
- intros a Sep;exact(proj1(Yee2 _ _ _ W s t ptr r a P Fit Sep E)).
Qed.
End Qcgr.

Module Qcgs.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcgr Qut QD7 Qa0 Qav QaY Qdf.
Definition YcaO:exp 64:=Cmp asm.NotLower(loc "len")(increment(strlit "i")(n2w 64)).
Definition YbkY:=While YcaO YTQ.

Lemma Ye7l {F}(s t:state 64 F)src ptr:
code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->
evaluate(discard "sha256_block"[Var Global(strlit "sha_st");src],s)=(None,t) ->
globals t=globals s /\YdA s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
cbn[OPT_MMAP eval]in Args;rewrite P in Args;destruct(eval s src)as[w|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "sha256_block")=Some([(strlit "stp",One);(strlit "blk",One)],(Yh guestFn_sha256_block,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Yg6i true en z ptr val C eq_refl Fit B)end.
Qed.
Lemma Ylay {F}(s:state 64 F)n i:
Ya s(strlit "len")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->
eval s YcaO=Some(ValWord(if i+64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;unfold YcaO;cbn[eval loc];rewrite(Ybc _ _ _ _ I),N,word_add_n2w.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+64)),(N.leb_spec(i+64)n);try lia;reflexivity.
Qed.
Theorem Ylar {F}(s t:state 64 F)ptr n i:
code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->
Ya s(strlit "len")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->
evaluate(YbkY,s)=(None,t) ->
exists j,Ya t(strlit "i")(n2w j) /\j<=n /\n-j<64 /\globals t=globals s /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\YdA s t(w2n ptr)64.
Proof.
remember(n-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i -> C P Fit N I Le Bound E;unfold YbkY in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ylay s n i N I Le Bound)in E.
destruct(N.leb_spec(i+64)n)as[More|Done].
2:{ injection E as <-;exists i;split;[exact I|split;[exact Le|split;[lia|split;[reflexivity|split;[auto|intros a _;reflexivity]]]]]. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YTQ,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfQ YTQ eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya3 _ _ _ _ Row)as(v & Call & Inc).
destruct(Ye7l(dec_clock s)v YEy ptr C P Fit Call)as(G & W).
pose proof(Yhv _ _ _ _ Call)as L.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(YcU _ _ _ _ Inc)as(x & Add & ->);rewrite(Ybc _ _ _ _ Iv),word_add_n2w in Add;injection Add as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+64)))v)in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k)by(intros k K;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _);congruence || reflexivity).
assert(Iz:Ya next(strlit "i")(n2w(i+64)))by reflexivity.
assert(Pz:FLOOKUP(globals next)(strlit "sha_st")=Some(ValWord ptr))by(change(FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord ptr));rewrite G;exact P).
destruct(IH(n-(i+64))ltac:(lia)next(i+64)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)Pz Fit
ltac:(unfold Ya;rewrite Names by discriminate;exact N)Iz More Bound E)as(j & J & B & R & Gt & Keys & Wt).
exists j;split;[exact J|split;[exact B|split;[exact R|split;[exact(eq_trans Gt G)|split]]]].
- intros k K;exact(eq_trans(Keys k K)(Names k K)).
- intros a Sep;exact(eq_trans(Wt a Sep)(W a Sep)).
Qed.
End Qcgs.

Module Qdkr.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcgr Qa0 Qav QaJ Qg1 QaY Qdf QaX.
Definition YdWY:=match Yh guestFn_sha256_finish with Dec _ _ _(Seq p _)=>p|_=>Skip end.
Definition Ye7o:=match YdWY with While _ p=>p|_=>Skip end.

Lemma YhHu {F}(s t:state 64 F)dest value ptr:
code s=Yi ->eval s dest=Some(ValWord ptr) ->w2n ptr+4<=dimword 64 ->
evaluate(discard "st_be32"[dest;value],s)=(None,t) ->
locals t=locals s /\globals t=globals s /\YdA s t(w2n ptr)4.
Proof.
intros C D Fit Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
change(OPT_MMAP(eval s)[dest;value]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value)as[w|]in Args;[injection Args as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be32,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
split;[reflexivity|];lazymatch type of B with evaluate(_,?en)=_=>exact(Ylan en z ptr _ C eq_refl Fit B)end.
Qed.

Lemma Ylax {F}(s t:state 64 F)out j:
code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "i")(n2w j) ->j<=8 ->w2n out+32<=dimword 64 ->
evaluate(YdWY,s)=(None,t) ->globals t=globals s /\YdA s t(w2n out)32.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> j C Out I J Fit Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 8)):exp 64).
change(evaluate(While g Ye7o,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run;destruct(negb _)eqn:On;[|injection Run as <-;split;[reflexivity|intros a _;reflexivity]].
assert(Lt:j<8)by(destruct(N.eq_dec j 8)as[->|Ne];[unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as <-;discriminate On|lia]).
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye7o,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ Ye7o eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ya3 _ _ _ _ Step)as(u & Call & Inc).
pose proof(Yud(dec_clock s)(strlit "out")(strlit "i")out(n2w j)4 Out I)as D.
unfold Ygh in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(out+n2w(j*4))%w=w2n out+j*4)by(apply Yq;lia).
lazymatch type of Call with evaluate(panLang.Call _ _[?de;?val],_)=_=>destruct(YhHu(dec_clock s)u de val(out+n2w(j*4))%w C D ltac:(lia)Call)as(L & Gu & Frame)end.
destruct(YcU _ _ _ _ Inc)as(v & Add & ->);cbn[eval OPT_MMAP]in Add;rewrite L,I in Add;injection Add as <-.
set(next:=set_var _ _ u)in *.
assert(Iz:Ya next(strlit "i")(n2w(j+1)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0),word_add_n2w;reflexivity).
assert(Oz:Ya next(strlit "out")out)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Out).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock next<=clock s-1)in Spent.
destruct(IH(clock next)ltac:(lia)next eq_refl(j+1) (eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Oz Iz ltac:(lia)Fit Run)as(Gt & W).
split;[exact(eq_trans Gt Gu)|intros a Sep;rewrite W by exact Sep;apply Frame;lia].
Qed.
Theorem Ylaw {F}(s t:state 64 F)out ret:
code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_sha256_finish,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\YdA s t(w2n out)32.
Proof.
intros C Out Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & fin & [= <-] & Run & ->).
set(head:=set_var _ _ s)in Run.
destruct(Qav.Ydl YdWY _ head fin ret(fun x y v X=>YfQ YdWY eq_refl x y _ X)Run)as(u & Loop & End).
assert(O:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
destruct(Yly u fin(Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exact(Ylax head u out 0 C O eq_refl ltac:(lia)Fit Loop).
Qed.
End Qdkr.

Module QxL.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcgr Qdkr Qcgs QhF Qh1 Qa0 QaY Qav.
Definition YaKU k:exp 64:=Var Global(strlit k).
Definition Ye7q:exp 64:=Op asm.Sub[Op asm.Add[YaKU "sha_pad";loc "total"];Const(n2w 8)].
Definition YlaB:exp 64:=panLang.Shift ast.Lsl(loc "len")(Const(n2w 3)).
Definition Ye7k src:=discard "sha256_block"[YaKU "sha_st";src].
Definition Yg6g:=If(Cmp asm.Equal(loc "total")(Const(n2w 128)))
(Ye7k(Op asm.Add[YaKU "sha_pad";Const(n2w 64)]))Skip.
Definition Ye7n:=discard "sha256_finish"[YaKU "sha_st";loc "out"].
Definition Ye7m:=Seq(discard "st_be64"[Ye7q;YlaB])
(Seq(Ye7k(YaKU "sha_pad"))(Seq Yg6g(Seq Ye7n(panLang.Return(Const(n2w 0)))))).
Definition outside_bytes(a p:word 64)n:=w2n a+8<=w2n p \/ w2n p+n<=w2n a.
Definition Yc9q a st pad out:=outside_bytes a st 64 /\outside_bytes a pad 128 /\outside_bytes a out 32.
Definition YIS {F}(s:state 64 F)(st pad:word 64):=
FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "sha_pad")=Some(ValWord pad).
Lemma Ylav {F}(s t:state 64 F)out:
code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Ye7n,s)=(None,t) ->
globals t=globals s /\YdA s t(w2n out)32.
Proof.
intros C O Fit E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
change(OPT_MMAP(eval s)[YaKU "sha_st";loc "out"]=Some vs)in Args;cbn[OPT_MMAP eval loc YaKU]in Args;rewrite O in Args;destruct(FLOOKUP(globals s)(strlit "sha_st"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "sha256_finish")=Some([(strlit "stp",One);(strlit "out",One)],(Yh guestFn_sha256_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Ylaw en z out val C eq_refl Fit B)end.
Qed.

Lemma Ylat {F}(s t:state 64 F)st pad out total ret:
code s=Yi ->YIS s st pad ->Ya s(strlit "total")(n2w total) ->Ya s(strlit "out")out ->
(total=64 \/total=128) ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Ye7m,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,Yc9q a st pad out ->memory t a=memory s a.
Proof.
intros C(St & Pad)Tot O Size StFit PadFit OutFit Run.
assert(D:eval s Ye7q=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold Ye7q;cbn[eval OPT_MMAP loc YaKU];rewrite Pad,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply Yq;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(YaTG _ _ _ _ _ _ _ ret _(w2n pad)128 Yfbt C D
(fun en last rv Ce Arg E=>st_be64_writes en last _ rv(w2n pad)128 Ce Arg ltac:(lia)ltac:(lia)ltac:(lia)E)Run)
as(u & Lu & Cu & (Gu & Wu) & Rest).
destruct(YaB(Ye7k(YaKU "sha_pad"))_ u t ret eq_refl Rest)as(v & First & More).
destruct(Ye7l u v _ st Cu ltac:(rewrite Gu;exact St)StFit First)as(Gv & Wv).
destruct(YaB Yg6g _ v t ret eq_refl More)as(z & Second & Tail).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
assert(Sv:FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord st))by(rewrite Gv,Gu;exact St).
assert(SecondFrame:locals z=locals v /\globals z=globals v /\YdA v z(w2n st)64).
{ destruct(YpI _ _ _ _ Second)as[(w & _ & _ & Call)| ->];[split;[exact(Yhv _ _ _ _ Call)|exact(Ye7l _ _ _ st Cv Sv StFit Call)]|split;[reflexivity|split;[reflexivity|intros a _;reflexivity]]]. }
destruct SecondFrame as(Lz & Gz & Wz).
destruct(YaB Ye7n _ z t ret eq_refl Tail)as(q & Finish & End).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite Lz,(Yhv _ _ _ _ First),Lu;exact O).
destruct(Ylav z q out(eq_trans(evaluate_code_invariant _ _ _ _ Second)Cv)Oz OutFit Finish)as(Gq & Wq).
destruct(Yly q t(Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(globals q=globals s);congruence|intros a(A & B & Fout);change(memory q a=memory s a);rewrite Wq,Wz,Wv,Wu;assumption || reflexivity].
Qed.
End QxL.

Module QcUw.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxL Qa0 Qee Qdl Qik Qne QdB QaY QaX.
Definition YbP1:=YaKU "sha_pad".
Definition Yg6k:=If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))
(Assign Local(strlit "total")(Const(n2w 128)))Skip.
Definition YdW2:exp 64:=Op asm.Add[YbP1;loc "rem"].
Definition YlaD:=Seq(discard "memzero"[YbP1;Const(n2w 128)])
(Seq(discard "memcpy"[YbP1;Op asm.Add[loc "p";loc "i"];loc "rem"])
(Seq(StoreByte YdW2(Const(n2w 128)))
(Dec(strlit "total")One(Const(n2w 64))(Seq Yg6k Ye7m)))).

Theorem YlaE {F}(s t:state 64 F)st pad out n ret:
mapped s ->YIS s st pad ->Ya s(strlit "rem")(n2w n) ->n<64 ->Ya s(strlit "out")out ->
w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(YlaD,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,Yc9q a st pad out ->memory t a=memory s a.
Proof.
intros M(St & Pad)Rem Small O StFit PadFit OutFit E.
destruct(YaB(discard "memzero" _)_ s t ret eq_refl E)as(u & Zero & R).
destruct(YNX s u YbP1(Const(n2w 128))pad 128(proj1 M)Pad eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Zero)as(Lu & Gu & Wu).
set(copy:=discard "memcpy"[YbP1;Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(YaB copy _ u t ret eq_refl R)as(v & Copy & R2).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact(proj1 M)).
assert(Pu:eval u YbP1=Some(ValWord pad))by(change(FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad));rewrite Gu;exact Pad).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w n)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w n)));rewrite Lu;exact Rem).
pose proof(Qee.copy_call_range u v YbP1(Op asm.Add[loc "p";loc "i"])(loc "rem")pad n Cu Pu Ru ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Wv.
assert(Gv:globals v=globals u)by(exact(Qik.globals_check_sound _ YzT copy eq_refl u v _ Cu Copy)).
pose proof(Yhv _ _ _ _ Copy)as Lv.
destruct(Y9I _ _ _ _ _ _ R2)as(z & Tag & R3).
assert(TagAddr:eval v YdW2=Some(ValWord(pad+n2w n)%w)).
{ unfold YdW2;cbn[eval OPT_MMAP YbP1 YaKU loc];rewrite Gv,Gu,Lv,Lu,Pad,Rem;change(Some(ValWord(pad+(n2w n+n2w 0))%w)=Some(ValWord(pad+n2w n)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w n)%w=w2n pad+n)by(apply Yq;lia).
destruct(YDQ YdW2(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia)Tag)as(Lz & Gz & Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value & fin & [= <-] & R4 & ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(YaB Yg6k Ye7m head fin ret eq_refl R4)as(q & Test & End).
assert(Tested:exists total,(total=64 \/total=128) /\Ya q(strlit "total")(n2w total) /\globals q=globals z /\memory q=memory z /\Ya q(strlit "out")out).
{ destruct(YpI _ _ _ _ Test)as[(w & _ & _ & A)| ->].
- destruct(YcU _ _ _ _ A)as(x & [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total & Sz & Tq & Gq & Mq & Oq).
assert(Cq:code q=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Tag),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Sq:YIS q st pad)by(unfold YIS;rewrite Gq,Gz,Gv,Gu;auto).
destruct(Ylat q fin st pad out total ret Cq Sq Tq Oq Sz StFit PadFit OutFit End)as(Gf & Wf).
split;[change(globals fin=globals s);congruence|intros a Sep;change(memory fin a=memory s a);rewrite Wf by exact Sep;rewrite Mq].
destruct Sep as(_ & PadSep & _);unfold outside_bytes in PadSep;rewrite Wz,Wv,Wu;lia || reflexivity.
Qed.
End QcUw.

Module Qbk4.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcgr Qcgs QxL QcUw Qut Qa0 Qav QaX QaY Qdf QaL Qee.
Definition Ye7p:=discard "sha256_state_init"[YaKU "sha_st"].
Lemma Ylaz {F}(s t:state 64 F)ptr:
code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->
evaluate(Ye7p,s)=(None,t) ->globals t=globals s /\YdA s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
change(OPT_MMAP(eval s)[YaKU "sha_st"]=Some vs)in Args;cbn[OPT_MMAP eval YaKU]in Args;rewrite P in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "sha256_state_init")=Some([(strlit "stp",One)],(Yh guestFn_sha256_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Yg6i false en z ptr val C eq_refl Fit B)end.
Qed.

Theorem Ye7i {F}(s t:state 64 F)st pad out n ret:
mapped s ->YIS s st pad ->Ya s(strlit "out")out ->Ya s(strlit "len")(n2w n) ->n+64<dimword 64 ->
w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_sha256,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,Yc9q a st pad out ->memory t a=memory s a.
Proof.
intros M(St & Pad)O Len Small StFit PadFit OutFit E.
destruct(YaB Ye7p _ s t ret eq_refl E)as(u & Init & Rest).
destruct(Ylaz s u st(proj1 M)St StFit Init)as(Gu & Wu);pose proof(Yhv _ _ _ _ Init)as Lu.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v & fin & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qav.Ydl YbkY _ head fin ret(fun x y v X=>YfQ YbkY eq_refl x y _ X)Phase)as(z & Blocks & After).
assert(Mh:mapped head)by(exact(YP _ _ _ _ Init M)).
assert(LenH:Ya head(strlit "len")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Len).
assert(StH:FLOOKUP(globals head)(strlit "sha_st")=Some(ValWord st))by(change(FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st));rewrite Gu;exact St).
destruct(Ylar head z st n 0(proj1 Mh)StH StFit LenH eq_refl ltac:(lia)Small Blocks)
as(j & Iz & Le & R & Gz & Keys & Wz).
assert(Nz:Ya z(strlit "len")(n2w n))by(unfold Ya;rewrite Keys by discriminate;exact LenH).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value & last & V & Body & ->).
cbn[eval OPT_MMAP]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;
rewrite <-n2w_sub in V by lia;injection V as <-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Gb:YIS b st pad)by(unfold YIS;change(globals b)with(globals z);rewrite Gz;change(globals head)with(globals u);rewrite Gu;auto).
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact O).
destruct(YlaE b last st pad out(n-j)ret(YP _ _ _ _ Blocks Mh)Gb eq_refl R Ob StFit PadFit OutFit Body)as(Gf & Wf).
split;[exact(eq_trans Gf(eq_trans Gz Gu))|intros a Sep;change(memory last a=memory s a);rewrite Wf by exact Sep].
change(memory z a=memory s a);rewrite Wz by exact(proj1 Sep);exact(Wu a(proj1 Sep)).
Qed.
End Qbk4.

Module Qx4.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.
Import QxL Qan Qad.
Lemma YlaA {F} (s t:state 64 F)hp:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
evaluate(Ymg,s)=(None,t) ->
YIS t hp(Yaa hp(n2w 64)).
Proof.
intros C Hp Hi E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "sha256_init")=Some([],(Yh guestFn_sha256_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e)in * end.
destruct(YaB(Yk2(strlit "sha_st")64)_ entry z rv eq_refl B)as(a & A & E1).
destruct(YaB(Yk2(strlit "sha_pad")128)_ a z rv eq_refl E1)as(b & P & End).
destruct(Yr6 entry a _ 64 hp C Hp Hi eq_refl A)as(_ & Hi1 & _ & G).
set(next:=Yaa hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Yr6 a b _ 128 next(eq_trans(evaluate_code_invariant _ _ _ _ A)C)Ha Hi1 eq_refl P)as(_ & _ & _ & G2).
destruct(Yly b z(panLang.Const(n2w 0))(n2w 0)rv eq_refl End)as(-> & ->).
unfold YIS;cbn[set_locals empty_locals globals];rewrite G2,G,!FLOOKUP_UPDATE;split;reflexivity.
Qed.
Definition Ycfe(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "sha256_init")).
Definition Yc9t:=Seq YmB YC9.
Example sha_runtime_checks:
List.forallb(entry_ok(strlit "sha_st")Ycfe)(functions guestAst)=true /\
List.forallb(entry_ok(strlit "sha_pad")Ycfe)(functions guestAst)=true /\
keeps_key(strlit "sha_st")Ycfe Yc9t=true /\keeps_key(strlit "sha_pad")Ycfe Yc9t=true.
Proof. vm_compute;auto. Qed.
Definition YNx:word 64:=n2w sourceBase.
Definition YPS:=Yaa YNx(n2w 64).
Example sha_buffers_before_sponge:w2n YNx+64<=w2n YF /\w2n YPS+128<=w2n YF.
Proof. vm_compute;split;discriminate. Qed.
Theorem YfZl {F}(s a b:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->evaluate(Yf2,s)=(None,a) ->evaluate(Ymg,a)=(None,b) ->
forall p u,reached Yc9t b p u ->YIS u YNx YPS.
Proof.
intros M Base Mem Sha p u Path;pose proof(YP _ _ _ _ Mem M)as Ma;pose proof(YP _ _ _ _ Sha Ma)as Mb.
pose proof(YeIQ s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
destruct(YlaA a b YNx(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as(St & Pad).
destruct sha_runtime_checks as(A & B & C & D).
unfold YIS;rewrite(proj2(Yam _ _ A Yc9t b p u(proj1 Mb)C Path)),(proj2(Yam _ _ B Yc9t b p u(proj1 Mb)D Path));auto.
Qed.
End Qx4.

Module Qaoz.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbk4 QxL Qx4 Qan Qa0 Qav.
Import Parameters.
Definition YaLY(floor:word 64)(a:word 64):=w2n YF<=w2n a /\w2n a+8<=w2n floor.
Lemma Yg6a {F}(s t:state 64 F)src len dest out floor:
mapped s ->YIS s YNx YPS ->
(forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->
w2n out+32<=dimword 64 ->
evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->
globals t=globals s /\forall a,YaLY floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M S Len D Fit E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
cbn[OPT_MMAP]in Args;destruct(eval s src)as[p|]in Args;[|discriminate Args];destruct(eval s len)as[v|]eqn:V in Args;[|discriminate Args];rewrite D in Args;injection Args as <-.
destruct(Len v V)as(n & -> & Bound).
assert(Fn:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_sha256,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Ye7i en z YNx YPS out n val M S eq_refl eq_refl Bound ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Fit Run)as(G & Frame)end.
split;[exact G|intros a(Above & Before)Apart;apply Frame;unfold Yc9q,outside_bytes;destruct sha_buffers_before_sponge as(A & B);repeat split;[right;lia|right;lia|exact Apart]].
Qed.
Lemma Ylas {F}(s t:state 64 F)src len dest out floor:
mapped s ->YIS s YNx YPS ->
(forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->
w2n floor<=w2n out ->w2n out+32<=dimword 64 ->
evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->
globals t=globals s /\forall a,YaLY floor a ->memory t a=memory s a.
Proof.
intros M S Len D Low Fit E;destruct(Yg6a s t src len dest out floor M S Len D Fit E)as(G & W).
split;[exact G|intros a R;apply W;[exact R|left;unfold YaLY in R;lia]].
Qed.
End Qaoz.

Module QapT.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Definition request_hash_loop:=match Yh guestFn_compute_requests_hash with
|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq p _)))=>p|_=>Skip end.
Definition YbHG:=match request_hash_loop with While _ row=>row|_=>Skip end.
Definition Yexz:exp 64:=Op asm.Add[loc "arr";Panop Mul[loc "i";Const(n2w 16)];Const(n2w 8)].
Theorem YkJf {F}(s t:state 64 F)base cat n j:
mapped s ->YIS s YNx YPS ->Ya s(strlit "arr")base ->Ya s(strlit "cat")cat ->
Ya s(strlit "i")(n2w j) ->j<n<=5 ->w2n cat+n*32+8<=w2n Yy ->
Y8Q s base n(w2n cat) ->evaluate(YbHG,s)=(None,t) ->
globals t=globals s /\(forall a,YaLY cat a ->memory t a=memory s a).
Proof.
intros M SG A C I(Lt & Small)Fit Prefix E.
destruct(Ya3 _ _ _ _ E)as(u & Run & Inc).
destruct(Prefix j Lt)as(buf & len & Lo & Nonempty & Bound & _ & Ln).
assert(LAddr:eval s Yexz=Some(ValWord(Yazq base j+n2w 8)%w)).
{ unfold Yexz;cbn[eval OPT_MMAP loc];rewrite A,I.
change(Some(ValWord(base+(n2w j*n2w 16+n2w 8))%w)=Some(ValWord(Yazq base j+n2w 8)%w));unfold Yazq;rewrite WORD_ADD_ASSOC,word_mul_n2w;reflexivity. }
assert(Len:forall v,eval s(panLang.Load One Yexz)=Some v ->exists l,v=ValWord(n2w l) /\l+64<dimword 64).
{ intros v V;destruct(Yhm s _ v V)as(w & ->);pose proof(Ym5 _ _ _ _ LAddr V)as Eq;rewrite Ln in Eq;injection Eq as <-.
exists(w2n len);rewrite n2w_w2n;split;[reflexivity|change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia]. }
pose proof(Yud s(strlit "cat")(strlit "i")cat(n2w j)32 C I)as D;unfold Ygh in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(cat+n2w(j*32))%w=w2n cat+j*32)by(apply Yq;change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Run with evaluate(panLang.Call _ _[?src;?le;?de],_)=_ =>
destruct(Ylas s u src le de(cat+n2w(j*32))%w cat M SG Len D ltac:(lia)
ltac:(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run)as(G & W)end.
destruct(YcU _ _ _ _ Inc)as(v & V & ->);split;[exact G|exact W].
Qed.
End QapT.

Module Qfh.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import alignment.
Import Parameters SourceSemantics.
Import QaL QwB Qpt Qm2 QauW Qtq.
Definition YuY(h ptr len:word64):=w2n len<=heapEnd /\
((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n YF<=w2n(byte_align ptr) /\w2n(byte_align ptr)+8<=w2n h).
Definition YRi(k:trie_block_kind):option N:=match k with leaf_block=>Some 48|branch_block=>Some 160|_=>None end.
Definition YbRW kinds(live:word64->Prop) (a:word64):=exists n off,live n /\YRi(kinds n)=Some off /\
(a=(n+n2w off)%w \/a=(n+n2w(off+8))%w).
Definition Y2u(h:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=YbRW kinds live;holds:=fun m=>forall n off,live n ->YRi(kinds n)=Some off ->
ordinaryDomain(n+n2w off)%w /\ordinaryDomain(n+n2w(off+8))%w /\YuY h(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A & B & V);split;[exact A|split;[exact B|]].
rewrite(W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma Yjrt {F}(s:state 64 F)h hp live kinds n:
mapped s ->YjG(w2n hp)live kinds ->w2n h<=w2n hp ->holds(Yli kinds live)(memory s) ->
holds(Y2u h kinds live)(memory s) ->live n ->kinds n=leaf_block ->Yb2s s hp n.
Proof.
intros M(Room & _)Before Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[Yde]in Room.
destruct(Graph n In)as(Tag & _);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w /\ordinaryDomain(n+n2w 56)%w /\YuY h(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd & Ld & Bound & First);change(w2n len<=heapEnd)in Bound.
destruct(YcQB s ptr len)as(f & Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[intro Pos;exact(N.le_trans _ _ _(proj2(proj2(First Pos)))Before)|exact Bound]]]]]]].
Qed.
End Qfh.

Module QgL.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import QaW.
Theorem Yi2M input ctxt s0 k pre last hdr dst wd ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
YaG(w2n hdr)(globals pre) ->Ycw pre hdr ->
Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Ya pre(strlit "wr")wd ->
lower<=clock last ->exists b,reached indexed_transactions pre Yv8 b /\evaluate(Yv8,b)=(Some(panSem.Return ret),last) /\
Ya b(strlit "wr")wd /\YaG(w2n hdr)(globals b) /\
(eval pre(YkL(strlit "pl")40)=Some(ValWord(n2w 0)) ->Ycw b hdr) /\
(YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->YdAf start h hdr en) ->Ycw b hdr).
Proof.
intros D start At Run Floor Table Dest Low Fit W EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaB(Call(Some(None,None))(strlit "build_mpt_indexed")Yac0)Yv8 pre last ret eq_refl Run)as(b & Call & Tail).
assert(Next:reached indexed_transactions pre Yv8 b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(Yhv _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(Yb05 pre b Yac0(w2n hdr)C Floor Call)|]]]].
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[YkL(strlit "pl")32;YkL(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
destruct(eval pre(YkL(strlit "pl")32))as[arr|]eqn:Array;[|discriminate Args];destruct(eval pre(YkL(strlit "pl")40))as[count|]eqn:Count;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- intros Zero;injection Zero as Z;subst count.
assert(N:Ya entry(strlit "n")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Floor as(mark & Heap & Before & Limit).
destruct(YfS4 entry mid mark dst rv(path_mapped _ _ _ _ M Enter)Heap Limit N O ltac:(pose proof(w2n_lt Yy);lia)Body)as(_ & Globals & Older).
apply(Yqm entry mid hdr hdr Table(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ Bound;apply Older;lia].
- intros Prior Saved Fill;exact(Yhh2 input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved Fill Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QgL.

Module QgQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.

Import QfM QnH.
Import Qgm Qbk3 QaM QfV QfQ QdB Qab.
Import Qfs QgO Qgo.
Definition YdeZ(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "wr" /\ f=strlit "alloc")|_=>false end.
Definition YbSE:=match prefix_target YdeZ[]byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition withdrawal_root_allocation:=DecCall(strlit "wr")One(strlit "alloc")[panLang.Const(n2w 32)]YbSE.
Example withdrawal_root_steps:prefix_target YdeZ[]byte_tail=Some withdrawal_root_allocation /\
prefix_target YaMk[strlit "wr"]YbSE=Some indexed_transactions /\
forallb(YaE YdeZ writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yi2T {F}(s t:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yy ->
evaluate(YfU,s)=(Some(panSem.Return ret),t) ->
exists pre last dst,reached YfU s indexed_transactions pre /\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(strlit "wr")dst /\
w2n hdr<=w2n dst /\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run;destruct withdrawal_root_steps as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first & lastb & Rb & _ & Byte).
destruct(Y9I _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached YfU s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:YaG(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(Ym0 YfU s(w2n hdr) (proj1 M)_ YdeZ Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaT _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(YaQF s entry z YfU(strlit "wr")YbSE 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound & fin & Site & Mb & L & _ & _ & Room & Limit & Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre & last & Next & Slots & End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yd5v {F}(s t pre:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yy ->
evaluate(YfU,s)=(Some(panSem.Return ret),t) ->reached YfU s indexed_transactions pre ->
exists dst,Ya pre(strlit "wr")dst /\w2n hdr<=w2n dst /\w2n dst+32<=w2n Yy.
Proof.
intros M Hp Cap E Site.
destruct(Yi2T s t hdr ret M Hp Cap E)as(p & last & dst & At & Tail & Facts).
assert(U:p=pre)by(eapply(Yble YaMk Yane(proj1 header_trie_single_site)YfU s p pre indexed_transactions(proj2 header_trie_single_site)(proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End QgQ.

Module QgT.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO.
Import QdB QJ QagT QaM QQ Qbd QnH Qaa Qak QaP QY QaJ Qa89 Qa8.
Import Qc2 QfM Q3z Qbc Qa0 QbY QPi.
Import QbmR QaSm Qbk3 QcJ Qad Qae QaS.
Import Qb8j QaF3 QbqO QcF Qan Qba Qc8 Qah Qab.

Example header_keeps_block_key:keeps_key(strlit "bs")Ydm YfU=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeQv {F}(s t:state 64 F)ret hp st pad:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ycw s hp ->
YbY s st pad YF ->evaluate(YfU,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached YfU s YM7 pre /\evaluate(YM7,pre)=(Some(panSem.Return ret),last) /\
Ya pre(strlit "h")hp /\Ycw pre hp /\(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
Proof.
intros M Hp Upper Table(St & Pad & Bounds)Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs & tab & _ & _ & _ & _ & Bound & _);lia).
change(evaluate(Dec(strlit "pl")One(YkL(strlit "si")0)YcSH,s)=(Some(panSem.Return ret),t))in Run.
destruct(YES _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v & t1 & Read & _ & R1 & E1).
destruct(YES _ _ _ _ _ _ _ _ _ R1 E1)as(raw & t2 & _ & _ & R2 & E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(YaQF s entry t2 _(strlit "h")Ybsp 248 hp ret M Hp Upper eq_refl R2 E2)
as(b & lastb & Rb & Mb & Lb & Memb & Gb & First & Cap1 & Eb).
set(oh:=Yaa hp(n2w 248))in *.
assert(Hb:Ya b(strlit "h")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64)by(pose proof(w2n_lt oh);lia).
destruct(Yfpk F b lastb ret hp Mb Hb Lo Fit Eb)as(c & lastc & Rc & Mc & Lc & Gc & Memc & Ec).
assert(Hc:Yo c oh)by(unfold Yo;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]YcSJ,c)=(Some(panSem.Return ret),lastc))in Ec.
destruct(YaQF b c lastc _(strlit "oh")YcSJ 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)
as(d & lastd & Rd & Md & Ld & Memd & Gd & Second & Cap2 & Ed).
set(tmp:=Yaa oh(n2w 32))in *.
assert(Hd:Yo d tmp)by(unfold Yo;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YaQF b d lastd _(strlit "tmp") (Seq YauM byte_tail)8 tmp ret Md Hd Cap2 eq_refl Rd Ed)
as(e & laste & Re & Me & Le & Meme & Ge & Third & Cap3 & Ee).
assert(He:Ya e(strlit "h")hp)by(unfold Ya;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:YbY e st pad YF)by(unfold YbY;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(Yf52 e laste ret hp tmp oh st pad YF Me He Te Oe Ke Fit ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Ee)as(pre & last & At & Pay & H & Mem).
assert(Visit:reached YfU s YM7 pre)by(eapply Yn;[exact Rb|];eapply Yn;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
assert(W:forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
{ intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity. }
split;[|exact W];apply(Yqm s pre hp hp Table(N.le_refl _)).
- exact(proj2(Yam _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- exact W.
Qed.
End QgT.

Module QgH.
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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QacU Qlm QbP QdK Qa2 QcE QaB Qc7 QZ Qat.
Import QyO.
Import QdB QJ QagT QaM QQ Qaa Qak QaP QY Qa89 Qa8.
Import QfM Q3z Qbc Qa0 QbY QPi.
Import QaSm Qbk3 QcJ Qad Qae QaS.
Import Qb8j QaF3 QbqO QcF Qan Qba Qc8 Qah Qab.


Import Qne QaJ QnH Qc2 QbmR Qbd.

Import asm.
Import QbI0 QbFM QfQ Qgh QbD Qam QcQ Qir QaEu.
Local Opaque guestAst Yi evaluate.
Definition indexed_transactions:=match Ybfv with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition size_guard:exp 64:=Cmp Lower(panLang.Const(n2w 8388608))(Var Local(strlit "bl")).
Definition reject_size:prog 64:=If size_guard(Raise(strlit "BlockErr")(panLang.Const(n2w 7)))panLang.Skip.
Example header_size_call:Ybfv=DecCall(strlit "bl")One(strlit "block_rlp_length")[loc "h";loc "pl"](Seq reject_size indexed_transactions).
Proof. reflexivity. Qed.
Lemma size_guard_return {F}(s t:state 64 F)size ret:
Ya s(strlit "bl")size ->evaluate(Seq reject_size indexed_transactions,s)=(Some(panSem.Return ret),t) ->
w2n size<=8388608 /\reached(Seq reject_size indexed_transactions)s indexed_transactions s /\evaluate(indexed_transactions,s)=(Some(panSem.Return ret),t).
Proof.
intros Key E;assert(G:eval s size_guard=Some(ValWord(if 8388608<?w2n size then n2w 1 else n2w 0))).
{ unfold size_guard;cbn[eval];rewrite Key;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(8388608<?w2n size)eqn:High.
- unfold reject_size in E;rewrite(evaluate_eqn(If _ _ _)s)in E;cbn[evaluate_body]in E;rewrite G in E.
change(match evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 7)),s)with
|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(indexed_transactions,z)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn(Raise _ _)s)in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));[destruct(_ && _)%bool|];discriminate E.
- assert(R:evaluate(reject_size,s)=(None,s)).
{ unfold reject_size;rewrite(evaluate_eqn(If _ _ _)s);cbn[evaluate_body];rewrite G;change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite R in E;apply N.ltb_ge in High;split;[exact High|split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact R]|exact E]].
Qed.
Theorem YeMm {F}(s t:state 64 F)hp ret:
mapped s ->Ya s(strlit "h")hp ->w2n hp<=w2n Yy ->Ycw s hp ->YaG(w2n hp)(globals s) ->
evaluate(YM7,s)=(Some(panSem.Return ret),t) ->
exists u fin size,reached YM7 s indexed_transactions u /\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\
Ya u(strlit "bl")size /\w2n size<=8388608 /\YaG(w2n hp)(globals u) /\Ycw u hp /\(forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
Proof.
intros M H Hi R Credit E.
destruct(Ygpp F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Credit E)
as(en & end_ & Site & Body & Hh & (base & Hp & Floor & Fit) & Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")Ydm YM7=true)by(vm_compute;reflexivity).
assert(Re:Ycw en hp).
{ apply(Yqm s en hp hp R(N.le_refl _));[exact(proj2(Yam _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(YI4 _ _ _ _ _ _ _ _ _ _ Site Body)as(vs & p & ls & rt & v & mid & last & Args & L & In & Call & Post & Tail & Exit).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(Ye4 v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdjW st mid base _ Me Hp Fit Call)as(Ptr & Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(K:Ya u(strlit "bl")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap & Step & Run).
exists u,last,size;split;[exact(Yn _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
split;[|intros a B;change(memory mid a=memory s a);rewrite(Same a ltac:(lia));exact(Keep a B)].
apply(Yqm en u hp hp Re(N.le_refl _)).
- rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ s _ u(proj1 M)Key Post)),(proj2(Yam _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End QgH.

Module QSN.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QaM QJ.
Definition Ye06(key:mlstring)(p:prog 64):=match p with
|Call(Some(Some(Global,_),None))_ _=>true|_=>framed key p end.
Lemma YgU9 {F} k p(s t:state 64 F):Ye06 k p=true ->evaluate(p,s)=(None,t) ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try solve[intros Q E;exact(Ybl k _ Q _ _ _ E Logic.I)].
destruct o as[[[[scope key]|]handler]|];try destruct scope;try destruct handler;try solve[intros Q E;exact(Ybl k _ Q _ _ _ E Logic.I)].
intros _ E;rewrite(Yam5 _ _ _ _ _ E);reflexivity.
Qed.
Fixpoint spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=
if mark p then true else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&spine_slot mark key b
|Seq a b=>Ye06 key a&&spine_slot mark key b|_=>false end.
Lemma YBr {F} mark target(u:state 64 F)p s key:
caller_path mark target u p s ->spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep & Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply YgU9;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
Qed.
End QSN.

Module QcUx.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QaM QJ.
Import QSN QdB.
Definition Yfyj(key:mlstring)(p:prog 64):=match p with StoreByte _ _=>true|_=>Ye06 key p end.
Lemma YhR3 {F} k p(s t:state 64 F):Yfyj k p=true ->evaluate(p,s)=(None,t) ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try exact(YgU9 _ _ s t);intros _ E;rewrite(YaEA _ _ _ _ E);reflexivity.
Qed.
Fixpoint byte_spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=
if mark p then true else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&byte_spine_slot mark key b
|Seq a b=>Yfyj key a&&byte_spine_slot mark key b|_=>false end.
Lemma Yfyl {F} mark target(u:state 64 F)p s key:
caller_path mark target u p s ->byte_spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[byte_spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep & Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply YhR3;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
Qed.
End QcUx.

Module Qcqn.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qad Qag QrR.
Lemma Yerz {F}(s t:state 64 F)tail hp ret:
mapped s ->Yo s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),mapped b /\locals b=locals s |+(strlit "mark",ValWord hp) /\Yx b=Yx s /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\globals t=globals fin.
Proof.
intros M H E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YP _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yo in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|split;reflexivity].
Qed.
End Qcqn.

Module QcUy.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Theorem YkJe {F}(s t:state 64 F)base cat n j:
mapped s ->YIS s YNx YPS ->
Ya s(strlit "arr")base ->Ya s(strlit "cat")cat ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w j) ->
j<=n<=5 ->w2n YF<=w2n base ->w2n base+80<=w2n cat ->w2n cat+n*32+8<=w2n Yy ->
Y8Q s base n(w2n cat) ->evaluate(request_hash_loop,s)=(None,t) ->
globals t=globals s /\forall a,YaLY cat a ->memory t a=memory s a.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> j M SG Arr Cat Nn I(Le & Small)Low Before Fit Prefix Run.
change(evaluate(While(Yakz "n")YbHG,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Yakz "n"))as[[[w]| |]|]eqn:Guard;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;split;[reflexivity|intros a _;reflexivity]].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(Yasq s "n" j n w Le ltac:(change(2^32)with 4294967296;lia)I Nn Guard Nz)as Less.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YbHG,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ YbHG eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(YkJf(dec_clock s)z base cat n j M SG Arr Cat I ltac:(lia)Fit Prefix Step)as(G & W).
assert(SGz:YIS z YNx YPS)by(unfold YIS;rewrite G;exact SG).
assert(Nz':Ya z(strlit "n")(n2w n))by(unfold Ya;rewrite(Ybl(strlit "n")YbHG eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Az:Ya z(strlit "arr")base)by(unfold Ya;rewrite(Ybl(strlit "arr")YbHG eq_refl _ _ _ Step Logic.I);exact Arr).
assert(Cz:Ya z(strlit "cat")cat)by(unfold Ya;rewrite(Ybl(strlit "cat")YbHG eq_refl _ _ _ Step Logic.I);exact Cat).
pose proof(Yor(strlit "i")YbHG 1 eq_refl(dec_clock s)(n2w j)I)as Iz.
rewrite Step in Iz;change(Ya z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
assert(Pz:Y8Q z base n(w2n cat)).
{ intros k K;destruct(Prefix k K)as(buf & size & Lo & One & B & A & D).
assert(Safe:w2n base+n*16<dimword 64)by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
destruct(YcFI base n k K Safe)as(P & Q).
exists buf,size;split;[exact Lo|split;[exact One|split;[exact B|]]].
split;rewrite W by(unfold YaLY;lia);assumption. }
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl(j+1)(YP _ _ _ _ Step M)SGz Az Cz Nz' Iz ltac:(lia)Low Before Fit Pz Run)as(Gt & Wt).
split;[exact(eq_trans Gt G)|intros a Region;exact(eq_trans(Wt a Region)(W a Region))].
Qed.
End QcUy.

Module Qdks.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QcUy QlM Qav.
Definition YbWw:exp 64:=Panop Mul[loc "n";Const(n2w 32)].
Definition concat_finish:prog 64:=Seq(discard "sha256"[loc "cat";YbWw;loc "out"])
(Seq(discard "heap_release"[loc "mark"])(panLang.Return(Const(n2w 0)))).
Lemma YfGj {F}(s:state 64 F)n:
Ya s(strlit "n")(n2w n) ->eval s YbWw=Some(ValWord(n2w(n*32))).
Proof. intro H;unfold YbWw;cbn[loc eval OPT_MMAP];rewrite H;change(Some(@ValWord 64(n2w n*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Theorem YkJd {F}(s t:state 64 F)mark n out floor ret:
mapped s ->YIS s YNx YPS ->n<=5 ->Ya s(strlit "n")(n2w n) ->
Ya s(strlit "mark")mark ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->
globals t=globals s |+(strlit "heap_ptr",ValWord mark) /\forall a,YaLY floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG Small Nn Mk Dst Fit E;unfold concat_finish in E.
Ltac take_call E u Call Tail:=lazymatch type of E with evaluate(Seq ?p _,_)=_=>
destruct(Ydl p _ _ _ _(fun x y v X=>YfQ p eq_refl x y _ X)E)as(u & Call & Tail)end.
take_call E u Sha Tail;take_call Tail z Release End.
assert(Len:forall v,eval s YbWw=Some v ->exists k,v=ValWord(n2w k) /\k+64<dimword 64).
{ intros v H;rewrite(YfGj s n Nn)in H;injection H as <-;exists(n*32);split;[reflexivity|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Yg6a s u(loc "cat")YbWw(loc "out")out floor M SG Len Dst Fit Sha)as(G & Frame).
assert(Mu:Ya u(strlit "mark")mark)by(unfold Ya;rewrite(Ybl(strlit "mark")(discard "sha256"[loc "cat";YbWw;loc "out"])eq_refl _ _ _ Sha Logic.I);exact Mk).
destruct(Yabp u z mark(proj1(YP _ _ _ _ Sha M))Mu Release)as(_ & Mem & Gl).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
change(globals z=globals s |+(strlit "heap_ptr",ValWord mark) /\forall a,YaLY floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory z a=memory s a);rewrite Gl,G,Mem;auto.
Qed.
End Qdks.

Module QcCP.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qcqn QaGs QcUy Qdks Qad QaX Qag Qav Qbd.
Definition Ydn1:exp 64:=Op asm.Add[YbWw;Const(n2w 8)].
Definition YfGh:prog 64:=Dec(strlit "i")One(Const(n2w 0))(Seq request_hash_loop concat_finish).
Theorem YgTp {F}(s t:state 64 F)base hp n out floor ret:
mapped s ->YIS s YNx YPS ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->
n<=5 ->w2n YF<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n out+32<=dimword 64 ->
Y8Q s base n(w2n hp) ->evaluate(Yh guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,YaLY floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E.
change(evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "cat")One(strlit "alloc")[Ydn1]YfGh),s)=(Some(panSem.Return ret),t))in E.
destruct(Yerz _ _ _ _ _ M H E)as(b & fin & Mb & Lb & Data & Alloc & Mt & Gt).
unfold Yx in Data;injection Data as MemB Gb.
Ltac Yagu name L := unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[|];first[reflexivity|assumption|congruence|exfalso;congruence].
assert(Nb:Ya b(strlit "n")(n2w n))by(Yagu "n" Lb).
assert(Sz:eval b Ydn1=Some(ValWord(n2w(n*32+8)))).
{ unfold Ydn1;cbn[eval OPT_MMAP];rewrite(YfGj b n Nb);change(Some(@ValWord 64(n2w(n*32)+n2w 8)%w)=Some(ValWord(n2w(n*32+8))));rewrite word_add_n2w;reflexivity. }
assert(Hb:Yo b hp)by(unfold Yo;rewrite Gb;exact H).
destruct(Yber b fin(strlit "cat")Ydn1 YfGh(n*32+8)hp ret Mb Hb Cap ltac:(change(dimword 64)with 18446744073709551616;lia)Sz Alloc)
as(c & last & Mc & Lc & MemC & Hc & Room & Limit & Phase & Mf & Gf & Gc).
destruct(returned_decl _ _ _ _ _ _ _ Phase)as(x & endst & V & Run & ->);injection V as <-.
set(head:=set_var(strlit "i")(ValWord(n2w 0))c)in *.
destruct(Ydl request_hash_loop concat_finish head endst ret(fun a z v X=>YfQ request_hash_loop eq_refl a z _ X)Run)as(u & Loop & Finish).
Ltac local_c lc lb := unfold Ya in *;rewrite lc,FLOOKUP_UPDATE;destruct(decide _);[congruence|];rewrite lb,FLOOKUP_UPDATE;destruct(decide _);congruence.
assert(Ac:Ya c(strlit "arr")base)by(local_c Lc Lb).
assert(Nc:Ya c(strlit "n")(n2w n))by(local_c Lc Lb).
assert(Oc:Ya c(strlit "out")out)by(local_c Lc Lb).
assert(Kc:Ya c(strlit "mark")hp)by(local_c Lc Lb).
assert(Cc:Ya c(strlit "cat")hp)by(Yagu "cat" Lc).
assert(SGc:YIS head YNx YPS).
{ change(YIS c YNx YPS);unfold YIS;rewrite Gc,Gb;destruct SG as(S1 & S2);split;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Pc:Y8Q head base n(w2n hp))by(change(Y8Q c base n(w2n hp));unfold Y8Q;rewrite MemC,MemB;exact Prefix).
Ltac Yb08 := apply Yav;[discriminate|assumption].
destruct(YkJe head u base hp n 0 Mc SGc ltac:(Yb08)ltac:(Yb08)ltac:(Yb08)ltac:(apply YaS)ltac:(lia)Low Before ltac:(lia)Pc Loop)as(Gu & Wu).
assert(SGu:YIS u YNx YPS)by(unfold YIS;rewrite Gu;exact SGc).
Ltac Ybbh key loopE := unfold Ya;rewrite(Ybl(strlit key)request_hash_loop eq_refl _ _ _ loopE Logic.I);apply Yav;[discriminate|assumption].
destruct(YkJd u endst hp n out floor ret(YP _ _ _ _ Loop Mc)SGu Small ltac:(Ybbh "n" Loop)ltac:(Ybbh "mark" Loop)ltac:(Ybbh "out" Loop)Fit Finish)as(Ge & We).
change(globals fin=globals endst)in Gf;change(memory fin=memory endst)in Mf.
change(globals u=globals c)in Gu.
split.
- rewrite Gt,Gf,Ge,Gu,Gc,Gb,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;symmetry;exact H|reflexivity].
- intros a Reg Apart;rewrite Mt,Mf,We by assumption;rewrite Wu by(unfold YaLY in *;lia);change(memory c a=memory s a);rewrite MemC,MemB;reflexivity.
Qed.
Theorem YgTn {F}(s t:state 64 F)base hp n out floor ret:
mapped s ->YIS s YNx YPS ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->
n<=5 ->w2n YF<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n floor<=w2n out ->w2n out+32<=dimword 64 ->
Y8Q s base n(w2n hp) ->evaluate(Yh guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,YaLY floor a ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Dlow Fit Prefix E;destruct(YgTp s t base hp n out floor ret M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E)as(G & W).
split;[exact G|intros a R;apply W;[exact R|left;unfold YaLY in R;lia]].
Qed.
End QcCP.

Module Qb8w.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import list.
Import QcCP QcF Qad QaX Qav.
Definition header_request_args:list(exp 64):=[RField 0(loc "reqs");RField 1(loc "reqs");loc "rh"].
Theorem Yi2z {F}(s t:state 64 F)base hp n dst hdr:
mapped s ->YIS s YNx YPS ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
Y8Q s base n(w2n hp) ->Ycw s hdr ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s /\Ycw t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Table E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Before:w2n YF<=w2n base)by(destruct Table as(bs & tab & _ & _ & A & B & C & _);lia).
Ltac param st := unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(YgTn entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)
Small Before Room ltac:(lia)Floor Fit Prefix Run)as(G & W).
split;[exact G|apply(Yqm entry z hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a A B;apply W;split;assumption]].
Qed.
End Qb8w.

Module QbqP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QnI.
Theorem YdTB {F}(s t:state 64 F)fr node hp:
code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
w2n hp<=w2n fr ->w2n fr+48<=dimword 64 ->evaluate(Yats,s)=(None,t) ->
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Fr Node Hp Fit Low End Run.
destruct(Ya3 _ _ _ _ Run)as(x & A & R1).
destruct(Ya3 _ _ _ _ R1)as(y & B & R2).
destruct(Ya3 _ _ _ _ R2)as(u & D & Call).
destruct(header_store s x _ fr 0(panLang.Const(n2w 0)) (n2w 0)Fr eq_refl A)as(Lx & Gx & Mx).
assert(Fx:Ya x(strlit "fr")fr)by(unfold Ya;rewrite Lx;exact Fr).
assert(Nx:Ya x(strlit "node")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8(Var Local(strlit "node"))node Fx Nx B)as(Ly & Gy & My).
assert(Fy:Ya y(strlit "fr")fr)by(unfold Ya;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16(panLang.Const(n2w 0)) (n2w 0)Fy eq_refl D)as(Lu & Gu & Mu).
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & Args & Look & Exec & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lu,Ly,Lx,Fr,Node in Args;injection Args as <-.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ D),(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord fr;ValWord node]=Some(p,(ls,sh)))in Look.
unfold lookup_code in Look;rewrite Cu,YbUy in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(FE:Ya entry(strlit "fr")fr)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(Ydjt entry z hp fr ret Cu HE Fit FE Exec)as Rest.
intros a Small.
assert(Sep:forall off,off<=40 ->a<>(fr+n2w off)%w)by(intros off Bound Eq;subst a;rewrite Yq in Small by lia;lia).
change(memory z a=memory s a);rewrite Rest by(first[left;exact Small|apply Sep;lia]).
change(memory u a=memory s a);rewrite Mu,My,Mx;repeat destruct(decide _);first[reflexivity|exfalso;apply(Sep 0 ltac:(lia));congruence|exfalso;apply(Sep 8 ltac:(lia));congruence|exfalso;apply(Sep 16 ltac:(lia));congruence].
Qed.
End QbqP.

Module QbyK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QnI.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qaw Qm1 QaNO QaS QbP QQ QJ QbqP Qwe Qoh QvJ Qdf QaB Qfk.
Definition fill_encoding_loop:=match YKD with Seq p _=>p|_=>panLang.Skip end.
Theorem YkTX {F}(s t:state 64 F)fr node hp ret:
code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yy ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
evaluate(Yak9,s)=(Some(panSem.Return ret),t) ->
exists entry post,reached Yak9 s fill_encoding_loop entry /\evaluate(fill_encoding_loop,entry)=(None,post) /\YmP entry fr[fr] /\
memory entry(fr+n2w 8)%w=Word node /\(forall a,w2n a+8<=w2n hp ->memory entry a=memory s a) /\memory t=memory post /\(mapped s ->Y7 s ->Y7 entry /\YaG(w2n hp)(globals entry)).
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
destruct(YcM _ _ _ _ _ _ Run)as(x & A & R1).
destruct(YcM _ _ _ _ _ _ R1)as(y & B & R2).
destruct(YcM _ _ _ _ _ _ R2)as(u & D & R3).
lazymatch type of R3 with evaluate(Seq ?p _,_)=_ =>
destruct(Ydl p _ _ _ _(fun a b v R=>Ywh p eq_refl a b(Some(panSem.Return v))R)R3)as(z & Call & Rest)end.
assert(Setup:evaluate(Yats,s)=(None,z)).
{ eapply normal_sequence;[exact A|eapply normal_sequence;[exact B|eapply normal_sequence;[exact D|exact Call]]]. }
destruct(Yc0K _ _ _ _ _ C Fr Node Sp Hp Fit Low Room Setup)as(Stack & Child & LocalFr).
lazymatch type of Rest with evaluate(?decl,_)=_=>assert(Site:reached Yak9 s decl z)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact A]|apply seq_right_run;exact B]|apply seq_right_run;exact D]|apply seq_right_run;exact Call])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Rest)as(v & last & Read & _ & Hit & Body & ->).
change(FLOOKUP(locals z)(strlit "fr")=Some v)in Read;rewrite LocalFr in Read;injection Read as <-.
set(head:=set_var YbF(ValWord fr)z)in *.
change(evaluate(Seq fill_encoding_loop(Seq(Y0g(strlit "scratch_release")(Var Local(strlit "mark")))(panLang.Return(panLang.Const(n2w 0)))),head)=(Some(panSem.Return ret),last))in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(fill_encoding_loop,head))as[[r|]post]eqn:Walk.
{ injection Body as -> _;pose proof(YfQ fill_encoding_loop eq_refl _ _ _ Walk)as Bad;contradiction. }
destruct(YaB(Y0g(strlit "scratch_release")(Var Local(strlit "mark")))_ post last ret eq_refl Body)as(fin & Release & End).
assert(Cp:code post=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Walk);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Setup);exact C).
destruct(Ycyy _ _ _ post fin scratch_release_decl Cp Release)as(mark & _ & _ & Mem & _).
destruct(Yly fin last(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exists head,post;split;[eapply reached_child;[exact Hit|apply seq_left_run]|split;[exact Walk|split;[exact Stack|split;[exact Child|split;[|split;[exact Mem|]]]]]].
- exact(YdTB s z fr node hp C Fr Node Hp Fit ltac:(change(2952790016<=w2n fr)in Low;change(w2n hp<=2952790016)in Fit;lia)ltac:(pose proof(w2n_lt hp);unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia)Setup).
- intros Map Arena;split;[exact(Yc66 s z None Map Arena Setup Logic.I)|].
destruct(YcFc Yats s z hp None(proj2 walk_arenas_checked)Map Hp Fit Setup Logic.I)as(next & Ptr & Limits);exists next;exact(conj Ptr Limits).
Qed.
End QbyK.

Module QcUz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QnI.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QbqP Qwe Qoh QvJ Qdf QaB Qfk.
Import Qm1 Qt1 QaS QQ Qaa QbyK Qaw QEE QG Qad.
Theorem YkP3 {F}(origin:prog 64)(start s t:state 64 F)node hp ret:
mapped s ->Y7 s ->Yo s hp ->Ya s(strlit "node")node ->
reached origin start(Yh guestFn__node_rlp_fill)s ->
evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
exists fr head post,reached origin start fill_encoding_loop head /\evaluate(fill_encoding_loop,head)=(None,post) /\
YmP head fr[fr] /\memory head(fr+n2w 8)%w=Word node /\
(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post /\Y7 head /\YaG(w2n hp)(globals head).
Proof.
intros M Arena;pose proof(proj1 M)as C;pose proof Arena as(orig & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & _);intros H Node At E.
unfold Yo in H;rewrite H in Hp;injection Hp as <-.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & p & ls & sh & rv & u & fin & [= <-] & L & _ & Mark & _ & Site & Tail & ->).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark)as[-> ->].
destruct(Yry _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs & pc & locals0 & rt & v & z & fin' & [= <-] & Look & _ & Alloc & _ & Init & Run & ->).
unfold lookup_code in Look;change(code(set_var _ _ _))with(code s)in Look;rewrite C,YyY in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dom.
lazymatch type of Alloc with evaluate(_,?st)=_=>assert(Az:Y7 z)by(exact(YbyL st z(n2w 48)v Arena C eq_refl Alloc))end.
apply(Yya(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p0 & low & Gp & Gf & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=Ypx(n2w 48)sp)in *;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Q:Ya entry(strlit "fr")q /\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact H. }
destruct(YkTX entry fin' q node hp ret(eq_trans Cz C)(proj1 Q)(proj2 Q)S H0 Fit ltac:(lia)ltac:(lia)Run)
as(head & post & Hit & Walk & Packed & Child & Older & Exit & Layout).
assert(Me:mapped entry)by(split;[exact(eq_trans Cz C)|exact(eq_trans Dom(proj2 M))]).
exists q,head,post;split;[exact(Yn _ _ _ _ _ _ Init Hit)|split;[exact Walk|split;[exact Packed|split;[exact Child|split;[|split;[exact Exit|exact(Layout Me Az)]]]]]].
intros a Small;rewrite Older by exact Small;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End QcUz.

Module QaGR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qaqg QaA0 Qaw.

Import QM0 QJ Qan QaF2 QaL QaJ.
Definition YaGY floor(a:word 64):=w2n YF<=w2n a /\w2n a+8<=floor.
Theorem Yk1c {F} (s u t:state 64 F)hp fp sp q rest(floor:N):
floor<=w2n hp ->code s=Yi ->YaL s hp fp sp ->YbK hp fp sp ->
YmP s sp(q::rest) ->Ya s(strlit "child")(n2w 0) ->
evaluate(Ywk,s)=(None,u) ->
(reached(If YbGF YXy Y5w)u Y5w u ->evaluate(Y5w,u)=(None,t) ->forall mid,evaluate(YGn,u)=(None,mid) ->forall p,In p(q::rest) \/ YaGY floor p ->memory mid p=memory u p) ->
evaluate(If YbGF YXy Y5w,u)=(None,t) ->
exists next after,YmP t next after /\YbMI sp next(q::rest)after /\forall a,YaGY floor a ->memory t a=memory s a.
Proof.
intros Floor C(Hp & Fp & Sp) (_ & Fit & Low & Order & High & _)Stack Init Scan Protect Choice.
pose proof(YbvA s u sp q rest C Stack Scan)as Packed.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)as Cu.
assert(ScanMem:forall a,w2n a+8<=floor ->memory u a=memory s a).
{ destruct Stack as(_ & Lsp & Top & Links).
destruct Links as(Base & Nz & Link & Tail).
pose proof(Yaoj _ _ _ Tail)as Room.
assert(FitQ:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
intros a Small;apply(Ycan s u q a C Top);[intro Eq;subst a;rewrite Yq in Small by lia;change(2952790016<=w2n sp)in Lsp;change(w2n hp<=2952790016)in Fit;lia|exact Scan]. }
destruct(YeLQ _ _ _ _ _ _ _(reached_root _ _)Choice)as[(_ & Push)|(Hit & Pop)].
- destruct(YbzS s u Ywk _ _ eq_refl Init Scan)as(node & Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key K;exact(YbD _ _(Ybw _ 4)Ywk(scan_preserves_pointer key K)s u None C Scan). }
destruct Packed as(Su & _ & Top & Links).
destruct(Yb5z u t sp fp hp node(q::rest)Cu Su ltac:(rewrite Keep by(cbn;auto);exact Fp)
ltac:(unfold scratchStart in Low;lia)Top Links Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low Push)
as(new & Above & Drop & _ & New & _ & Writes).
exists new,(new::q::rest);split;[exact New|split;[left;exists new;auto|intros a[_ Small];rewrite Writes by(left;lia);exact(ScanMem a Small)]].
- specialize(Protect Hit Pop);exists sp,rest;destruct(Ycux u t sp q rest Cu Packed ltac:(intros mid Done a In;apply(Protect mid Done a);left;exact In)Pop)as(StackT & Move).
split;[exact StackT|split;[exact Move|]].
destruct(Ya3 _ _ _ _ Pop)as(mid & Done & Step);destruct(YcU _ _ _ _ Step)as(v & _ & ->).
intros a Small;change(memory mid a=memory s a);rewrite(Protect mid Done a(or_intror Small));apply ScanMem;exact(proj2 Small).
Qed.
End QaGR.

Module QbqQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QaF2 Qaqg QaA0 Qaw.
Import Qayf QaGR QaS.
Definition Yetz {F} root(start:state 64 F)floor:=forall u sp q rest,
reached root start Y6V u ->YmP u sp(q::rest) ->forall popped,reached Y6V u Y5w u ->evaluate(Y5w,u)=(None,popped) ->forall mid,evaluate(YGn,u)=(None,mid) ->
forall p,In p(q::rest) \/YaGY floor p ->memory mid p=memory u p.
Theorem YiBq {F} root(start s t:state 64 F)sp q rest floor:
reached root start Yj0 s ->code s=Yi ->Y7 s ->YmP s sp(q::rest) ->
YaG floor(globals s) ->Yetz root start floor ->evaluate(Yj0,s)=(None,t) ->
exists next after,YmP t next after /\YbMI sp next(q::rest)after /\forall a,YaGY floor a ->memory t a=memory s a.
Proof.
intros Here C(hp & fp & ptr & (Hp & Fp & Sp) & Ordered)Packed(heap & Gp & Lower & Cap)Protect Run;rewrite Hp in Gp;injection Gp as <-.
destruct Packed as(G & Low & Top & Links);rewrite G in Sp;injection Sp as <-.
destruct(YdH _ _ _ _ _ _ Run)as(nd & a & Read & A & ->).
destruct(Yhm _ _ _ Read)as(node & ->).
destruct(YdH _ _ _ _ _ _ A)as(kind & b & Tag & B & ->).
destruct(Yhm _ _ _ Tag)as(k & ->).
destruct(YdH _ _ _ _ _ _ B)as(child & c & [= <-] & D & ->).
destruct(YdH _ _ _ _ _ _ D)as(found & last & [= <-] & E & ->).
destruct(Ya3 _ _ _ _ E)as(mid & Scan & Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(K:Ya entry YbF q /\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbF,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:YmP entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
assert(Site:reached root start Y6V mid).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ Scan)].
unfold entry.
lazymatch type of A with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ Here
(dec_run(strlit "nd")One _ p s _ Read eq_refl))as H1 end.
lazymatch type of B with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ H1
(dec_run(strlit "k")One _ p _ _ Tag eq_refl))as H2 end.
lazymatch type of D with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ H2
(dec_run(strlit "child")One(panLang.Const(n2w 0))p _(ValWord(n2w 0))eq_refl eq_refl))as H3 end.
eapply reached_child;[exact H3|apply dec_run;reflexivity]. }
pose proof(YbvA entry mid sp q rest C Initial Scan)as Mid.
destruct(Yk1c entry mid last hp fp sp q rest floor Lower C(conj Hp(conj Fp G))Ordered Initial
(proj2 K)Scan(Protect mid sp q rest Site Mid last)Choice)as(next & after & Final & Move & Older).
exists next,after;split;[repeat(apply YbLB;[discriminate|]);exact Final|exact(conj Move Older)].
Qed.
End QbqQ.

Module Qcqo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QaF2 Qaqg QaA0 Qaw.
Import Qayf QaGR.
Import QbqQ QbyK Qm1 QaNO Qdf QdK QaS.
Import panProps.
Theorem YkPY {F} root(start s t:state 64 F)floor sp frames:
reached root start fill_encoding_loop s ->mapped s ->Y7 s ->YaG floor(globals s) ->YmP s sp frames ->
Yetz root start floor ->evaluate(fill_encoding_loop,s)=(None,t) ->forall a,YaGY floor a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames Same At M Arena Floor Packed Finish E.
change(evaluate(While(Cmp asm.NotEqual(Var Local YbF)(panLang.Const(n2w 0)))Yj0,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as <-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Row:reached root start Yj0(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption]).
destruct(evaluate(Yj0,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(YfQ Yj0 eq_refl _ _ _ Run)as Bad;destruct r;contradiction || discriminate E. }
destruct frames as[|q rest].
{ destruct Packed as(_ & _ & Top & _);cbn[eval]in G;rewrite Top in G;injection G as <-;contradiction Nz;reflexivity. }
destruct(YiBq root start(dec_clock s)u sp q rest floor Row(proj1 M)Arena Packed Floor Finish Run)as(next & after & Live & Move & Old).
assert(U:mapped u)by(exact(YP _(dec_clock s)_ _ Run M)).
assert(Au:Y7 u)by(exact(YbSj(dec_clock s)u None M Arena Run Logic.I)).
assert(Fu:YaG floor(globals u))by(exact(Yp8 _(Ytr floor)_(YfhE floor)Yj0(proj1 walk_arenas_checked)(dec_clock s)u None M Floor Run Logic.I)).
assert(Next:reached root start fill_encoding_loop u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|exact Nz|exact Tick|exact Run|left;reflexivity]]).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in *;lia).
intros a Bound;rewrite(IH(clock u)Short u t next after eq_refl Next U Au Fu Live Finish E a Bound);apply Old;exact Bound.
Qed.
End Qcqo.

Module QbCf.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qad Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L QEE.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j QOc.
Import Qa72 QaNO Qm1 QiB QdK Qam ProtectedGlobal Qa2.
Definition Ydu8 f:=walk_helpers f ||bool_decide(f=strlit "scratch_mark" \/ f=strlit "scratch_release").
Lemma Yeti:arena_check Ydu8(Yh guestFn__node_rlp_fill)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydu9 {F} low:@YtB(YaG low)F Ydu8.
Proof.
intros f Checked;unfold Ydu8 in Checked;apply Bool.orb_true_iff in Checked;destruct Checked as[Walk|Scratch];[exact(YfhE low f Walk)|].
apply bool_decide_spec in Scratch;destruct Scratch as[->| ->];intros vs pc ls rt L s t value M(hp & Hp & B)Run;
exists hp;split;[|exact B| |exact B].
- assert(Fn:FLOOKUP Yi(strlit "scratch_mark")=Some([],(Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
rewrite(YbD _ _(Ybw(strlit "heap_ptr")1)(Yh guestFn_scratch_mark)eq_refl(set_locals ls s)t _(proj1 M)Run);exact Hp.
- assert(Fn:FLOOKUP Yi(strlit "scratch_release")=Some([(strlit "m",One)],(Yh guestFn_scratch_release,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
rewrite(YbD _ _(Ybw(strlit "heap_ptr")1)(Yh guestFn_scratch_release)eq_refl(set_locals ls s)t _(proj1 M)Run);exact Hp.
Qed.
Theorem YfXL {F}(s t:state 64 F)hdr ret:
mapped s ->Yatq s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
Ycw t hdr ->Yatq t hdr.
Proof.
intros M(hp & Hp & Low & Fit & (St & Pad & A & P & H & H2) & T)E Tab.
assert(Floor:YaG(w2n hdr)(globals s))by(exists hp;auto).
destruct(Yp8 _(Ytr _)_(Ydu9 _)_ Yeti s t _ M Floor E Logic.I)as(next & Next & L & Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|split;[|exact Tab]]]].
split;[|split;[|auto]].
- rewrite(YbD _ _(Ybw(strlit "keccak_st")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact St.
- rewrite(YbD _ _(Ybw(strlit "keccak_pad")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact Pad.
Qed.
End QbCf.

Module QaUr.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QL0 QwB.
Import QaRH QaEr QawD Qm2 QaGR.
Lemma YdMv {F}(s:state 64 F)live kinds node child:
holds(Yli kinds live)(memory s) ->live node ->child<>n2w 0 ->Yetu(memory s)node child ->live child.
Proof.
intros G In Nz[[T C]|(T & i & Bound & C)];destruct(G node In)as(Tag & Edges);rewrite T in Tag;destruct(kinds node);try discriminate Tag.
- cbn[YGP]in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
- specialize(Edges i Bound);unfold YmR in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
Qed.
Theorem YgDR {F}(s:state 64 F)h hp(hdr:word 64)live kinds node a value:
YdT s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n Yy ->
YbY s Yc3 Yc2 YF ->
(YaGY(w2n hdr)a \/w2n Yy<=w2n a) ->
YbDF s node(Yij a value).
Proof.
intros(o & d & sec & Heap & _ & _ & Floor & _ & _ & High & _ & Blocks & Graph & _)In Low Fit(St & Pad & Al & Ap & Rs & Rp)Region.
assert(Above:w2n YF<=w2n a)by(destruct Region as[[A B]|A];[exact A|change(2701132496<=w2n a);change(2952790016<=w2n a)in A;lia]).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds & _);specialize(Bounds n Member);specialize(High n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
unfold YaGY in Region;subst a;rewrite Yq in Region by(pose proof(w2n_lt hp);lia).
destruct Region as[[_ Gap]|Gap];lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;rewrite Heap in P;injection P as <-;intros x Eq;change(x=a)in Eq;subst x;destruct Region as[[_ H]|H];[left;lia|right;exact H].
- intros _ st pad S P;rewrite St in S;injection S as <-;rewrite Pad in P;injection P as <-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold YnM in Over;lia.
- intros child C(Nz & _);intro Eq;apply(Away child(YdMv s live kinds node child Graph In Nz C)24 ltac:(lia));symmetry;exact Eq.
Qed.
End QaUr.

Module QaSZ.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QL0 QwB.
Import QaRH QaEr QawD Qm2 QaGR.
Import QaUr Qav QlM QlP Qayf Qaqg QnY Qad.
Lemma Yc0J m low frames:packed_rlp_links m low frames ->forall p,In p frames ->low<=w2n p.
Proof.
revert low;induction frames as[|q rest IH];intros low Links p Inside;[contradiction|].
destruct Links as(Base & _ & _ & Tail);destruct Inside as[<-|In];[exact Base|pose proof(IH _ Tail p In);lia].
Qed.
Theorem Yhld {F}(s t:state 64 F)h hp(hdr:word 64)live kinds node sp q rest:
mapped s ->YmP s sp(q::rest) ->Ya s(strlit "nd")node ->
YdT s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n Yy ->
YbY s Yc3 Yc2 YF ->YN2 s q node ->
evaluate(YGn,s)=(None,t) ->forall a,In a(q::rest) \/YaGY(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M(_ & Low & Top & Links)Nd Pool InN Below Fit Scratch Data E a Region.
change(Ya s(strlit "top")q)in Top.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Fr:Ya en(strlit "fr")q)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya en(strlit "node")node)by reflexivity.
assert(P:YbDF en node(Yij a(memory s a))).
{ apply(YgDR en h hp hdr live kinds node a(memory s a)Pool InN Below Fit Scratch).
destruct Region as[Member|T];[right;pose proof(Yc0J _ _ _ Links a Member);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia|left;exact T]. }
exact(YdHI en mid node q(Yij a(memory s a))rv M Fr N Data P eq_refl Run).
Qed.
End QaSZ.

Module Qdkt.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qad Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L QEE.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j QOc.
Import Qa72 QaNO Qm1 QiB QdK Qam ProtectedGlobal Qa2.
Import QcUz QbqQ Qcqo QbyK QbCf QlP Qayf Qpq Qaw.
Theorem YkP2 {F}(start s t:state 64 F)hp node hdr ret:
mapped start ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)s ->
Y7 s ->Yo s hp ->Ya s(strlit "node")node ->w2n hdr<=w2n hp ->
Yatq s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
(forall head fr,reached(Yh guestFn__node_rlp_fill)s fill_encoding_loop head ->YmP head fr[fr] ->
memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->
Yetz fill_encoding_loop head(w2n hdr)) ->Yatq t hdr.
Proof.
intros M At A Hp Node Low Layout Run Finish.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkP3(Yh guestFn__node_rlp_fill)s s t node hp ret Ms A Hp Node(reached_root _ _)Run)as(fr & head & post & Hit & Walk & Packed & Child & Older & Exit & Arenas & (next & Ptr & Floor & Cap)).
pose proof(YkPY fill_encoding_loop head head post(w2n hdr)fr[fr] (reached_root _ _) (path_mapped _ _ _ _ Ms Hit)Arenas ltac:(exists next;split;[exact Ptr|lia])Packed(Finish head fr Hit Packed Child Older)Walk)as Keep.
apply(YfXL s t hdr ret Ms Layout Run);destruct Layout as(base & _ & _ & _ & _ & Tab).
apply(Yqm s t hdr hdr Tab(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
- exact(YbD _ _(Ybw(strlit "bs")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 Ms)Run).
- intros a Above Below;rewrite Exit,Keep by exact(conj Above Below);apply Older;lia.
Qed.
End Qdkt.

Module QbCg.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qad Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L QEE.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j QOc.
Import Qa72 QaNO Qm1 QiB QdK Qam ProtectedGlobal Qa2.
Import QcUz QbqQ Qcqo QbyK QbCf QlP Qayf Qpq Qaw.
Import Qmf QcL Qai QaSZ Qdkt Qaqg QnY QaGR.
Definition YezV {F}(start:state 64 F)h(hdr:word 64)lo:=forall s hp live kinds node,
reached QG.entry_call start(Yh guestFn__node_rlp_fill)s ->lo<=clock s ->YdT s h hp live kinds ->
live node ->Ya s(strlit "node")node ->memory s(node+n2w 8)%w=Word(n2w 0) ->Yatq s hdr ->
forall z rv,evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return rv),z) ->
forall head fr,reached(Yh guestFn__node_rlp_fill)s fill_encoding_loop head ->YmP head fr[fr] ->
memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->
forall u sp q rest popped mid,reached fill_encoding_loop head Y6V u ->YmP u sp(q::rest) ->reached Y6V u Y5w u ->evaluate(Y5w,u)=(None,popped) ->evaluate(YGn,u)=(None,mid) ->
exists hp' local_live local_kinds nd,YdT u h hp' local_live local_kinds /\local_live nd /\Ya u(strlit "nd")nd /\w2n hp'<=w2n Yy /\YN2 u q nd.
Theorem YhhS {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YezV start h hdr lower ->forall en,lower<=clock en ->YdAf start h hdr en.
Proof.
intros M Base Low Prior Saved Inputs en Time z hp live kinds node rv At Pool In Nd Miss Layout E.
assert(Heap:Yo en hp)by(destruct Pool as(o & d & sec & P & _);exact P).
assert(Floor:w2n hdr<=w2n hp)by(destruct Pool as(o & d & sec & _ & _ & _ & R & _);lia).
apply(YkP2 start en z hp node hdr rv M At(YlZ start en(Yh guestFn__node_rlp_fill)lower M Base Prior Saved eq_refl At Time)Heap Nd Floor Layout E).
intros head fr Hit Packed Child Older u sp q rest Site Stack popped Actual Pop mid Run a Region.
destruct(Inputs en hp live kinds node At Time Pool In Nd Miss Layout z rv E head fr Hit Packed Child Older u sp q rest popped mid Site Stack Actual Pop Run)as(next & lv & kd & nd & Pu & Member & N & Fit & Data).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))as Global.
exact(Yhld u mid h next hdr lv kd nd sp q rest(path_mapped _ _ _ _ M Global)Stack N Pu Member Low Fit(Ylf6 start u Y6V M Base eq_refl Global)Data Run a Region).
Qed.
End QbCg.

Module QcCQ.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgu QbNd QbNe Qad Qae Qam QaC QaP.

Import Qal2 QaNP Qabq Qdz Qdf.
Lemma YlNM {F}(s:state 64 F)j n:
j<=n ->n<=2^32 ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->
eval s(Yakz "nwd")=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I Nn;cbn[Yakz loc eval];rewrite I,Nn;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold YfG in *;
change(INT_MIN 64)with 9223372036854775808 in *;change(2^32)with 4294967296 in Cap;
rewrite !w2n_n2w in *;change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small in * by lia.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64))), (N.ltb_spec j n);try reflexivity;lia.
Qed.

Theorem YhpZ {F}(s t:state 64 F)base hp j n:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n base+n*16<=w2n hp ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->
Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->n<=2^32 ->
YbmG s base n j(w2n hp) ->evaluate(YaeR,s)=(None,t) ->
exists top,Yo t top /\w2n hp<=w2n top<=w2n Yy /\YbmG t base n n(w2n top) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> hp j M H Cap Room Arr I Nn Le Bound Prefix Run.
change(evaluate(While(Yakz "nwd")YaEZ,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YlNM s j n Le Bound I Nn)in Run.
destruct(j<?n)eqn:Cmp.
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;injection Run as <-;apply N.ltb_ge in Cmp;assert(j=n)by lia;subst j.
exists hp;split;[exact H|split;[lia|split;[exact Prefix|auto]]]. }
apply N.ltb_lt in Cmp;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YaEZ,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ YaEZ eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(YlOq(dec_clock s)z hp base j n M H Cap Room Arr I Cmp Prefix Step)as(Pz & G & Grow & Limit & Iz & Older).
set(next:=Yaa hp(n2w 64))in *.
assert(Hz:Yo z next)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Nz:Ya z(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybl(strlit "nwd")YaEZ eq_refl _ _ _ Step Logic.I);exact Nn).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1) (YP _ _ _ _ Step M)Hz Limit ltac:(lia)Az Iz Nz ltac:(lia)Bound Pz Run)
as(top & Ht & Limits & Pt & Keys & Low).
exists top;split;[exact Ht|split;[lia|split;[exact Pt|split]]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
- intros a Old;exact(eq_trans(Low a Old)(Older a Old)).
Qed.
End QcCQ.

Module Qdku.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgu QbNd QbNe Qad Qae Qam QaC QaP.

Import QcUv Qal2 QaNP Qabq Qdz Qdf.

Theorem YlN9 {F}(s t:state 64 F)base hp j:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n base<=w2n hp ->j<=w2n hp ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->
evaluate(YaeR,s)=(None,t) ->
exists top,Yo t top /\w2n hp<=w2n top<=w2n Yy /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> hp j M H Cap Low J Arr I Run.
change(evaluate(While(Yakz "nwd")YaEZ,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s(Yakz "nwd"))as[[[w]| |]|];try discriminate Run.
destruct(negb _);[|injection Run as <-;exists hp;split;[exact H|split;[lia|auto]]].
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YaEZ,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ YaEZ eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Yhp3(dec_clock s)z hp base(n2w j)M H Cap Arr I Step)
as(size & Size & G & Grow & Limit & Iz & _ & _ & Older).
rewrite word_add_n2w in Iz;rewrite word_mul_n2w in Older;fold(Yazq base j)in Older.
assert(Fit:w2n base+(j+1)*16<dimword 64)by(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(YcFI base(j+1)j ltac:(lia)Fit)as(A & B).
set(next:=Yaa hp(n2w 64))in *.
assert(Hz:Yo z next)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;exact Arr).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1) (YP _ _ _ _ Step M)Hz Limit ltac:(lia)ltac:(lia)Az Iz Run)
as(top & Ht & Limits & Keys & Before).
exists top;split;[exact Ht|split;[lia|split]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
- intros a Old;rewrite Before by exact Old;apply Older;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End Qdku.

Module QbRQ.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgu QbNd QbNe Qad Qae Qam QaC QaP.
Import Qal2 QcCQ QaNP QPi Qab QfV QaS Qaf QbD Qaa QcF QJ Qdf Qav Qgm Qai QEE Qfl QcJ QaSm Qdw.
Import Qdku.
Theorem YcSL {F}(s t:state 64 F)hdr wd ret:
mapped s ->YaG(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->
evaluate(Yv8,s)=(Some(panSem.Return ret),t) ->
exists base top count u last,reached Yv8 s YKl u /\
evaluate(YKl,u)=(Some(panSem.Return ret),last) /\
eval s(YkL(strlit "pl")56)=Some(ValWord count) /\
FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\Ya u(strlit "nwd")count /\Ya u(strlit "wr")wd /\
Yo u top /\w2n hdr<=w2n base<=w2n top /\w2n top<=w2n Yy /\
(Ycw s hdr ->Ycw u hdr).
Proof.
intros M Floor D Run.
destruct(YktZ s t hdr wd ret M Floor D Run)as(n & base & hp & head & last & Hit & Phase & Val & I & Nn & W & Array & Hp & Low & Room & Cap & Table).
change(evaluate(Seq YaeR YKl,head)=(Some(panSem.Return ret),last))in Phase.
destruct(Qav.Ydl YaeR _ head last ret(fun x y v X=>YfQ YaeR eq_refl x y _ X)Phase)as(u & Loop & Tail).
destruct(YlN9 head u base hp 0(path_mapped _ _ _ _ M Hit)Hp Cap ltac:(lia)ltac:(lia)Array I Loop)
as(top & Ht & TRange & Keys & Older).
exists base,top,n,u,last;split;[eapply reached_child;[exact Hit|apply seq_right_run;exact Loop]|split;[exact Tail|split;[exact Val|split]]].
- rewrite Keys by discriminate;exact Array.
- assert(Nu:Ya u(strlit "nwd")n)by(unfold Ya;rewrite(Ybl(strlit "nwd")YaeR eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Wu:Ya u(strlit "wr")wd)by(unfold Ya;rewrite(Ybl(strlit "wr")YaeR eq_refl _ _ _ Loop Logic.I);exact W).
split;[exact Nu|split;[exact Wu|split;[exact Ht|split;[lia|split;[lia|]]]]].
intro Tab;apply(Yqm head u hdr hdr(Table Tab)(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Loop))|intros a _ H;apply Older;lia].
Qed.
End QbRQ.

Module QbWm.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import Qae Qat.
Import QcJ QbWl.
Import QaNP Qb8v.
Import Qgu QbRQ QbCg QaW.
Theorem YkRU input ctxt s0 k s t hdr wd ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yv8 s ->
YaG(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->
evaluate(Yv8,s)=(Some(panSem.Return ret),t) ->
exists u last,reached Yv8 s YI2 u /\evaluate(YI2,u)=(Some(panSem.Return ret),last) /\
YaG(w2n hdr)(globals u) /\(Ycw s hdr ->
(eval s(YkL(strlit "pl")56)=Some(ValWord(n2w 0)) ->Ycw u hdr) /\
(forall lower,lower<=clock t ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->YezV start h hdr lower) ->Ycw u hdr)).
Proof.
intros D start At Floor W Low Fit E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcSL s t hdr wd ret(path_mapped _ _ _ _ M At)Floor W E)
as(base & top & n & b & last & Hit & Phase & Count & Arr & Nn & Wb & Hp & Before & Limit & Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaB(Call(Some(None,None))(strlit "build_mpt_indexed")args)YI2 b last ret eq_refl Phase)as(u & Call & Tail).
assert(Next:reached Yv8 s YI2 u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(YwH _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaG(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(Yb05 b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
intro Tab;specialize(Table Tab);split.
- intro Empty;rewrite Empty in Count;injection Count as <-.
exact(YiAs b u(Var Global(strlit "wd_rlp_slices"))(Var Local(strlit "nwd"))(Var Local(strlit "wr"))wd hdr Mb Credit Table Nn Wb Low Fit Call).
- intros lower Cut Prior Saved Fill.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
eapply(Yhh2 input ctxt s0 k entry mid hdr wd lower rv D Enter Prior Saved(fun h L=>YhhS start h hdr lower M(Yad _ _ _ D)L Prior Saved(Fill h L))Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QbWm.

Module Qdkv.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcTR QcCt Qa6B Qal2 Qae Qad.
Import Qanw Qdf Qb8k QcTQ.
Theorem YkIZ {F}(s t:state 64 F)base hp j n:
mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->
n<=j<=5 ->Yo s hp ->w2n hp<=w2n Yy ->w2n base+80<=w2n hp ->
Y8Q s base n(w2n hp) ->evaluate(YdRM,s)=(None,t) ->
exists top count,count<=5 /\Ya t(strlit "arr")base /\Ya t(strlit "n")(n2w count) /\Yo t top /\
w2n hp<=w2n top<=w2n Yy /\Y8Q t base count(w2n top) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j n;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> hp j n M Arr I Nn B H Cap Room Prefix Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 5)):exp 64).
change(evaluate(While g Ya8l,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On.
2:{ injection Run as <-;exists hp,n;split;[lia|split;[exact Arr|split;[exact Nn|split;[exact H|split;[lia|split;[exact Prefix|auto]]]]]]. }
assert(Lt:j<5).
{ destruct(N.eq_dec j 5)as[->|Ne];[|lia].
unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as <-;discriminate On. }
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ya8l,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ Ya8l eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(YkJb(dec_clock s)z base hp n M Arr Nn ltac:(lia)H Cap Room Prefix Step)
as(next & c & Len & Nz & Pz & Hz & Lz & Keys & Older).
pose proof(Yor(strlit "i")Ya8l 1(proj2 request_counter_checks)(dec_clock s)(n2w j)I)as Iz.
rewrite Step in Iz;change(Ya z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
pose proof(Yor(strlit "arr")Ya8l 0 eq_refl(dec_clock s)base Arr)as Az.
rewrite Step in Az;change(Ya z(strlit "arr")(base+n2w 0)%w)in Az;rewrite(proj1 WORD_ADD_0)in Az.
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1)c(YP _ _ _ _ Step M)Az Iz Nz ltac:(lia)Hz ltac:(lia)ltac:(lia)Pz Run)
as(top & count & Bound & At_ & Nt & Ht & Range & Pt & Kg & L).
exists top,count;split;[exact Bound|split;[exact At_|split;[exact Nt|split;[exact Ht|split;[lia|split;[exact Pt|split]]]]]].
- intros key K;exact(eq_trans(Kg key K)(Keys key K)).
- intros a Low;exact(eq_trans(L a Low)(Older a Low)).
Qed.
End Qdkv.

Module Qb10.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb8k QaGs Qae Qad QaX QaC QaP Qdf Qav QaNO Qm1 QbP.
Import Qdkv Qanw.
Theorem YdwC {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_encode_execution_requests,s)=(Some(panSem.Return ret),t) ->
exists n top,n<=5 /\ret=panSem.RStruct[ValWord hp;ValWord(n2w n)] /\Yo t top /\w2n hp+80<=w2n top<=w2n Yy /\ Y8Q t hp n(w2n top) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap E.
destruct(Yber s t(strlit "arr") (Panop Mul[Const(n2w 5);Const(n2w 16)])YgTe 80 hp ret M H Cap
ltac:(vm_compute;reflexivity)eq_refl E)as(b & last & Mb & Lb & Mem & Hb & Room & Limit & Body & Mt & Gt & Gb).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(z & f & [= <-] & Body2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body2)as(z & fin & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qav.Ydl YdRM _ head fin ret(fun x y v X=>YfQ YdRM eq_refl x y _ X)Phase)as(u & Loop & Ret).
assert(N0:Ya head(strlit "n")(n2w 0))by reflexivity.
assert(A0:Ya head(strlit "arr")hp).
{ unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;reflexivity. }
assert(Prefix:Y8Q head hp 0(w2n(Yaa hp(n2w 80))))by(intros a Lt;lia).
destruct(YkIZ head u hp(Yaa hp(n2w 80))0 0 Mb A0 eq_refl N0 ltac:(lia)Hb Limit Room Prefix Loop)
as(top & n & Bound & A & Nu & Hu & Bounds & Pu & Keys & Older).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval OPT_MMAP]in Ret;rewrite A,Nu in Ret;injection Ret as <- <-.
exists n,top;split;[exact Bound|split;[reflexivity|split;[unfold Yo;rewrite Gt;exact Hu|split;[lia|split]]]].
- unfold Y8Q;rewrite Mt;exact Pu.
- split.
+ intros key K;rewrite Gt;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Keys by exact K;
change(FLOOKUP(globals b)key=FLOOKUP(globals s)key);rewrite Gb,FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
+ intros a Low;rewrite Mt;change(memory u a=memory s a);rewrite Older by exact Low;exact(f_equal(fun m=>m a)Mem).
Qed.
End Qb10.

Module Qbty.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import QbCg.
Import Qgu QbWm QaW.
Import Qb10 Qanw.
Definition after_request_encoding:=match YI2 with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YgMc {F}(s t:state 64 F)hdr ret:
mapped s ->YaG(w2n hdr)(globals s) ->evaluate(YI2,s)=(Some(panSem.Return ret),t) ->
exists base top n u last,reached YI2 s after_request_encoding u /\
evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5 /\
FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\
Yo u top /\w2n hdr<=w2n base /\w2n base+80<=w2n top<=w2n Yy /\Y8Q u base n(w2n top) /\
(forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
(Ycw s hdr ->Ycw u hdr).
Proof.
intros M(base & Hp & Low & Limit)E.
destruct(Yry _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Enter & Call & X & Site & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdwC en z base val M Hp Limit Call)as(n & top & Bound & -> & Hz & Range & Pref & Keys & Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
- intros T;apply(Yqm s u hdr hdr T(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Call))|intros a _ B;apply Older;lia].
Qed.
End Qbty.

Module Qgv.
Import QPi.
Import QcUx.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QSN Qb8w Qbty Qgm QdB QaM Qfs Qax QJ.
Import QbqO QgO QgQ Qgo QY QgE.
Example header_payload_slot_checked:byte_spine_slot YaMk(strlit "pl")YcSH=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdyX {F}(s pre:state 64 F)si pl:
mapped s ->Ya s(strlit "si")si ->memory s si=Word pl ->reached YfU s indexed_transactions pre ->
Ya pre(strlit "pl")pl.
Proof.
intros M Si Obj Site;destruct header_trie_single_site as(Closed & Spine).
pose proof(YSE YaMk Yane Closed YfU Spine s pre indexed_transactions(proj1 M)Site eq_refl)as Path.
change(caller_path YaMk indexed_transactions pre(Dec(strlit "pl")One(YkL(strlit "si")0)YcSH)s)in Path.
inversion Path;subst.
lazymatch goal with Read:eval _ _=Some ?v,Tail:caller_path _ _ _ _ _ |- _=>
destruct(Yhm _ _ _ Read)as(w & ->);destruct(YJV _ _ _ _ Read)as(x & X & W);
unfold Ya in X,Si;rewrite Si in X;injection X as <-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <-;
unfold Ya;rewrite(Yfyl _ _ _ _ _ _ Tail header_payload_slot_checked);reflexivity end.
Qed.
End Qgv.

Module Qf6.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters SourceSemantics.
Import Qau Qaj Qdj QanQ QaAc QcF Qjs QJ QG QHX Qan.
Local Opaque guestAst.
Definition Yw9 {F}(start:state 64 F)(hdr arr:word64):=
w2n hdr<=w2n arr \/forall key,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Theorem YdrH input ctxt s0 k row hdr arr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YkH row ->Ycw row hdr ->Yw9 start hdr arr ->
exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr.
Proof.
intros D start M Base At(bs & tab & Bs & _ & _ & B & T & _) [Before|Before].
- destruct(Yez1 input ctxt s0 k row D At)as(key & b & K & G & Low);rewrite Bs in G;injection G as <-.
exists key;split;[exact K|lia].
- destruct(Ybtc start row YkH M Base eq_refl At)as(key & K & G & _).
exists key;split;[exact G|exact(Before key K)].
Qed.
End Qf6.

Module QbmV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QnI.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qaw Qm1 QaNO QaS QbP QQ QJ QbqP Qwe Qoh QvJ Qdf QaB Qfk.
Definition fill_encoding_loop:=match YKD with Seq p _=>p|_=>panLang.Skip end.
Import QnY.
End QbmV.

Module QbCh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QnI.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QbqP Qwe Qoh QvJ Qdf QaB Qfk.
Import Qm1 Qt1 QaS QQ Qaa QbyK Qaw QEE QG Qad.
Import QnY Qp6 QbmV.
End QbCh.

Module Qakw.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import alignment.
Import Parameters SourceSemantics.
Import Qfh QwB QaL Qm2 Qbjm QaVQ QbY Qnk.
Definition Yary(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=fun a=>exists n,live n /\a=(n+n2w 16)%w;holds:=fun m=>forall n,live n ->
aligned 3 n /\ordinaryDomain(n+n2w 16)%w /\w2n(theWord(m(n+n2w 16)%w))<=heapEnd|}.
intros m m' W H n In;destruct(H n In)as(Al & D & Size);split;[exact Al|split;[exact D|rewrite W;[exact Size|exists n;auto]]].
Defined.
Lemma Yoo k:32<=Yde k.
Proof. destruct k;cbn[Yde];lia. Qed.
Theorem Yi9j {F}(s:state 64 F)h hp kinds live node:
mapped s ->w2n YF<=w2n h ->w2n hp<=w2n Yy ->(forall n,live n ->w2n h+16<=w2n n) ->
YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->
holds(Y2u h kinds live)(memory s) ->holds(Yary live)(memory s) ->
live node ->kinds node=branch_block ->(forall i,i<16 ->YmR(memory s)node i<>node) ->
YbY s Yc3 Yc2 YF ->
YazY s node hp Yc3 Yc2.
Proof.
intros M Low Cap High(Fit & Apart)Graph Values Cache In K NotSelf(_ & _ & As & Ap & S & P).
destruct(Graph node In)as(Tag & Edges);rewrite K in Tag,Edges;cbn[YGP]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w /\ordinaryDomain(node+n2w 168)%w /\YuY h(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_ & _ & Length & Value).
assert(Geo:forall c,live c ->32<=Yde(kinds c) /\w2n c+Yde(kinds c)<=w2n hp /\w2n h+16<=w2n c)
by(intros c H;auto using Yoo).
destruct(Geo node In)as(_ & Size & Above);rewrite K in Size;cbn[Yde]in Size.
pose proof(Cache node In)as(Al & _).
apply(Yfxg s(fun c=>live c /\c<>node)node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n YF)with 2701132496 in Low;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom & VL & VH);split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|left;lia]]].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+ intros c(Ic & Ne);destruct(Geo c Ic)as(Min & FitC & Hi);destruct(Cache c Ic)as(_ & Dom & Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_ & _ & VH);left;lia.
+ intros c d(Ic & _) (Id & _);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold Yajr;lia].
Qed.
End Qakw.

Module QbI2.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import alignment.
Import Parameters SourceSemantics.
Import Qakw Qfh QwB QaL QaCZ Qa6w QbY Qnk QAb.
Theorem Yf9q {F}(s:state 64 F)(h hp:word64)kinds live node child:
mapped s ->w2n YF<=w2n h ->w2n hp<=w2n Yy ->(forall n,live n ->w2n h+16<=w2n n) ->
YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->holds(Yary live)(memory s) ->
live node ->kinds node=extension_block ->memory s(node+n2w 48)%w=Word child ->child<>n2w 0 ->child<>node ->
YbY s Yc3 Yc2 YF ->
YbGw s node hp Yc3 Yc2.
Proof.
intros M Low Cap High(Fit & Apart)Graph Cache In K Ptr Non Ne(_ & _ & As & Ap & S & P).
destruct(Graph node In)as(Tag & Edge);rewrite K in Tag,Edge;cbn[YGP]in Edge;rewrite Ptr in Edge.
assert(Ic:live child)by(destruct Edge as[Z|I];[contradiction|exact I]).
destruct(Cache node In)as(Al & _);destruct(Cache child Ic)as(_ & Dom & Len).
assert(T:memory s node=Word(n2w 2))by(destruct(memory s node)as[w];change(w=n2w 2)in Tag;rewrite Tag;reflexivity).
pose proof(Fit node In)as Fn;rewrite K in Fn;cbn[Yde]in Fn.
pose proof(Fit child Ic)as Fc;pose proof(Yoo(kinds child))as Min;pose proof(High node In)as N;pose proof(High child Ic)as Ch.
apply(YiHD s node child hp Yc3 Yc2).
- unfold YfWJ;split;[exact Cap|split;[exact Fn|split;[lia|split]]].
+ destruct(Apart child node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X].
+ repeat split;try assumption;lia.
- exact T.
- exact Ptr.
- rewrite(proj2 M);apply Y5E.
+ rewrite Yq by(pose proof(w2n_lt hp);lia);change sourceBase with 2701131776;change(w2n YF)with 2701132496 in Low;lia.
+ rewrite Yq by(pose proof(w2n_lt hp);lia);change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Cap;lia.
+ apply aligned_iff;rewrite Yq by(pose proof(w2n_lt hp);lia);apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+48)mod 8=0);lia.
- exact Dom.
- exact Len.
Qed.
End QbI2.

Module QbNf.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import alignment.
Import Parameters SourceSemantics.
Import Qakw QbI2 QwB QaL QaCZ QaTz QbY Qnk QAb Qee QawD.
Theorem Ygs3 {F}(s:state 64 F)node hp:
mapped s ->w2n YF<=w2n node ->aligned 3 node ->w2n node+56<=w2n hp ->w2n hp<=w2n Yy ->
memory s node=Word(n2w 2) ->memory s(node+n2w 48)%w=Word(n2w 0) ->
YbGw s node hp Yc3 Yc2.
Proof.
intros M Low Al Room Cap Tag Ptr;change(w2n YF)with 2701132496 in Low;change(w2n Yy)with 2952790016 in Cap.
assert(A:forall i,i<=48 ->w2n(node+n2w i)%w=w2n node+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(D:memaddrs s(node+n2w 48)%w).
{ rewrite(proj2 M);apply Y5E;[rewrite A by lia;change sourceBase with 2701131776;lia|rewrite A by lia;change scratchStart with 2952790016;lia|apply aligned_iff;rewrite A by lia;apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+48)mod 8=0);lia]. }
set(z:=n2w 0:word64);destruct(memory s z)as[tag]eqn:Z;destruct(memory s(z+n2w 16)%w)as[len]eqn:L.
exists z,tag,len;split;[exact Tag|split;[exact Room|split;[exact Ptr|split;[exact D|split;[exact Z|split;[exact L|]]]]]].
assert(X:forall a,Yavx node z a ->(w2n a=w2n node+48 \/w2n a=0 \/w2n a=16)).
{ intros a[<-|[<-|[<-|[]]]];[left;apply A;lia|right;left;reflexivity|right;right;reflexivity]. }
split;[intros a In;destruct(X a In)as[H|[H|H]];lia|].
split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;discriminate|split;[vm_compute;discriminate|]]]].
assert(Outside:forall a,cells(YbPc(memory s)node z)a ->
(w2n a=0 \/w2n a=16 \/w2n a=w2n node+48 \/2952790016<=w2n a)).
{ intros a[In|Big];[destruct(X a In);tauto|change(2952790016<=w2n a)in Big;tauto]. }
split;[intros a In Over;pose proof(Outside a In);change(w2n a<2701132160+200 /\2701132160<w2n a+8)in Over;lia|].
split;[intros a In Over;pose proof(Outside a In);change(w2n a<2701132360+136 /\2701132360<w2n a+8)in Over;lia|].
split;[intros(Ne & _);exfalso;apply Ne;reflexivity|].
split;intros In;apply Outside in In;rewrite A in In by lia;lia.
Qed.
End QbNf.

Module Qak5.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import alignment.
Import Parameters.
Import Qakw QbI2 QbNf Qfh QwB QaL QbY Qm2 QL0 QnY QnI QiQ Qoh Qayf Qaw QcL.
Definition Yc2K {F}(s:state 64 F)live kinds:=forall n,live n ->match kinds n with
|hashed_block=>False|extension_block=>theWord(memory s(n+n2w 48)%w)<>n
|branch_block=>forall i,i<16 ->YmR(memory s)n i<>n|leaf_block=>True end.
Definition Ymw {F}(s:state 64 F)h live kinds:=
holds(Y2u h kinds live)(memory s) /\holds(Yary live)(memory s) /\Yc2K s live kinds.
Theorem YcT0 {F}(s:state 64 F)h hp live kinds node:
mapped s ->YdT s h hp live kinds ->Ymw s h live kinds ->live node ->
w2n YF<=w2n h ->w2n hp<=w2n Yy ->
YbY s Yc3 Yc2 YF ->Y40 s node hp.
Proof.
intros M Pool(V & Cache & Edges)In Low Cap Layout;destruct Pool as(o & d & sec & Heap & _ & _ & Room & _ & _ & High & _ & Blocks & Graph & _).
pose proof(Edges node In)as E;destruct(kinds node)eqn:K.
- contradiction.
- left;exact(Yjrt s h hp live kinds node M Blocks ltac:(lia)Graph V In K).
- right;exists Yc3,Yc2;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+ pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[Yde]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(Ygs3 s node hp M ltac:(lia)Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+ exact(Yf9q s h hp kinds live node c M Low Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists Yc3,Yc2;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+ pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[Yde]in Size;lia.
+ exact(Yi9j s h hp kinds live node M Low Cap High Blocks Graph V Cache In K E Layout).
Qed.
End Qak5.

Module QaAe.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qfh QwB QaL Qtq.
Lemma Ylp1 kinds live a:YaeC kinds live a ->
exists n off,live n /\a=(n+n2w off)%w /\off+8<=Yde(kinds n) /\
(kinds n=leaf_block ->off<48) /\(kinds n=branch_block ->off<160).
Proof.
intros(n & In & [->|Edge]).
- exists n,0;rewrite(proj1 WORD_ADD_0);split;[exact In|destruct(kinds n);cbn[Yde];repeat split;try congruence;lia].
- destruct(kinds n)eqn:K in Edge;try contradiction.
+ exists n,48;rewrite K;repeat split;try assumption;try discriminate;cbn[Yde];lia.
+ destruct Edge as(i & I & ->);exists n,(32+i*8);rewrite K;unfold slot_address;repeat split;try assumption;try discriminate;cbn[Yde];lia.
Qed.
Lemma Yay7 kinds live a:YbRW kinds live a ->
exists n off,live n /\a=(n+n2w off)%w /\off+8<=Yde(kinds n) /\
((kinds n=leaf_block /\48<=off) \/(kinds n=branch_block /\160<=off)).
Proof.
intros(n & k & In & V & Pos);destruct(kinds n)eqn:K in V;try discriminate V;injection V as <-;
destruct Pos as[->| ->].
all:eexists n;eexists;split;[exact In|split;[reflexivity|rewrite K;cbn[Yde];intuition lia]].
Qed.
Theorem Yf33(hp:word64)live kinds h:YjG(w2n hp)live kinds ->
Yh8(cells(Yli kinds live))(cells(Y2u h kinds live)).
Proof.
intros(Fit & Sep)a X V;destruct(Ylp1 _ _ _ X)as(n & i & Nn & A & Bi & L & B).
destruct(Yay7 _ _ _ V)as(m & j & Mm & A' & Bj & K).
pose proof(Fit _ Nn)as Fn;pose proof(Fit _ Mm)as Fm;pose proof(w2n_lt hp)as Hp.
assert(S:w2n a=w2n n+i)by(rewrite A,Yq;lia).
assert(T:w2n a=w2n m+j)by(rewrite A',Yq;lia).
destruct(decide(n=m))as[->|D];[destruct K as[(Kl & J)|(Kb & J)];[specialize(L Kl)|specialize(B Kb)];lia|destruct(Sep n m Nn Mm D);lia].
Qed.
End QaAe.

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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import alignment.
Import QL0 Qak5 QwB QaAe Qfh Qakw QaL Qat6 Qtq QzW QYC QWH QO8 QOc Qm2 Qxy QTn Qad Qjd.
Theorem Ydwj {F}(s t:state 64 F)h hp next live kinds:
YdT s h hp live kinds ->Ymw s h live kinds ->aligned 3 hp ->w2n hp<=w2n next ->Yo t next ->
(forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YdT t h next live kinds /\Ymw t h live kinds.
Proof.
intros(out & dst & sec & Hp & Hash & Idx & Room & WS & DS & Above & Sec & Blocks & Graph & Paths & High)
(Values & Cache & Edges)Al Grow Next Gl Dom Be Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=Yde(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yq by lia;lia. }
assert(G:forall a,YaeC kinds live a ->memory t a=memory s a).
{ intros a(n & In & Edge);pose proof(proj1 Blocks n In);destruct(Yat3(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
assert(H:forall n,live n ->YtN(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n I K off O;apply Field;[exact I|destruct K as[->| ->];cbn[Yde];lia]. }
split.
- exists out,dst,sec;split;[exact Next|rewrite !Gl by auto].
split;[exact Hash|split;[exact Idx|split;[lia|split;[exact WS|split;[exact DS|split;[exact Above|]]]]]].
split;[rewrite Old;[exact Sec|rewrite Yq by lia;lia]|split].
+ split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)].
+ split;[exact(holds_local(Yli kinds live) (memory s) (memory t)G Graph)|split].
* intros n I K;destruct(Paths n I K)as(key & len & P & L & V & Away);exists key,len.
rewrite !H by(assumption || auto);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct V as[Z|(Fit & Bytes)];[left;exact Z|right;split;[lia|]].
assert(Nib:forall a,YJY key(w2n len)a ->memory t a=memory s a).
{ intros a Cell;pose proof(YaPE key len(w2n hp)a Fit Limit Cell);apply Old.
assert(A:aligned 3 a)by(destruct Cell as(i & _ & ->);unfold byte_align;apply aligned_align).
apply aligned_iff in Al,A;change(w2n hp mod 8=0)in Al;change(w2n a mod 8=0)in A;lia. }
pose proof(holds_local(YeLd(memaddrs s)(be s)key(w2n len))_ _ Nib Bytes)as Fm.
intros i I0;destruct(Fm i I0)as(w & W & Small);exists w;split;[unfold Yg7;rewrite Dom,Be;exact W|exact Small].
* intros n I K key len P L;rewrite H in P,L by(assumption || auto);exact(High n I K key len P L).
- split.
+ apply(holds_local(Y2u h kinds live)(memory s)(memory t));[|exact Values];intros a Cell;destruct(Yay7 _ _ _ Cell)as(n & off & I & -> & Fit & _);exact(Field n off I Fit).
+ split.
* apply(holds_local(Yary live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(Yoo(kinds n));lia].
* intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
-- rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
-- intros i B;unfold YmR;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QaSo.

Module QboP.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Qah Qhp QJ.
Definition YbGH(f:funname):bool:=List.existsb(fun k=>bool_decide(f=k))
(strlit "alloc"::strlit "scratch_alloc"::strlit "scratch_mark"::strlit "scratch_release"::strlit "trap_with"::YcQd).
Lemma YiKe key:key=strlit "mpt_hash_scratch" \/key=strlit "mpt_key_scratch" ->
List.forallb(entry_ok key YbGH)(functions guestAst)=true /\
keeps_key key YbGH(Yh guestFn__node_rlp_fill)=true.
Proof. intros[->| ->];vm_compute;auto. Qed.
Theorem YgLG {F}(s t:state 64 F)p key:
code s=Yi ->reached(Yh guestFn__node_rlp_fill)s p t ->
key=strlit "mpt_hash_scratch" \/key=strlit "mpt_key_scratch" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C At K;destruct(YiKe key K)as(Closed & Root).
exact(proj2(Yam key YbGH Closed _ _ _ _ C Root At)).
Qed.
End QboP.

Module QbWn.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters.
Import Qav QiQ Qpm QoR QaCY Qfk QaC QbqP QnI Qad QoS Qmf Qa7.
Lemma YfuF {F}(s t:state 64 F)kf kn fr node hp:
code s=Yi ->Ya s kf fr ->Ya s kn node ->Yo s hp ->w2n hp<=w2n Yy ->
w2n Yy<=w2n fr ->w2n fr+48<=dimword 64 ->
evaluate(Call(Some(None,None))(strlit "_node_rlp_begin")[Var Local kf;Var Local kn],s)=(None,t) ->
memory t(fr+n2w 16)%w=memory s(fr+n2w 16)%w.
Proof.
intros C Fr Node Hp Fit Low Room Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & ret & u & Args & L & Exec & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Fr,Node in Args;injection Args as <-.
rewrite C in L;destruct(YaLH _ _ _ _ _ _ _ _ _ _ YbUy L)as(-> & -> & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Fe:Ya en(strlit "fr")fr)by(unfold en,Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(Ydjt en u hp fr ret C Hp Fit Fe Exec);try(unfold YaPS;right;rewrite Yq by lia;lia);
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Theorem Ye20 {F}(s t:state 64 F)fr node hp:
code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->Yo s hp ->
w2n hp<=w2n Yy ->w2n Yy<=w2n fr ->w2n fr+48<=dimword 64 ->
evaluate(Yats,s)=(None,t) ->memory t(fr+n2w 16)%w=Word(n2w 0).
Proof.
intros C Fr Node Hp Cap Low Room Run;destruct(Ya3 _ _ _ _ Run)as(x & S0 & R);destruct(Ya3 _ _ _ _ R)as(y & S8 & E);destruct(Ya3 _ _ _ _ E)as(u & S16 & Call).
destruct(header_store s x _ fr 0(panLang.Const(n2w 0))(n2w 0)Fr eq_refl S0)as(Lx & Gx & _).
assert(Fx:Ya x(strlit "fr")fr)by(unfold Ya;rewrite Lx;exact Fr).
assert(Nx:Ya x(strlit "node")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8(Var Local(strlit "node"))node Fx Nx S8)as(Ly & Gy & _).
assert(Fy:Ya y(strlit "fr")fr)by(unfold Ya;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16(panLang.Const(n2w 0))(n2w 0)Fy eq_refl S16)as(Lu & Gu & W).
rewrite(YfuF u t(strlit "fr")(strlit "node")fr node hp);try assumption.
- rewrite W;destruct(decide _);congruence.
- rewrite(evaluate_code_invariant _ _ _ _ S16),(evaluate_code_invariant _ _ _ _ S8),(evaluate_code_invariant _ _ _ _ S0);exact C.
- unfold Ya;rewrite Lu,Ly,Lx;exact Fr.
- unfold Ya;rewrite Lu,Ly,Lx;exact Node.
- unfold Yo;rewrite Gu,Gy,Gx;exact Hp.
Qed.

Theorem Yh1i {F}(s t:state 64 F)q parent node hp:
code s=Yi ->Ya s(strlit "cf")q ->Ya s(strlit "top")parent ->Ya s(strlit "child")node ->
Yo s hp ->w2n hp<=w2n Yy ->w2n Yy<=w2n q ->w2n q+48<=dimword 64 ->
evaluate(YbeJ,s)=(None,t) ->memory t(q+n2w 16)%w=Word(n2w 0).
Proof.
intros C Cf Top Node Hp Cap Low Room Run;destruct(YdmR s t q parent node Cf Top Node Run)as(u & Tail & Lu & Gu & Cu & W).
destruct(Ya3 _ _ _ _ Tail)as(v & Call & Assign);destruct(YcU _ _ _ _ Assign)as(w & _ & ->).
change(memory v(q+n2w 16)%w=Word(n2w 0));rewrite(YfuF u v(strlit "cf")(strlit "child")q node hp);try assumption.
- rewrite W;cbn[Ych5 written_value];destruct(decide((q+n2w 16)%w=(q+n2w 16)%w));congruence.
- exact(eq_trans Cu C).
- unfold Ya;rewrite Lu;exact Cf.
- unfold Ya;rewrite Lu;exact Node.
- unfold Yo;rewrite Gu;exact Hp.
Qed.
End QbWn.

Module QaU2.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaSZ QaUr QaRH QL0 QwB QaL QnY Qaqg Qad QbY Qav.
Theorem Yf9u {F}(s t:state 64 F)h hp live kinds node q:
mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")node ->
YdT s h hp live kinds ->live node ->w2n hp<=w2n Yy ->
YbY s Yc3 Yc2 YF ->YN2 s q node ->
evaluate(YGn,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M Top Nd Pool InN Fit Scratch Data E a Region.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Fr:Ya en(strlit "fr")q)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya en(strlit "node")node)by reflexivity.
assert(P:YbDF en node(Yij a(memory s a))).
{ apply(YgDR en h hp h live kinds node a(memory s a)Pool InN(N.le_refl _)Fit Scratch).
right;exact Region. }
exact(YdHI en mid node q(Yij a(memory s a))rv M Fr N Data P eq_refl Run).
Qed.
End QaU2.

Module QaU3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Parameters.
Import Qakw Qfh QwB QaL QnY Qa9f QaUr Qa70 Qee QbY Qaqg Qad QO8.
Theorem YcQk {F}(s t:state 64 F)hp live kinds fr node a:
mapped s ->Yo s hp ->YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->live node ->
w2n YF<=w2n a ->w2n a+8<=w2n hp ->~Yvg live kinds a ->
YbY s Yc3 Yc2 YF ->
Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YN2 s fr node ->evaluate(YGn,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros M H Blocks Graph In Low Room Outside(St & Pad & _ & _ & RS & RP)Top Nd Info Run.
assert(Apart:forall n j,live n ->j<32 ->a<>(n+n2w j)%w).
{ intros n j Nn J Eq;apply Outside;exists n;split;[exact Nn|rewrite Eq,Yq;pose proof(Yoo(kinds n));pose proof(proj1 Blocks n Nn);pose proof(w2n_lt hp);lia]. }
apply(YfYn s t fr node hp a M Top Nd Info H Room);[|exact Run].
intros[E|[E|[(_ & st & pad & S & P & Over)|(c & Slot & Need & E)]]].
- exact(Apart node 8 In ltac:(lia)E).
- exact(Apart node 16 In ltac:(lia)E).
- rewrite St in S;rewrite Pad in P;injection S as <-;injection P as <-;unfold YnM in Over;lia.
- exact(Apart c 24(YdMv s live kinds node c Graph In(proj1 Need)Slot)ltac:(lia)E).
Qed.
End QaU3.
