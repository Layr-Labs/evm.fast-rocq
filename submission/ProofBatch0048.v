From Candidate Require Import ProofBatch0044 ProofBatch0012 ProofBatch0000 ProofBatch0007 ProofBatch0036 ProofBatch0035 ProofBatch0003 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0026 ProofBatch0028 ProofBatch0039 ProofBatch0005 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0034 ProofBatch0032 ProofBatch0002 ProofBatch0030 ProofBatch0006 ProofBatch0040 ProofBatch0023 ProofBatch0013 ProofBatch0045 ProofBatch0037 ProofBatch0042 ProofBatch0021 ProofBatch0047 ProofBatch0041 ProofBatch0043 ProofBatch0009 ProofBatch0027 ProofBatch0011 ProofBatch0014 ProofBatch0033 ProofBatch0017 ProofBatch0046 ProofBatch0022 ProofBatch0008 ProofBatch0018 ProofBatch0031 ProofBatch0038.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words byte alignment.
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
Module QaOx.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaOu QaOH QaOv QaOw.
Theorem YcWS {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node key level len top:code start=Yh ->reached origin start Yi8 s ->Ya s(strlit "node")node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "top")top ->Yd3 s h hp live kinds ->live node ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yi8,s)=(None,t) ->
(Ya t(strlit "res")node/\Yd3 t h hp live kinds/\YcA t hdr/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")top) \/
(exists u z,reached origin start(Ys3 true)u/\
Yd3 u h hp live kinds/\YcA u hdr/\Ya u(strlit "node")node/\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w/\YcVS u top key level len/\evaluate(Ys3 true,u)=(None,z)).
Proof.
intros C At N Nz Tag K Lv Len Top Pool In Low Table E.
pose proof(YP _ _ C _ _ At)as Cs.
destruct(YcWQ start s t node C At N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcWR start s u z h hp live kinds hdr node key level len top C Site Path Cs N Tag K Lv Len Top Pool In Low Table Run)as[(R&P&T&Off&End)|(x&y&Next&P&T&Nx&Fit&Cursor&Push)].
- left;set(pre:=set_var(strlit "go")(ValWord(n2w 0))s).
split;[exact(YcI pre z(strlit "k")(strlit "res")node ltac:(discriminate)R)|].
split;[exact P|split;[exact T|split;[exact(YcI pre z(strlit "k")(strlit "go")(n2w 0)ltac:(discriminate)Off)|exact(YcI pre z(strlit "k")(strlit "top")top ltac:(discriminate)End)]]].
- destruct(YcGO s u node Cs N Path)as(_&_&W).
destruct(Ybi3(YcGN s(theWord(memory s node)))u node Cs(YcGP s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
assert(Same:memory u(node+n2w 40)%w=memory s(node+n2w 40)%w).
{ apply Away;intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
rewrite Same in Fit;right;exists x,y;auto 10.
Qed.
End QaOx.
Module QaOy.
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
Import QLM Qcl QaT QcP QaM QHP Qao QqT Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD QrF QL3 QMb QMx Qt9 Qau QfT QLy Qub QbH QvU QMz QII QMw QMq QGN QDV QIr QjP QaG QHW Qfv QaKZ QaL Qah Qa1 Qlb Qec QcX QMW QaKW QbJ Qir QF2 QGt QaKb Qch QM9 QaY Qfu.
Import Qa2 QPV QaFm Qa6G Qa6H Qlf QlR QcD Q0C QaLt QaKy QZo.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qay Qam QaLr QaLs Qaw QaB QaM8 Q6q QPG QaLq QaLu QaMH QRR QaLv QjY QWH QzY QS9 QaOo QcE QaOG QaOx.
Definition YcWT {F}{origin:prog 64}(start:state 64 F)h hp live kinds hdr node key level len:=exists u z,reached origin start(Ys3 true)u/\Yd3 u h hp live kinds/\
YcA u hdr/\Ya u(strlit "node")node/\YcVS u(n2w 0)key level len/\evaluate(Ys3 true,u)=(None,z).
Theorem YcWU {F}{origin:prog 64}(start s mid:state 64 F)h hp live kinds node hdr key level len:code start=Yh ->reached origin start(While Ye3 Yi8)(delete_start s) ->w2n hdr<=w2n h ->YcA s hdr ->Yd3 s h hp live kinds ->live node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->evaluate(While Ye3 Yi8,delete_start s)=(None,mid) ->
(Ya mid(strlit "res")node/\Yd3 mid h hp live kinds/\YcA mid hdr/\eval mid YiT=Some(ValWord(n2w 0))) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w/\YcWT(origin:=origin)start h hp live kinds hdr node key level len).
Proof.
intros C At Low Table Pool In Nz Tag N K Lv Len Run;set(entry:=delete_start s)in*.
assert(Top:Ya entry YbL(n2w 0))by reflexivity.
assert(Args:Ya(dec_clock entry)(strlit "node")node/\Ya(dec_clock entry)(strlit "key")key/\Ya(dec_clock entry)(strlit "level")level/\Ya(dec_clock entry)(strlit "klen")len).
{ unfold entry,delete_start,Ya;cbn[dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Nd&Ky&Lvl&Ln).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry Ye3=Some(ValWord(n2w 1)))by reflexivity;rewrite Go in Run;cbn[bool_decide]in Run.
destruct(clock entry=?0)eqn:B;[discriminate Run|apply N.eqb_neq in B].
destruct(evaluate(Yi8,dec_clock entry))as[[v|]u]eqn:Row.
- pose proof(YfT Yi8 eq_refl _ _ _ Row)as Ord;destruct v;try contradiction;discriminate Run.
- pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ Go ltac:(discriminate)B))as Site.
destruct(YcWS start(dec_clock entry)u h hp live kinds hdr node key level len(n2w 0)C Site Nd Nz Tag Ky Lvl Ln Top Pool In Low Table Row)as[(R&P&T&Off&Stack)|(x&y&Next&P&T&Nx&Fit&Cursor&Push)].
+rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Stop:eval u Ye3=Some(ValWord(n2w 0)))by(cbn[Ye3 Yyf eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as<-;left;split;[exact R|split;[exact P|split;[exact T|cbn[YiT Yyf eval];rewrite Stack;reflexivity]]].
+right;split;[exact Fit|exists x,y;auto 8].
Qed.
End QaOy.
Module QaOz.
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
Import QLM Qcl QaT QcP QaM QHP Qao QqT Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD QrF QL3 QMb QMx Qt9 Qau QfT QLy Qub QbH QvU QMz QII QMw QMq QGN QDV QIr QjP QaG QHW Qfv QaKZ QaL Qah Qa1 Qlb Qec QcX QMW QaKW QbJ Qir QF2 QGt QaKb Qch QM9 QaY Qfu.
Import Qa2 QPV QaFm Qa6G Qa6H Qlf QlR QcD Q0C QaLt QaKy QZo.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qay Qam QaLr QaLs Qaw QaB QaM8 Q6q QPG QaLq QaLu QaMH QRR QaLv QjY QWH QzY QS9 QaOo QcE QaOx Qyk QaOy.
Theorem YcWV {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds node hdr key level len ret:code start=Yh ->reached origin start(Yi guestFn__mpt_delete_node_body)s ->w2n hdr<=w2n h ->YcA s hdr ->Yd3 s h hp live kinds ->live node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->evaluate(Yi guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node/\Yd3 t h hp live kinds/\YcA t hdr) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w/\YcWT(origin:=origin)start h hp live kinds hdr node key level len).
Proof.
intros C At Low Table Pool In Nz Tag Nd K Lv Len E.
do 3(let val:=fresh "v" in let fin:=fresh "after" in let Inner:=fresh "Inner" in let Tail:=fresh "Tail" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val&fin&Read&_&Inner&Tail& ->);injection Read as<-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While Ye3 Yi8)(Seq(While YiT Yp8)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Visit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Ye3 Yi8,delete_start s))as[[o|]u]eqn:D.
- injection E as ->_;exact(False_rect _(YfT(While Ye3 Yi8)eq_refl _ _ _ D)).
- destruct(YcWU start s u h hp live kinds node hdr key level len C Visit Low Table Pool In Nz Tag Nd K Lv Len D)as[(Res&P&T&Off)|Push];[|right;exact Push].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn[evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(Yl7 u _(Var Local(strlit "res"))node ret Res E)as(-> & ->);left;auto.
Qed.
End QaOz.
Module QaP0.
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
Import QLM Qcl QaT QcP QaM QHP Qao QqT Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD QrF QL3 QMb QMx Qt9 Qau QfT QLy Qub QbH QvU QMz QII QMw QMq QGN QDV QIr QjP QaG QHW Qfv QaKZ QaL Qah Qa1 Qlb Qec QcX QMW QaKW QbJ Qir QF2 QGt QaKb Qch QM9 QaY Qfu.
Import Qa2 QPV QaFm Qa6G Qa6H Qlf QlR QcD Q0C QaLt QaKy QZo.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qay Qam QaLr QaLs Qaw QaB QaM8 Q6q QPG QaLq QaLu QaMH QRR QaLv QjY QWH QzY QS9 QaOo QcE QH2 Qyk QaOz QaOy.
Lemma YcWW {F} kind f args(s t:state 64 F):evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[p[ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem YcWX {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds node hdr key level len ret:code start=Yh ->reached origin start Y5l s ->w2n hdr<=w2n h ->YcA s hdr ->Yd3 s h hp live kinds ->live node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->evaluate(Y5l,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node/\path_returned_root t h node/\YcA t hdr) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w/\YcWT(origin:=origin)start h hp live kinds hdr node key level len).
Proof.
intros Cstart At Low Table Pool In Nz Tag Node K Lv Len E;pose proof(YP _ _ Cstart _ _ At)as C.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&mark&z&last& [= <-] &Look&_&Mark&_&Site&Tail& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->;apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail)as(v&fin&Read&_&Next&Body& ->);injection Read as<-;clear Tail Site;rename Body into Tail;rename Next into Site).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run a b caller))as BodySite;destruct(Ydv a b caller end_ ret ltac:(intros x y v R;destruct(YcJr _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
destruct(YcJr _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Visit:reached origin start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact BodySite|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact(YcWW _ _ _ caller _ Try)]]]. }
assert(Nd:Ya caller(strlit "node")node)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Ya caller(strlit "key")key/\Ya caller(strlit "klen")len/\Ya caller(strlit "level")level).
{ unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Kc&Lc&Vc).
cbn[OPT_MMAP eval]in A;rewrite Nd,Kc,Lc,Vc in A;injection A as<-.
assert(D:FLOOKUP Yh(strlit "_mpt_delete_node_body")=Some(YNH,(Yi guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yh)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:Ya entry(strlit "key")key/\Ya entry(strlit "level")level/\Ya entry(strlit "klen")len).
{ unfold entry,Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Key as(Ky&Lvl&Ln).
destruct(YcWV start entry finish h hp live kinds node hdr key level len rv Cstart Visit Low Table Pool In Nz Tag N Ky Lvl Ln Inner)as[(-> &P&Ready)|Push];[|right;exact Push].
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in*;destruct(YaD a b done_ last ret eq_refl End)as(u&Release&Return)end.
assert(Cf:code done_=Yh)by(change(code finish=Yh);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcJs done_ u _ Cf Release)as(Loc&Memory&Globals).
assert(Res:Ya u(strlit "res")node)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yl7 u _(Var Local(strlit "res"))node ret Res Return)as(-> & ->).
left;split;[reflexivity|split].
- change(path_returned_root u h node);pose proof(evaluate_invariants _ _ _ _ Release)as(Dom&_&Endian&_).
assert(Own:path_returned_root done_ h node)by(apply Y59;exists hp,live,kinds;exact(conj P(or_intror In))).
unfold path_returned_root,Yvs,Ywk,Yx9,YyS,YboC,Yhv;rewrite Dom,Endian,Memory,(Globals(strlit "heap_ptr")ltac:(discriminate)),(Globals(strlit "mpt_hash_scratch")ltac:(discriminate)),(Globals(strlit "mpt_key_scratch")ltac:(discriminate));exact Own.
- change(YcA u hdr).
apply(Yqk done_ u hdr hdr Ready(N.le_refl _));[exact(Globals(strlit "bs")ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
End QaP0.
Module QaP1.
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
Import QLM Qcl QaT QcP QaM QHP Qao QqT Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD QrF QL3 QMb QMx Qt9 Qau QfT QLy Qub QbH QvU QMz QII QMw QMq QGN QDV QIr QjP QaG QHW Qfv QaKZ QaL Qah Qa1 Qlb Qec QcX QMW QaKW QbJ Qir QF2 QGt QaKb Qch QM9 QaY Qfu.
Import Qa2 QPV QaFm Qa6G Qa6H Qlf QlR QcD Q0C QaLt QaKy QZo.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qay Qam QaLr QaLs Qaw QaB QaM8 Q6q QPG QaLq QaLu QaMH QRR QaLv QjY QWH QzY QS9 QaOo QcE Qzl QaP0 QaOy QaMI.
Definition YcWY {F}(s:state 64 F)h hdr node:=exists key len hp live kinds,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n len/\live node/\kinds node=extension_block/\YcWT(origin:=YBy)s h hp live kinds hdr node key(n2w 0)len.
Theorem YcWZ {F}(start s t:state 64 F)h node hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBy s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YXL s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(YBy,s)=(None,t) ->(path_replacement t h/\YcA t hdr) \/YcWY s h hdr node.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;destruct(YcJz s h Forest)as(key&len&Pair&hp&out&dst&root&sec&live&kinds& (Ptr&Hash&Idx&Room&GLo&KLow&Above& (R&Secure) &Blocks&Graph&Valid&Paths&High) &_).
rewrite Cell in R;injection R as<-;destruct Valid as[Bad|In];[contradiction|].
assert(Pool:Yd3 s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached YBy s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact(reached_root _ _)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YET;exact E]]]. }
change(OPT_MMAP(eval s)Y5k=Some vs)in Args;unfold Y5k in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Ya entry(strlit "key")key/\Ya entry(strlit "level")(n2w 0) /\Ya entry(strlit "klen")len).
{ unfold entry,Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Keys as(Ky&Lv&Ln).
destruct(YcWX s entry z h hp live kinds node hdr key(n2w 0)len v(YP _ _(proj1 M)_ _ At)Visit Low Table Pool In Nz Tag N Ky Lv Ln Run)as[(-> &Ready&T)|(Fit&Push)].
- left;split;[|exact T];eapply(YcJw _ h node);[| |exact Ready];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
- assert(Kind:kinds node=extension_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
right;exists key,len,hp,live,kinds;replace(len-n2w 0)%w with len in Fit by word_ring;auto 8.
Qed.
End QaP1.
Module QaP2.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qnw Qg5 QeY QaL QaDg QaK1 QaDe QaP Qjy.
Import extra.
Import QaKE QGr Qub Qiy Q3M QC6 QLy Qa5.
Definition YcWa(q parent node seg len:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(Yb8O parent node seg len) /\a=(q+n2w i)%w;holds:=fun m=>forall i w,List.In(i,w)(Yb8O parent node seg len) ->m(q+n2w i)%w=panSem.Word w|}.
intros m m' Same Old i w Member;rewrite Same;[apply Old;exact Member|exists i,w;auto].
Defined.
Theorem YcWb {F}(s t:state 64 F)fp sp parent node seg len:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbL parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->evaluate(Ys3 true,s)=(None,t) ->exists q,Ya t YbL q/\globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q/\w2n q+40<=w2n sp/\holds(YcWa q parent node seg len)(memory t).
Proof.
intros C Sp Fp Range Top N S L E.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,YzS in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(YyZ(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(q:=Yqi(n2w 40)sp)in*;specialize(Room Range);change(w2n q+40<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q)by reflexivity.
assert(Other:forall k w,k<>strlit "fr" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[change(strlit "fr"=k)in Eq;congruence|exact W]. }
destruct(Yb8V entry u q parent node seg len Q(Other YbL parent ltac:(discriminate)Top) (Other(strlit "node")node ltac:(discriminate)N) (Other(strlit "seg")seg ltac:(discriminate)S) (Other(strlit "sl")len ltac:(discriminate)L)Fill)as(G&New&Par&Stores).
exists q;split;[apply YcI;[discriminate|exact New]|split;[exact(eq_trans G Gl)|split;[exact Above|split;[exact Room|]]]].
intros i w Member;change(memory u(q+n2w i)%w=panSem.Word w);rewrite Stores.
destruct Member as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as<- <-;rewrite YUa;try reflexivity;repeat constructor.
Qed.
End QaP2.
Module QaP3.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz.
Definition YcWc {F}(u z:state 64 F) (hp node:word 64):=exists parent q sp seg sl,Ya u YbL parent/\Ya u(strlit "seg")seg/\Ya u(strlit "sl")sl/\
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\Ya z YbL q/\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q) /\w2n hp<=w2n q/\w2n q+40<=w2n sp/\
holds(YcWa q parent node seg sl)(memory z) /\
(forall lvl,Ya u(strlit "level")lvl ->Ya z(strlit "level")(lvl+sl)%w).
Definition YcWd {F}(s:state 64 F)h hdr node:=exists key len hp live kinds u z child,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n len/\
reached YBy s(Ys3 true)u/\evaluate(Ys3 true,u)=(None,z) /\
Ya u(strlit "node")node/\live node/\kinds node=extension_block/\
child=theWord(memory u(node+n2w 48)%w) /\Ya z(strlit "node")child/\YgI live child/\
Yd3 z h hp live kinds/\YcA z hdr/\
(forall k l,Ye2 u h hp live kinds k l ->Ye2 z h hp live kinds k l) /\YcWc u z hp node/\YcVS u(n2w 0)key(n2w 0)len.
Theorem YcWe {F}(start s t:state 64 F)h hdr node lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YBy s ->w2n hdr<=w2n h ->evaluate(YBy,s)=(None,t) ->lower<=clock t ->YcWY s h hdr node ->YcWd s h hdr node.
Proof.
intros M B Prior Saved Site Low E End(k&l&hp&live&kinds&Pair&Fit&In&Kind&u&z&At&Pool&Table&N&Cursor&Run).
pose proof(Yn _ _ _ _ _ _ Site At)as Reach.
pose proof(Ywm _ _ _ _ At)as Bound;rewrite E in Bound;cbn[snd]in Bound.
pose proof(YcH2 start u(Ys3 true)lower M B Prior Saved eq_refl Reach ltac:(lia))as Arenas.
destruct(YcWO start u z h hp live kinds hdr node M Arenas Reach N Pool Table Low Run)as(Post&T&Keep).
destruct Arenas as(base&fp&sp& (Heap&Fp&Sp) &_&BoundHP&Floor&Order&_).
destruct Pool as(out&dst&sec&Hp&_&_&_&_&_&_&_&Blocks&Graph&_);rewrite Hp in Heap;injection Heap as<-.
destruct(YcH0 start u true M Reach)as(parent&Top).
destruct(YcWN start u node(proj1 M)Reach N)as(_&seg&sl&S&L).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Ydr]in Room.
pose proof(YcFh u z node seg sl parent sp fp(YP _ _(proj1 M)_ _ Reach)Sp Fp Order Top N S L ltac:(lia)Run)as Child.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge.
destruct(YcWb u z fp sp parent node seg sl(YP _ _(proj1 M)_ _ Reach)Sp Fp Order Top N S L Run)as(q&TopZ&Gz&Lo&Hi&Words).
assert(Rec:YcWc u z hp node).
{ exists parent,q,sp,seg,sl;split;[exact Top|split;[exact S|split;[exact L|split;[exact Sp|split;[exact TopZ|]]]]].
split;[rewrite Gz,FLOOKUP_UPDATE;reflexivity|split;[lia|split;[exact Hi|split;[exact Words|]]]].
intros lvl Lev;exact(YcE3 u z lvl sl Lev L Run). }
exists k,l,hp,live,kinds,u,z,(theWord(memory u(node+n2w 48)%w)).
repeat first[assumption|reflexivity|split].
Qed.
Theorem YcWf {F}(start s t:state 64 F)h hdr node lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YBy s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YXL s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(YBy,s)=(None,t) ->lower<=clock t ->
(path_replacement t h/\YcA t hdr) \/YcWd s h hdr node.
Proof.
intros M B Prior Saved At H R Forest Cell Nz Tag Low Table E Time.
destruct(YcWZ start s t h node hdr M B At H R Forest Cell Nz Tag Low Table E)as[Done|Push];[left;exact Done|].
right;exact(YcWe start s t h hdr node lower M B Prior Saved At Low E Time Push).
Qed.
End QaP3.
Module QaP4.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Qoi Qzl QjP QaY Qfu QaB QaKz Qql Qaw QaC QaL2 QsA Q6q QaM6 QcE QaMM.
Theorem YcWg(track:bool) {F}(s t:state 64 F)hdr h n ptr len ret:code s=Yh ->path_returned_root s h n ->n<>n2w 0 ->theWord(memory s n)=n2w 1 ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(YVk,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\path_returned_root t h n/\(Ym3 track)t hdr.
Proof.
intros C Own Nz Tag Nd P L Low Table E.
destruct(YcL4 s t h n ptr len ret C Own Nz Tag Nd P L E)as(R&After).
split;[exact R|split;[exact After|]].
destruct Own as(hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Lo&Idx&Above&Sec&Blocks&Graph& [Z|In] &_);[contradiction|].
pose proof(proj1(Graph n In))as T;rewrite Tag in T.
assert(K:kinds n=leaf_block)by(destruct(kinds n);first[reflexivity|discriminate T]).
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Ydr]in Fit.
specialize(Above n In);pose proof(w2n_lt hp)as Limit.
destruct(YcIA s t n ptr len ret C Nd P L E)as(_&G&Away).
apply((YcVF track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
End QaP4.
Module QaP5.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE.
Theorem YcWh(track:bool) {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y7S s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds ek el ->Ye2 s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(Y7S,s)=(Some(panSem.Return ret),t) ->(Ym3 track)t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL Low Table E.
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
assert(Tz:(Ym3 track)after hdr).
{ apply((YcVF track)s after hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals z=globals s);reflexivity|exact D|intros a _ _;change(memory z a=memory s a);rewrite(f_equal fst Obs:memory z=memory s);reflexivity]. }
apply((YcVR track)start after u h hp live kinds ek el rk rl pl ptr size ret hdr M B Site(P Pool)(K _ _ Old)(K _ _ Incoming));try assumption.
all:unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End QaP5.
Module QaP6.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaL2 QaMM Qyk QaMN QsA Qw0 QaP4 QaP5 QcE.
Theorem YcWi(track:bool) {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn__insert_into_leaf)s ->Yd3 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ye2 s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(Yi guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->(Ym3 track)t hdr.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL Low Table E.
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
- injection Run as -> <-;assert(Own:path_returned_root en h node)by(apply Y59;exists hp,live,kinds;exact(conj Pool(or_intror In))).
exact(proj2(proj2((YcWg track)en mid hdr h node ptr size ret C Own Nz Tag Nd P Ln Low Table Probe))).
- destruct(YcL5 en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
destruct(YVR en mid h hp live kinds Mem G D BE)as(PoolAfter&KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Tm:(Ym3 track)mid hdr).
{ apply((YcVF track)en mid hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact D|intros addr _ _;rewrite Mem;reflexivity]. }
apply((YcWh track)start mid z h hp live kinds ek el rk rl ptr size ret hdr M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming));try assumption.
all:unfold Ya;rewrite Loc;assumption.
Qed.
End QaP6.
Module QaP7.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaL2 QaMM Qyk QaMN QsA Qw0 QaMO QaM7 QPV Qfv Qa6G QNp Qqo QaM6 QaP6 QaOo QcE QaMP.
Lemma YcWj(track:bool) {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size hdr:let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Yd3 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ye2 s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(call,s)=(None,t) ->(Ym3 track)t hdr.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL Low Table E.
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
exact((YcWi track)start en z h hp live kinds node rk rl ptr size v hdr M B Site Pool In Kind Nz Buf Nd K Ln P Sz Low Table Run).
Qed.
Theorem YcWk(track:bool) {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yta s ->Yd3 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ye2 s h hp live kinds(key+level)%w(len-level)%w ->Ynx s key len level ptr size ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(Yta,s)=(None,t) ->(Ym3 track)t hdr.
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Low Table E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YP _ _(proj1 M)_ _ At)as C.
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
assert(Own:path_returned_root en h node)by(apply Y59;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcWE track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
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
exact((YcWj track)start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size hdr M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Low Tu Choice).
Qed.
Definition YcWl {F} := @YcWk true F.
End QaP7.
Module QaP8.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY QaMH QaL2 QaMM Qyk QaMN QsA Qw0 QaMO QaM7 QPV Qfv QNp Qqo QaM6 QaMP QaLz Qa6S Qds Qua QaY Qfu QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QaLS QaP7 QcE QaOb.
Theorem YcWm {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yec s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Yd3 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ye2 s h hp live kinds(key+level)%w(len-level)%w ->Ynx s key len level ptr size ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yec,s)=(None,t) ->YcVy t hdr.
Proof.
intros M B At N Sl Pool In Kind Nz Buf(K&L&Lv&V&VL)Low Table E.
unfold Yec,outer_step in At,E;cbn[first_loop Yi guestFn__mpt_insert_node body]in At,E.
do 4(let v:=fresh "v" in let u:=fresh "u" in let Next:=fresh "Next" in let Body:=fresh "Body" in
destruct(Yyq _ _ _ _ _ _ _ _ At E)as(v&u&_&Next&Body& ->);clear At E;rename Next into At;rename Body into E).
destruct(Ya3 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya3 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcY _ _ _ _ Reset)as(vr& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "slot")(n2w 0) /\Ynx en key len level ptr size).
{ unfold en,Ynx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Params as(Nd&Slot&Keys).
pose proof(YcWl start en last h hp live kinds node key len level ptr size hdr M B ChoSite Pool In Kind Nz Nd Buf Keys Low Table Choice)as Tab.
destruct(YcL9 start en last h hp live kinds node key len level ptr size M B ChoSite Pool In Kind Nz Nd Buf Keys Choice)as(r&R&Ready&Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
destruct(YcVz last _ hdr r ltac:(rewrite Code;exact(YP _ _(proj1 M)_ _ ChoSite)) (Keep(strlit "slot") (n2w 0)ltac:(discriminate)ltac:(discriminate)Slot)R Tab(Keep(strlit "go") (n2w 0)ltac:(discriminate)ltac:(discriminate)eq_refl)Tail)as(root&Res&Post&Off).
exists root;split;[repeat apply YcI;try discriminate;exact Res|split;[exact Post|unfold inactive in*;repeat apply YcI;try discriminate;exact Off]].
Qed.
End QaP8.
Module QaP9.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY QaMH QaL2 QaMM Qyk QaMN QsA Qw0 QaMO QaM7 QPV Qfv QNp Qqo QaM6 QaMP QaLz QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Qa6S Qds Qua QaY Qfu QZo QaLS QaMQ QaP8 QaOb QcE.
Lemma YcWn {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Ye3 Yec)s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->Yd3 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ye2 s h hp live kinds(key+level)%w(len-level)%w ->Ynx s key len level ptr size ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(While Ye3 Yec,s)=(None,t) ->YcVy t hdr.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys Low Table E;assert(G:eval s Ye3=Some(ValWord(n2w 1)))by(cbn[Ye3 Yyf eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yec,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfT Yec eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yec(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YcWm start(dec_clock s)u h hp live kinds node key len level ptr size hdr M B Site Nd Slot Pool In Kind Nz Buf Keys Low Table Row)as(r&R&Ready&Off).
assert(Stop:eval u Ye3=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Ye3 Yyf eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem YcWo {F}(start s t:state 64 F)h hp live kinds node key len level ptr size ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->Yd3 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ye2 s h hp live kinds(key+level)%w(len-level)%w ->Ynx s key len level ptr size ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yi guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->YcA t hdr.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Low Table Run;rewrite insertion_prologue_checked in Run,At;unfold Yb1f,Yb1e in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1d in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Ye3 Yec,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfT(While Ye3 Yec)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:Ynx entry key len level ptr size)by(unfold entry,Ynx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct(YcWn start entry u h hp live kinds node key len level ptr size hdr M B Site N ltac:(reflexivity)ltac:(reflexivity)Pool In Kind Nz Buf Args Low Table Loop)as(r&R&Ready&Off).
destruct(Yl7 u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exact Ready.
Qed.
End QaP9.
Module QaPA.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY QaMH QaL2 QaMM Qyk QaMN QsA Qw0 QaMO QaM7 QNp Qqo QaM6 QaMP QaLz Qa6S Qds Qua QaY Qfu Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Q0C QaKy QZo QaLv QaLq QaLy QaM0 QaMR QaM1 QaLu Q6q QaP9 QcE.
Theorem YcWp {F}(start s t:state 64 F)h node hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yx4 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YXL s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yx4,s)=(None,t) ->YcA t hdr.
Proof.
intros M B At H Old Own Cell Nz Tag Floor Table E;destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YET;exact E]]]. }
assert(D:FLOOKUP Yh(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcJz s h Own)as(key&len&Pair&hp&out&dst&root&sec&live&kinds&Layout&Data&Upper).
destruct Layout as(Ptr&Hash&Idx&Room&Low&KLow&Above& (Root&Secure) &Blocks&Graph&Valid&Paths&High).
rewrite Cell in Root;injection Root as<-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=leaf_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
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
assert(Buf0:Ye2 entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
exact(YcWo start entry z h hp live kinds node key len(n2w 0)ptr size v hdr M B Visit N Pool In Kind Nz Buf0 Keys Floor Table Run).
Qed.
End QaPA.
Module QaPB.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QOC Quy Qaw Qrr QCh QeM QdD QM0 QaKr QaKq QBz QF1 QaKt QaKp QaKs QaKk QaKu.
Import QO3 QaKv QaAC QaY QaB QaN QU1 Qa6R Qay Qam QaKx QZo QaL0 QaKz QRR Q1H QS9 QaOj QaOi QaOf QaOe QaOZ QcE QaS QaM2 QqT QaKy QaMI Qzl QaLv QaMS QaLq Q6q Q0C QaOp QaOk QaML QaOq QaP3 QaPA Qai.
Definition YcWq {F}(start:state 64 F)h hdr lower:=forall del s t old,let p:=if del:bool then YBy else Yx4 in
reached QG.entry_call start p s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->old<>n2w 0 ->memory s h=Word old ->YXL s h ->
((theWord(memory s old)=n2w 2/\(del=false \/YcWd s h hdr old)) \/theWord(memory s old)=n2w 3) ->YaJ(w2n hdr)(globals s) ->YcA s hdr ->evaluate(p,s)=(None,t) ->lower<=clock t ->path_replacement t h/\YcA t hdr.
Theorem YcWr {F}(start s t:state 64 F)h hdr old lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YcWq start h hdr lower ->reached QG.entry_call start YHP s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YXL s h ->YaJ(w2n hdr)(globals s) ->YcA s hdr ->evaluate(YHP,s)=(None,t) ->lower<=clock t ->path_replacement t h/\YcA t hdr.
Proof.
intros M B Low Prior Saved Remaining Site H Root Cell Forest Floor Table E Time.
destruct(decide(old=n2w 0))as[->|Nz].
{ split;[exact(YcKI start s t h M B Site H Root Forest E)|].
destruct(YcW7 start s t hdr M B Site Root Floor Table E)as(r&R&T);exact T. }
assert(Cases:forall del,reached QG.entry_call start(if del:bool then YBy else Yx4)s ->evaluate((if del then YBy else Yx4),s)=(None,t) ->path_replacement t h/\YcA t hdr).
{ intros del At Run;destruct(decide(theWord(memory s old)=n2w 1))as[Leaf|Other].
- destruct del;split.
+exact(YcKs start s t h old M B At H Root Forest Cell Nz Leaf Run).
+exact(YcWK start s t h old hdr M B At H Root Forest Cell Nz Leaf Low Table Run).
+exact(YcLD start s t h old M B At H Root Forest Cell Nz Leaf Run).
+exact(YcWp start s t h old hdr M B At H Root Forest Cell Nz Leaf Low Table Run).
- assert(Internal:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ assert(NH:theWord(memory s old)<>n2w 0)by(destruct del;[exact(YcL3 start s t old M B At Root Nz Run)|exact(YcL2 start s t old M B At Root Nz Run)]).
destruct(YcJz s h Forest)as(key&len&_&hp&out&dst&root&sec&live&kinds& (_&_&_&_&_&_&_& (R&_) &_&Tags&Valid&_) &_).
rewrite Cell in R;injection R as<-;destruct Valid as[Zero|In];[contradiction|].
pose proof(proj1(Tags old In))as K;destruct(kinds old);[exfalso;apply NH|exfalso;apply Other|left|right];exact K. }
destruct Internal as[Ext|Br].
+destruct del.
*destruct(YcWf start s t h hdr old lower M B Prior Saved At H Root Forest Cell Nz Ext Low Table Run Time)as[Done|Push];[exact Done|].
exact(Remaining true s t old At H Root Nz Cell Forest(or_introl(conj Ext(or_intror Push)))Floor Table Run Time).
*exact(Remaining false s t old At H Root Nz Cell Forest(or_introl(conj Ext(or_introl eq_refl)))Floor Table Run Time).
+exact(Remaining del s t old At H Root Nz Cell Forest(or_intror Br)Floor Table Run Time). }
let g:=eval hnf in YHP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBy Yx4,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in*end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YBy Yx4)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YBy Yx4 s w G))as At.
destruct(negb _)eqn:Side;[exact(Cases true At E)|exact(Cases false At E)].
Qed.
End QaPB.
Module QaPC.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QdD QM0 QaKr QaKq QBz QF1 QaKt QaKp QaKs QaKk QaKu.
Import QO3 QaKv QaAC QaY QaB QaN QU1 Qa6R Qay Qam QaKx QZo QaL0 Q0C QaKz Qzl QRR QaLq Q1H QS9.
Import QaOj QaOi QaOf QaOe QaOZ QcE QaS QaOk QaPB Qai.
Theorem YcWs {F}(start s t:state 64 F)h hdr ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->YcJj s h ->w2n hdr<=w2n h ->YcWA s ->YcA s hdr ->YcWq start h hdr lower ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcA t hdr/\YcJj t h.
Proof.
intros M B Prior Saved At H Own Below Order Table Writes E Time;destruct(YcHw _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcJq start s en h M B At H Own Edge)as(Hm&Data).
destruct(YcEc start s M B At)as(hp&n&P&Cap&_).
assert(Credit:YaJ(w2n hdr)(globals s)).
{ destruct Own as(p&out&dst&root&sec&live&kinds&Ptr&_&_&Room&_);rewrite P in Ptr;injection Ptr as<-;exists hp;split;[exact P|lia]. }
pose proof(YcWC start s en h hdr M B At H Order Credit Table Edge)as T.
pose proof(YcW6 start s en h hdr M B At H Credit Edge)as Floor.
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YDD _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFR en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaD p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YXL(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&out&dst&root&sec&live&kinds&key&len&Graph&Pair&More).
exists hpv,out,dst,root,sec,live,kinds,key,len;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
assert(Bound:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ Store)as After;change(lower<=clock end_)in Time;lia. }
destruct(YcWr start _ before h hdr old lower M B Below Prior Saved Writes Site HH RR Cell Data' Floor T Step Bound)as(Ready&Keep).
split;[|exact(path_store_result before end_ h ret Ready Store)].
destruct Ready as(r&Hafter&Rafter&_);exact(YcVw before end_ hdr h r ret Hafter Rafter Below Keep Store).
Qed.
End QaPC.
Module QaPD.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QdD QM0 QaKr QaKq QBz QF1 QaKt QaOY Qgs QaOX QcE Qab Qaj QG QaS Qav QGO QaKk.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import QaOf Qda Qay Qa6R Qam QaOk QaOi QaOW QRR Q6q QaKv Qa0 QbJ.
Local Opaque guestAst Yh evaluate.
Import QaPC QaPB Qai QaOl.
Theorem YcWt input ctxt s0 k row t hdr h i lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YcWq start h hdr lower ->reached QG.entry_call start Yiu row ->Ya row(strlit "m")h ->Ya row(strlit "i")i ->w2n hdr<=w2n h ->YcJj row h ->YcA row hdr ->evaluate(Yiu,row)=(None,t) ->lower<=clock t ->YcJj t h/\YcA t hdr/\Ya t(strlit "m")h.
Proof.
intros D start Prior Saved Writes Seen Hr Ix Low Graph Tr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
assert(EndH:Ya t(strlit "m")h)by(unfold Ya;rewrite(Ybi(strlit "m")Yiu eq_refl _ _ _ Run Logic.I);exact Hr).
destruct(YcHl _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya3 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yiu row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHJ _ _ _ _ _ _ _ Seen Path)as At.
pose proof(YcVt input ctxt s0 k row st hdr i D Seen Ix Tr Path)as T.
pose proof(YcWB input ctxt s0 k row st i D Seen Ix Path)as Order.
destruct(YcVs start row st h i M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbE _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Yb1b Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHf setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkH;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
pose proof(YcVu st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcY _ _ _ _ Inc)as(val&_& ->).
destruct(YcWs start _ mid h hdr v lower M Base Prior Saved Visit Hin Owned Low Order T Writes Call Time)as(Keep&Next).
exact(conj Next(conj Keep EndH)).
Qed.
End QaPD.
Module QaPE.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QaKu QbJ QaOX QaKv QcE.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import Qds QaOl QaOk Q6q QRR QaOm QaPD QaPB Qai.
Theorem YcWu input ctxt s0 k head t hdr h lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YcWq start h hdr lower ->w2n hdr<=w2n h ->reached QG.entry_call start Yu4 head ->YcWD head hdr h ->evaluate(Yu4,head)=(None,t) ->lower<=clock t ->YcWD t hdr h.
Proof.
intros D start Prior Saved Writes Low Site Initial Run Time.
assert(All:forall n s,clock s=n ->reached Yu4 head Yu4 s ->YcWD s hdr h ->evaluate(Yu4,s)=(None,t) ->YcWD t hdr h).
{ induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Inv E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yiu,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Inv].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Row:reached Yu4 head Yiu(dec_clock s))by(eapply reached_child;[exact Path|eapply while_body_run;[exact G|exact Nz|exact Tick]]).
rewrite fix_clock_evaluate in E;destruct(evaluate(Yiu,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfT Yiu eq_refl _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
- assert(Ix:exists i,Ya s(strlit "i")i).
{ cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]| |]|]eqn:I;try discriminate G;exists i;exact I. }
destruct Ix as(i&Iv).
destruct Inv as(Graph&T&Hm).
pose proof(evaluate_clock _ _ _ _ E)as RowEnd.
pose proof(YcWt input ctxt s0 k(dec_clock s)u hdr h i lower D Prior Saved Writes(Yn _ _ _ _ _ _ Site Row)Hm Iv Low Graph T B ltac:(lia))as Kept.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
refine(IH(clock u)ltac:(lia)u eq_refl _ Kept E).
exact(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl))). }
exact(All _ head eq_refl(reached_root _ _)Initial Run).
Qed.
End QaPE.
Module QaPF.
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
Import lemmas.
Import Qa0 Qfz QGr QaC QaO QbJ QaL QdP QU QKM.
Lemma YcWv {F} ext(s t:state 64 F):evaluate(Ys3 ext,s)=(None,t) ->Ya t(strlit "go")(n2w 1).
Proof.
intros E;destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&_&_&_&Run& ->).
apply YcI;[destruct ext;discriminate|].
destruct ext;cbv[Yb8M Y8l]in Run;repeat(let mid:=fresh "mid" in let Tail:=fresh "Tail" in destruct(Ya3 _ _ _ _ Run)as(mid&_&Tail);clear Run;rename Tail into Run).
all:destruct(YcY _ _ _ _ Run)as(value& [= <-] & ->);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaPF.
Module QaPG.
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
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QbC QaX QaO Qbw Qfz Qaa Qjb Qt9 Qh1 QNA QNp QKM QNQ QaKg QGr QaC QqT.
Lemma scoped_sole_parent {F} origin mark parent(start initial s:state 64 F)q:YpW mark parent ->code start=Yh ->reached QG.entry_call start origin initial ->excludes_site(YhY mark(Yi4 mark))(fun _=>true)origin=true ->mark origin=false ->reached origin initial q s ->mark q=true ->exists x,reached origin initial parent x/\child_run parent x q s.
Proof.
intros((D&P) &Only&_&_)C Begin Good Off At M.
destruct(Yf2 mark _ _ D P origin initial s q(YP _ _ C _ _ Begin)Good Off At M)as(p&x&R&Edge& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _ C(Yn _ _ _ _ _ _ Begin R)Matched)as Member.
rewrite Only in Member;destruct Member as[<-|[]];exists x;auto.
Qed.
Fixpoint scoped_route_check origin ds mark:=match ds with[]=>true|_::tail=>let m:=YNY tail mark in negb(m origin) &&excludes_site(YhY m(Yi4 m))(fun _=>true)origin&&scoped_route_check origin tail mark end.
End QaPG.
Module QaPH.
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
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QbC QaX QaO Qbw Qjb Qfz QNp QKM QNQ QaKg QGr QaC.
Definition YcWw:=List.map strlit["k";"seg";"sl";"pl"].
Definition YcWx {F}(z t:state 64 F):=t=set_locals(locals t)z/\
forall k,~List.In k YcWw ->FLOOKUP(locals t)k=FLOOKUP(locals z)k.
Lemma YcWy {F}(z:state 64 F):YcWx z z.
Proof. split;[destruct z;reflexivity|reflexivity]. Qed.
Lemma YcWz {F}(s z t:state 64 F)k:List.In k YcWw ->YcWx z t ->YcWx z(YcQ s t k).
Proof.
intros Member(State&Loc);split.
- rewrite State at 1;reflexivity.
- intros key Away;rewrite<-Loc by exact Away;unfold YcQ;cbn[set_locals locals];unfold res_var.
destruct(FLOOKUP(locals s)k);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;destruct(decide _)as[Eq|];[subst;contradiction|reflexivity|subst;contradiction|reflexivity].
Qed.
End QaPH.
Module QaPI.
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
Import Qpk ProtectedGlobal Qmx Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw QHP Qc8 Qch Qfz Qt9.
Definition YcX0(p:prog 64):bool:=YcFp p||match p with DecCall k _ f _(Seq(panLang.Call _ g _)_) =>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(g=strlit "memcpy")|_=>false end.
Example delete_concat_sites:YcX0 YLR=true/\YcX0(Yi guestFn_nibbles_concat)=true.
Proof. split;reflexivity. Qed.
Example delete_concat_excludes_writers:forallb(YaG YcX0 Yl4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_concat_excludes_initializers:forallb(YaG YcX0 Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcX1 {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YD QG.entry_call s lower ->YC QG.entry_call s lower ->YcX0 p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y8 u.
Proof.
apply(YkO YcX0 s u p lower delete_concat_excludes_writers delete_concat_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
End QaPI.
Module QaPJ.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Q4Y QWH QzY QjY QZ.
Open Scope N_scope.
Lemma YcX2 {F}(s t:state 64 F)dst src n a:copy_prefix s t dst src n ->(forall i,i<n ->a<>byte_offset dst i) ->YboC s a ->YboC t a.
Proof. intros(_&Keep)Away(v&Read&Bound);exists v;rewrite(Keep a Away);auto. Qed.
Lemma YcX3 {F}(s t:state 64 F)dst src n:copy_prefix s t dst src n ->YyS s src n ->YyS t dst n.
Proof.
intros(Reads&_)Source i B;destruct(Source i B)as(v&R&Small);exists v;split;[exact(eq_trans(Reads i B)R)|exact Small].
Qed.
Theorem YcX4 {F}(s u t:state 64 F)dst a b al bl:w2n dst+al+bl<=dimword 64 ->(bl=0 \/w2n b+bl<=w2n dst) ->YyS s a al ->YyS s b bl ->copy_prefix s u dst a al ->copy_prefix u t(byte_offset dst al)b bl ->YyS t dst(al+bl).
Proof.
intros Cap Below Left Right First Second.
pose proof(YcX3 s u dst a al First Left)as Prefix.
assert(Suffix:YyS u b bl).
{ intros j B;apply(YcX2 s u dst a al _ First);[|exact(Right j B)].
intros i I Eq;apply(f_equal w2n)in Eq;change(w2n(byte_offset b j)=w2n(byte_offset dst i))in Eq.
destruct Below as[->|L];[lia|];rewrite !YzB in Eq by(pose proof(w2n_lt dst);lia);lia. }
pose proof(YcX3 u t(byte_offset dst al)b bl Second Suffix)as Copied.
intros j J;destruct(N.lt_ge_cases j al)as[Prior|Later].
- apply(YcX2 u t(byte_offset dst al)b bl _ Second);[|exact(Prefix j Prior)].
intros i I Eq;assert(A:w2n dst+al<dimword 64)by lia.
apply(f_equal w2n)in Eq;change(w2n(byte_offset dst j)=w2n(byte_offset(byte_offset dst al)i))in Eq.
rewrite(YzB dst j)in Eq by lia.
rewrite YzB in Eq by(rewrite YzB by lia;lia).
rewrite YzB in Eq by lia;lia.
- specialize(Copied(j-al)ltac:(lia)).
replace(dst+n2w j)%w with(byte_offset dst al+n2w(j-al))%w;[exact Copied|].
unfold byte_offset;rewrite<-WORD_ADD_ASSOC,word_add_n2w;replace(al+(j-al))with j by lia;reflexivity.
Qed.
End QaPJ.
Module QaPK.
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
Import QgA Qaw Qhi Qau Qad QcJ Qa7P Qi6 QdI QQ Qfz Qk8 Qlm QaPJ Q4Y QjY QzY QWH QC6.
Lemma YcX5 {F} dst src len tail(s t:state 64 F)v out ptr n:code s=Yh ->eval s dst=Some(ValWord out) ->eval s src=Some(ValWord ptr) ->eval s len=Some(ValWord(n2w n)) ->n+32<dimword 64 ->w2n out+n<=dimword 64 ->w2n ptr+n<=dimword 64 ->(w2n out+n<=w2n ptr \/w2n ptr+n<=w2n out) ->evaluate(Seq(copy_call dst src len)tail,s)=(Some(panSem.Return v),t) ->exists u,locals u=locals s/\code u=Yh/\copy_prefix s u out ptr n/\evaluate(tail,u)=(Some(panSem.Return v),t).
Proof.
intros C D S N Fit DR SR Sep E;destruct(Ydv _ _ _ _ _ ltac:(intros a b w R;exact(Yiq(copy_call dst src len)eq_refl _ _ _ R))E)as(u&Copy&Run).
exists u;split;[exact(proj1(copy_call_range s u dst src len out n C D N Fit DR Copy))|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)|split;[exact(Ybao s u dst src len out ptr n C D S N Fit DR SR Sep Copy)|exact Run]]].
Qed.
Theorem YcX6 {F}(s t:state 64 F)hp fp sp a b al bl v:code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "al")(n2w al) ->Ya s(strlit "bl")(n2w bl) ->
(al=0 \/w2n a+al<=w2n hp) ->(bl=0 \/w2n b+bl<=w2n hp) ->YyS s a al ->YyS s b bl ->al+bl+32<dimword 64 ->evaluate(Yi guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->v=ValWord hp/\Yx9 t hp(n2w(al+bl))(w2n(Yab hp(n2w(al+bl)))).
Proof.
intros C P O PA PB A B Left Right NA NB Fit E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&ptr&allocated&last&Args&L&Run&Copies& ->).
change(extra.OPT_MMAP(eval s) [Y4Q "al" "bl"]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(Y2H _ _ _ _ _ A B),word_add_n2w in Args;injection Args as<-.
rewrite C in L;destruct(YzZ _ _ _ _(dec_clock s)allocated hp fp sp ptr C P O L Run)as(-> &Room&Pt&Ot&Mem).
rewrite w2n_n2w,N.mod_small in Room by lia.
set(entry:=set_var(strlit "out") (ValWord hp) (set_locals(locals s)allocated))in*.
assert(H:Ya entry(strlit "out")hp/\ Ya entry(strlit "al") (n2w al) /\ Ya entry(strlit "bl") (n2w bl))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct H as(HP&Al&Bl).
assert(Ce:code entry=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(w2n_lt(Yab hp(n2w(al+bl))))as Max.
assert(Ap:Ya entry(strlit "a")a/\Ya entry(strlit "b")b)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ap as(Aptr&Bptr).
assert(SeparatedRanges:forall(ptr:word 64)(n:N)(base:word 64),w2n hp<=w2n base ->(n=0 \/w2n ptr+n<=w2n hp) ->w2n ptr+n<=dimword 64/\(w2n base+n<=w2n ptr \/w2n ptr+n<=w2n base)).
{ intros ptr n base OrderBase[->|Earlier];pose proof(w2n_lt ptr);pose proof(w2n_lt hp);split;lia. }
destruct(SeparatedRanges a al hp(N.le_refl _)Left)as(Ra&Sa).
destruct(YcX5(named "out")(named "a")(named "al")_ entry last v hp a al Ce HP Aptr Al ltac:(lia)ltac:(lia)Ra Sa Copies)as(mid&L1&C1&First&Tail).
assert(Hm:Ya mid(strlit "out")hp/\Ya mid(strlit "al")(n2w al) /\Ya mid(strlit "bl")(n2w bl) /\Ya mid(strlit "b")b)by(unfold Ya;rewrite L1;auto).
destruct Hm as(Hp1&Al1&Bl1&Bp).
assert(Base:w2n(hp+n2w al)%w=w2n hp+al)by(apply Yq;lia).
destruct(SeparatedRanges b bl(hp+n2w al)%w ltac:(lia)Right)as(Rb&Sb).
destruct(YcX5(Y4Q "out" "al")(named "b")(named "bl")_ mid last v _ b bl C1(Y2H _ _ _ _ _ Hp1 Al1)Bp Bl1 ltac:(lia)ltac:(lia)Rb Sb Tail)as(done0&L2&C2&Second&Ret).
assert(Hd:Ya done0(strlit "out")hp)by(unfold Ya;rewrite L2;exact Hp1).
destruct(Yb8F done0 last(strlit "out")hp v Hd Ret)as(-> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(Carry:forall ptr n,YyS s ptr n ->YyS entry ptr n).
{ unfold entry,YyS,YboC,Yhv;cbn[set_var set_locals memory memaddrs be];rewrite Mem,Dom,End;auto. }
split;[reflexivity|unfold Yx9;rewrite w2n_n2w,N.mod_small by lia;split;[exact Room|]].
exact(YcX4 entry mid done0 hp a b al bl ltac:(lia)Right(Carry _ _ NA)(Carry _ _ NB)First Second).
Qed.
End QaPK.
Module QaPL.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import byte alignment.
Import QaLp QaL0 QaPK Qk8 Qbb QC6.
Lemma YcX7 {F}(s t:state 64 F)h hp next live kinds p res:Yd3 s h hp live kinds ->aligned 3 hp ->w2n hp<=w2n next ->evaluate(p,s)=(res,t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) ->
(forall k,List.In k[strlit "mpt_hash_scratch";strlit "mpt_key_scratch"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Yd3 t h next live kinds.
Proof.
intros(out&dst&sec&Hp&O&D&Room&Low&Idx&Above&Cell&Blocks&Graph&Paths&Keys)Al Grow Run H G Mem.
destruct(YcJo s t(w2n h+16)hp(w2n next)kinds live p res Al Grow Blocks Above Paths Keys Run ltac:(auto))as(New&High).
destruct(YcI6 hp kinds live out Blocks ltac:(intros n In;specialize(Above n In);lia))as(Foot&_).
exists out,dst,sec;split;[exact H|split;[rewrite G by(cbn;tauto);exact O|split;[rewrite G by(cbn;tauto);exact D|split;[lia|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[rewrite Mem;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
destruct Blocks as(Fit&Apart);split;[split;[intros n In;specialize(Fit n In);lia|exact Apart]|].
split;[exact(YbBp _ hp _ _ Mem Foot Graph)|exact(conj New High)].
Qed.
Lemma YcX8 {F}(t:state 64 F)h hp next live kinds len:w2n h+16<=w2n hp ->aligned 3 hp ->Yke(w2n hp)live kinds ->Yx9 t hp len(w2n next) ->Ye2 t h next live kinds hp len.
Proof.
intros Low Al Blocks Slice;split.
- apply(YcJf t(w2n hp)(w2n next)live kinds hp len(N.le_refl _)Al(w2n_lt next)Blocks Slice).
- intros a(j&B& ->);unfold byte_align;rewrite w2n_align.
change(w2n h+16<=w2n(hp+n2w j)%w/8*8).
destruct Slice as(Fit&_);rewrite Yq by(pose proof(w2n_lt next);lia).
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;lia.
Qed.
End QaPL.
Module QaPM.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qa2 QaPL QaPK Qk8 Qbb ProtectedGlobal.
Lemma YcX9 {F}(s:state 64 F)h hp live kinds k l:Ye2 s h hp live kinds k l ->
(w2n l=0 \/w2n k+w2n l<=w2n hp) /\YyS s k(w2n l).
Proof. intros(([->|(Fit&Bytes)] &_) &_);[split;[left;reflexivity|intros j J;change(j<0)in J;lia]|auto]. Qed.
Theorem YcXA {F}(s t:state 64 F)h hp fp sp live kinds hdr a b al bl v:code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->Yd3 s h hp live kinds ->YcA s hdr ->w2n hdr<=w2n h ->Ye2 s h hp live kinds a al ->Ye2 s h hp live kinds b bl ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->evaluate(Yi guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->let len:=n2w(w2n al+w2n bl)in let next:=Yab hp len in
v=ValWord hp/\YaK t next fp sp/\Ybz next fp sp/\
Yd3 t h next live kinds/\YcA t hdr/\Ye2 t h next live kinds hp len/\
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
cbv zeta;intros C P O Pool Table Low A B Ap Bp Al Bl Run.
destruct(YcX9 s h hp live kinds a al A)as(LA&NA).
destruct(YcX9 s h hp live kinds b bl B)as(LB&NB).
assert(Fit:w2n al+w2n bl+32<dimword 64).
{ destruct O as(_&Cap&_);unfold scratchStart in Cap;change(dimword 64)with 18446744073709551616;destruct LA,LB;lia. }
assert(Aw:Ya s(strlit "al")(n2w(w2n al)))by(rewrite n2w_w2n;exact Al).
assert(Bw:Ya s(strlit "bl")(n2w(w2n bl)))by(rewrite n2w_w2n;exact Bl).
destruct(YcX6 s t hp fp sp a b(w2n al)(w2n bl)v C P O Ap Bp Aw Bw LA LB NA NB Fit Run)as(Val&Slice).
destruct(Yb8d s t hp fp sp(w2n al)(w2n bl)v C P O Aw Bw Fit Run)as(_&Pt&Ot&Room&Changed).
pose proof Pool as(out&dst&sec&_&_&_&Hroom&_&_&_&_&Blocks&_).
destruct O as(_&_&_&_&_&Align&_).
assert(G:forall k,List.In k[strlit "mpt_hash_scratch";strlit "mpt_key_scratch";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Member;refine(YbI k _(Ybx k 6)_ _ s t _ C Run).
destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
split;[exact Val|split;[exact Pt|split;[exact Ot|split]]].
- apply(YcX7 s t h hp(Yab hp(n2w(w2n al+w2n bl)))live kinds _ _ Pool Align ltac:(lia)Run(proj1 Pt));[intros k[<-|[<-|[]]];apply G;cbn;tauto|intros;apply Changed;left;assumption].
- split;[apply(Yqk s t hdr hdr Table(N.le_refl _));[apply G;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Changed;left;lia]|split].
+exact(YcX8 t h hp _ live kinds _ Hroom Align Blocks Slice).
+split;[|intros;apply Changed;left;assumption]. intros addr Above;apply Changed;right;destruct Ot as(_&Limit&Fp&_);lia.
Qed.
End QaPM.
Module QaPN.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QaPI QaPM.
Theorem YcXB {F}(start s t:state 64 F)h hp live kinds hdr a b al bl v lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_nibbles_concat)s ->Yd3 s h hp live kinds ->YcA s hdr ->w2n hdr<=w2n h ->Ye2 s h hp live kinds a al ->Ye2 s h hp live kinds b bl ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->evaluate(Yi guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->lower<=clock t ->let len:=n2w(w2n al+w2n bl)in let next:=Yab hp len in
v=ValWord hp/\Yd3 t h next live kinds/\YcA t hdr/\Ye2 t h next live kinds hp len/\
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
cbv zeta;intros M B Prior Saved At P T Low A D Pa Pb La Lb Run Time.
pose proof(evaluate_clock _ _ _ _ Run)as Bound.
destruct(YcX1 start s _ lower M B Prior Saved(proj2 delete_concat_sites)At ltac:(lia))as(base&fp&sp&Pointers&Order).
pose proof P as(out&dst&sec&H&_);pose proof(proj1 Pointers)as H0;rewrite H in H0;injection H0 as<-.
destruct(YcXA s t h hp fp sp live kinds hdr a b al bl v(YP _ _(proj1 M)_ _ At)Pointers Order P T Low A D Pa Pb La Lb Run)as(V&_&_&Pool&Table&Buf&Keep).
exact(conj V(conj Pool(conj Table(conj Buf Keep)))).
Qed.
End QaPN.
Module QaPO.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QaLR Qa7A QaLQ Qa7T Qfu QaM9 QaOa.
Theorem YcXC(track:bool) {F}(start s t:state 64 F)h hp live kinds hdr nib len ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_node_new_leaf)s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib len ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Yi guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\(Ym3 track)t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table K L V S Run.
destruct(YcKW start s t h hp live kinds nib len ptr size ret M B Site Pool Buf K L V S Run)as(R&P&_).
pose proof Pool as(out&dst&sec&Hp&_&_&Room&_).
destruct(YTY start s(Yi guestFn_node_new_leaf)M B eq_refl Site)as(base&Ptr&_&Cap&_);rewrite Hp in Ptr;injection Ptr as<-.
assert(Sc:YCu(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(YaAP s t hp ret(YP _ _(proj1 M)_ _ Site)Hp Cap Sc Run)as(_&Size&Limit&G&Mem).
split;[exact R|split].
- apply Y59;do 3 eexists;split;[exact P|right;right;reflexivity].
- split;[apply((YcVF track)s t hdr hdr Table(N.le_refl _));[rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Mem;left;lia]|].
intros addr Bound;apply Mem;right;change(w2n(Yab hp(n2w 64))<=scratchStart)in Limit;lia.
Qed.
Definition YcXD {F} := @YcXC true F.
End QaPO.
Module QaPP.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QaLQ QaPO Qa7T.
Theorem YcXE {F}(start s t:state 64 F)h hp live kinds hdr x y payload size nib len ret:let args:=[x;y;payload;size]in let p:=panLang.Call None(strlit "node_new_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib len ->w2n hdr<=w2n h ->YcA s hdr ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\YcA t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros args p M B At Pool Buf Low Table X Y E.
destruct(YcJ4 s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&_).
assert(Tick:clock s<>0)by(intro Z;unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Z in E;discriminate).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]).
assert(End:t=set_locals(locals t)u).
{ unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as<-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y in A;destruct(eval s payload)as[v|],(eval s size)as[n|];try discriminate A;injection A as<-.
assert(D:FLOOKUP Yh(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Sh as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? _ R2];subst.
inversion R2 as[|? ? ? ? Sv R3];subst;inversion R3 as[|? ? ? ? Sn _];subst.
destruct v as[[ptr]| |],n as[[sizew]| |];try discriminate Sv;try discriminate Sn.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Args:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")sizew).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Args as(N&Len&Ptr&Size).
destruct(YcXD start entry u h hp live kinds hdr nib len ptr sizew ret M B Site Pool Buf Low Table N Len Ptr Size Run)as(R&P&T&Mem).
rewrite End;exact(conj R(conj P(conj T Mem))).
Qed.
End QaPP.
Module QaPQ.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qk8 QGN QaPP Qyk Qa6q.
Definition YcXF:=match concat_finish with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Lemma YcXG {F}(s:state 64 F)child len:Ya s(strlit "nc")child ->memaddrs s(child+n2w 40)%w ->memory s(child+n2w 40)%w=panSem.Word len ->eval s child_len=Some(ValWord len).
Proof.
intros N Domain Cell;unfold child_len;cbn[eval];rewrite(Ybe s _ _ _ N);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[change(Some(Val(memory s(child+n2w 40)%w))=Some(ValWord len));rewrite Cell;reflexivity|contradiction].
Qed.
Theorem YcXH {F}(start s t:state 64 F)h hp live kinds hdr cat al bl ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcXF s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "cat")cat ->Ya s(strlit "ck")(n2w 1) ->Ya s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->evaluate(YcXF,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\YcA t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table Cat Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v&last&Sum&_&At&Choose& ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as<-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in*.
assert(K:Ya en(strlit "ck")(n2w 1))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq ?cond ?leaf,_)=_=>assert(Skip:evaluate(cond,en)=(None,en))by(rewrite(YnW _ _ _ _ G),evaluate_eqn;reflexivity);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run cond leaf en en Skip))as Called;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,Skip in Choose end.
assert(Ptr:Ya en(strlit "cat")cat)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cat).
assert(Ln:Ya en(strlit "cl")(al+bl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
lazymatch type of Choose with evaluate(panLang.Call None _[?x;?y;?p;?n],_)=_=>exact(YcXE start en last h hp live kinds hdr x y p n cat(al+bl)%w ret M B Called Pool Buf Low Table Ptr Ln Choose)end.
Qed.
End QaPQ.
Module QaPR.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Lemma YcXI {F}(s:state 64 F)h hp live kinds node key len:Yd3 s h hp live kinds ->live node ->Yuo(kinds node) ->memory s(node+n2w 32)%w=panSem.Word key ->memory s(node+n2w 40)%w=panSem.Word len ->Ye2 s h hp live kinds key len.
Proof.
intros(out&dst&sec&_&_&_&_&_&_&_&_&_&_&Paths&Above)In Kind Ptr Len.
destruct(Paths node In Kind)as(p&l&P&L&Slice&Disjoint).
rewrite Ptr in P;injection P as<-;rewrite Len in L;injection L as<-.
split;[exact(conj Slice Disjoint)|exact(Above node In Kind key len Ptr Len)].
Qed.
End QaPR.
Module QaPS.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QaPN QaPQ Qk8 QGN Qlk Qa6q QaPR.
Theorem YcXJ {F}(start s t:state 64 F)h hp live kinds hdr seg sl child ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start concat_finish s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds seg sl ->live child ->kinds child=leaf_block ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")child ->Ya s(strlit "ck")(n2w 1) ->evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcA t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S L N K Run Time.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
change(extra.OPT_MMAP(eval s)[named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "seg")=Some(ValWord seg))in S;change(eval s(named "sl")=Some(ValWord sl))in L;rewrite S,L in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as<-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(Ytb s(strlit "nc")child 32 key rv N Key Ptr)as ->.
pose proof(Ytb s(strlit "nc")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP Yh(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yi guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Inputs:Ya entry(strlit "a")seg/\Ya entry(strlit "al")sl/\Ya entry(strlit "b")key/\Ya entry(strlit "bl")bl).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A&Al&Bp&Bw).
pose proof(YcXI s h hp live kinds child key bl Pool In(or_introl Kind)Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[YcQ set_locals clock]in Time.
destruct(YcXB start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> &Pz&Tz&New&High&Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in*end.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks child In)as Room;rewrite Kind in Room;cbn[Ydr]in Room.
assert(Sum:n2w(w2n sl+w2n bl)=(sl+bl)%w)by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:Ya en(strlit "cat")hp/\Ya en(strlit "ck")(n2w 1) /\Ya en(strlit "sl")sl/\Ya en(strlit "nc")child).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out&Ck&Sc&Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom&_).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(YWL s _ _ _(Ybe s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YcXG en child bl Nc Domain Cell)as Read.
destruct(YcXH start en last h(Yab hp(sl+bl)%w)live kinds hdr hp sl bl ret M B Next Pz New Low Tz Out Ck Sc Read Tail)as(V&Own&T&Final).
exists(Yab hp(sl+bl)%w);split;[exact V|split;[exact Own|split;[exact T|]]].
intros addr Up;change(memory last addr=memory s addr);rewrite Final by exact Up;exact(High addr Up).
Qed.
End QaPS.
Module QaPT.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QY QaPS Qk8 QGN Qa7R Qyk Qlk.
Lemma YcXK {F}root(start s:state 64 F)g yes tail:reached root start(Seq(If g yes panLang.Skip)tail)s ->eval s g=Some(ValWord(n2w 0)) ->reached root start tail s.
Proof. intros At G;eapply reached_child;[exact At|apply seq_right_run;rewrite(YnW _ _ _ _ G),evaluate_eqn;reflexivity]. Qed.
Theorem YcXL {F}(start s t:state 64 F)h hp live kinds hdr seg sl child ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn__delete_ext_finish)s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds seg sl ->live child ->kinds child=leaf_block ->child<>n2w 0 ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")child ->evaluate(Yi guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcA t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Buf In Kind Nz Low Table S L N E Time.
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc"))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ N);destruct(bool_decide _)eqn:Eq;[apply bool_decide_spec in Eq;contradiction|reflexivity]. }
unfold Yi in E,At;cbn[guestFn__delete_ext_finish body]in E,At.
pose proof(YcXK _ _ _ _ _ _ At G)as At1;rewrite(Yb8f _ _ _ _ G)in E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E)as(v&u&Read&_&Site&Run& ->).
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_).
pose proof(proj1(Graph child In))as Tag;rewrite Kind in Tag.
assert(Cell:Yj s child 0=panSem.Word(n2w 1)).
{ unfold Yj;rewrite(proj1 WORD_ADD_0);destruct(memory s child)as[w];cbn[theWord]in Tag;subst w;reflexivity. }
pose proof(Ytb s(strlit "nc")child 0(n2w 1)v N Cell Read)as ->.
set(en:=set_var(strlit "ck")(ValWord(n2w 1))s)in*.
assert(Fields:Ya en(strlit "ck")(n2w 1) /\Ya en(strlit "nc")child/\Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(K&Ch&Sg&Sl).
assert(G3:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 3)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
assert(G0:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
pose proof(YcXK _ _ _ _ _ _ Site G3)as Skip3;pose proof(YcXK _ _ _ _ _ _ Skip3 G0)as Arm.
rewrite(Yb8f _ _ _ _ G3),(Yb8f _ _ _ _ G0)in Run.
exact(YcXJ start en u h hp live kinds hdr seg sl child ret lower M B Prior Saved Arm Pool Buf In Kind Low Table Sg Sl Ch K Run Time).
Qed.
End QaPT.
Module QaPU.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qa7V QPV QaPT Qk8.
Import Qfu Qa7U Qpc QaY.
Lemma YcXM {F}root(start s t:state 64 F)g p q v:reached root start(Seq(If g p panLang.Skip)q)s ->exits_or_tail p=true ->evaluate(Seq(If g p panLang.Skip)q,s)=(Some(panSem.Return v),t) ->
(reached root start p s/\evaluate(p,s)=(Some(panSem.Return v),t)) \/
(reached root start q s/\evaluate(q,s)=(Some(panSem.Return v),t)).
Proof.
intros At End E;pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Arm.
destruct(negb _)eqn:On.
- destruct(evaluate(p,s))as[[r|]last]eqn:R;[injection E as -> ->;left;auto|exfalso;exact(Yb9J p End s last R)].
- rewrite(evaluate_eqn panLang.Skip)in E;right;split;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbn[ValWord];rewrite On,evaluate_eqn;reflexivity]|exact E].
Qed.
Theorem YcXN {F}root(start s t:state 64 F)node v:code s=Yh ->reached root start Yb9L s ->Ya s(strlit "vl")(n2w 0) ->Ya s(strlit "node")node ->evaluate(Yb9L,s)=(Some(panSem.Return v),t) ->
(v=ValWord node/\t=empty_locals s) \/ (reached root start Yb9M s/\evaluate(Yb9M,s)=(Some(panSem.Return v),t)).
Proof.
intros C At Vl N E;let p:=eval hnf in Yb9L in change(reached root start p s)in At;change(evaluate(p,s)=(Some(panSem.Return v),t))in E.
destruct(YcXM _ _ _ _ _ _ _ _ At eq_refl E)as[(_&Zero)|(Next&Rest)].
- assert(G:eval s(Cmp asm.Equal(Var Local(strlit "vl"))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(exact(branch_guard _ _ _ _ Vl)).
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero;rewrite fix_clock_evaluate,(Yr8 _ _ _ _ G)in Zero.
lazymatch type of Zero with context[evaluate(?call,s)]=>destruct(evaluate(call,s))as[[r|]u]eqn:R;[injection Zero as -> ->|];exfalso;exact(Y5W s _ _ _ C R I)end.
- destruct(YcXM _ _ _ _ _ _ _ _ Next eq_refl Rest)as[Child|(_&Last)];[right;exact Child|left].
destruct(Yl7 s t(Var Local(strlit "node"))node v N Last)as(-> & ->);split;reflexivity.
Qed.
End QaPU.
Module QaPV.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qnw Qg5 QeY QaL QaDg QaK1 QaDe QaP Qjy.
Import extra.
Import QaKE QGr Qub Qiy Q3M QC6 QLy Qa5.
Definition YcXO(q parent node idx:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(Yb8P parent node idx) /\a=(q+n2w i)%w;holds:=fun m=>forall i w,List.In(i,w)(Yb8P parent node idx) ->m(q+n2w i)%w=panSem.Word w|}.
intros m m' Same Old i w Member;rewrite Same;[apply Old;exact Member|exists i,w;auto].
Defined.
Theorem YcXP {F}(s t:state 64 F)fp sp parent node idx:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbL parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->evaluate(Ys3 false,s)=(None,t) ->exists q,Ya t YbL q/\globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q/\w2n q+40<=w2n sp/\holds(YcXO q parent node idx)(memory t).
Proof.
intros C Sp Fp Range Top N I E.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,YzS in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(YyZ(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(q:=Yqi(n2w 40)sp)in*;specialize(Room Range);change(w2n q+40<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr2")q)by reflexivity.
assert(Other:forall k w,k<>strlit "fr2" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[change(strlit "fr2"=k)in Eq;congruence|exact W]. }
destruct(Yb8W entry u q parent node idx Q(Other YbL parent ltac:(discriminate)Top) (Other(strlit "node")node ltac:(discriminate)N) (Other(strlit "idx")idx ltac:(discriminate)I)Fill)as(G&New&Par&Stores).
exists q;split;[apply YcI;[discriminate|exact New]|split;[exact(eq_trans G Gl)|split;[exact Above|split;[exact Room|]]]].
intros i w Member;change(memory u(q+n2w i)%w=panSem.Word w);rewrite Stores.
destruct Member as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as<- <-;rewrite YUa;try reflexivity;repeat constructor.
Qed.
End QaPV.
Module QaPW.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH.
Definition YGD {F}(s t:state 64 F)h hp live kinds r kind:=exists next more ks,Yd3 t h next more ks/\more r/\ks r=kind/\
(forall n,live n ->more n/\ks n=kinds n) /\
(forall key len,Ye2 s h hp live kinds key len ->Ye2 t h next more ks key len).
Lemma YcXQ {F}(s t:state 64 F)h hp live kinds next kind:Yd3 s h hp live kinds ->Yd3 t h next(fun n=>live n \/n=hp)(YhB kinds hp kind) ->
(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h next(fun n=>live n \/n=hp)(YhB kinds hp kind)k l) ->YGD s t h hp live kinds hp kind.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&Blocks&_)P Buf.
exists next,(fun n=>live n \/n=hp),(YhB kinds hp kind).
split;[exact P|split;[right;reflexivity|split;[unfold YhB;destruct(decide _);congruence|split;[|exact Buf]]]].
intros n In;split;[left;exact In|unfold YhB;destruct(decide _)as[->|];[|reflexivity]].
exfalso;pose proof(proj1 Blocks hp In)as Fit;destruct(kinds hp);cbn[Ydr]in Fit;lia.
Qed.
Lemma YcXR {F}(s mid t:state 64 F)h hp newhp live kinds r kind:
(forall k l,Ye2 s h hp live kinds k l ->Ye2 mid h newhp live kinds k l) ->YGD mid t h newhp live kinds r kind ->YGD s t h hp live kinds r kind.
Proof.
intros Keep(next&more&ks&Pool&In&K&Old&Buf);exists next,more,ks;split;[exact Pool|split;[exact In|split;[exact K|split;[exact Old|intros;apply Buf,Keep;assumption]]]].
Qed.
End QaPW.
Module QaPX.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPV QaPW.
Inductive saved_trie_frame:Type:=
|saved_extension(q node seg len:word 64)
|saved_branch(q node idx:word 64).
Definition saved_address f:=match f with saved_extension q _ _ _|saved_branch q _ _=>q end.
Definition YSV(fs:list saved_trie_frame):word 64:=match fs with[]=>n2w 0|f::_=>saved_address f end.
Definition YcXS f parent:=match f with|saved_extension q n k l=>YcWa q parent n k l|saved_branch q n i=>YcXO q parent n i end.
Definition YcXT:heap_assertion.
Proof. refine {|cells:=fun _=>False;holds:=fun _=>True|};auto. Defined.
Fixpoint saved_stack_words fs:heap_assertion:=match fs with|[]=>YcXT|f::rest=>YbBn(YcXS f(YSV rest))(saved_stack_words rest)end.
Definition Y0t {F}(s:state 64 F)h hp live kinds f:=match f with|saved_extension _ n k l=>live n/\kinds n=extension_block/\Ye2 s h hp live kinds k l|saved_branch _ n i=>live n/\kinds n=branch_block/\w2n i<16 end.
Lemma YcXU {F}(s t:state 64 F)h hp live kinds r kind fs:YGD s t h hp live kinds r kind ->List.Forall(Y0t s h hp live kinds)fs ->exists hp2 more ks,Yd3 t h hp2 more ks/\more r/\ks r=kind/\List.Forall(Y0t t h hp2 more ks)fs.
Proof.
intros(hp2&more&ks&P&In&K&Old&Buf)Frames;exists hp2,more,ks;split;[exact P|split;[exact In|split;[exact K|]]].
induction Frames as[|f fs D Tail IH];constructor;[|exact IH].
destruct f as[q n k l|q n i];cbn[Y0t]in*;destruct D as(L&Tag&B);destruct(Old n L)as(L2&Same);rewrite Same;auto.
Qed.
Lemma YcXV f parent a:w2n(saved_address f)+40<=dimword 64 ->cells(YcXS f parent)a ->w2n(saved_address f)<=w2n a/\w2n a<w2n(saved_address f)+40.
Proof.
destruct f as[q n k l|q n i];intros Cap(off&w&Entry& ->);change(w2n q+40<=dimword 64)in Cap;assert(Small:off<=32)by(repeat destruct Entry as[Eq|Entry];try contradiction;injection Eq as<- <-;lia);cbn[saved_address];rewrite Yq by lia;lia.
Qed.
Lemma YcXW fs low a:List.Forall(fun f=>low<=w2n(saved_address f) /\w2n(saved_address f)+40<=dimword 64)fs ->cells(saved_stack_words fs)a ->low<=w2n a.
Proof.
intros Frames;induction Frames as[|f tail[B Cap]F IH];[intros[]|intros[Here|Later];[pose proof(YcXV _ _ _ Cap Here);lia|exact(IH Later)]].
Qed.
Lemma YcXX fs low(m m':YyE):List.Forall(fun f=>low<=w2n(saved_address f) /\w2n(saved_address f)+40<=dimword 64)fs ->
(forall a,low<=w2n a ->m' a=m a) ->holds(saved_stack_words fs)m ->holds(saved_stack_words fs)m'.
Proof.
intros F Keep;apply holds_local;intros a Cell;apply Keep;exact(YcXW _ _ _ F Cell).
Qed.
Lemma YcXY f fs floor(m m':YyE):w2n(saved_address f)+40<=floor ->floor<=dimword 64 ->List.Forall(fun g=>floor<=w2n(saved_address g) /\w2n(saved_address g)+40<=dimword 64)fs ->
(forall a,floor<=w2n a ->m' a=m a) ->holds(saved_stack_words fs)m ->holds(YcXS f(YSV fs))m' ->holds(saved_stack_words(f::fs))m'.
Proof.
intros Room Cap F Keep Old New;split;[|split;[exact New|exact(YcXX _ _ _ _ F Keep Old)]].
intros a Here Later;pose proof(YcXV f(YSV fs)a ltac:(lia)Here);pose proof(YcXW _ _ _ F Later);lia.
Qed.
End QaPX.
Module QaPY.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPV QaPX.
Definition YYK {F}(s:state 64 F)low fs:=deletion_stack(memory s)low(List.map saved_address fs) /\
List.Forall(fun f=>low<=w2n(saved_address f) /\w2n(saved_address f)+40<=dimword 64)fs/\
holds(saved_stack_words fs)(memory s).
Inductive pending_trie_push:=push_extension_data(node key len:word 64)|push_branch_data(node idx:word 64).
Definition YcXZ p:=match p with push_extension_data _ _ _=>true|_=>false end.
Definition YcXa p q:=match p with push_extension_data n k l=>saved_extension q n k l|push_branch_data n i=>saved_branch q n i end.
Definition YcXb {F}(s:state 64 F)p:=match p with|push_extension_data n k l=>Ya s(strlit "node")n/\Ya s(strlit "seg")k/\Ya s(strlit "sl")l|push_branch_data n i=>Ya s(strlit "node")n/\Ya s(strlit "idx")i end.
Lemma YcXc {F}(s t:state 64 F)p fp sp parent:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbL parent ->YcXb s p ->evaluate(Ys3(YcXZ p),s)=(None,t) ->exists q,Ya t YbL q/\holds(YcXS(YcXa p q)parent)(memory t).
Proof.
intros C Sp Fp B Top Fields Run;destruct p as[n k l|n i].
- destruct Fields as(N&K&L);destruct(YcWb s t fp sp parent n k l C Sp Fp B Top N K L Run)as(q&T&_&_&_&W);exists q;auto.
- destruct Fields as(N&I);destruct(YcXP s t fp sp parent n i C Sp Fp B Top N I Run)as(q&T&_&_&_&W);exists q;auto.
Qed.
Theorem YcXd {F}(s t:state 64 F)p fp sp fs:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->Ya s YbL(YSV fs) ->YYK s(w2n sp)fs ->YcXb s p ->evaluate(Ys3(YcXZ p),s)=(None,t) ->exists q,Ya t YbL q/\globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q/\w2n q+40<=w2n sp/\YYK t(w2n q)(YcXa p q::fs) /\
(forall a,w2n sp<=w2n a ->memory t a=memory s a).
Proof.
intros C Sp Fp Bound Top(Stack&Ranges&Old)Inputs Run.
assert(PTop:YSV fs=YEy(List.map saved_address fs))by(destruct fs;reflexivity).
assert(Loc:Qfz.push_locals s(YcXZ p))by(destruct p;cbn[YcXZ Qfz.push_locals];unfold YcXb in Inputs;destruct Inputs;split;eauto).
destruct(Yb8a _ s t sp fp(List.map saved_address fs)C Sp Fp Bound(eq_rect _(Ya s YbL)Top _ PTop)Stack Loc Run)as(q&Tf&G&Floor&Cap&Next&Keep).
destruct(YcXc s t p fp sp(YSV fs)C Sp Fp ltac:(lia)Top Inputs Run)as(q' &Tf' &Words).
unfold Ya in Tf';rewrite Tf in Tf';injection Tf' as<-.
assert(Addr:saved_address(YcXa p q)=q)by(destruct p;reflexivity).
exists q;split;[exact Tf|split;[exact G|split;[exact Floor|split;[exact Cap|split;[|exact Keep]]]]].
split;[cbn[List.map];rewrite Addr;exact Next|split].
- constructor;[rewrite Addr;pose proof(w2n_lt sp);lia|].
eapply List.Forall_impl;[|exact Ranges];cbv beta;intros f[Lo Room];split;lia.
- apply(YcXY(YcXa p q)fs(w2n sp)(memory s)(memory t));[rewrite Addr;exact Cap|pose proof(w2n_lt sp);lia|exact Ranges|exact Keep|exact Old|exact Words].
Qed.
End QaPY.
Module QaPZ.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY.
Theorem YcXe {F}(start s t:state 64 F)p h hp live kinds hdr sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ys3(YcXZ p))s ->Yd3 s h hp live kinds ->YcA s hdr ->w2n hdr<=w2n h ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya s YbL(YSV fs) ->YYK s(w2n sp)fs ->List.Forall(Y0t s h hp live kinds)fs ->YcXb s p ->Y0t s h hp live kinds(YcXa p sp) ->evaluate(Ys3(YcXZ p),s)=(None,t) ->lower<=clock t ->exists q,Ya t YbL q/\Ya t(strlit "go")(n2w 1) /\globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\
w2n hp<=w2n q/\w2n q+40<=w2n sp/\YYK t(w2n q)(YcXa p q::fs) /\
Yd3 t h hp live kinds/\YcA t hdr/\List.Forall(Y0t t h hp live kinds)(YcXa p q::fs) /\
(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l).
Proof.
intros M B Prior Saved At Pool T Low Sp Top Stack Frames Inputs New Run Time.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
assert(Obs:YcH1(Ys3(YcXZ p))=true)by(destruct p;reflexivity).
destruct(YcH2 start s _ lower M B Prior Saved Obs At ltac:(lia))as(hp0&fp&sp0& (Heap&Fp&S) &Ord).
pose proof Pool as(_&_&_&Hp&_);rewrite Hp in Heap;injection Heap as<-;rewrite Sp in S;injection S as<-.
destruct Ord as(L&Cap&FrameLow&High&_).
pose proof(YP _ _(proj1 M)_ _ At)as C.
assert(Pos:0<w2n fp)by(unfold scratchStart in FrameLow;lia).
destruct(YcXd s t p fp sp fs C Sp Fp ltac:(lia)Top Stack Inputs Run)as(q&R&G&Floor&Room&StackT&Keep).
assert(Loc:Qfz.push_locals s(YcXZ p))by(destruct p;cbn[YcXZ Qfz.push_locals];unfold YcXb in Inputs;destruct Inputs;split;eauto).
destruct(YcWM _ s t h hp live kinds hdr fp sp(YSV fs)C Sp Fp ltac:(lia)ltac:(lia)Top Loc Pool T Low Run)as(P&T2&Buf).
assert(Move:forall f,Y0t s h hp live kinds f ->Y0t t h hp live kinds f)by(intros f;destruct f;cbn[Y0t];intuition).
exists q;split;[exact R|split;[exact(YcWv _ _ _ Run)|split;[exact G|split;[lia|split;[exact Room|split;[exact StackT|split;[exact P|split;[exact T2|split;[|exact Buf]]]]]]]]].
constructor;[apply Move;destruct p;exact New|eapply List.Forall_impl;[exact Move|exact Frames]].
Qed.
End QaPZ.
Module QaPa.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaPZ QaKV Qoi QaPM.
Definition YcXf {F}(t:state 64 F)h hp live kinds hdr node key len level fs j q child:=let frames:=saved_branch q node(n2w j)::fs in
j<16/\YgI live child/\Ya t(strlit "node")child/\Ya t(strlit "level")(level+n2w 1)%w/\
Ya t(strlit "go")(n2w 1) /\Ya t YbL q/\Ya t(strlit "key")key/\Ya t(strlit "klen")len/\
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) /\YYK t(w2n q)frames/\
Yd3 t h hp live kinds/\YcA t hdr/\List.Forall(Y0t t h hp live kinds)frames/\Ye2 t h hp live kinds key len.
Theorem YcXg {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YcDq s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->Ye2 s h hp live kinds key len ->YcA s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<w2n len ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya s YbL(YSV fs) ->YYK s(w2n sp)fs ->List.Forall(Y0t s h hp live kinds)fs ->evaluate(YcDq,s)=(None,t) ->lower<=clock t ->exists j q,YcXf t h hp live kinds hdr node key len level fs j q(Ynn(memory s)node j).
Proof.
intros M B Prior Saved At Pool In Kind Buf Table Low N K Len Lv Less Sp Top Stack Frames E Time.
destruct(Yyq _ _ _ _ _ _ _ _ At E)as(v&u&Read&Hit&Run& ->).
destruct(YboE s _(proj2(YcX9 s h hp live kinds key len Buf)_ Less))as(j&Small&Scalar).
rewrite n2w_w2n in Scalar;change(eval s YcDp=Some v)in Read;unfold YcDp in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite K,Lv in Read.
change(eval s(LoadByte(Const(key+(level+n2w 0))%w))=Some v)in Read;rewrite(proj1 WORD_ADD_0),Scalar in Read;injection Read as<-.
set(entry:=set_var(strlit "idx")(ValWord(n2w j))s)in*.
assert(Old:forall k w,k<>strlit "idx" ->Ya s k w ->Ya entry k w)by(intros k w Ne V;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Id:Ya entry(strlit "idx")(n2w j))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Old(strlit "node")node ltac:(discriminate)N)as En.
assert(J:w2n(n2w j:word 64)<16)by(rewrite w2n_n2w,N.mod_small;[exact Small|change(j<18446744073709551616);lia]).
destruct(YcXe start entry u(push_branch_data node(n2w j))h hp live kinds hdr sp fs lower M B Prior Saved Hit Pool Table Low Sp(Old YbL(YSV fs)ltac:(discriminate)Top)Stack Frames(conj En Id)(conj In(conj Kind J))Run Time)as(q&T&Go&G&Floor&Room&StackU&P&Tab&Data&Keep).
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&Blocks&Graph&_).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YcH2 start entry(Ys3 false)lower M B Prior Saved eq_refl Hit ltac:(change(lower<=clock u)in Time;lia))as(base&fp&sp0& (Heap&Fp&S) &O).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Heap;rewrite Hp in Heap;injection Heap as<-.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp0))in S;rewrite Sp in S;injection S as<-.
destruct O as(_&Hcap&Fcap&Space&_);pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[Ydr]in Fit.
pose proof(YcF9 entry u node(n2w j)(YSV fs)sp fp(YP _ _(proj1 M)_ _ Hit)Sp Fp Space(Old YbL(YSV fs)ltac:(discriminate)Top)En Id J ltac:(lia)Run)as Child.
rewrite w2n_n2w,N.mod_small in Child by(change(j<18446744073709551616);lia).
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;specialize(Edge j Small).
pose proof(YcE4 entry u level(Old(strlit "level")level ltac:(discriminate)Lv)Run)as Level.
assert(Stay:forall k w,k<>strlit "idx" ->framed k(Ys3 false)=true ->Ya s k w ->Ya u k w).
{ intros k w Ne Frame V;unfold Ya;rewrite(Ybi k _ Frame _ _ _ Run Logic.I);apply Old;assumption. }
exists j,q;cbv zeta;unfold YcXf;cbv zeta.
split;[exact Small|split;[exact Edge|split;[apply YcI;[discriminate|exact Child]|split;[apply YcI;[discriminate|exact Level]|split;[apply YcI;[discriminate|exact Go]|split;[apply YcI;[discriminate|exact T]|split;[apply YcI;[discriminate|exact(Stay(strlit "key")key ltac:(discriminate)eq_refl K)]|split;[apply YcI;[discriminate|exact(Stay(strlit "klen")len ltac:(discriminate)eq_refl Len)]|]]]]]]]].
split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(conj StackU(conj P(conj Tab(conj Data(Keep _ _ Buf)))))].
Qed.
End QaPa.
Module QaPb.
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
Import QaOv QaOu QaMH QaOH.
Definition YcXh:=match Y5O with If _ _(If _ _ arm)=>arm|_=>panLang.Skip end.
Lemma YcXi {F}(s t:state 64 F)node keylen:Ya s(strlit "level")keylen ->Ya s(strlit "klen")keylen ->Ya s(strlit "node")node ->memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->evaluate(YcXh,s)=(None,t) ->t=set_var(strlit "res")(ValWord node)s.
Proof.
intros Level Len N Cell Run.
let g:=eval hnf in YcXh in change(evaluate(g,s)=(None,t))in Run.
lazymatch type of Run with evaluate(If ?g _ _,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Level,Len;cbn[ValWord asm.word_cmp];rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity);rewrite(Yr8 _ _ _ _ G)in Run end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s(Cmp _ ?x _)]=>set(field:=x)in*end.
cbn[eval]in Run;fold field in Run;destruct(eval s field)as[v|]eqn:Read;[|discriminate Run].
pose proof(Yzj s node 168(n2w 0)v N Cell Read)as ->.
change(evaluate(Assign Local(strlit "res")(Var Local(strlit "node")),s)=(None,t))in Run.
exact(YOq _ _ _ _ _ N Run).
Qed.
End QaPb.
Module QaPc.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH Qh0 QY Qoi Qdf.
Lemma YcXj {F}(s:state 64 F)h hp live kinds node j val ck:mapped s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w j) ->j<16 ->eval s(panLang.Load One Yb9N)=Some val ->eval(set_var(strlit "child")val s)(panLang.Load One(increment(strlit "child")(n2w 0)))=Some ck ->exists child,val=ValWord child/\live child/\child<>n2w 0/\
memory s(slot_address node j)=panSem.Word child/\ck=Val(memory s child) /\
theWord(memory s child)=Yn5(kinds child).
Proof.
intros(_&M) (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_)In K Node Idx Small Read Kind.
set(one:=set_var(strlit "child")val s)in*.
assert(V:FLOOKUP(locals one)(strlit "child")=Some val)by(unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval increment extra.OPT_MMAP]in Kind;rewrite V in Kind;destruct val as[[child] | | ];try discriminate Kind.
change(mem_load One(child+(n2w 0+n2w 0))%w(memaddrs one) (memory one) (structs one)=Some ck)in Kind;rewrite !(proj1 WORD_ADD_0)in Kind.
assert(A:eval s Yb9N=Some(ValWord(node+n2w(32+j*8))%w)).
{ unfold Yb9N,named;cbn[eval extra.OPT_MMAP];rewrite Node,Idx.
change(Some(ValWord(node+(n2w 32+((n2w j*n2w 8)+n2w 0)))%w)=Some(ValWord(node+n2w(32+j*8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
pose proof(Yme s Yb9N _ child A Read)as Slot.
cbn[mem_load mem_load_f is_wf_shape]in Kind;destruct(classical_dec _)as[Dom|];[|discriminate Kind].
change(memaddrs s child)in Dom;rewrite M in Dom.
assert(Non:child<>n2w 0)by(intro E;subst child;destruct(YCp _ Dom)as[Bad _];change(sourceBase<=0)in Bad;unfold sourceBase in Bad;lia).
destruct(Graph node In)as(_&Edges);rewrite K in Edges;specialize(Edges j Small).
change(YgI live(theWord(memory s(node+n2w(32+j*8))%w)))in Edges;rewrite Slot in Edges.
destruct Edges as[Bad|Member];[contradiction|].
change(Some(Val(memory s child))=Some ck)in Kind;injection Kind as<-.
exists child;split;[reflexivity|split;[exact Member|split;[exact Non|split;[exact Slot|split;[reflexivity|exact(proj1(Graph child Member))]]]]].
Qed.
End QaPc.
Module QaPd.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPc Qa7T Qa6s Qpc.
Theorem YcXk {F}root(start s t:state 64 F)h hp live kinds node j ret:mapped s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w j) ->j<16 ->reached root start Yb9M s ->evaluate(Yb9M,s)=(Some(panSem.Return ret),t) ->exists child entry last,live child/\child<>n2w 0/\kinds child<>hashed_block/\
entry=set_var(strlit "ck")(ValWord(Yn5(kinds child)))(set_var(strlit "child")(ValWord child)s) /\
reached root start Yb8r entry/\evaluate(Yb8r,entry)=(Some(panSem.Return ret),last) /\
t=set_locals(locals t)last.
Proof.
intros M Pool In K N Id Small Site E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(val&u&Read&_&At&R& ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At R)as(ck&last&TagRead&_&Hit&Body& ->).
destruct(YcXj s h hp live kinds node j val ck M Pool In K N Id Small Read TagRead)as(child& -> &Member&Non&Slot& -> &Tag).
set(one:=set_var(strlit "child")(ValWord child)s)in*.
set(entry:=set_var(strlit "ck")(Val(memory s child))one)in*.
pose proof(Yb6e _ _ _ entry last ret(proj1 M)Body)as G.
assert(V:FLOOKUP(locals entry)(strlit "ck")=Some(Val(memory s child)))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof G as Test;cbn[eval]in Test;rewrite V in Test.
destruct(memory s child)as[w]eqn:Cell.
change(w=Yn5(kinds child))in Tag;subst w.
assert(NotHash:kinds child<>hashed_block)by(intro H;rewrite H in Test;discriminate Test).
assert(Reach:reached root start Yb8r entry).
{ eapply reached_child;[exact Hit|apply seq_right_run;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;reflexivity]. }
exists child,entry,last;split;[exact Member|split;[exact Non|split;[exact NotHash|split;[unfold entry;try rewrite Cell;reflexivity|split;[exact Reach|split;[exact(after_mpt_guard _ _ _ entry last ret(proj1 M)Body)|reflexivity]]]]]].
Qed.
End QaPd.
Module QaPe.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QdS.
Lemma YcXl {F}k sh f args a b q root(start s t:state 64 F)ret:reached root start(DecCall k sh f args(Seq(StoreByte a b)q))s ->evaluate(DecCall k sh f args(Seq(StoreByte a b)q),s)=(Some(panSem.Return ret),t) ->exists mid last,evaluate(DecCall k sh f args(StoreByte a b),s)=(None,YcQ s mid k) /\
reached root start q mid/\evaluate(q,mid)=(Some(panSem.Return ret),last) /\t=YcQ s last k/\
exists vs pc ls rt val z,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\evaluate(StoreByte a b,set_var k val(set_locals(locals s)z))=(None,mid).
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate E].
destruct(evaluate(Seq(StoreByte a b)q,_))as[r last]eqn:Body;injection E as -> <-.
destruct(Yb90 _ _ _ _ _ _ Body)as(mid&Byte&Tail).
assert(Enter:entry_call s f args pc ls rt)by(exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]).
assert(Hit:reached root start q mid).
{ eapply reached_child;[eapply reached_child;[exact Site|apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;eapply continuation_run;eassumption]|apply seq_right_run;exact Byte]. }
exists mid,last;split;[|split;[exact Hit|split;[exact Tail|split;[reflexivity|exists vs,pc,ls,rt,v,z;repeat first[assumption|split]]]]].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L,Tick,fix_clock_evaluate,Call,Sh,Byte;reflexivity.
Qed.
End QaPe.
Module QaPf.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH.
Import alignment.
Import QaPL Qbb QWH QzY.
Lemma YcXm {F}(s t:state 64 F)(h hp next:word 64)live kinds j:Ya s(strlit "nib")hp ->Ya s(strlit "idx")(n2w j) ->j<16 ->w2n h+16<=w2n hp ->aligned 3 hp ->w2n hp+8<=w2n next ->Yke(w2n hp)live kinds ->evaluate(StoreByte(named "nib")(named "idx"),s)=(None,t) ->Ye2 t h next live kinds hp(n2w 1) /\locals t=locals s/\globals t=globals s/\
YdH s t(w2n hp)8.
Proof.
intros N I Small Low Align Fit Blocks Run.
assert(Size:w2n(n2w j:word 64)<16)by(rewrite w2n_n2w,N.mod_small;[exact Small|change(j<18446744073709551616);lia]).
destruct(YboD s t(named "nib") (named "idx")hp(n2w j)N I Size Run)as(Byte&_).
split;[|exact(YEV(named "nib") (named "idx")s t hp(w2n hp)8 N ltac:(lia)Run)].
apply(YcX8 t h hp next live kinds(n2w 1)Low Align Blocks).
split;[change(w2n hp+1<=w2n next);lia|].
intros i B;change(i<1)in B;assert(i=0)by lia;subst i;rewrite(proj1 WORD_ADD_0);exact Byte.
Qed.
End QaPf.
Module QaPg.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH.
Import alignment.
Import Qa2 QaPf QaPL Qbb Qhi Qad Qi6 Qau.
Definition YcXn:prog 64:=DecCall(strlit "nib")One(strlit "alloc")[Const(n2w 8)](StoreByte(named "nib")(named "idx")).
Theorem YcXo {F}(s t:state 64 F)h hp fp sp live kinds hdr j:code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->Yd3 s h hp live kinds ->YcA s hdr ->w2n hdr<=w2n h ->Ya s(strlit "idx")(n2w j) ->j<16 ->evaluate(YcXn,s)=(None,t) ->let next:=Yab hp(n2w 8)in
Yd3 t h next live kinds/\YcA t hdr/\Ye2 t h next live kinds hp(n2w 1) /\
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
cbv zeta;intros C P O Pool Table Low Id Small E.
pose proof Pool as(out&dst&sec&_&_&_&Room&_&_&_&_&Blocks&_).
pose proof O as(_&_&_&_&_&Align&_).
pose proof E as Run;destruct(Yhf _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&mid& [= <-] &L&Alloc&Byte& ->).
rewrite C in L;destruct(YzZ _ _ _ _(dec_clock s)z hp fp sp val C P O L Alloc)as(-> &Fit&Pz&Oz&Mem).
change(w2n hp+8<=w2n(Yab hp(n2w 8)))in Fit.
lazymatch type of Byte with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")hp/\Ya entry(strlit "idx")(n2w j))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct N as(N&I).
destruct(YcXm entry mid h hp(Yab hp(n2w 8))live kinds j N I Small Room Align Fit Blocks Byte)as(Buf&_&G&Around).
set(final:=YcQ s mid(strlit "nib"))in*.
assert(Gf:forall k,List.In k[strlit "mpt_hash_scratch";strlit "mpt_key_scratch";strlit "bs"] ->FLOOKUP(globals final)k=FLOOKUP(globals s)k).
{ intros k Member;refine(YbI k _(Ybx k 6)_ _ s final _ C Run).
destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hp \/w2n hp+8<=w2n a ->memory final a=memory s a)by(intros a B;change(memory mid a=memory s a);rewrite(Around a B);change(memory z a=memory s a);rewrite Mem;reflexivity).
assert(Hp:FLOOKUP(globals final)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 8))))by(change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 8))));rewrite G;exact(proj1 Pz)).
split;[apply(YcX7 s final h hp(Yab hp(n2w 8))live kinds _ _ Pool Align ltac:(lia)Run Hp);[intros k[<-|[<-|[]]];apply Gf;cbn;tauto|intros;apply Keep;left;assumption]|].
split;[apply(Yqk s final hdr hdr Table(N.le_refl _));[apply Gf;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Keep;left;lia]|].
split;[exact Buf|split;intros a B;apply Keep;[right;destruct Oz as(_&Cap&Fp&_);lia|left;exact B]].
Qed.
End QaPg.
Module QaPh.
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
Import Qpk ProtectedGlobal Qmx Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw QHP Qc8 Qch Qfz Qt9 Qa7T.
Definition YcXp(p:prog 64):bool:=match p with|DecCall k _ f _(Seq(StoreByte _ _)_) =>bool_decide(k=strlit "nib") &&bool_decide(f=strlit "alloc")
|_=>false end.
Example collapse_nibble_excludes_writers:forallb(YaG YcXp Yl4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example collapse_nibble_excludes_initializers:forallb(YaG YcXp Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcXq {F}(s u:state 64 F)lower:mapped s ->base_addr s=n2w sourceBase ->YD QG.entry_call s lower ->YC QG.entry_call s lower ->reached QG.entry_call s Yb8r u ->lower<=clock u ->Y8 u.
Proof.
intros M B Early Saved At Bound.
apply(YkO YcXp s u Yb8r lower collapse_nibble_excludes_writers collapse_nibble_excludes_initializers);try assumption;try reflexivity.
Qed.
End QaPh.
Module QaPi.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPe Qa7T QaPg Qbb Qhi QaPh.
Definition YcXr:=match Yb8r with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Theorem YcXs {F}(start s t:state 64 F)h hp live kinds hdr j ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yb8r s ->Yd3 s h hp live kinds ->YcA s hdr ->w2n hdr<=w2n h ->Ya s(strlit "idx")(n2w j) ->j<16 ->evaluate(Yb8r,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->let next:=Yab hp(n2w 8)in exists mid last,reached QG.entry_call start YcXr mid/\evaluate(YcXr,mid)=(Some(panSem.Return ret),last) /\
locals mid=(locals s|+ (strlit "nib",ValWord hp)) /\Yd3 mid h next live kinds/\
YcA mid hdr/\Ye2 mid h next live kinds hp(n2w 1) /\
(forall addr,scratchStart<=w2n addr ->memory mid addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory mid addr=memory s addr) /\t=YcQ s last(strlit "nib").
Proof.
cbv zeta;intros M Base Prior Saved Site Pool Table Low Id Small E Time.
pose proof(evaluate_clock _ _ _ _ E)as Bound;pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(YcXq start s lower M Base Prior Saved Site ltac:(lia))as(hp0&fp&sp&Ptr&Ord).
pose proof Pool as(out&dst&sec&H&_);pose proof(proj1 Ptr)as H0;rewrite H in H0;injection H0 as<-.
destruct(YcXl _ _ _ _ _ _ _ _ _ _ _ _ Site E)as(mid&last&Prefix&Hit&Tail&End&vs&pc&ls&rt&val&z& [= <-] &L&Alloc&Byte).
destruct(YcXo s _ h hp fp sp live kinds hdr j C Ptr Ord Pool Table Low Id Small Prefix)as(P&T&B&High&Below).
rewrite C in L;destruct(YzZ _ _ _ _(dec_clock s)z hp fp sp val C Ptr Ord L Alloc)as(-> &_).
lazymatch type of Byte with evaluate(_,?st)=_=>set(entry:=st)in Byte end.
assert(N:Ya entry(strlit "nib")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YEV(named "nib")(named "idx")entry mid hp(w2n hp)8 N ltac:(lia)Byte)as(Loc&_).
exists mid,last;split;[exact Hit|split;[exact Tail|split;[exact Loc|exact(conj P(conj T(conj B(conj High(conj Below End)))) )]]].
Qed.
End QaPi.
Module QaPj.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QcX QaMF QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QaLR Qa7A QaLQ Qa7T Qfu QaM9 QaOa QaME.
Theorem YcXt {F}(start s t:state 64 F)h hp live kinds hdr nib len child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_node_new_ext)s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib len ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->YgI live child ->evaluate(Yi guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\YcA t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table N L Ch In Run.
destruct(YcKi start s t h hp live kinds nib len child ret M B Site Pool Buf N L Ch In Run)as(R&P).
pose proof Pool as(out&dst&sec&Hp&_&_&Room&_).
destruct(YTY start s(Yi guestFn_node_new_ext)M B eq_refl Site)as(base&Ptr&_&Cap&_);rewrite Hp in Ptr;injection Ptr as<-.
assert(Sc:YCu(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(YaAQ s t hp ret(YP _ _(proj1 M)_ _ Site)Hp Cap Sc Run)as(_&Size&Limit&G&Mem).
split;[exact R|split;[exact P|split;[apply(Yqk s t hdr hdr Table(N.le_refl _));[rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Mem;left;lia]|]]].
intros addr Bound;apply Mem;right;change(w2n(Yab hp(n2w 56))<=scratchStart)in Limit;lia.
Qed.
Theorem YcXu {F}(start s t:state 64 F)h hp live kinds hdr x y z nib len child ret:let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib len ->w2n hdr<=w2n h ->YcA s hdr ->YgI live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\YcA t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros args call M B At Pool Buf Low Table Valid X Y Z E.
destruct(YcJ4 s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:t=set_locals(locals t)u).
{ unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as<-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yh(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yi guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
destruct(YcXt start entry u h hp live kinds hdr nib len child ret M B Site Pool Buf Low Table N Len Ch Valid Run)as(R&P&T&Mem).
rewrite End;exact(conj R(conj P(conj T Mem))).
Qed.
End QaPj.
Module QaPk.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QEZ QaPj QaPi Qa7T.
Theorem YcXv {F}(start s t:state 64 F)h hp live kinds hdr nib child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcXr s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib(n2w 1) ->YcA s hdr ->w2n hdr<=w2n h ->live child ->Ya s(strlit "nib")nib ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Yn5(kinds child)) ->evaluate(YcXr,s)=(Some(panSem.Return ret),t) ->
(kinds child=branch_block/\ret=ValWord hp/\path_returned_root t h hp/\YcA t hdr/\(forall a,scratchStart<=w2n a ->memory t a=memory s a)) \/
(kinds child<>branch_block/\reached QG.entry_call start Yb8s s/\evaluate(Yb8s,s)=(Some(panSem.Return ret),t)).
Proof.
intros M B At Pool Buf T Low In N Ch K E.
let code:=eval hnf in YcXr in change(reached QG.entry_call start code s)in At;change(evaluate(code,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in*;set(ext:=call)in*;change q with Yb8s in*end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
destruct(decide(kinds child=branch_block))as[Kind|Kind].
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K,Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(Yr8 _ _ _ _ G)in E.
destruct(evaluate(ext,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(Yb92 _ _ _ _ Run)].
left;split;[exact Kind|eapply(YcXu start s u h hp live kinds hdr(named "nib")(Const(n2w 1))(named "child")nib(n2w 1)child ret);[exact M|exact B|exact Hit|exact Pool|exact Buf|exact Low|exact T|right;exact In|exact N|reflexivity|exact Ch|exact Run]].
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;destruct(kinds child);try reflexivity;contradiction).
assert(Skip:evaluate(If guard ext panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
right;split;[exact Kind|split;[eapply reached_child;[exact At|apply seq_right_run;exact Skip]|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E;exact E]].
Qed.
End QaPk.
Module QaPl.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaLQ QEZ Qa7T Qa6q QaPP QaPj.
Definition YcXw:=match Yb8s with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YcXx:exp 64:=Op asm.Add[Const(n2w 1);Yb8t].
Theorem YcXy {F}(start s t:state 64 F)h hp live kinds hdr cat child bl ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcXw s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds cat(n2w 1+bl)%w ->YcA s hdr ->w2n hdr<=w2n h ->live child ->Yuo(kinds child) ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Yn5(kinds child)) ->Ya s(strlit "cat")cat ->eval s Yb8t=Some(ValWord bl) ->evaluate(YcXw,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\YcA t hdr/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B At Pool Buf Table Low In Kind Ch K Cat Len E.
assert(Sum:eval s YcXx=Some(ValWord(n2w 1+bl)%w)).
{ unfold YcXx;cbn[eval];fold Yb8t;cbn[extra.OPT_MMAP];rewrite Len;change(Some(ValWord(n2w 1+(bl+n2w 0))%w)=Some(ValWord(n2w 1+bl)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
let p:=eval hnf in YcXw in change(reached QG.entry_call start p s)in At;change(evaluate(p,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in*;set(leaf:=call)in*;set(ext:=q)in*end.
destruct Kind as[Kind|Kind];rewrite Kind in K.
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(Yr8 _ _ _ _ G)in E.
destruct(evaluate(leaf,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(Yb92 _ _ _ _ Run)].
unfold leaf in Run;lazymatch type of Run with evaluate(panLang.Call None _[?x;?y;?v;?n],_)=_=>exact(YcXE start s u h hp live kinds hdr x y v n cat(n2w 1+bl)%w ret M B Hit Pool Buf Low Table Cat Sum Run)end.
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
assert(Skip:evaluate(If guard leaf panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Skip))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E.
unfold ext in E;destruct(YcJ4 s t _ _ ret E)as(vs&pc&ls&rt&u&Args&_).
change(extra.OPT_MMAP(eval s)[named "cat";YcXx;panLang.Load One(increment(strlit "child")(n2w 48))]=Some vs)in Args.
change(eval s(named "cat")=Some(ValWord cat))in Cat;cbn[extra.OPT_MMAP]in Args;rewrite Cat,Sum in Args.
destruct(eval s(panLang.Load One _))as[val|]eqn:Read;try discriminate Args.
destruct(memory s(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(Ytb s(strlit "child")child 48 grand val Ch Cell Read)as ->.
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
destruct(Graph child In)as(_&Edges);rewrite Kind in Edges;cbn[YHS]in Edges;rewrite Cell in Edges.
lazymatch type of E with evaluate(panLang.Call None _[?x;?y;?z],_)=_=>exact(YcXu start s t h hp live kinds hdr x y z cat(n2w 1+bl)%w grand ret M B Hit Pool Buf Low Table Edges Cat Sum Read E)end.
Qed.
End QaPl.
Module QaPm.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QaPN QaPQ Qk8 QGN Qlk Qa6q QaPR Qa7T QaPl.
Theorem YcXz {F}(start s t:state 64 F)h hp live kinds hdr seg child ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yb8s s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds seg(n2w 1) ->live child ->Yuo(kinds child) ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "nib")seg ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Yn5(kinds child)) ->evaluate(Yb8s,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcA t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S N K Run Time.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
change(extra.OPT_MMAP(eval s)[named "nib";Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));Yb8t]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "nib")=Some(ValWord seg))in S;rewrite S in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s Yb8t)as[sz|]eqn:Len;try discriminate Args;injection Args as<-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(Ytb s(strlit "child")child 32 key rv N Key Ptr)as ->.
pose proof(Ytb s(strlit "child")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP Yh(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yi guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Inputs:Ya entry(strlit "a")seg/\Ya entry(strlit "al")(n2w 1) /\Ya entry(strlit "b")key/\Ya entry(strlit "bl")bl).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A&Al&Bp&Bw).
pose proof(YcXI s h hp live kinds child key bl Pool In Kind Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[YcQ set_locals clock]in Time.
destruct(YcXB start entry z h hp live kinds hdr seg key(n2w 1)bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> &Pz&Tz&New&High&Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in*end.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks child In)as Room;assert(Room48:w2n child+48<=w2n hp)by(destruct Kind as[F1|F1];rewrite F1 in Room;cbn[Ydr]in Room;lia).
assert(Sum:n2w(w2n(n2w 1:word 64)+w2n bl)=(n2w 1+bl)%w)by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:Ya en(strlit "cat")hp/\Ya en(strlit "ck")(Yn5(kinds child)) /\Ya en(strlit "child")child).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out&Ck&Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom&_).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(YWL s _ _ _(Ybe s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Read:eval en Yb8t=Some(ValWord bl)).
{ unfold Yb8t;cbn[eval];rewrite(Ybe en _ _ _ Nc);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory en(child+n2w 40)%w))=Some(ValWord bl));rewrite Cell;reflexivity|contradiction]. }
destruct(YcXy start en last h(Yab hp(n2w 1+bl)%w)live kinds hdr hp child bl ret M B Next Pz New Tz Low In Kind Nc Ck Out Read Tail)as(V&Own&T&Final).
exists(Yab hp(n2w 1+bl)%w);split;[exact V|split;[exact Own|split;[exact T|]]].
intros addr Up;change(memory last addr=memory s addr);rewrite Final by exact Up;exact(High addr Up).
Qed.
End QaPm.
Module QaPn.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH Qab QaPd QaPi QaPk QaPm.
Theorem YcY0 {F}(start s t:state 64 F)h hp live kinds hdr node j ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yb9M s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->YcA s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w j) ->j<16 ->evaluate(Yb9M,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcA t hdr/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Table Low Node Id Small E Time.
destruct(YcXk _ start s t h hp live kinds node j ret(path_mapped _ _ _ _ M At)Pool In Kind Node Id Small At E)as(child&en&last&Member&Non&NotHash& -> &Site&Run&End).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(I:Ya entry(strlit "idx")(n2w j))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Id).
assert(Time1:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(YcXs start entry last h hp live kinds hdr j ret lower M B Prior Saved Site Pool Table Low I Small Run Time1)as(mid&final&Choice&Tail&Loc&P&T&Buf&High&Below&Finish).
assert(Args:Ya mid(strlit "nib")hp/\Ya mid(strlit "child")child/\Ya mid(strlit "ck")(Yn5(kinds child)))by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(N&Ch&K).
assert(Tf:lower<=clock final)by(rewrite Finish in Time1;exact Time1).
assert(Lift:forall r,ret=ValWord r ->path_returned_root final h r ->YcA final hdr ->
(forall a,scratchStart<=w2n a ->memory final a=memory mid a) ->exists root,ret=ValWord root/\path_returned_root t h root/\YcA t hdr/\(forall a,scratchStart<=w2n a ->memory t a=memory s a)).
{ intros r R P0 T0 H;exists r;rewrite End;rewrite Finish;split;[exact R|split;[exact P0|split;[exact T0|]]].
intros a Up;change(memory final a=memory s a);rewrite H by exact Up;exact(High a Up). }
destruct(YcXv start mid final h(Yab hp(n2w 8))live kinds hdr hp child ret M B Choice P Buf T Low Member N Ch K Tail)as[(_&R&P0&T0&H)|(NotBranch&Hit&Cat)];[eapply Lift;eassumption|].
assert(Path:Yuo(kinds child))by(destruct(kinds child);unfold Yuo in*;intuition congruence).
destruct(YcXz start mid final h(Yab hp(n2w 8))live kinds hdr hp child ret lower M B Prior Saved Hit P Buf Member Path Low T N Ch K Cat Tf)as(r&R&P0&T0&H).
exact(Lift r R P0 T0 H).
Qed.
End QaPn.
Module QaPo.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM6 QaG Qw0 QaM4 QaMA QcE QaLT.
Lemma YcY1(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node off rhs value:Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->(off=160 \/off=168) ->
(Ym3 track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->eval s rhs=Some(ValWord value) ->evaluate(panLang.Store(increment(strlit "node")(n2w off))rhs,s)=(None,t) ->Yd3 t h hp live kinds/\(Ym3 track)t hdr/\locals t=locals s/\
(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\
memory t(node+n2w off)%w=panSem.Word value/\(forall a,a<>(node+n2w off)%w ->memory t a=memory s a).
Proof.
intros Pool In K I Table Low N V E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&Above&_&Blocks&Graph&_).
destruct(YbK s t _ rhs _ _(Ybe _ _ _ _ N)V E)as(_&Cell&Away).
destruct(Ybl _ _ _ _ E)as(L&G).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[Ydr]in Size.
assert(Post:holds(YlK kinds live)(memory t)).
{ apply(Y3k _(fun a=>a=(node+n2w 160)%w \/a=(node+n2w 168)%w)(memory s)(memory t));[|exact(YcJ7(w2n hp)kinds live node ltac:(lia)Blocks In K)|exact Graph].
intros a H;apply Away;destruct I as[->| ->];tauto. }
assert(Off:forall i,List.In i[off] ->i+8<=Ydr(kinds node) /\(Yuo(kinds node) ->i<>32/\i<>40)).
{ intros i[<-|[]];rewrite K;destruct I as[->| ->];cbn;intuition discriminate. }
assert(W:YvQ(YcKR node[off])(memory s)(memory t))by(intros a H;apply Away;intros ->;apply H;exists off;cbn;auto).
destruct(YcKX s t h hp live kinds node[off]_ Pool In Off E G Post W)as(P&Buf).
split;[exact P|split;[|exact(conj L(conj Buf(conj Cell Away)))]].
apply((YcVF track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Cap;apply Away;intros ->;specialize(Above node In);rewrite Yq in Cap by(destruct I;lia);lia.
Qed.
Definition YcY2 {F} := @YcY1 true F.
End QaPo.
Module QaPp.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QaLS QNp Qqo QDV QaM3 Qjb QaO QPG QaLz QaM7 Q6q QcE QaZ QZ Qzl QaMH QaMP QaOu QaOv QaPb.
Import QaPo QII.
Theorem YcY3 {F} root(start s t:state 64 F)h hp live kinds hdr node len:reached root start YcXh s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "node")node ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->evaluate(YcXh,s)=(None,t) ->exists u,reached root start YbiC u/\evaluate(YbiC,u)=(None,t) /\
locals u=locals s/\Yd3 u h hp live kinds/\YcA u hdr/\
memory u(node+n2w 160)%w=panSem.Word(n2w 0) /\memory u(node+n2w 168)%w=panSem.Word(n2w 0) /\
(forall k l,Ye2 s h hp live kinds k l ->Ye2 u h hp live kinds k l) /\
(forall addr,addr<>(node+n2w 160)%w ->addr<>(node+n2w 168)%w ->memory u addr=memory s addr).
Proof.
intros Site Pool In Kind Low Table N Level Len Value Run.
let p:=eval hnf in YcXh in change(evaluate(p,s)=(None,t))in Run;change(reached root start p s)in Site.
lazymatch type of Run with evaluate(If ?g ?yes ?no,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Level,Len;cbn[ValWord asm.word_cmp];rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity);pose proof(reached_child _ _ _ _ _ _ Site(branch_run g yes no s _ G))as Test;rewrite(Yr8 _ _ _ _ G)in Run end.
destruct(memory s(node+n2w 168)%w)as[w]eqn:Cell;assert(Nz:w<>n2w 0)by(intros ->;contradiction).
lazymatch type of Run with evaluate(If ?g ?yes ?no,_)=_=>set(guard:=g)in*;assert(Chosen:eval s guard=Some(ValWord(n2w 0)))by(pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold guard in*;lazymatch type of E with context[eval s(Cmp _ ?x _)]=>set(field:=x)in*end;cbn[eval]in E|-*;fold field in E|-*;destruct(eval s field)as[v|]eqn:Read;[|discriminate E];pose proof(Yzj s node 168 w v N Cell Read)as ->;cbn[ValWord asm.word_cmp];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]);pose proof(reached_child _ _ _ _ _ _ Test(branch_run guard yes no s _ Chosen))as Writes;rewrite(YnW _ _ _ _ Chosen)in Run end.
destruct(Ya3 _ _ _ _ Run)as(mid&A&Rest).
pose proof(reached_child _ _ _ _ _ _ Writes(seq_right_run _ _ _ _ A))as After.
destruct(Ya3 _ _ _ _ Rest)as(u&B&End).
pose proof(reached_child _ _ _ _ _ _ After(seq_right_run _ _ _ _ B))as Call.
destruct(YcY2 s mid h hp live kinds hdr node 160(Const(n2w 0))(n2w 0)Pool In Kind(or_introl eq_refl)Table Low N eq_refl A)as(P1&T1&L1&Buf1&C1&Keep1).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite L1;exact N).
destruct(YcY2 mid u h hp live kinds hdr node 168(Const(n2w 0))(n2w 0)P1 In Kind(or_intror eq_refl)T1 Low Nm eq_refl B)as(P2&T2&L2&Buf2&C2&Keep2).
exists u;split;[exact Call|split;[exact End|split;[exact(eq_trans L2 L1)|split;[exact P2|split;[exact T2|]]]]].
split;[rewrite Keep2;[exact C1|intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate]|split;[exact C2|split]].
- intros k l Buf;exact(Buf2 k l(Buf1 k l Buf)).
- intros addr X Y;rewrite Keep2 by exact Y;apply Keep1,X.
Qed.
End QaPp.
Module QaPq.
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
Import QcD Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH.
Theorem YcY4 {F}root(start s t:state 64 F)h hp live kinds hdr node ret:code s=Yh ->reached root start(Yi guestFn__collapse_branch)s ->Ya s(strlit "node")node ->memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->Yd3 s h hp live kinds ->YcA s hdr ->evaluate(Yi guestFn__collapse_branch,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node/\memory t=memory s/\globals t=globals s/\Yd3 t h hp live kinds/\YcA t hdr) \/
(exists u last j,reached root start Yb9M u/\evaluate(Yb9M,u)=(Some(panSem.Return ret),last) /\
j<16/\Ya u(strlit "idx")(n2w j) /\Ya u(strlit "node")node/\
Yd3 u h hp live kinds/\YcA u hdr/\memory u=memory s/\
(forall ptr len,Ye2 s h hp live kinds ptr len ->Ye2 u h hp live kinds ptr len) /\t=set_locals(locals t)last).
Proof.
intros C At Node Empty Pool Table E.
do 3(let val:=fresh "v" in let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val&fin&Read&_&Inner&Tail& ->);injection Read as<-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with evaluate(Seq _ ?q,?en)=(_,?last)=>set(entry:=en)in*;change(evaluate(Seq Yb93 q,entry)=(Some(panSem.Return ret),last))in E end.
destruct(Ydv _ _ _ _ _(fun a b w R=>Yb98 scan_guard Yb94(@Yiq F Yb94 eq_refl)a b _ R)E)as(mid&Scan&Cases).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Scan))as CasesAt.
assert(Inputs:Ya entry(strlit "node")node/\Ya entry(strlit "i")(n2w 0) /\Ya entry(strlit "idx")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Inputs as(Ne&I&J);assert(I0:Yb95 entry)by(exists 0;split;[lia|exact J]).
destruct(Yb97 entry mid 0 ltac:(lia)I I0 Scan)as(j&Bound&Jm).
pose proof(Yf7 no_reads(@Yhb F)Yb93 eq_refl entry mid _ C Scan)as Data.
pose proof(f_equal fst Data:memory mid=memory s)as Mem;pose proof(f_equal snd Data:globals mid=globals s)as G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(Dom&_&End&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybi(strlit "node")Yb93 eq_refl entry mid _ Scan Logic.I);exact Ne).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ CasesAt Cases)as(vl&last&Read&_&Site&Run& ->).
assert(V:vl=ValWord(n2w 0))by(apply(Ytb mid(strlit "node")node 168(n2w 0)vl Nm);[change(memory mid(node+n2w 168)%w=panSem.Word(n2w 0));rewrite Mem;exact Empty|exact Read]);subst vl.
set(u:=set_var(strlit "vl")(ValWord(n2w 0))mid)in*.
assert(Loc:Ya u(strlit "node")node/\Ya u(strlit "idx")(n2w j) /\Ya u(strlit "vl")(n2w 0))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(N&Id&Vl).
destruct(YVR s u h hp live kinds Mem G Dom End)as(P&Buf).
assert(T:YcA u hdr)by(apply(Yqk s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G;reflexivity|exact Dom|intros a _ _;change(memory mid a=memory s a);rewrite Mem;reflexivity]).
assert(Cu:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)).
destruct(YcXN root start u last node ret Cu Site Vl N Run)as[(-> & ->)|(Child&Call)].
- left;exact(conj eq_refl(conj Mem(conj G(conj(P Pool)T)))).
- right;exists u,last,j;split;[exact Child|split;[exact Call|split;[exact Bound|split;[exact Id|split;[exact N|split;[exact(P Pool)|split;[exact T|split;[exact Mem|split;[exact Buf|reflexivity]]]]]]]]].
Qed.
End QaPq.
Module QaPr.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPq.
Theorem YcY5 {F}root(start s t:state 64 F)h hp live kinds hdr node:code s=Yh ->reached root start YbiC s ->Ya s(strlit "node")node ->memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->Yd3 s h hp live kinds ->YcA s hdr ->evaluate(YbiC,s)=(None,t) ->
(Ya t(strlit "res")node/\memory t=memory s/\globals t=globals s/\Yd3 t h hp live kinds/\YcA t hdr) \/
(exists u last j ret,reached root start Yb9M u/\evaluate(Yb9M,u)=(Some(panSem.Return ret),last) /\
j<16/\Ya u(strlit "idx")(n2w j) /\Ya u(strlit "node")node/\
Yd3 u h hp live kinds/\YcA u hdr/\memory u=memory s/\
(forall ptr len,Ye2 s h hp live kinds ptr len ->Ye2 u h hp live kinds ptr len) /\
t=set_var(strlit "res")ret(set_locals(locals s)last)).
Proof.
intros C At N Empty Pool Table E.
pose proof(YET _ _ _ _ _ E)as Tick.
destruct(Yrh _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&Args&L&Run& ->).
pose proof Args as Orig.
change(extra.OPT_MMAP(eval s)[named "node"]=Some args)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(named "node")=Some(ValWord node))in N;rewrite N in Args;injection Args as<-.
assert(Site:reached root start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);eexists;split;[exact Orig|split;[exact L|exact Tick]]]. }
assert(D:FLOOKUP Yh(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yi guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcY4 root start entry z h hp live kinds hdr node rv C Site En Empty Pool Table Run)as[(-> &Mem&G&P&T)|(u&last&j&Reach&Tail&Bound&Id&Node&P&T&Mem&B&Eq)].
- left;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Mem(conj G(conj P T)))].
- right;exists u,last,j,rv;split;[exact Reach|split;[exact Tail|split;[exact Bound|split;[exact Id|split;[exact Node|split;[exact P|split;[exact T|split;[exact Mem|split;[exact B|rewrite Eq at 1;reflexivity]]]]]]]]].
Qed.
End QaPr.
Module QaPs.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPb QaPp QaPr.
Theorem YcY6 {F}root(start s t:state 64 F)h hp live kinds hdr node len:code s=Yh ->reached root start YcXh s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "node")node ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->evaluate(YcXh,s)=(None,t) ->
(Ya t(strlit "res")node/\Yd3 t h hp live kinds/\YcA t hdr/\
(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\
(forall addr,addr<>(node+n2w 160)%w ->addr<>(node+n2w 168)%w ->memory t addr=memory s addr)) \/
(exists u last j ret,reached root start Yb9M u/\evaluate(Yb9M,u)=(Some(panSem.Return ret),last) /\
j<16/\Ya u(strlit "idx")(n2w j) /\Ya u(strlit "node")node/\
Yd3 u h hp live kinds/\YcA u hdr/\
(forall k l,Ye2 s h hp live kinds k l ->Ye2 u h hp live kinds k l) /\
(forall addr,addr<>(node+n2w 160)%w ->addr<>(node+n2w 168)%w ->memory u addr=memory s addr) /\
t=set_var(strlit "res")ret(set_locals(locals s)last)).
Proof.
intros C At Pool In K Low Table N Level Len Non E.
destruct(YcY3 root start s t h hp live kinds hdr node len At Pool In K Low Table N Level Len Non E)as(a&Site&Call&Loc&Pa&Ta&_&Clear&Buf&Frame).
assert(Ca:code a=Yh)by(rewrite<-(evaluate_code_invariant _ _ _ _ Call),(evaluate_code_invariant _ _ _ _ E);exact C).
assert(Na:Ya a(strlit "node")node)by(unfold Ya;rewrite Loc;exact N).
destruct(YcY5 root start a t h hp live kinds hdr node Ca Site Na Clear Pa Ta Call)as[(Res&Mem&G&P&T)|(u&last&j&ret&Hit&Run&Bound&Id&Node&P&T&Mem&B&End)].
- pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&End&_).
destruct(YVR a t h hp live kinds Mem G Dom End)as(_&Bt).
left;split;[exact Res|split;[exact P|split;[exact T|split;[intros;apply Bt,Buf;assumption|intros;rewrite Mem;auto]]]].
- right;exists u,last,j,ret;split;[exact Hit|split;[exact Run|split;[exact Bound|split;[exact Id|split;[exact Node|split;[exact P|split;[exact T|split;[intros;apply B,Buf;assumption|split;[intros;rewrite Mem;auto|rewrite<-Loc;exact End]]]]]]]]].
Qed.
End QaPs.
Module QaPt.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPn QaPs QaPb.
Theorem YcY7 {F}(start s t:state 64 F)h hp live kinds hdr node len lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YcXh s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "node")node ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->evaluate(YcXh,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "res")r/\path_returned_root t h r/\YcA t hdr/\
(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In K Cap Low Table N Lv Len Non E Time.
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks node In)as Fit;rewrite K in Fit;cbn[Ydr]in Fit.
assert(Away:forall a,scratchStart<=w2n a ->a<>(node+n2w 160)%w/\a<>(node+n2w 168)%w).
{ intros a Up;split;intros ->;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia. }
destruct(YcY6 _ start s t h hp live kinds hdr node len(YP _ _(proj1 M)_ _ At)At Pool In K Low Table N Lv Len Non E)as[(R&P&T&_&Frame)|(u&last&j&ret&Hit&Run&Small&Id&Node&P&T&_&Frame&End)].
- exists node;split;[exact R|split;[apply Y59;exists hp,live,kinds;split;[exact P|right;exact In]|split;[exact T|intros a High;destruct(Away a High);auto]]].
- assert(Tm:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(YcY0 start u last h hp live kinds hdr node j ret lower M B Prior Saved Hit P In K T Low Node Id Small Run Tm)as(r& -> &Own&Tab&High).
exists r;rewrite End;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Own|split;[exact Tab|]]].
intros a Up;change(memory last a=memory s a);rewrite High by exact Up;destruct(Away a Up);auto.
Qed.
End QaPt.
Module QaPu.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QbJ QaPX QaPY Qa7Q.
Lemma YcY8 {F}(s t:state 64 F)low fs:YYK s low fs ->(forall a,low<=w2n a ->memory t a=memory s a) ->YYK t low fs.
Proof.
intros(Stack&Range&Words)Keep;split;[exact(Yb8X _ _ _ _ Stack Keep)|split;[exact Range|exact(YcXX fs low _ _ Range Keep Words)]].
Qed.
Lemma YcY9 {F}(s:state 64 F)low f fs:YYK s low(f::fs) ->YYK s low fs.
Proof.
intros((Lo&_&_&Stack) &R&_&_&Words);inversion R as[|? ? _ Range];subst.
split;[|exact(conj Range Words)]. destruct fs as[|g rest];[exact I|].
destruct Stack as(Next&Nz&Parent&More);split;[lia|exact(conj Nz(conj Parent More))].
Qed.
Theorem YcYA {F}(s t:state 64 F)low f fs r:YYK s low(f::fs) ->Ya s YbL(saved_address f) ->Ya s(strlit "res")r ->evaluate(Yb8J,s)=(None,t) ->Ya t YbL(YSV fs) /\Ya t(strlit "res")r/\YYK t low fs/\
memory t=memory s/\globals t=globals s.
Proof.
intros Full Top R E;pose proof Full as((Lo&NZ&Parent&_) &_).
assert(Link:memory s(saved_address f+n2w 0)%w=panSem.Word(YSV fs))by(rewrite(proj1 WORD_ADD_0);destruct fs;exact Parent).
destruct(YcY _ _ _ _ E)as(v&Read& ->).
pose proof(YQN s(saved_address f)0(YSV fs)v Top Link Read)as ->.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R|split;[exact(YcY9 s low f fs Full)|split;reflexivity]]].
Qed.
End QaPu.
Module QaPv.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QaLS QNp Qqo QDV QaM3 Qjb QaO QPG QaLz QaM7 Q6q QcE QaZ QZ Qzl QaMH QaMP QaOu QaOv QaPb Qai QaPt QaPp QaPX QaPY QaPa QaPu Qoi Q1H.
Lemma YcYB {F}(s t:state 64 F)h hp live kinds hdr n key len lev fs j q child:YcXf t h hp live kinds hdr n key len lev fs j q child ->YcXf(YcQ s t(strlit "k"))h hp live kinds hdr n key len lev fs j q child.
Proof.
intros(J&In&N&L&Go&T&K&Len&Rest);unfold YcXf;cbv zeta;split;[exact J|split;[exact In|]].
repeat first[exact Rest|split;[apply YcI;[discriminate|assumption]|]].
Qed.
Theorem YcYC {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yi8 s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ye2 s h hp live kinds key len ->YcA s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<w2n len ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n hp<=w2n sp ->Ya s YbL(YSV fs) ->YYK s(w2n sp)fs ->List.Forall(Y0t s h hp live kinds)fs ->evaluate(Yi8,s)=(None,t) ->lower<=clock t ->exists j q,YcXf t h hp live kinds hdr node key len level fs j q(Ynn(memory s)node j).
Proof.
intros M B Prior Saved At Pool In Kind Nz KeyBuf Table Low N Key Len Lev Less Sp HeapBelow Top Stack Frames E Time.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcWQ start s t node(proj1 M)At N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcWP s u h hp live kinds hdr node C N Pool In Low Table Path)as(K&Off&Pu&Tu&Buf&Keep).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _(n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in Y5O in change(evaluate(p,u)=(None,z))in Run;change(reached QG.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l(If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l(If f m n)u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(YnW _ _ _ _ T1),(YnW _ _ _ _ T2)in Run.
destruct(YcGO s u node C N Path)as(_&_&W).
destruct(Ybi3(YcGN s(theWord(memory s node)))u node C(YcGP s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
pose proof(Keep(strlit "level")level ltac:(discriminate)ltac:(discriminate)Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate)Len)as Ln.
let arm:=eval hnf in YcXh in change(evaluate(arm,u)=(None,z))in Run;change(reached QG.entry_call start arm u)in Hit.
lazymatch type of Run with evaluate(If ?g ?l ?r,_)=_=>assert(Guard:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Lv,Ln;cbn[ValWord asm.word_cmp];destruct(bool_decide(level=len))eqn:Eq;[apply bool_decide_spec in Eq;subst;lia|reflexivity]);pose proof(reached_child _ _ _ _ _ _ Hit(branch_run g l r u _ Guard))as Binding;rewrite(YnW _ _ _ _ Guard)in Run end.
assert(SpU:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
{ pose proof(YbI(strlit "scratch_ptr")_(Ybx _ 6)YXX eq_refl(YcGN s(theWord(memory s node)))u None C W)as G;rewrite G;exact Sp. }
pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[Ydr]in Fit.
assert(Su:YYK u(w2n sp)fs).
{ apply(YcY8 s u _ _ Stack);intros a Up;apply Away;intros ->;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia. }
assert(Fu:List.Forall(Y0t u h hp live kinds)fs).
{ eapply List.Forall_impl;[|exact Frames];intros f D;destruct f;cbn[Y0t]in*;intuition. }
destruct(YcXg start u z h hp live kinds hdr node key len level sp fs lower M B Prior Saved Binding Pu In Kind(Buf _ _ KeyBuf)Tu Low(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)(Keep(strlit "key")key ltac:(discriminate)ltac:(discriminate)Key)Ln Lv Less SpU(Keep YbL(YSV fs)ltac:(discriminate)ltac:(discriminate)Top)Su Fu Run Time)as(j&q&Result).
pose proof(proj1 Result)as Small.
assert(Slot:Ynn(memory u)node j=Ynn(memory s)node j).
{ unfold Ynn,slot_address;rewrite Away;[reflexivity| | |];intros Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists j,q;apply YcYB;rewrite<-Slot;exact Result.
Qed.
End QaPv.
Module QaPw.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaPa QaPv Qoi.
Theorem YcYD {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YLR s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ye2 s h hp live kinds key len ->YcA s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<w2n len ->Ya s(strlit "go")(n2w 1) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n hp<=w2n sp ->Ya s YbL(YSV fs) ->YYK s(w2n sp)fs ->List.Forall(Y0t s h hp live kinds)fs ->evaluate(YLR,s)=(None,t) ->lower<=clock t ->exists u j q,reached QG.entry_call start YLR u/\evaluate(YLR,u)=(None,t) /\clock u<clock s/\
w2n(level+n2w 1)%w=w2n level+1/\w2n(level+n2w 1)%w<=w2n len/\
YcXf u h hp live kinds hdr node key len level fs j q(Ynn(memory s)node j).
Proof.
intros M B Prior Saved At P In Kind Nz Buf Table Low N Key Len Lv Less Go Sp Floor Top Stack Frames E Time.
assert(G:eval s Ye3=Some(ValWord(n2w 1)))by(cbn[Ye3 Yyf eval];rewrite Go;reflexivity).
unfold YLR in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Site:reached QG.entry_call start Yi8(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
destruct(evaluate(Yi8,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfT Yi8 eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ E)as CU.
destruct(YcYC start(dec_clock s)u h hp live kinds hdr node key len level sp fs lower M B Prior Saved Site P In Kind Nz Buf Table Low N Key Len Lv Less Sp Floor Top Stack Frames Row ltac:(lia))as(j&q&Result).
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(Sum:w2n(level+n2w 1)%w=w2n level+1)by(rewrite Yq;[reflexivity|pose proof(w2n_lt len);lia]).
exists u,j,q;split;[eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]|split;[exact E|split;[lia|split;[exact Sum|split;[lia|exact Result]]]]].
Qed.
End QaPw.
Module QaPx.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaPa QaPw Qoi QaPI.
Definition YcYE {F}(s:state 64 F)h hp live kinds hdr key len fs node level sp:=YgI live node/\Ya s(strlit "node")node/\Ya s(strlit "level")level/\w2n level<=w2n len/\
Ya s(strlit "go")(n2w 1) /\Ya s YbL(YSV fs) /\Ya s(strlit "key")key/\Ya s(strlit "klen")len/\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\YYK s(w2n sp)fs/\
Yd3 s h hp live kinds/\YcA s hdr/\List.Forall(Y0t s h hp live kinds)fs/\Ye2 s h hp live kinds key len.
Definition YcYF f:=match f with saved_branch _ _ _=>True|_=>False end.
Definition YcYG(kinds:word 64->trie_block_kind)(node level len:word 64):=node=n2w 0 \/kinds node<>branch_block \/level=len.
Theorem YcYH {F}(start:state 64 F)h hp live kinds hdr key len lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n hdr<=w2n h ->forall s t fs node level sp,reached QG.entry_call start YLR s ->evaluate(YLR,s)=(None,t) ->lower<=clock t ->YcYE s h hp live kinds hdr key len fs node level sp ->exists u extra next lev top,reached QG.entry_call start YLR u/\evaluate(YLR,u)=(None,t) /\
YcYE u h hp live kinds hdr key len(extra++fs)next lev top/\YcYG kinds next lev len/\
w2n lev=w2n level+N.of_nat(List.length extra) /\clock u<=clock s/\List.Forall YcYF extra/\(extra=[] ->YcYG kinds node level len).
Proof.
intros M B Prior Saved Low s;remember(clock s)as fuel eqn:Clock;revert s Clock.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t fs node level sp Site Loop Time Cursor.
destruct(classic(YcYG kinds node level len))as[Done|NotDone].
- exists s,[],node,level,sp;split;[exact Site|split;[exact Loop|split;[exact Cursor|split;[exact Done|split;[cbn;lia|split;[lia|split;[constructor|auto]]]]]]].
- assert(Nz:node<>n2w 0)by(intro Eq;apply NotDone;left;exact Eq).
assert(Kind:kinds node=branch_block)by(destruct(decide(kinds node=branch_block))as[X|X];[exact X|exfalso;apply NotDone;right;left;exact X]).
destruct Cursor as(Live&N&Lv&Fit&Go&Top&K&Len&Sp&Stack&Pool&T&Frames&Buf).
destruct Live as[Bad|In];[contradiction|].
assert(Less:w2n level<w2n len).
{ destruct(N.eq_dec(w2n level)(w2n len))as[Eq|Ne];[exfalso;apply NotDone;right;right;rewrite<-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity|lia]. }
pose proof(evaluate_clock _ _ _ _ Loop)as Bound.
destruct(YcX1 start s YLR lower M B Prior Saved(proj1 delete_concat_sites)Site ltac:(lia))as(base&fp&scratch& (Heap&Fp&S) &_&BaseCap&FpLow&SpLow&_).
pose proof Pool as(_&_&_&Hp&_);rewrite Hp in Heap;injection Heap as<-;rewrite Sp in S;injection S as<-.
destruct(YcYD start s t h hp live kinds hdr node key len level sp fs lower M B Prior Saved Site Pool In Kind Nz Buf T Low N K Len Lv Less Go Sp ltac:(lia)Top Stack Frames Loop Time)as(mid&j&q&Hit&Tail&Drop&Sum&Fits&_&Edge&Nd&Lev&On&Tp&Key&Size&Scr&St&P&Table&Fr&KeyB).
set(frame:=saved_branch q node(n2w j)).
assert(Next:YcYE mid h hp live kinds hdr key len(frame::fs)(Ynn(memory s)node j)(level+n2w 1)%w q)by(repeat first[assumption|split]).
destruct(IH(clock mid)Drop mid eq_refl t(frame::fs)_ _ q Hit Tail Time Next)as(u&extra&n&l&sp2&At&End&Final&Stop&Gain&Down&Branches&_).
exists u,(extra++[frame]),n,l,sp2;split;[exact At|split;[exact End|split;[rewrite<-List.app_assoc;exact Final|split;[exact Stop|split;[rewrite List.length_app,Nat2N.inj_add;cbn;lia|split;[lia|split;[apply List.Forall_app;split;[exact Branches|constructor;[exact I|constructor]]|destruct extra;discriminate]]]]]]].
Qed.
End QaPx.
Module QaPy.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaPu QaPV Qa7Q.
Theorem YcYI {F}(s t:state 64 F)h hp live kinds hdr low q node idx r fs:Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->YgI live r ->w2n idx<16 ->YcA s hdr ->w2n hdr<=w2n h ->w2n hp<=low ->YYK s low(saved_branch q node idx::fs) ->Ya s YbL q ->Ya s(strlit "fnode")node ->Ya s(strlit "res")r ->evaluate(Yb9P,s)=(None,t) ->Yd3 t h hp live kinds/\YcA t hdr/\YYK t low(saved_branch q node idx::fs) /\
(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\
locals t=locals s/\globals t=globals s/\memory t(slot_address node(w2n idx))=panSem.Word r/\
(forall a,a<>slot_address node(w2n idx) ->memory t a=memory s a).
Proof.
intros Pool In Kind Valid Small Table Low Floor Stack Top Node R Run.
pose proof Stack as(_&_&_&Words&_).
assert(Slot:memory s(q+n2w 32)%w=panSem.Word idx)by(apply(Words 32 idx);cbn;tauto).
assert(Dom:memaddrs s(q+n2w 32)%w).
{ destruct(classical_dec(memaddrs s(q+n2w 32)%w))as[D|D];[exact D|].
assert(Off:eval s saved_slot=None).
{ unfold saved_slot;cbn[eval];rewrite(Ybe _ _ _ _ Top);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. }
unfold Yb9P in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(A:eval s Yb9O=None)by(unfold Yb9O;cbn[eval extra.OPT_MMAP];rewrite Node,Off;reflexivity).
rewrite A in Run;discriminate. }
assert(A:eval s Yb9O=Some(ValWord(slot_address node(w2n idx)))).
{ unfold Yb9O;cbn[eval extra.OPT_MMAP];rewrite Node,(Yb9Q _ _ _ Top Dom Slot).
change(Some(ValWord(node+(n2w 32+((idx*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node(w2n idx)))).
unfold slot_address;rewrite(proj1 WORD_ADD_0);replace idx with(n2w(w2n idx):word 64)at 1 by apply n2w_w2n;rewrite word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YcKY s t h hp live kinds node(w2n idx)r Yb9O(Var Local(strlit "res"))Pool In Kind Small Valid A R Run)as(P&Buf).
destruct(YbK s t Yb9O(Var Local(strlit "res"))(slot_address node(w2n idx))r A R Run)as(_&Cell&Away).
destruct(Ybl _ _ _ _ Run)as(L&G).
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_);pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Ydr]in Room.
pose proof(Above node In)as Base.
assert(Range:w2n(slot_address node(w2n idx))=w2n node+32+w2n idx*8)by(unfold slot_address;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
split;[exact P|split;[apply(Yqk s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ B;apply Away;intros ->;lia]|split;[apply(YcY8 s t low _ Stack);intros a H;apply Away;intros ->;lia|exact(conj Buf(conj L(conj G(conj Cell Away))))]]].
Qed.
End QaPy.
Module QaPz.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH.
Import alignment.
Import QaLp QaPL.
Lemma YcYJ {F}(s t:state 64 F)h hp next live kinds key len p res:aligned 3 hp ->w2n hp<=w2n next ->evaluate(p,s)=(res,t) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ye2 s h hp live kinds key len ->Ye2 t h next live kinds key len.
Proof.
intros Al Grow E Frame((Data&Apart) &Low);split;[split;[|exact Apart]|exact Low].
destruct Data as[Zero|Slice];[left;exact Zero|right].
assert(S:Yx9 t key len(w2n hp)).
{ apply(YcF2 s t p res key len(w2n hp)(fun a=>w2n hp<w2n a+8)E Slice).
- intros a Miss;apply Frame;lia.
- intros a Cell Bad;pose proof(YcJn key len hp a Al(proj1 Slice)Cell);lia. }
destruct S as(Fit&Bytes);split;[lia|exact Bytes].
Qed.
End QaPz.
Module QaQ0.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPe Qa7T QaPg Qbb Qhi QaPh QaPi QaPz.
Theorem YcYK {F}(start s t:state 64 F)h hp live kinds hdr j ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yb8r s ->Yd3 s h hp live kinds ->YcA s hdr ->w2n hdr<=w2n h ->Ya s(strlit "idx")(n2w j) ->j<16 ->evaluate(Yb8r,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->let next:=Yab hp(n2w 8)in exists mid last,reached QG.entry_call start YcXr mid/\evaluate(YcXr,mid)=(Some(panSem.Return ret),last) /\
locals mid=(locals s|+ (strlit "nib",ValWord hp)) /\Yd3 mid h next live kinds/\
YcA mid hdr/\Ye2 mid h next live kinds hp(n2w 1) /\
(forall addr,scratchStart<=w2n addr ->memory mid addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory mid addr=memory s addr) /\t=YcQ s last(strlit "nib") /\
(forall k l,Ye2 s h hp live kinds k l ->Ye2 mid h next live kinds k l).
Proof.
cbv zeta;intros M Base Prior Saved Site Pool Table Low Id Small E Time.
pose proof(evaluate_clock _ _ _ _ E)as Bound;pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(YcXq start s lower M Base Prior Saved Site ltac:(lia))as(hp0&fp&sp&Ptr&Ord).
pose proof Pool as(out&dst&sec&H&_);pose proof(proj1 Ptr)as H0;rewrite H in H0;injection H0 as<-.
destruct(YcXl _ _ _ _ _ _ _ _ _ _ _ _ Site E)as(mid&last&Prefix&Hit&Tail&End&vs&pc&ls&rt&val&z& [= <-] &L&Alloc&Byte).
destruct(YcXo s _ h hp fp sp live kinds hdr j C Ptr Ord Pool Table Low Id Small Prefix)as(P&T&B&High&Below).
rewrite C in L;destruct(YzZ _ _ _ _(dec_clock s)z hp fp sp val C Ptr Ord L Alloc)as(-> &Room&_).
lazymatch type of Byte with evaluate(_,?st)=_=>set(entry:=st)in Byte end.
assert(N:Ya entry(strlit "nib")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YEV(named "nib")(named "idx")entry mid hp(w2n hp)8 N ltac:(lia)Byte)as(Loc&_).
pose proof Ord as(_&_&_&_&_&Al&_).
assert(Keep:forall k l,Ye2 s h hp live kinds k l ->Ye2 mid h(Yab hp(n2w 8))live kinds k l).
{ intros k l Borrow;change(w2n hp+8<=w2n(Yab hp(n2w 8)))in Room.
exact(YcYJ s(YcQ s mid(strlit "nib"))h hp(Yab hp(n2w 8))live kinds k l _ _ Al ltac:(lia)Prefix Below Borrow). }
exists mid,last;split;[exact Hit|split;[exact Tail|split;[exact Loc|exact(conj P(conj T(conj B(conj High(conj Below(conj End Keep))))) )]]].
Qed.
End QaQ0.
Module QaQ1.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaLR Qa7A QaLQ Qa7T Qfu.
Theorem YcYL {F}(start s t:state 64 F)h hp live kinds nib len child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_node_new_ext)s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib len ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->YgI live child ->evaluate(Yi guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->let more:=fun x=>live x \/x=hp in let ks:=YhB kinds hp extension_block in let next:=Yab hp(n2w 56)in
ret=ValWord hp/\Yd3 t h next more ks/\
forall k l,Ye2 s h hp live kinds k l ->Ye2 t h next more ks k l.
Proof.
intros M B Site Pool(Data&Low)Ni Ln Ch Valid Run.
pose proof Pool as(out&dst&sec&Hp&_&_&_&_&_&_&_&Blocks&Graph&_).
destruct(YTY start s(Yi guestFn_node_new_ext)M B eq_refl Site)as(base&Ptr&_&Cap&_);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
assert(Sc:YCu(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAQ s t hp ret C Hp Cap Sc Run)as Fresh.
destruct(YcIF start s t hp kinds live nib len child ret M B Site Hp Blocks Graph Ni Ln Ch Valid Run)as(New&Post).
destruct(Yb7M s t nib len child ret C Ni Ln Ch Run)as(n&Val&_&K&L&_);rewrite(proj1 Fresh)in Val;injection Val as<-.
split;[exact(proj1 Fresh)|split;[|intros;eapply YcKQ;eassumption]].
apply(QPG.fresh_split_pool s t _ ret h hp extension_block live kinds Pool Run Fresh New Post).
- intros _;exact(YcK2 s t _ ret hp 56 live kinds nib len Run Fresh Data K L).
- intros _ k l P V;rewrite K in P;rewrite L in V;injection P as<-;injection V as<-;exact Low.
Qed.
End QaQ1.
Module QaQ2.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QaLQ QaPO Qa7T QaM9 QaQ1 QaPW.
Theorem YcYM {F}(start s t:state 64 F)h hp live kinds x y payload size nib len ret:let args:=[x;y;payload;size]in let p:=panLang.Call None(strlit "node_new_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib len ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YGD s t h hp live kinds hp leaf_block.
Proof.
intros args p M B At Pool Buf X Y E.
destruct(YcJ4 s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&_).
assert(Tick:clock s<>0)by(intro Z;unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Z in E;discriminate).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]).
assert(End:t=set_locals(locals t)u).
{ unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as<-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y in A;destruct(eval s payload)as[v|],(eval s size)as[n|];try discriminate A;injection A as<-.
assert(D:FLOOKUP Yh(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Sh as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? _ R2];subst.
inversion R2 as[|? ? ? ? Sv R3];subst;inversion R3 as[|? ? ? ? Sn _];subst.
destruct v as[[ptr]| |],n as[[sizew]| |];try discriminate Sv;try discriminate Sn.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Args:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")sizew).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Args as(N&Len&Ptr&Size).
destruct(YcKW start entry u h hp live kinds nib len ptr sizew ret M B Site Pool Buf N Len Ptr Size Run)as(R&P&Buf1).
rewrite End;split;[exact R|eapply YcXQ;[exact Pool|exact P|exact Buf1]].
Qed.
Theorem YcYN {F}(start s t:state 64 F)h hp live kinds x y z nib len child ret:let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib len ->YgI live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YGD s t h hp live kinds hp extension_block.
Proof.
intros args call M B At Pool Buf Valid X Y Z E.
destruct(YcJ4 s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:t=set_locals(locals t)u).
{ unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as<-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yh(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yi guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
destruct(YcYL start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R&P&Buf1).
rewrite End;split;[exact R|eapply YcXQ;[exact Pool|exact P|exact Buf1]].
Qed.
End QaQ2.
Module QaQ3.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QEZ QaPj QaPi Qa7T QaPW QaQ2.
Theorem YcYO {F}(start s t:state 64 F)h hp live kinds hdr nib child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcXr s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib(n2w 1) ->YcA s hdr ->w2n hdr<=w2n h ->live child ->Ya s(strlit "nib")nib ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Yn5(kinds child)) ->evaluate(YcXr,s)=(Some(panSem.Return ret),t) ->
(kinds child=branch_block/\ret=ValWord hp/\YGD s t h hp live kinds hp extension_block) \/
(kinds child<>branch_block/\reached QG.entry_call start Yb8s s/\evaluate(Yb8s,s)=(Some(panSem.Return ret),t)).
Proof.
intros M B At Pool Buf T Low In N Ch K E.
let code:=eval hnf in YcXr in change(reached QG.entry_call start code s)in At;change(evaluate(code,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in*;set(ext:=call)in*;change q with Yb8s in*end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
destruct(decide(kinds child=branch_block))as[Kind|Kind].
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K,Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(Yr8 _ _ _ _ G)in E.
destruct(evaluate(ext,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(Yb92 _ _ _ _ Run)].
left;split;[exact Kind|eapply(YcYN start s u h hp live kinds(named "nib")(Const(n2w 1))(named "child")nib(n2w 1)child ret);[exact M|exact B|exact Hit|exact Pool|exact Buf|right;exact In|exact N|reflexivity|exact Ch|exact Run]].
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;destruct(kinds child);try reflexivity;contradiction).
assert(Skip:evaluate(If guard ext panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
right;split;[exact Kind|split;[eapply reached_child;[exact At|apply seq_right_run;exact Skip]|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E;exact E]].
Qed.
End QaQ3.
Module QaQ4.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaLQ QEZ Qa7T Qa6q QaPP QaPj QaPl QaQ2 QaPW.
Theorem YcYP {F}(start s t:state 64 F)h hp live kinds hdr cat child bl ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcXw s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds cat(n2w 1+bl)%w ->YcA s hdr ->w2n hdr<=w2n h ->live child ->Yuo(kinds child) ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Yn5(kinds child)) ->Ya s(strlit "cat")cat ->eval s Yb8t=Some(ValWord bl) ->evaluate(YcXw,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YGD s t h hp live kinds hp(kinds child).
Proof.
intros M B At Pool Buf Table Low In Kind Ch K Cat Len E.
assert(Sum:eval s YcXx=Some(ValWord(n2w 1+bl)%w)).
{ unfold YcXx;cbn[eval];fold Yb8t;cbn[extra.OPT_MMAP];rewrite Len;change(Some(ValWord(n2w 1+(bl+n2w 0))%w)=Some(ValWord(n2w 1+bl)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
let p:=eval hnf in YcXw in change(reached QG.entry_call start p s)in At;change(evaluate(p,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in*;set(leaf:=call)in*;set(ext:=q)in*end.
destruct Kind as[Kind|Kind];rewrite Kind in K.
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(Yr8 _ _ _ _ G)in E.
destruct(evaluate(leaf,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(Yb92 _ _ _ _ Run)].
unfold leaf in Run;lazymatch type of Run with evaluate(panLang.Call None _[?x;?y;?v;?n],_)=_=>rewrite Kind;exact(YcYM start s u h hp live kinds x y v n cat(n2w 1+bl)%w ret M B Hit Pool Buf Cat Sum Run)end.
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
assert(Skip:evaluate(If guard leaf panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Skip))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E.
unfold ext in E;destruct(YcJ4 s t _ _ ret E)as(vs&pc&ls&rt&u&Args&_).
change(extra.OPT_MMAP(eval s)[named "cat";YcXx;panLang.Load One(increment(strlit "child")(n2w 48))]=Some vs)in Args.
change(eval s(named "cat")=Some(ValWord cat))in Cat;cbn[extra.OPT_MMAP]in Args;rewrite Cat,Sum in Args.
destruct(eval s(panLang.Load One _))as[val|]eqn:Read;try discriminate Args.
destruct(memory s(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(Ytb s(strlit "child")child 48 grand val Ch Cell Read)as ->.
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
destruct(Graph child In)as(_&Edges);rewrite Kind in Edges;cbn[YHS]in Edges;rewrite Cell in Edges.
lazymatch type of E with evaluate(panLang.Call None _[?x;?y;?z],_)=_=>rewrite Kind;exact(YcYN start s t h hp live kinds x y z cat(n2w 1+bl)%w grand ret M B Hit Pool Buf Edges Cat Sum Read E)end.
Qed.
End QaQ4.
Module QaQ5.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QaPN QaPQ Qk8 QGN Qlk Qa6q QaPR Qa7T QaPl QaPM QaQ4 QaPW QaPz QaPI.
Theorem YcYQ {F}(start s t:state 64 F)h hp live kinds hdr seg child ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yb8s s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds seg(n2w 1) ->live child ->Yuo(kinds child) ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "nib")seg ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Yn5(kinds child)) ->evaluate(Yb8s,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\YGD s t h hp live kinds r(kinds child).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S N K Run Time.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
change(extra.OPT_MMAP(eval s)[named "nib";Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));Yb8t]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "nib")=Some(ValWord seg))in S;rewrite S in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s Yb8t)as[sz|]eqn:Len;try discriminate Args;injection Args as<-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(Ytb s(strlit "child")child 32 key rv N Key Ptr)as ->.
pose proof(Ytb s(strlit "child")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP Yh(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yi guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Inputs:Ya entry(strlit "a")seg/\Ya entry(strlit "al")(n2w 1) /\Ya entry(strlit "b")key/\Ya entry(strlit "bl")bl).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A&Al&Bp&Bw).
pose proof(YcXI s h hp live kinds child key bl Pool In Kind Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[YcQ set_locals clock]in Time.
destruct(YcXB start entry z h hp live kinds hdr seg key(n2w 1)bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> &Pz&Tz&New&High&Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in*end.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks child In)as Room;assert(Room48:w2n child+48<=w2n hp)by(destruct Kind as[F1|F1];rewrite F1 in Room;cbn[Ydr]in Room;lia).
assert(Sum:n2w(w2n(n2w 1:word 64)+w2n bl)=(n2w 1+bl)%w)by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:Ya en(strlit "cat")hp/\Ya en(strlit "ck")(Yn5(kinds child)) /\Ya en(strlit "child")child).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out&Ck&Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom&_).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(YWL s _ _ _(Ybe s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Read:eval en Yb8t=Some(ValWord bl)).
{ unfold Yb8t;cbn[eval];rewrite(Ybe en _ _ _ Nc);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory en(child+n2w 40)%w))=Some(ValWord bl));rewrite Cell;reflexivity|contradiction]. }
destruct(YcYP start en last h(Yab hp(n2w 1+bl)%w)live kinds hdr hp child bl ret M B Next Pz New Tz Low In Kind Nc Ck Out Read Tail)as(R&Result).
pose proof(evaluate_clock _ _ _ _ Cat)as StartClock.
destruct(YcX1 start entry _ lower M B Prior Saved(proj2 delete_concat_sites)Site ltac:(lia))as(base&fp&sp&Ptrs&Order).
pose proof Pool as(_&_&_&Hp&_);pose proof(proj1 Ptrs)as Hp0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
destruct Order as(_&Cap&_&_&_&Align&_).
assert(Grow:w2n hp<=w2n(Yab hp(n2w 1+bl)%w)).
{ destruct New as((Dat&_) &_);destruct Dat as[Zero|(Fit&_)];[|lia].
exfalso;pose proof(proj1(YcX9 s h hp live kinds key bl Buf))as LenFit.
rewrite<-Sum in Zero;apply(f_equal(@w2n 64))in Zero;rewrite w2n_n2w,N.mod_small in Zero;change(w2n(n2w 1:word 64))with 1 in*;change(w2n(n2w 0:word 64))with 0 in*;[lia|change(1+w2n bl<18446744073709551616);unfold scratchStart in Cap;destruct LenFit;lia]. }
exists(Yab hp(n2w 1+bl)%w);split;[exact R|].
apply(YcXR s en _ h hp(Yab hp(n2w 1+bl)%w)live kinds _ _);[|exact Result].
intros k l H;exact(YcYJ entry z h hp(Yab hp(n2w 1+bl)%w)live kinds k l _ _ Align Grow Cat Below H).
Qed.
End QaQ5.
Module QaQ6.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH Qab QaPd QaPi QaPk QaPm QaPW QaQ0 QaQ3 QaQ5.
Theorem YcYR {F}(start s t:state 64 F)h hp live kinds hdr node j ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yb9M s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->YcA s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w j) ->j<16 ->evaluate(Yb9M,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r k,ret=ValWord r/\Yuo k/\YGD s t h hp live kinds r k.
Proof.
intros M B Prior Saved At Pool In Kind Table Low Node Id Small E Time.
destruct(YcXk _ start s t h hp live kinds node j ret(path_mapped _ _ _ _ M At)Pool In Kind Node Id Small At E)as(child&en&last&Member&Non&NotHash& -> &Site&Run&End).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(I:Ya entry(strlit "idx")(n2w j))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Id).
assert(Time1:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(YcYK start entry last h hp live kinds hdr j ret lower M B Prior Saved Site Pool Table Low I Small Run Time1)as(mid&final&Choice&Tail&Loc&P&T&Buf&High&Below&Finish&Preserve).
assert(Args:Ya mid(strlit "nib")hp/\Ya mid(strlit "child")child/\Ya mid(strlit "ck")(Yn5(kinds child)))by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(N&Ch&K).
assert(Tf:lower<=clock final)by(rewrite Finish in Time1;exact Time1).
assert(Lift:forall r k,YGD mid final h(Yab hp(n2w 8))live kinds r k ->YGD s t h hp live kinds r k).
{ intros r k H;rewrite End,Finish;apply(YcXR s mid _ h hp(Yab hp(n2w 8))live kinds r k);[exact Preserve|exact H]. }
destruct(YcYO start mid final h(Yab hp(n2w 8))live kinds hdr hp child ret M B Choice P Buf T Low Member N Ch K Tail)as[(_&R&H)|(NotBranch&Hit&Cat)].
- exists(Yab hp(n2w 8)),extension_block;split;[exact R|split;[right;reflexivity|exact(Lift _ _ H)]].
- assert(Path:Yuo(kinds child))by(destruct(kinds child);unfold Yuo in*;intuition congruence).
destruct(YcYQ start mid final h(Yab hp(n2w 8))live kinds hdr hp child ret lower M B Prior Saved Hit P Buf Member Path Low T N Ch K Cat Tf)as(r&R&H).
exists r,(kinds child);exact(conj R(conj Path(Lift _ _ H))).
Qed.
End QaQ6.
Module QaQ7.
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
Import Qa7V QPV Qk8.
Import Qa7U Qng Qyk Qir QcJ Qay Qlk QaMH Qfu QaPU QaPn QaQ6 QaPW QaQ2 QaPP QaPT Qa6s Qpc.
Lemma YcYS {F}(s:state 64 F)h hp live kinds key:Ye2 s h hp live kinds key(n2w 0).
Proof. split;[split;[left;reflexivity|]|];intros a(j&Bound&_);change(j<0)in Bound;lia. Qed.
Theorem YcYT {F}(start s t:state 64 F)h hp live kinds hdr node j ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yb9L s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->YcA s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w j) ->j<16 ->evaluate(Yb9L,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r k,ret=ValWord r/\(k=branch_block \/Yuo k) /\YGD s t h hp live kinds r k/\
YcA t hdr/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Table Low N Id Small E Time.
pose proof(YP _ _(proj1 M)_ _ At)as C.
let body:=eval hnf in Yb9L in change(reached QG.entry_call start body s)in At;change(evaluate(body,s)=(Some(panSem.Return ret),t))in E.
destruct(YcXM _ _ _ _ _ _ _ _ At eq_refl E)as[(Zero&Leaf)|(More&Rest)].
- pose proof(Yb6e _ _ _ s t ret C Leaf)as G.
pose proof(YcXK _ _ _ _ _ _ Zero G)as Site.
apply after_mpt_guard in Leaf;[|exact C].
pose proof(YcYS s h hp live kinds node)as Empty.
lazymatch type of Leaf with evaluate(panLang.Call None _[?x;?y;?p;?l],_)=_=>destruct(YcXE start s t h hp live kinds hdr x y p l node(n2w 0)ret M B Site Pool Empty Low Table N eq_refl Leaf)as(R&_&T&High);destruct(YcYM start s t h hp live kinds x y p l node(n2w 0)ret M B Site Pool Empty N eq_refl Leaf)as(_&Root)end.
exists hp,leaf_block;split;[exact R|split;[right;left;reflexivity|exact(conj Root(conj T High))]].
- destruct(YcXM _ _ _ _ _ _ _ _ More eq_refl Rest)as[(Hit&One)|(_&Last)].
+destruct(YcY0 start s t h hp live kinds hdr node j ret lower M B Prior Saved Hit Pool In Kind Table Low N Id Small One Time)as(r&R&_&T&High).
destruct(YcYR start s t h hp live kinds hdr node j ret lower M B Prior Saved Hit Pool In Kind Table Low N Id Small One Time)as(r2&k&R2&Path&Root).
rewrite R in R2;injection R2 as<-;exists r,k;exact(conj R(conj(or_intror Path)(conj Root(conj T High)))).
+destruct(Yl7 s t(Var Local(strlit "node"))node ret N Last)as(-> & ->).
exists node,branch_block;split;[reflexivity|split;[left;reflexivity|split;[|split;[exact Table|intros;reflexivity]]]].
exists hp,live,kinds;split;[exact Pool|split;[exact In|split;[exact Kind|auto]]].
Qed.
End QaQ7.
Module QaQ8.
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
Import QcD Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaQ7 QaPW.
Theorem YcYU {F}(start s t:state 64 F)h hp live kinds hdr node ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn__collapse_branch)s ->Ya s(strlit "node")node ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->YcA s hdr ->w2n hdr<=w2n h ->evaluate(Yi guestFn__collapse_branch,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r k,ret=ValWord r/\(k=branch_block \/Yuo k) /\YGD s t h hp live kinds r k/\YcA t hdr/\
(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M Base Prior Saved At Node Pool In Kind Table Low E Time;pose proof(YP _ _(proj1 M)_ _ At)as C.
do 3(let val:=fresh "v" in let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val&fin&Read&_&Inner&Tail& ->);injection Read as<-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with evaluate(Seq _ ?q,?en)=(_,?last)=>set(entry:=en)in*;change(evaluate(Seq Yb93 q,entry)=(Some(panSem.Return ret),last))in E end.
destruct(Ydv _ _ _ _ _(fun a b w R=>Yb98 scan_guard Yb94(@Yiq F Yb94 eq_refl)a b _ R)E)as(mid&Scan&Cases).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Scan))as CasesAt.
assert(Inputs:Ya entry(strlit "node")node/\Ya entry(strlit "i")(n2w 0) /\Ya entry(strlit "idx")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Inputs as(Ne&I&J);assert(I0:Yb95 entry)by(exists 0;split;[lia|exact J]).
destruct(Yb97 entry mid 0 ltac:(lia)I I0 Scan)as(j&Bound&Jm).
pose proof(Yf7 no_reads(@Yhb F)Yb93 eq_refl entry mid _ C Scan)as Data.
pose proof(f_equal fst Data:memory mid=memory s)as Mem;pose proof(f_equal snd Data:globals mid=globals s)as G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(Dom&_&End&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybi(strlit "node")Yb93 eq_refl entry mid _ Scan Logic.I);exact Ne).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ CasesAt Cases)as(vl&last&Read&_&Site&Run& ->).
set(u:=set_var(strlit "vl")vl mid)in*.
assert(Loc:Ya u(strlit "node")node/\Ya u(strlit "idx")(n2w j))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(N&Id).
destruct(YVR s u h hp live kinds Mem G Dom End)as(P&Buf).
assert(T:YcA u hdr)by(apply(Yqk s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G;reflexivity|exact Dom|intros a _ _;change(memory mid a=memory s a);rewrite Mem;reflexivity]).
destruct(YcYT start u last h hp live kinds hdr node j ret lower M Base Prior Saved Site(P Pool)In Kind T Low N Id Bound Run Time)as(r&k&R&K&Result&Final&High).
exists r,k;split;[exact R|split;[exact K|split;[eapply(YcXR s u _ h hp hp live kinds r k);[exact Buf|exact Result]|split;[exact Final|]]]].
intros a Up;change(memory last a=memory s a);rewrite High by exact Up;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaQ8.
Module QaQ9.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPq QaQ8 QaPW.
Theorem YcYV {F}(start s t:state 64 F)h hp live kinds hdr node arg lower:let call:=panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[arg]in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start call s ->eval s arg=Some(ValWord node) ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->YcA s hdr ->w2n hdr<=w2n h ->evaluate(call,s)=(None,t) ->lower<=clock t ->exists r k,Ya t(strlit "res")r/\(k=branch_block \/Yuo k) /\YGD s t h hp live kinds r k/\YcA t hdr/\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\(forall key w,key<>strlit "res" ->Ya s key w ->Ya t key w).
Proof.
intros call M Base Prior Saved At N Pool In Kind Table Low E Time;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(YET _ _ _ _ _ E)as Tick.
destruct(Yrh _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&Args&L&Run& ->).
pose proof Args as Orig.
change(extra.OPT_MMAP(eval s)[arg]=Some args)in Args;cbn[extra.OPT_MMAP]in Args.
rewrite N in Args;injection Args as<-.
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);eexists;split;[exact Orig|split;[exact L|exact Tick]]]. }
assert(D:FLOOKUP Yh(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yi guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcYU start entry z h hp live kinds hdr node rv lower M Base Prior Saved Site En Pool In Kind Table Low Run Time)as(r&k& -> &K&Result&T&High).
exists r,k;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact K|split;[exact Result|split;[exact T|split;[exact High|]]]]].
intros key w Ne V;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaQ9.
Module QaQA.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaPu QaPV QaPy QaPW QaQ9 Qlb Qa7Q QbJ.
Lemma YcYW {F}(s:state 64 F)q w:Ya s YbL q ->memory s(q+n2w 16)%w=panSem.Word(n2w 3) ->eval s Yb9V=Some(ValWord w) ->w=n2w 0.
Proof.
intros T Cell G;unfold Yb9V in G;set(e:=panLang.Load One(increment YbL(n2w 16)))in G.
cbn[eval]in G;fold e in G;destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(YQN _ _ _ _ _ T Cell R)in G;injection G as<-;reflexivity.
Qed.
Theorem YcYX {F}(start s t:state 64 F)h hp live kinds hdr low q node idx child fs lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yp8 s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->YgI live child ->w2n idx<16 ->YcA s hdr ->w2n hdr<=w2n h ->w2n hp<=low ->scratchStart<=low ->YYK s low(saved_branch q node idx::fs) ->Ya s YbL q ->Ya s(strlit "res")child ->evaluate(Yp8,s)=(None,t) ->lower<=clock t ->exists r k,Ya t(strlit "res")r/\(k=branch_block \/Yuo k) /\YGD s t h hp live kinds r k/\
YcA t hdr/\Ya t YbL(YSV fs) /\YYK t low fs.
Proof.
intros M B Prior Saved At Pool In Kind Valid Id Table Low Bound Scratch Stack Top Res E Time.
pose proof Stack as(_&_&_&Words&_);rewrite Yb8L in At,E.
destruct(Yyq _ _ _ _ _ _ _ _ At E)as(v&z&Read&Site&Body& ->).
assert(Cell:memory s(q+n2w 8)%w=panSem.Word node)by(apply(Words 8 node);cbn;tauto).
pose proof(YQN s q 8 node v Top Cell Read)as ->.
set(en:=set_var(strlit "fnode")(ValWord node)s)in*.
assert(Args:Ya en YbL q/\Ya en(strlit "fnode")node/\Ya en(strlit "res")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(Te&N&R);destruct(Ya3 _ _ _ _ Body)as(mid&Finish&Pop).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Test.
rewrite unwind_branches in Test,Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
destruct(eval en Yb9V)as[[[w]| |]|]eqn:G;try discriminate Finish.
pose proof(YcYW en q w Te(Words 16(n2w 3)ltac:(cbn;tauto))G)as ->.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Arm.
change(evaluate(Yb9S,en)=(None,mid))in Finish.
destruct(Ya3 _ _ _ _ Finish)as(u&Store&Call).
pose proof(reached_child _ _ _ _ _ _ Arm(seq_right_run _ _ _ _ Store))as Hit.
destruct(YcYI en u h hp live kinds hdr low q node idx child fs Pool In Kind Valid Id Table Low Bound Stack Te N R Store)as(P&T&St&Buff&Loc&Gl&Slot&Away).
assert(Nu:Ya u(strlit "fnode")node/\Ya u YbL q)by(unfold Ya;rewrite Loc;auto).
destruct Nu as(Fn&Tu);pose proof(evaluate_clock _ _ _ _ Pop)as End;change(lower<=clock z)in Time.
destruct(YcYV start u mid h hp live kinds hdr node(named "fnode")lower M B Prior Saved Hit Fn P In Kind T Low Call ltac:(lia))as(r&k&Rm&Path&Root&Tm&High&Stay).
assert(Sm:YYK mid low(saved_branch q node idx::fs))by(apply(YcY8 u mid _ _ St);intros;apply High;lia).
destruct(YcYA mid z low(saved_branch q node idx)fs r Sm(Stay YbL q ltac:(discriminate)Tu)Rm Pop)as(Tz&Rz&Sz&Mem&Globals).
pose proof(evaluate_invariants _ _ _ _ Pop)as(Dom&_&Be&_).
assert(Result:YGD s z h hp live kinds r k).
{ destruct Root as(nh&more&ks&Pm&Member&K&Old&Buf).
destruct(YVR mid z h nh more ks Mem Globals Dom Be)as(Pz&Bz).
exists nh,more,ks;split;[exact(Pz Pm)|split;[exact Member|split;[exact K|split;[exact Old|intros;apply Bz,Buf,Buff;assumption]]]]. }
assert(Tab:YcA z hdr)by(apply(Yqk mid z hdr hdr Tm(N.le_refl _));[rewrite Globals;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
exists r,k;split;[apply YcI;[discriminate|exact Rz]|split;[exact Path|split;[exact Result|split;[exact Tab|split;[apply YcI;[discriminate|exact Tz]|exact Sz]]]]].
Qed.
End QaQA.
Module QaQB.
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
Import Qpk ProtectedGlobal Qmx Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw QHP Qc8 Qch Qfz Qt9 Qlb.
Definition YcYY(p:prog 64):bool:=match p with|While _(Dec k _ _ _) =>bool_decide(k=strlit "fnode")
|_=>false end.
Example delete_unwind_excludes_writers:forallb(YaG YcYY Yl4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_unwind_excludes_initializers:forallb(YaG YcYY Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcYZ {F}(s u:state 64 F)lower:mapped s ->base_addr s=n2w sourceBase ->YD QG.entry_call s lower ->YC QG.entry_call s lower ->reached QG.entry_call s(While YiT Yp8)u ->lower<=clock u ->Y8 u.
Proof.
intros M B Early Saved At Bound.
apply(YkO YcYY s u(While YiT Yp8)lower delete_unwind_excludes_writers delete_unwind_excludes_initializers);try assumption;try reflexivity.
Qed.
End QaQB.
Module QaQC.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQA QaQB QaPx Qlb.
Definition YcYa {F}(s:state 64 F)h hdr low fs:=exists hp live kinds r,Yd3 s h hp live kinds/\YcA s hdr/\
YgI live r/\(r=n2w 0 \/kinds r<>hashed_block) /\Ya s(strlit "res")r/\Ya s YbL(YSV fs) /\
YYK s low fs/\List.Forall(Y0t s h hp live kinds)fs.
Theorem YcYb {F}(start:state 64 F)h hdr low lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n hdr<=w2n h ->scratchStart<=low ->forall extra fs s t,List.Forall YcYF extra ->YcYa s h hdr low(extra++fs) ->reached QG.entry_call start(While YiT Yp8)s ->evaluate(While YiT Yp8,s)=(None,t) ->lower<=clock t ->exists u,YcYa u h hdr low fs/\reached QG.entry_call start(While YiT Yp8)u/\
evaluate(While YiT Yp8,u)=(None,t) /\clock u<=clock s.
Proof.
intros M B Prior Saved Low Floor extra;induction extra as[|f rest IH];intros fs s t Branches Inputs At E Time.
- exists s;split;[exact Inputs|split;[exact At|split;[exact E|lia]]].
- inversion Branches as[|? ? Is Tail];subst;destruct f as[q node seg len|q node idx];[contradiction|].
destruct Inputs as(hp&live&kinds&child&Pool&T&Valid&_&R&Top&Stack&Frames).
inversion Frames as[|? ? Data Rem];subst;destruct Data as(In&Kind&Small).
pose proof Stack as((Lo&Nz&_) &_).
change(Ya s YbL q)in Top;change(q<>n2w 0)in Nz.
assert(G:eval s YiT=Some(ValWord(n2w 1))).
{ cbn[YiT Yyf eval];rewrite Top;cbn[YSV saved_address ValWord asm.word_cmp];destruct(bool_decide(q=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
pose proof(evaluate_clock _ _ _ _ E)as Cs.
destruct(YcYZ start s lower M B Prior Saved At ltac:(lia))as(base&fp&sp& (Heap&_) &_&Cap&_).
pose proof Pool as(_&_&_&Hp&_);rewrite Hp in Heap;injection Heap as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E;destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yp8,dec_clock s))as[[o|]mid]eqn:Row.
+pose proof(YfT Yp8 eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
+assert(Site:reached QG.entry_call start Yp8(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
assert(Next:reached QG.entry_call start(While YiT Yp8)mid)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]).
pose proof(evaluate_clock _ _ _ _ E)as Cm.
destruct(YcYX start(dec_clock s)mid h hp live kinds hdr low q node idx child(rest++fs)lower M B Prior Saved Site Pool In Kind Valid Small T Low ltac:(lia)Floor Stack Top R Row ltac:(lia))as(r&k&Out&Tags&Root&T2&Parent&St).
destruct(YcXU(dec_clock s)mid h hp live kinds r k(rest++fs)Root Rem)as(nh&more&ks&P&L&Tag&Fr).
assert(Ready:YcYa mid h hdr low(rest++fs)).
{ exists nh,more,ks,r;split;[exact P|split;[exact T2|split;[right;exact L|split;[right;rewrite Tag;destruct Tags as[->|[->| ->]];discriminate|exact(conj Out(conj Parent(conj St Fr)))]]]]. }
destruct(IH fs mid t Tail Ready Next E Time)as(u&Final&Reached&End&Cu).
pose proof(evaluate_clock _ _ _ _ Row)as Cr;change(clock mid<=clock s-1)in Cr.
exists u;split;[exact Final|split;[exact Reached|split;[exact End|lia]]].
Qed.
End QaQC.
Module QaQD.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QaLS QNp Qqo QDV QaM3 Qjb QaO QPG QaLz QaM7 Q6q QcE QaZ QZ Qzl QaMH QaMP QaOu QaOv.
Theorem YcYc {F}(s t:state 64 F)h hp live kinds node hdr top:code s=Yh ->Yd3 s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->Ya s YbL top ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yi8,s)=(None,t) ->
(Ya t(strlit "res")node \/Ya t(strlit "res")(n2w 0)) /\Yd3 t h hp live kinds/\YcA t hdr/\
Ya t(strlit "go")(n2w 0) /\Ya t YbL top/\(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\(forall a,w2n hp<=w2n a ->memory t a=memory s a).
Proof.
intros C Pool In Kind Nz Tag N Top Low Table E.
destruct(YcWQ s s t node C(reached_root _ _)N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcWP s u h hp live kinds hdr node C N Pool In Low Table Path)as(K&Off&Pu&Tu&Buf&Keep).
rewrite Tag in K;pose proof(branch_guard u _(n2w 1)(n2w 1)K)as Test;let p:=eval hnf in Y5O in change(evaluate(p,u)=(None,z))in Run;rewrite(Yr8 _ _ _ _ Test)in Run.
pose proof(YP _ _ C _ _ Site)as Cu.
pose proof(Yf7 YaEx(@YPF F)YcKJ eq_refl u z None Cu Run)as Obs.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
pose proof(f_equal fst Obs:memory z=memory u)as Mem;pose proof(f_equal snd Obs:globals z=globals u)as G.
pose proof(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)as Nu.
destruct(YcGO s u node C N Path)as(_&_&W).
destruct(Ybi3(YcGN s(theWord(memory s node)))u node C(YcGP s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
split.
- destruct(YcKL u z node Cu Nu Run)as[R|R];[left|right];apply YcI;[discriminate|exact R|discriminate|exact R].
- split;[exact(proj1(YVR u z h hp live kinds Mem G Dom End)Pu)|split].
+change(YcA z hdr);apply(Yqk u z hdr hdr Tu(N.le_refl _));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity].
+split;[apply YcI;[discriminate|unfold Ya;rewrite(Ybi(strlit "go")YcKJ eq_refl _ _ _ Run I);exact Off]|split].
*apply YcI;[discriminate|unfold Ya;rewrite(Ybi YbL YcKJ eq_refl _ _ _ Run I);exact(Keep YbL top ltac:(discriminate)ltac:(discriminate)Top)].
*split;[intros k l B;exact(proj2(YVR u z h hp live kinds Mem G Dom End)k l(Buf k l B))|].
intros a High;change(memory z a=memory s a);rewrite Mem.
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Ydr]in Room.
apply Away;intros ->;rewrite Yq in High by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaQD.
Module QaQE.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QaLS QNp Qqo QDV QaM3 Qjb QaO QPG QaLz QaM7 Q6q QcE QaZ QZ Qzl QaMH QaMP QaOu QaOv QaPb.
Theorem YcYd {F}(s t:state 64 F)h hp live kinds node hdr top len:code s=Yh ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->theWord(memory s node)=n2w 3 ->Ya s(strlit "node")node ->Ya s YbL top ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yi8,s)=(None,t) ->Ya t(strlit "res")node/\Yd3 t h hp live kinds/\YcA t hdr/\
Ya t(strlit "go")(n2w 0) /\Ya t YbL top/\(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\(forall a,w2n hp<=w2n a ->memory t a=memory s a).
Proof.
intros C Pool In Kind Nz Tag N Top Lev Len Empty Low Table E.
destruct(YcWQ s s t node C(reached_root _ _)N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcWP s u h hp live kinds hdr node C N Pool In Low Table Path)as(K&Off&Pu&Tu&Buf&Keep).
rewrite Tag in K;pose proof(branch_guard u _(n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in Y5O in change(evaluate(p,u)=(None,z))in Run;rewrite(YnW _ _ _ _ T1),(YnW _ _ _ _ T2)in Run.
destruct(YcGO s u node C N Path)as(_&_&W).
destruct(Ybi3(YcGN s(theWord(memory s node)))u node C(YcGP s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
assert(EmptyU:memory u(node+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Away;[exact Empty| | |];intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate. }
pose proof(YcXi u z node len(Keep(strlit "level")len ltac:(discriminate)ltac:(discriminate)Lev)(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate)Len)(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)EmptyU Run)as ->.
split;[apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Pu|split;[exact Tu|]]].
split;[apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off]|split].
- apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Keep YbL top ltac:(discriminate)ltac:(discriminate)Top)].
- split;[exact Buf|intros a High;change(memory u a=memory s a)].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Ydr]in Room.
apply Away;intros ->;rewrite Yq in High by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaQE.
Module QaQF.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QaLS QNp Qqo QDV QaM3 Qjb QaO QPG QaLz QaM7 Q6q QcE QaZ QZ Qzl QaMH QaMP QaOu QaOv QaPb Qai QaPt QaPp.
Theorem YcYe {F}(start s t:state 64 F)h hp live kinds node hdr top len lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yi8 s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s YbL top ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yi8,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "res")r/\path_returned_root t h r/\YcA t hdr/\
Ya t(strlit "go")(n2w 0) /\Ya t YbL top/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Nz N Top Lev Len Non Cap Low Table E Time.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcWQ start s t node(proj1 M)At N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcWP s u h hp live kinds hdr node C N Pool In Low Table Path)as(K&Off&Pu&Tu&Buf&Keep).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _(n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in Y5O in change(evaluate(p,u)=(None,z))in Run;change(reached QG.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l(If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l(If f m n)u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(YnW _ _ _ _ T1),(YnW _ _ _ _ T2)in Run.
destruct(YcGO s u node C N Path)as(_&_&W).
destruct(Ybi3(YcGN s(theWord(memory s node)))u node C(YcGP s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
assert(NonU:memory u(node+n2w 168)%w<>panSem.Word(n2w 0))by(rewrite Away;[exact Non| | |];intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate).
pose proof(Keep(strlit "level")len ltac:(discriminate)ltac:(discriminate)Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate)Len)as Ln.
pose proof(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)as Nu.
destruct(YcY7 start u z h hp live kinds hdr node len lower M B Prior Saved Hit Pu In Kind Cap Low Tu Nu Lv Ln NonU Run Time)as(r&Res&Own&T&High).
destruct(YcY3 _ start u z h hp live kinds hdr node len Hit Pu In Kind Low Tu Nu Lv Ln NonU Run)as(a&_&Call&Loc&_).
destruct(Yrh _ _ _ _ _ Call)as(args&pc&ls&rt&rv&last&_&_&_&Ez).
assert(Stay:forall k v,k<>strlit "res" ->Ya u k v ->Ya z k v).
{ intros k v Ne H;rewrite Ez;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence. }
exists r;split;[apply YcI;[discriminate|exact Res]|split;[exact Own|split;[exact T|split]]].
- apply YcI;[discriminate|apply Stay;[discriminate|exact Off]].
- split;[apply YcI;[discriminate|apply Stay;[discriminate|exact(Keep YbL top ltac:(discriminate)ltac:(discriminate)Top)]]|].
intros addr Up;change(memory z addr=memory s addr);rewrite High by exact Up.
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Ydr]in Room.
apply Away;intros ->;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaQF.
Module QaQG.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPn QaPs QaPb QaQ6 QaPW.
Theorem YcYf {F}(start s t:state 64 F)h hp live kinds hdr node len lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YcXh s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "node")node ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->evaluate(YcXh,s)=(None,t) ->lower<=clock t ->exists r k,Ya t(strlit "res")r/\(k=branch_block \/Yuo k) /\YGD s t h hp live kinds r k.
Proof.
intros M B Prior Saved At Pool In K Cap Low Table N Lv Len Non E Time.
destruct(YcY6 _ start s t h hp live kinds hdr node len(YP _ _(proj1 M)_ _ At)At Pool In K Low Table N Lv Len Non E)as[(R&P&T&Buf&Frame)|(u&last&j&ret&Hit&Run&Small&Id&Node&P&T&Buf&Frame&End)].
- exists node,branch_block;split;[exact R|split;[left;reflexivity|]].
exists hp,live,kinds;split;[exact P|split;[exact In|split;[exact K|split;[auto|exact Buf]]]].
- assert(Tm:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(YcYR start u last h hp live kinds hdr node j ret lower M B Prior Saved Hit P In K T Low Node Id Small Run Tm)as(r&k& -> &Path&Result).
exists r,k;rewrite End;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[right;exact Path|]].
eapply(YcXR s u _ h hp hp live kinds r k);[exact Buf|exact Result].
Qed.
End QaQG.
Module QaQH.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QaLS QNp Qqo QDV QaM3 Qjb QaO QPG QaLz QaM7 Q6q QcE QaZ QZ Qzl QaMH QaMP QaOu QaOv QaPb Qai QaPt QaPp Q1H QaQG QaPW.
Theorem YcYg {F}(start s t:state 64 F)h hp live kinds node hdr top len lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yi8 s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s YbL top ->Ya s(strlit "level")len ->Ya s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yi8,s)=(None,t) ->lower<=clock t ->exists r k,Ya t(strlit "res")r/\(k=branch_block \/Yuo k) /\YGD s t h hp live kinds r k.
Proof.
intros M B Prior Saved At Pool In Kind Nz N Top Lev Len Non Cap Low Table E Time.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcWQ start s t node(proj1 M)At N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcWP s u h hp live kinds hdr node C N Pool In Low Table Path)as(K&Off&Pu&Tu&Buf&Keep).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _(n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in Y5O in change(evaluate(p,u)=(None,z))in Run;change(reached QG.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l(If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l(If f m n)u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(YnW _ _ _ _ T1),(YnW _ _ _ _ T2)in Run.
destruct(YcGO s u node C N Path)as(_&_&W).
destruct(Ybi3(YcGN s(theWord(memory s node)))u node C(YcGP s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
assert(NonU:memory u(node+n2w 168)%w<>panSem.Word(n2w 0))by(rewrite Away;[exact Non| | |];intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate).
pose proof(Keep(strlit "level")len ltac:(discriminate)ltac:(discriminate)Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate)Len)as Ln.
pose proof(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)as Nu.
destruct(YcYf start u z h hp live kinds hdr node len lower M B Prior Saved Hit Pu In Kind Cap Low Tu Nu Lv Ln NonU Run Time)as(r&k&R&Kinds&Result).
exists r,k;split;[apply YcI;[discriminate|exact R]|split;[exact Kinds|]].
eapply(YcXR s u _ h hp hp live kinds r k);[exact Buf|exact Result].
Qed.
End QaQH.
Module QaQI.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPx QaQC QaPX QaPY QaPu QaMJ QaQD QaQE QaQF QaQH.
Lemma YcYh {F}(s t:state 64 F)h hp live kinds hdr low fs r:YYK s low fs ->List.Forall(Y0t s h hp live kinds)fs ->Yd3 t h hp live kinds ->YcA t hdr ->YgI live r ->(r=n2w 0 \/kinds r<>hashed_block) ->Ya t(strlit "res")r ->Ya t YbL(YSV fs) ->(forall a,low<=w2n a ->memory t a=memory s a) ->
(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) ->YcYa t h hdr low fs.
Proof.
intros St F0 P T V K R Top High Buf;exists hp,live,kinds,r;split;[exact P|split;[exact T|split;[exact V|split;[exact K|split;[exact R|split;[exact Top|split;[exact(YcY8 s t low fs St High)|]]]]]]].
eapply List.Forall_impl;[|exact F0];intros f Data;destruct f;cbn[Y0t]in*;intuition.
Qed.
Theorem YcYi {F}(start s t:state 64 F)h hp live kinds hdr key len fs node lev sp lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n hdr<=w2n h ->w2n hp<=w2n sp ->w2n hp<=scratchStart ->scratchStart<=w2n sp ->reached QG.entry_call start Yi8 s ->YcYE s h hp live kinds hdr key len fs node lev sp ->YcYG kinds node lev len ->(node<>n2w 0 ->kinds node<>extension_block) ->evaluate(Yi8,s)=(None,t) ->lower<=clock t ->Ya t(strlit "go")(n2w 0) /\YcYa t h hdr(w2n sp)fs.
Proof.
intros M B Prior Saved Low Floor Cap Scratch At(Live&N&Lv&Fit&Go&Top&K&Len&Sp&St&P&T&Frames&Buf)End Other E Time.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(decide(node=n2w 0))as[->|Nz].
- pose proof(YcGm s t N E)as ->.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
exists hp,live,kinds,(n2w 0);split;[exact P|split;[exact T|split;[left;reflexivity|split;[left;reflexivity|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top|exact(conj St Frames)]]]]]].
- destruct Live as[Z|In];[contradiction|].
pose proof P as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag.
specialize(Other Nz);destruct(kinds node)eqn:Kind;[exfalso;apply(YcKw s t node C N Nz E);exact Tag| |contradiction|].
+destruct(YcYc s t h hp live kinds node hdr(YSV fs)C P In Kind Nz Tag N Top Low T E)as(Result&Pt&Tt&Off&TopT&Bf&High);split;[exact Off|].
assert(Lift:forall r,YgI live r ->(r=n2w 0 \/kinds r<>hashed_block) ->Ya t(strlit "res")r ->YcYa t h hdr(w2n sp)fs)by(intros r V V0 R;apply(YcYh s t h hp live kinds hdr(w2n sp)fs r St Frames Pt Tt V V0 R TopT);[intros;apply High;lia|exact Bf]).
destruct Result as[R|R];[apply(Lift node);[right;exact In|right;rewrite Kind;discriminate|exact R]|apply(Lift(n2w 0));[left;reflexivity|left;reflexivity|exact R]].
+destruct End as[Z|[Ne|Eq]];[contradiction|congruence|subst lev].
destruct(decide(memory s(node+n2w 168)%w=panSem.Word(n2w 0)))as[Empty|Value].
*destruct(YcYd s t h hp live kinds node hdr(YSV fs)len C P In Kind Nz Tag N Top Lv Len Empty Low T E)as(R&Pt&Tt&Off&TopT&Bf&High).
assert(NotHash:kinds node<>hashed_block)by(rewrite Kind;discriminate).
split;[exact Off|apply(YcYh s t h hp live kinds hdr(w2n sp)fs node St Frames Pt Tt(or_intror In)(or_intror NotHash)R TopT);[intros;apply High;lia|exact Bf]].
*destruct(YcYe start s t h hp live kinds node hdr(YSV fs)len lower M B Prior Saved At P In Kind Nz N Top Lv Len Value Cap Low T E Time)as(r&R&_&Tt&Off&TopT&High).
destruct(YcYg start s t h hp live kinds node hdr(YSV fs)len lower M B Prior Saved At P In Kind Nz N Top Lv Len Value Cap Low T E Time)as(r2&k&R2&Tags&Root).
unfold Ya in R2;rewrite R in R2;injection R2 as<-.
destruct(YcXU s t h hp live kinds r k fs Root Frames)as(nh&more&ks&Pt&Member&Rt&Fr).
split;[exact Off|exists nh,more,ks,r;split;[exact Pt|split;[exact Tt|split;[right;exact Member|split;[right;rewrite Rt;destruct Tags as[->|[->| ->]];discriminate|split;[exact R|split;[exact TopT|split;[apply(YcY8 s t _ _ St);intros;apply High;lia|exact Fr]]]]]]]].
Qed.
End QaQI.
Module QaQJ.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QaPI QaPz QaPM Qk8.
Theorem YcYj {F}(start s t:state 64 F)h hp live kinds hdr a b al bl v lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_nibbles_concat)s ->Yd3 s h hp live kinds ->YcA s hdr ->w2n hdr<=w2n h ->Ye2 s h hp live kinds a al ->Ye2 s h hp live kinds b bl ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->evaluate(Yi guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->lower<=clock t ->let len:=n2w(w2n al+w2n bl)in let next:=Yab hp len in
forall k l,Ye2 s h hp live kinds k l ->Ye2 t h next live kinds k l.
Proof.
cbv zeta;intros M B Prior Saved At P T Low A D Pa Pb La Lb Run Time k l Borrow.
pose proof(evaluate_clock _ _ _ _ Run)as Bound.
destruct(YcX1 start s _ lower M B Prior Saved(proj2 delete_concat_sites)At ltac:(lia))as(base&fp&sp&Pointers&Order).
pose proof P as(_&_&_&H&_);pose proof(proj1 Pointers)as H0;rewrite H in H0;injection H0 as<-.
destruct(YcX9 s h hp live kinds a al A)as(LA&NA);destruct(YcX9 s h hp live kinds b bl D)as(LB&NB).
assert(Fit:w2n al+w2n bl+32<dimword 64)by(destruct Order as(_&Cap&_);unfold scratchStart in Cap;change(dimword 64)with 18446744073709551616;destruct LA,LB;lia).
assert(Aw:Ya s(strlit "al")(n2w(w2n al)))by(rewrite n2w_w2n;exact La).
assert(Bw:Ya s(strlit "bl")(n2w(w2n bl)))by(rewrite n2w_w2n;exact Lb).
destruct(Yb8d s t hp fp sp(w2n al)(w2n bl)v(YP _ _(proj1 M)_ _ At)Pointers Order Aw Bw Fit Run)as(_&_&_&Room&Around).
destruct Order as(_&_&_&_&_&Al&_).
apply(YcYJ s t h hp(Yab hp(n2w(w2n al+w2n bl)))live kinds k l _ _ Al ltac:(lia)Run);[intros;apply Around;left;assumption|exact Borrow].
Qed.
End QaQJ.
Module QaQK.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qk8 QGN QaPP Qyk Qa6q Qlk QaPQ QaPj QaLQ QEZ QaQ2 QaPW.
Theorem YcYk {F}(start s t:state 64 F)h hp live kinds hdr cat al bl ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcXF s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "cat")cat ->Ya s(strlit "ck")(n2w 1) ->Ya s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->evaluate(YcXF,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YGD s t h hp live kinds hp leaf_block.
Proof.
intros M B Site Pool Buf Low Table Cat Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v&last&Sum&_&At&Choose& ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as<-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in*.
assert(K:Ya en(strlit "ck")(n2w 1))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq ?cond ?leaf,_)=_=>assert(Skip:evaluate(cond,en)=(None,en))by(rewrite(YnW _ _ _ _ G),evaluate_eqn;reflexivity);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run cond leaf en en Skip))as Called;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,Skip in Choose end.
assert(Ptr:Ya en(strlit "cat")cat)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cat).
assert(Ln:Ya en(strlit "cl")(al+bl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
lazymatch type of Choose with evaluate(panLang.Call None _[?x;?y;?p;?n],_)=_=>exact(YcYM start en last h hp live kinds x y p n cat(al+bl)%w ret M B Called Pool Buf Ptr Ln Choose)end.
Qed.
Theorem YcYl {F}(start s t:state 64 F)h hp live kinds hdr cat al bl child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcXF s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "cat")cat ->live child ->kinds child=extension_block ->Ya s(strlit "nc")child ->Ya s(strlit "ck")(n2w 2) ->Ya s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->evaluate(YcXF,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YGD s t h hp live kinds hp extension_block.
Proof.
intros M B Site Pool Buf Low Table Cat In Kind Nc Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v&last&Sum&_&At&Choose& ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as<-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in*.
assert(K:Ya en(strlit "ck")(n2w 2))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq(If ?g ?p _)_,_)=_=>set(ext:=p)in*end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,(Yr8 _ _ _ _ G)in Choose.
destruct(evaluate(ext,en))as[[r|]u]eqn:Run;[injection Choose as -> <-|exfalso;exact(Yb92 _ _ _ _ Run)].
assert(Vals:Ya en(strlit "cat")cat/\Ya en(strlit "cl")(al+bl)%w/\Ya en(strlit "nc")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Vals as(Cat1&Length&Ch).
unfold ext in Run;destruct(YcJ4 en u _ _ ret Run)as(vs&pc&ls&rt&z&Args&_).
change(extra.OPT_MMAP(eval en)[named "cat";named "cl";panLang.Load One(increment(strlit "nc")(n2w 48))]=Some vs)in Args.
change(eval en(named "cat")=Some(ValWord cat))in Cat1;change(eval en(named "cl")=Some(ValWord(al+bl)%w))in Length;cbn[extra.OPT_MMAP]in Args;rewrite Cat1,Length in Args.
destruct(eval en(panLang.Load One _))as[val|]eqn:Field;try discriminate Args.
destruct(memory en(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(Ytb en(strlit "nc")child 48 grand val Ch Cell Field)as ->.
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
destruct(Graph child In)as(_&Edges);rewrite Kind in Edges;change(YgI live(theWord(memory en(child+n2w 48)%w)))in Edges;rewrite Cell in Edges.
lazymatch type of Run with evaluate(panLang.Call None _[?x;?y;?z],_)=_=>exact(YcYN start en u h hp live kinds x y z cat(al+bl)%w grand ret M B Hit Pool Buf Edges Cat1 Length Field Run)end.
Qed.
End QaQK.
Module QaQL.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QaPN QaPQ Qk8 QGN Qlk Qa6q QaPR QaPW QaQJ QaQK.
Theorem YcYm {F}(start s t:state 64 F)h hp live kinds hdr seg sl child ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start concat_finish s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds seg sl ->live child ->Yuo(kinds child) ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")child ->Ya s(strlit "ck")(Yn5(kinds child)) ->evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\YGD s t h hp live kinds r(kinds child).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S L N K Run Time.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
change(extra.OPT_MMAP(eval s)[named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "seg")=Some(ValWord seg))in S;change(eval s(named "sl")=Some(ValWord sl))in L;rewrite S,L in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as<-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(Ytb s(strlit "nc")child 32 key rv N Key Ptr)as ->.
pose proof(Ytb s(strlit "nc")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP Yh(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yi guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Inputs:Ya entry(strlit "a")seg/\Ya entry(strlit "al")sl/\Ya entry(strlit "b")key/\Ya entry(strlit "bl")bl).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A&Al&Bp&Bw).
pose proof(YcXI s h hp live kinds child key bl Pool In Kind Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[YcQ set_locals clock]in Time.
pose proof(YcYj start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as Keep.
destruct(YcXB start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> &Pz&Tz&New&High&Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in*end.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks child In)as Room;assert(Room48:w2n child+48<=w2n hp)by(destruct Kind as[E1|E2];[rewrite E1 in Room|rewrite E2 in Room];cbn[Ydr]in Room;lia).
assert(Sum:n2w(w2n sl+w2n bl)=(sl+bl)%w)by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz,Keep.
assert(Loc:Ya en(strlit "cat")hp/\Ya en(strlit "ck")(Yn5(kinds child)) /\Ya en(strlit "sl")sl/\Ya en(strlit "nc")child).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out&Ck&Sc&Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom&_).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(YWL s _ _ _(Ybe s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YcXG en child bl Nc Domain Cell)as Read.
exists(Yab hp(sl+bl)%w).
assert(Lift:YGD en last h(Yab hp(sl+bl)%w)live kinds(Yab hp(sl+bl)%w)(kinds child) ->YGD s(YcQ s last(strlit "cat"))h hp live kinds(Yab hp(sl+bl)%w)(kinds child)).
{ intros Post;apply(YcXR s en _ h hp(Yab hp(sl+bl)%w)live kinds _ _);[exact Keep|exact Post]. }
destruct Kind as[Kind|Kind];rewrite Kind in Ck;cbn[Yn5]in Ck.
- destruct(YcYk start en last h(Yab hp(sl+bl)%w)live kinds hdr hp sl bl ret M B Next Pz New Low Tz Out Ck Sc Read Tail)as(R&Post).
split;[exact R|apply Lift;rewrite Kind;exact Post].
- destruct(YcYl start en last h(Yab hp(sl+bl)%w)live kinds hdr hp sl bl child ret M B Next Pz New Low Tz Out In Kind Nc Ck Sc Read Tail)as(R&Post).
split;[exact R|apply Lift;rewrite Kind;exact Post].
Qed.
End QaQL.
Module QaQM.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QY QaPS Qk8 QGN Qa7R Qyk Qlk QaQL QaPW QaPT.
Theorem YcYn {F}(start s t:state 64 F)h hp live kinds hdr seg sl child ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn__delete_ext_finish)s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds seg sl ->live child ->Yuo(kinds child) ->child<>n2w 0 ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")child ->evaluate(Yi guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\YGD s t h hp live kinds r(kinds child).
Proof.
intros M B Prior Saved At Pool Buf In Kind Nz Low Table S L N E Time.
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc"))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ N);destruct(bool_decide _)eqn:Eq;[apply bool_decide_spec in Eq;contradiction|reflexivity]. }
unfold Yi in E,At;cbn[guestFn__delete_ext_finish body]in E,At.
pose proof(YcXK _ _ _ _ _ _ At G)as At1;rewrite(Yb8f _ _ _ _ G)in E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E)as(v&u&Read&_&Site&Run& ->).
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_).
pose proof(proj1(Graph child In))as Tag.
assert(Cell:Yj s child 0=panSem.Word(Yn5(kinds child))).
{ unfold Yj;rewrite(proj1 WORD_ADD_0);destruct(memory s child)as[w];cbn[theWord]in Tag;subst w;reflexivity. }
pose proof(Ytb s(strlit "nc")child 0(Yn5(kinds child))v N Cell Read)as ->.
set(en:=set_var(strlit "ck")(ValWord(Yn5(kinds child)))s)in*.
assert(Fields:Ya en(strlit "ck")(Yn5(kinds child)) /\Ya en(strlit "nc")child/\Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(K&Ch&Sg&Sl).
assert(G3:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite(branch_guard _ _ _ _ K);destruct Kind as[->| ->];reflexivity).
assert(G0:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(rewrite(branch_guard _ _ _ _ K);destruct Kind as[->| ->];reflexivity).
pose proof(YcXK _ _ _ _ _ _ Site G3)as Skip3;pose proof(YcXK _ _ _ _ _ _ Skip3 G0)as Arm.
rewrite(Yb8f _ _ _ _ G3),(Yb8f _ _ _ _ G0)in Run.
exact(YcYm start en u h hp live kinds hdr seg sl child ret lower M B Prior Saved Arm Pool Buf In Kind Low Table Sg Sl Ch K Run Time).
Qed.
End QaQM.
Module QaQN.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM6 QaG Qw0 QaM4 QaMA QcE.
Theorem YcYo(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node child a rhs:Yd3 s h hp live kinds ->live node ->kinds node=extension_block ->YgI live child ->
(Ym3 track)s hdr ->w2n hdr<=w2n h ->eval s a=Some(ValWord(node+n2w 48)%w) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->Yd3 t h hp live kinds/\(Ym3 track)t hdr/\(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\
(forall addr,w2n hp<=w2n addr ->memory t addr=memory s addr).
Proof.
intros Pool In Kind Ch Table Low A V E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&Above&_&Blocks&Graph&_).
destruct(Ybl _ _ _ _ E)as(_&G).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[Ydr]in Room.
pose proof(Above node In)as Lo;pose proof(YcKO s t(w2n hp)kinds live node child a rhs ltac:(lia)Blocks Graph In Kind Ch A V E)as Post.
destruct(YbK s t a rhs _ _ A V E)as(_&_&Away).
assert(W:YvQ(YcKR node[48])(memory s)(memory t)).
{ intros addr Outside;apply Away;intros ->;apply Outside;exists 48;cbn;auto. }
assert(Off:forall i,List.In i[48] ->i+8<=Ydr(kinds node) /\(Yuo(kinds node) ->i<>32/\i<>40)).
{ intros i[<-|[]];rewrite Kind;cbn;intuition discriminate. }
destruct(YcKX s t h hp live kinds node[48]_ Pool In Off E G Post W)as(P&Buf).
split;[exact P|split].
- apply((YcVF track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros addr _ Bound;apply Away;intros ->;rewrite Yq in Bound by lia;lia.
- split;[exact Buf|intros addr High;apply Away;intros ->;rewrite Yq in High by lia;lia].
Qed.
Definition YcYp {F} := @YcYo true F.
End QaQN.
Module QaQO.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qay QcJ QaY Qa7P Qpc QiY QaG QaQN Qa7R Qk8 QbJ QaPW.
Theorem YcYq {F}(s t:state 64 F)h hp live kinds hdr node child v:Yd3 s h hp live kinds ->live node ->kinds node=extension_block ->live child ->kinds child=branch_block ->child<>n2w 0 ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "node")node ->Ya s(strlit "nc")child ->evaluate(Yi guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->v=ValWord node/\YGD s t h hp live kinds node extension_block/\YcA t hdr/\(forall addr,w2n hp<=w2n addr ->memory t addr=memory s addr).
Proof.
intros Pool Parent Kind In Branch NZ Low Table Node Child E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_).
pose proof(proj1(Graph child In))as T;rewrite Branch in T.
assert(Tag:memory s child=panSem.Word(n2w 3))by(destruct(memory s child)as[w];change(w=n2w 3)in T;subst;reflexivity).
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ Child);destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]. }
unfold Yi in E;cbn[guestFn__delete_ext_finish body]in E;rewrite(Yb8f _ _ _ s G)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(vck&u&Read&Body& ->).
change(eval s(panLang.Load One(increment(strlit "nc") (n2w 0)))=Some vck)in Read.
cbn[eval]in Read;rewrite(Ybe s(strlit "nc")child(n2w 0)Child)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;[|discriminate];rewrite(proj1 WORD_ADD_0),Tag in Read;injection Read as<-.
set(entry:=set_var(strlit "ck") (ValWord(n2w 3))s)in*.
assert(K:Ya entry(strlit "ck") (n2w 3) /\ Ya entry(strlit "node")node/\ Ya entry(strlit "nc")child)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct K as(Ck&Nd&Nc).
assert(G3:eval entry(Cmp asm.Equal(Var Local(strlit "ck")) (panLang.Const(n2w 3)))=Some(ValWord(n2w 1)))by exact(branch_guard _ _ _ _ Ck).
lazymatch type of Body with evaluate(Seq(If _ ?p _)_,_)=_=>pose proof(Yb8e _ p _ entry u v G3 eq_refl Body)as R end.
lazymatch type of R with evaluate(Seq ?p _,_)=_=>assert(NR:forall(a b:state 64 F)w,evaluate(p,a)<>(Some(panSem.Return w),b))by(intros a b w S;exact(Yiq p eq_refl _ _ _ S))end.
destruct(Ydv _ _ _ _ _ NR R)as(z&Write&Ret).
destruct(YcYp entry z h hp live kinds hdr node child(increment(strlit "node")(n2w 48)) (Var Local(strlit "nc"))Pool Parent Kind(or_intror In)Table Low(Ybe _ _ _ _ Nd)Nc Write)as(P&Tz&Keep&High).
destruct(Ybl _ _ _ _ Write)as(Loc&_).
assert(Nz:Ya z(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nd).
destruct(Yb8F z u(strlit "node")node v Nz Ret)as(-> & ->).
split;[reflexivity|split;[exists hp,live,kinds;split;[exact P|split;[exact Parent|split;[exact Kind|split;[auto|exact Keep]]]]|exact(conj Tz High)]].
Qed.
End QaQO.
Module QaQP.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qk8 Qa7R QHW Qa7V.
Lemma YcYr {F}(s t:state 64 F)node:code s=Yh ->Ya s(strlit "fnode")node ->Ya s(strlit "res")(n2w 0) ->evaluate(Yb9U,s)=(None,t) ->Ya t(strlit "res")(n2w 0) /\memory t=memory s/\globals t=globals s.
Proof.
intros C N R E.
destruct(Yrh _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&Args&L&Run& ->).
change(extra.OPT_MMAP(eval s)Yb9T=Some args)in Args;unfold Yb9T in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(named "fnode")=Some(ValWord node))in N;change(eval s(named "res")=Some(ValWord(n2w 0)))in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _))as[seg|]eqn:Seg;try discriminate Args;destruct(eval s saved_slot)as[sl|]eqn:Len;try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "_delete_ext_finish")=Some([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(Yi guestFn__delete_ext_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Ids:Ya entry(strlit "node")node/\ Ya entry(strlit "nc")(n2w 0) /\ FLOOKUP(locals entry)(strlit "sl")=Some sl)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Ids as(Nd&Ch&Vl).
destruct(Yb8g entry z rv Ch Run)as(-> &Mem&G).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Mem G)].
Qed.
End QaQP.
Module QaQQ.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QbJ Qlb QaQP Qa7Q QHW QaKE.
Lemma YcYs {F}(s:state 64 F)q w:Ya s YbL q ->memory s(q+n2w 16)%w=panSem.Word(n2w 2) ->eval s Yb9V=Some(ValWord w) ->w=n2w 1.
Proof.
intros T Cell G;unfold Yb9V in G.
set(e:=panLang.Load One(increment YbL(n2w 16)))in G.
cbn[eval]in G;fold e in G;destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(YQN _ _ _ _ _ T Cell R)in G;injection G as<-;reflexivity.
Qed.
Lemma YcYt {F}(s t:state 64 F)q parent node seg sl:code s=Yh ->Ya s YbL q ->Ya s(strlit "res")(n2w 0) ->holds(YcWa q parent node seg sl)(memory s) ->evaluate(Yp8,s)=(None,t) ->Ya t YbL parent/\Ya t(strlit "res")(n2w 0) /\memory t=memory s/\globals t=globals s.
Proof.
intros C Top Res Words E;rewrite Yb8L in E.
destruct(Yyq _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&z&Read&_&Tail& ->).
assert(R:memory s(q+n2w 8)%w=panSem.Word node)by(apply(Words 8 node);cbn;tauto).
pose proof(YQN s q 8 node v Top R Read)as ->.
set(entry:=set_var(strlit "fnode")(ValWord node)s)in*.
destruct(Ya3 _ _ _ _ Tail)as(mid&Finish&Pop).
assert(Et:Ya entry YbL q)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert(Er:Ya entry(strlit "res")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Res).
assert(En:Ya entry(strlit "fnode")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tm:Ya mid YbL q)by(unfold Ya;rewrite(Ybi YbL Yb8I eq_refl _ _ _ Finish I);exact Et).
rewrite unwind_branches,evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
destruct(eval entry Yb9V)as[[[w]| |]|]eqn:G;try discriminate Finish.
pose proof(YcYs entry q w Et(Words 16(n2w 2)ltac:(cbn;tauto))G)as ->.
change(evaluate(Yb9U,entry)=(None,mid))in Finish.
destruct(YcYr entry mid node C En Er Finish)as(Rm&Mem&Globals).
destruct(YcY _ _ _ _ Pop)as(v&ReadPop& ->).
assert(Parent:memory mid(q+n2w 0)%w=panSem.Word parent)by(rewrite Mem;apply(Words 0 parent);cbn;tauto).
pose proof(YQN mid q 0 parent v Tm Parent ReadPop)as ->.
split;[apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rm]|exact(conj Mem Globals)].
Qed.
End QaQQ.
Module QaQR.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qk8 QGN QaPP Qyk Qa6q Qlk QaPQ QaPj QaLQ QEZ.
Theorem YcYu {F}(start s t:state 64 F)h hp live kinds hdr cat al bl child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcXF s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "cat")cat ->live child ->kinds child=extension_block ->Ya s(strlit "nc")child ->Ya s(strlit "ck")(n2w 2) ->Ya s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->evaluate(YcXF,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\path_returned_root t h hp/\YcA t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table Cat In Kind Nc Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v&last&Sum&_&At&Choose& ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as<-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in*.
assert(K:Ya en(strlit "ck")(n2w 2))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq(If ?g ?p _)_,_)=_=>set(ext:=p)in*end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,(Yr8 _ _ _ _ G)in Choose.
destruct(evaluate(ext,en))as[[r|]u]eqn:Run;[injection Choose as -> <-|exfalso;exact(Yb92 _ _ _ _ Run)].
assert(Vals:Ya en(strlit "cat")cat/\Ya en(strlit "cl")(al+bl)%w/\Ya en(strlit "nc")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Vals as(Cat1&Length&Ch).
unfold ext in Run;destruct(YcJ4 en u _ _ ret Run)as(vs&pc&ls&rt&z&Args&_).
change(extra.OPT_MMAP(eval en)[named "cat";named "cl";panLang.Load One(increment(strlit "nc")(n2w 48))]=Some vs)in Args.
change(eval en(named "cat")=Some(ValWord cat))in Cat1;change(eval en(named "cl")=Some(ValWord(al+bl)%w))in Length;cbn[extra.OPT_MMAP]in Args;rewrite Cat1,Length in Args.
destruct(eval en(panLang.Load One _))as[val|]eqn:Field;try discriminate Args.
destruct(memory en(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(Ytb en(strlit "nc")child 48 grand val Ch Cell Field)as ->.
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
destruct(Graph child In)as(_&Edges);rewrite Kind in Edges;change(YgI live(theWord(memory en(child+n2w 48)%w)))in Edges;rewrite Cell in Edges.
lazymatch type of Run with evaluate(panLang.Call None _[?x;?y;?z],_)=_=>exact(YcXu start en u h hp live kinds hdr x y z cat(al+bl)%w grand ret M B Hit Pool Buf Low Table Edges Cat1 Length Field Run)end.
Qed.
End QaQR.
Module QaQS.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import QaPN QaPQ Qa6q QaPR QY QaPS QGN Qa7R Qyk Qlk Qa7V QPV Qk8 QbJ Qlb QaQP Qa7Q QHW QaKE QaQQ.
Import QaQR QaPT.
Theorem YcYv {F}(start s t:state 64 F)h hp live kinds hdr seg sl child ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start concat_finish s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds seg sl ->live child ->kinds child=extension_block ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")child ->Ya s(strlit "ck")(n2w 2) ->evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcA t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S L N K Run Time.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
change(extra.OPT_MMAP(eval s)[named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "seg")=Some(ValWord seg))in S;change(eval s(named "sl")=Some(ValWord sl))in L;rewrite S,L in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as<-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(Ytb s(strlit "nc")child 32 key rv N Key Ptr)as ->.
pose proof(Ytb s(strlit "nc")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP Yh(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yi guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Inputs:Ya entry(strlit "a")seg/\Ya entry(strlit "al")sl/\Ya entry(strlit "b")key/\Ya entry(strlit "bl")bl).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A&Al&Bp&Bw).
pose proof(YcXI s h hp live kinds child key bl Pool In(or_intror Kind)Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[YcQ set_locals clock]in Time.
destruct(YcXB start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> &Pz&Tz&New&High&Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in*end.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks child In)as Room;rewrite Kind in Room;cbn[Ydr]in Room.
assert(Sum:n2w(w2n sl+w2n bl)=(sl+bl)%w)by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:Ya en(strlit "cat")hp/\Ya en(strlit "ck")(n2w 2) /\Ya en(strlit "sl")sl/\Ya en(strlit "nc")child).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out&Ck&Sc&Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom&_).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(YWL s _ _ _(Ybe s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YcXG en child bl Nc Domain Cell)as Read.
destruct(YcYu start en last h(Yab hp(sl+bl)%w)live kinds hdr hp sl bl child ret M B Next Pz New Low Tz Out In Kind Nc Ck Sc Read Tail)as(V&Own&T&Final).
exists(Yab hp(sl+bl)%w);split;[exact V|split;[exact Own|split;[exact T|]]].
intros addr Up;change(memory last addr=memory s addr);rewrite Final by exact Up;exact(High addr Up).
Qed.
Theorem YcYw {F}(start s t:state 64 F)h hp live kinds hdr seg sl child ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn__delete_ext_finish)s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds seg sl ->live child ->kinds child=extension_block ->child<>n2w 0 ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")child ->evaluate(Yi guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcA t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Buf In Kind Nz Low Table S L N E Time.
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc"))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ N);destruct(bool_decide _)eqn:Eq;[apply bool_decide_spec in Eq;contradiction|reflexivity]. }
unfold Yi in E,At;cbn[guestFn__delete_ext_finish body]in E,At.
pose proof(YcXK _ _ _ _ _ _ At G)as At1;rewrite(Yb8f _ _ _ _ G)in E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E)as(v&u&Read&_&Site&Run& ->).
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_).
pose proof(proj1(Graph child In))as Tag;rewrite Kind in Tag.
assert(Cell:Yj s child 0=panSem.Word(n2w 2)).
{ unfold Yj;rewrite(proj1 WORD_ADD_0);destruct(memory s child)as[w];cbn[theWord]in Tag;subst w;reflexivity. }
pose proof(Ytb s(strlit "nc")child 0(n2w 2)v N Cell Read)as ->.
set(en:=set_var(strlit "ck")(ValWord(n2w 2))s)in*.
assert(Fields:Ya en(strlit "ck")(n2w 2) /\Ya en(strlit "nc")child/\Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(K&Ch&Sg&Sl).
assert(G3:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 3)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
assert(G0:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
pose proof(YcXK _ _ _ _ _ _ Site G3)as Skip3;pose proof(YcXK _ _ _ _ _ _ Skip3 G0)as Arm.
rewrite(Yb8f _ _ _ _ G3),(Yb8f _ _ _ _ G0)in Run.
exact(YcYv start en u h hp live kinds hdr seg sl child ret lower M B Prior Saved Arm Pool Buf In Kind Low Table Sg Sl Ch K Run Time).
Qed.
End QaQS.
Module QaQT.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qa7V QPV QaPT Qk8 QaQM QaQO QaPW QaQS.
Theorem YcYx {F}(start s t:state 64 F)h hp live kinds hdr q parent node seg sl child lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yb9U s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds seg sl ->live node ->kinds node=extension_block ->live child ->kinds child<>hashed_block ->child<>n2w 0 ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "fnode")node ->Ya s(strlit "res")child ->Ya s YbL q ->holds(YcWa q parent node seg sl)(memory s) ->evaluate(Yb9U,s)=(None,t) ->lower<=clock t ->exists r k,Ya t(strlit "res")r/\Yuo k/\YGD s t h hp live kinds r k/\YcA t hdr/\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Buf Parent PK In NotHash Nz Cap Low Table N R Top Words E Time.
pose proof(YP _ _(proj1 M)_ _ At)as C;pose proof(YET _ _ _ _ _ E)as Tick.
destruct(Yrh _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&Args&L&Run& ->).
pose proof Args as Args0.
change(extra.OPT_MMAP(eval s)Yb9T=Some args)in Args;unfold Yb9T in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(named "fnode")=Some(ValWord node))in N;change(eval s(named "res")=Some(ValWord child))in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _))as[path|]eqn:Seg;try discriminate Args;destruct(eval s saved_slot)as[vallen|]eqn:Len;try discriminate Args;injection Args as<-.
pose proof(YQN s q 24 seg path Top(Words 24 seg ltac:(cbn;tauto))Seg)as ->.
pose proof(YQN s q 32 sl vallen Top(Words 32 sl ltac:(cbn;tauto))Len)as ->.
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);do 1 eexists;split;[exact Args0|split;[exact L|exact Tick]]]. }
assert(D:FLOOKUP Yh(strlit "_delete_ext_finish")=Some([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(Yi guestFn__delete_ext_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Inputs:Ya entry(strlit "nc")child/\Ya entry(strlit "seg")seg/\Ya entry(strlit "sl")sl).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(Ch&S&Sl).
assert(Nd:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Out:exists r k,rv=ValWord r/\Yuo k/\YGD entry z h hp live kinds r k/\YcA z hdr/\(forall a,scratchStart<=w2n a ->memory z a=memory s a)).
{ destruct(decide(kinds child=branch_block))as[Branch|Other].
- destruct(YcYq entry z h hp live kinds hdr node child rv Pool Parent PK In Branch Nz Low Table Nd Ch Run)as(V&P&T&H).
exists node,extension_block;split;[exact V|split;[right;reflexivity|split;[exact P|split;[exact T|intros;apply H;lia]]]].
- assert(Path:Yuo(kinds child))by(destruct(kinds child);unfold Yuo;intuition congruence).
destruct(YcYn start entry z h hp live kinds hdr seg sl child rv lower M B Prior Saved Site Pool Buf In Path Nz Low Table S Sl Ch Run Time)as(r&V&P).
assert(O:exists r0,rv=ValWord r0/\path_returned_root z h r0/\YcA z hdr/\(forall a,scratchStart<=w2n a ->memory z a=memory entry a)).
{ destruct Path as[K|K];[exact(YcXL start entry z h hp live kinds hdr seg sl child rv lower M B Prior Saved Site Pool Buf In K Nz Low Table S Sl Ch Run Time)|exact(YcYw start entry z h hp live kinds hdr seg sl child rv lower M B Prior Saved Site Pool Buf In K Nz Low Table S Sl Ch Run Time)]. }
destruct O as(r0&_&_&T&High);exists r,(kinds child);exact(conj V(conj Path(conj P(conj T High)))). }
destruct Out as(r&k& -> &Kind&P&T&Mem).
exists r,k;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Kind(conj P(conj T Mem)))].
Qed.
End QaQT.
Module QaQU.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaPu QaQC QaPW QaQT QaQQ Qlb Qa7Q QbJ.
Theorem YcYy {F}(start s t:state 64 F)h hdr low q node seg sl fs lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n hdr<=w2n h ->scratchStart<=low ->reached QG.entry_call start Yp8 s ->
(forall hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart) ->YcYa s h hdr low(saved_extension q node seg sl::fs) ->evaluate(Yp8,s)=(None,t) ->lower<=clock t ->YcYa t h hdr low fs.
Proof.
intros M B Prior Saved Low Floor At Limit(hp&live&kinds&child&Pool&T&Valid&Good&R&Top&Stack&Frames)E Time.
inversion Frames as[|? ? Data Rem];subst;destruct Data as(In&Kind&Buf).
pose proof Stack as(_&_&_&Words&_);pose proof(YP _ _(proj1 M)_ _ At)as C;change(Ya s YbL q)in Top.
destruct(decide(child=n2w 0))as[->|Nz].
- destruct(YcYt s t q(YSV fs)node seg sl C Top R Words E)as(TopT&Res&Mem&G).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Be&_);destruct(YVR s t h hp live kinds Mem G Dom Be)as(Pt&Bt).
exists hp,live,kinds,(n2w 0);split;[exact(Pt Pool)|split;[apply(Yqk s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|split;[left;reflexivity|split;[left;reflexivity|split;[exact Res|split;[exact TopT|split]]]]]].
+apply(YcY8 s t _ _(YcY9 s low _ fs Stack));intros;rewrite Mem;reflexivity.
+eapply List.Forall_impl;[|exact Rem];intros f D;destruct f;cbn[Y0t]in*;intuition.
- destruct Valid as[Bad|Ch];[contradiction|];destruct Good as[Bad|NotHash];[contradiction|].
rewrite Yb8L in At,E;destruct(Yyq _ _ _ _ _ _ _ _ At E)as(v&z&Read&Site&Body& ->).
assert(Cell:memory s(q+n2w 8)%w=panSem.Word node)by(apply(Words 8 node);cbn;tauto).
pose proof(YQN s q 8 node v Top Cell Read)as ->;set(en:=set_var(strlit "fnode")(ValWord node)s)in*.
assert(Args:Ya en YbL q/\Ya en(strlit "fnode")node/\Ya en(strlit "res")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(Te&N&Re);destruct(Ya3 _ _ _ _ Body)as(mid&Finish&Pop).
assert(Tm:Ya mid YbL q)by(unfold Ya;rewrite(Ybi YbL Yb8I eq_refl _ _ _ Finish I);exact Te).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Test.
rewrite unwind_branches in Test,Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
destruct(eval en Yb9V)as[[[w]| |]|]eqn:G;try discriminate Finish.
pose proof(YcYs en q w Te(Words 16(n2w 2)ltac:(cbn;tauto))G)as ->.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
pose proof Pool as(_&_&_&Hp&_);pose proof(evaluate_clock _ _ _ _ Pop)as End;change(lower<=clock z)in Time.
destruct(YcYx start en mid h hp live kinds hdr q(YSV fs)node seg sl child lower M B Prior Saved Hit Pool Buf In Kind Ch NotHash Nz(Limit hp Hp)Low T N Re Te Words Finish ltac:(lia))as(r&k&Rm&Path&Root&Tab&High).
assert(Sm:YYK mid low(saved_extension q node seg sl::fs))by(apply(YcY8 s mid _ _ Stack);intros;apply High;lia).
destruct(YcYA mid z low(saved_extension q node seg sl)fs r Sm Tm Rm Pop)as(Tz&Rz&Sz&Mem&Globals).
destruct(YcXU en mid h hp live kinds r k fs Root Rem)as(nh&more&ks&Pm&Member&K&Fr).
pose proof(evaluate_invariants _ _ _ _ Pop)as(Dom&_&Be&_);destruct(YVR mid z h nh more ks Mem Globals Dom Be)as(Pz&Bz).
exists nh,more,ks,r;split;[exact(Pz Pm)|split;[apply(Yqk mid _ hdr hdr Tab(N.le_refl _));[rewrite<-Globals;reflexivity|exact Dom|intros;rewrite<-Mem;reflexivity]|split;[right;exact Member|split;[right;rewrite K;destruct Path as[->| ->];discriminate|split;[apply YcI;[discriminate|exact Rz]|split;[apply YcI;[discriminate|exact Tz]|split;[exact Sz|]]]]]]].
eapply List.Forall_impl;[|exact Fr];intros f D;destruct f;cbn[Y0t]in*;intuition.
apply Bz;assumption.
Qed.
End QaQU.
Module QaQV.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6I QjY QaMH QaOF QcE QCe QKM Qa6J QaL Qah QaOG.
Theorem YcYz {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:code start=Yh ->reached origin start YcDu s ->Yd3 s h hp live kinds ->YcA s hdr ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s YbL parent ->evaluate(YcDu,s)=(None,t) ->
(Ya t(strlit "res")node/\memory t=memory s/\globals t=globals s/\Yd3 t h hp live kinds/\YcA t hdr/\
forall k w,k<>strlit "res" ->k<>strlit "pl" ->Ya s k w ->Ya t k w) \/
(w2n sl<=w2n(len-level)%w/\exists u z,reached origin start(Ys3 true)u/\
Yd3 u h hp live kinds/\YcA u hdr/\Ya u(strlit "node")node/\
YcVS u parent key level len/\Ya u(strlit "seg")seg/\Ya u(strlit "sl")sl/\memory u=memory s/\globals u=globals s/\memaddrs u=memaddrs s/\be u=be s/\evaluate(Ys3 true,u)=(None,z) /\t=YcQ s z(strlit "pl")).
Proof.
intros C At Pool Table N S L K Lv Len Top E.
destruct(YBG _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&mid&last&Args&Look&Enter&Run&_&Site&Arm& ->).
pose proof(YP _ _ C _ _ At)as Cs;rewrite Cs in Look.
pose proof(YPF(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))mid _ Cs Run)as Obs.
pose proof(YIk _ _ _ _ _ _ _ E)as Tick.
assert(Call:QJ.entry_call s(strlit "common_prefix_length")Yb0t pc ls rt).
{ exists vs;split;[exact Args|split;[rewrite Cs;exact Look|exact Tick]]. }
destruct(Yb0u s mid pc ls rt val seg sl key level len Cs S L K Lv Len Call Run)as(pl& -> &Bsl&Blen).
lazymatch type of Arm with evaluate(_,?x)=_=>set(u:=x)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YVR s u h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&_).
assert(T:YcA u hdr).
{ apply(Yqk s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals mid=globals s);reflexivity|exact D|intros a _ _;change(memory mid a=memory s a);rewrite(f_equal fst Obs:memory mid=memory s);reflexivity]. }
assert(Guard:eval u YcDs=Some(ValWord(if w2n pl<?w2n sl then n2w 1 else n2w 0))).
{ unfold u,YcDs;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;change(Some(ValWord(if(pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord(if w2n pl<?w2n sl then(n2w 1:word 64)else n2w 0)));rewrite word_lo_w2n;reflexivity. }
unfold YcDt in Arm,Site;destruct(w2n pl<?w2n sl)eqn:Side.
- rewrite(Yr8 _ _ _ _ Guard)in Arm.
assert(Nu:Ya u(strlit "node")node)by exact N.
rewrite(YOq _ _ _ _ _ Nu Arm);left.
split;[apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact(P Pool)|split;[exact T|]]]].
intros k w Nr Npl H;apply YcI;[congruence|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(YnW _ _ _ _ Guard)in Arm;right;apply N.ltb_ge in Side.
split;[lia|exists u,last;split;[eapply reached_child;[exact Site|exact(branch_run _ _ _ _ _ Guard)]|]].
split;[exact(P Pool)|split;[exact T|split;[exact N|split;[exact(conj Top(conj K(conj Lv Len)))|split;[exact S|split;[exact L|split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact D|split;[exact BE|auto]]]]]]]]]].
Qed.
End QaQV.
Module QaQW.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe.
Definition ext_delete_arm:=match Y5O with If _ _(If _ arm _) =>arm|_=>panLang.Skip end.
Import QaQV QaPH.
Theorem YcZ0 {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:code start=Yh ->reached origin start ext_delete_arm s ->Yd3 s h hp live kinds ->YcA s hdr ->Ya s(strlit "node")node ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s YbL parent ->evaluate(ext_delete_arm,s)=(None,t) ->
(memory t=memory s/\globals t=globals s/\Ya t(strlit "res")node/\Yd3 t h hp live kinds/\YcA t hdr/\
(forall k w,List.In k[strlit "go";strlit "top"] ->Ya s k w ->Ya t k w)) \/
(w2n sl<=w2n(len-level)%w/\exists u z,reached origin start(Ys3 true)u/\
Yd3 u h hp live kinds/\YcA u hdr/\Ya u(strlit "node")node/\YcVS u parent key level len/\Ya u(strlit "seg")seg/\Ya u(strlit "sl")sl/\memory u=memory s/\globals u=globals s/\memaddrs u=memaddrs s/\be u=be s/\evaluate(Ys3 true,u)=(None,z) /\YcWx z t).
Proof.
intros C At Pool Tab Nd Seg Sl K Lv Len Top E.
destruct(Yyq _ _ _ _ _ _ _ _ At E)as(v&z&Read&At1&R1& ->).
pose proof(Yzj s node 32 seg v Nd Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by exact Nd.
destruct(Yyq _ _ _ _ _ _ _ _ At1 R1)as(v&mid&Read2&Site&Run& ->).
pose proof(Yzj a node 40 sl v Na Sl Read2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
change(reached origin start YcDu en)in Site.
assert(S:Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl/\Ya en(strlit "node")node/\Ya en(strlit "key")key/\Ya en(strlit "level")level/\Ya en(strlit "klen")len).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct S as(S&L&N&X&Y&Z).
destruct(YcYz start en mid h hp live kinds hdr node seg sl key level len parent C Site Pool Tab N S L X Y Z Top Run)as[(R&Mem&Gl&P&T&Keep)|(Fit&u&last&A&P&T&N' &Cursor&Su&Lu&Mem&Gl&D&BE&Call& ->)].
- left;split;[exact Mem|split;[exact Gl|]];split;[repeat(apply YcI;[discriminate|]);exact R|split;[exact P|split;[exact T|]]].
intros k w[<-|[<-|[]]]W;repeat(apply YcI;[discriminate|]);apply Keep;[discriminate|discriminate|exact W|discriminate|discriminate|exact W].
- right;split;[exact Fit|exists u,last].
assert(Post:YcWx last(YcQ s(YcQ a(YcQ en last(strlit "pl"))(strlit "sl"))(strlit "seg")))by(repeat(apply YcWz;[cbn;tauto|]);apply YcWy).
exact(conj A(conj P(conj T(conj N'(conj Cursor(conj Su(conj Lu(conj Mem(conj Gl(conj D(conj BE(conj Call Post)))))))))))).
Qed.
End QaQW.
Module QaQX.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qa7V QPV QaPT Qk8.
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQC QaQU QaQB Qlb QaPx QaPZ QaKX.
Theorem YcZ1 {F}(start s t:state 64 F)h hp live kinds hdr key len node level seg sl sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ys3 true)s ->Yd3 s h hp live kinds ->YcA s hdr ->w2n hdr<=w2n h ->live node ->kinds node=extension_block ->Ye2 s h hp live kinds seg sl ->Ye2 s h hp live kinds key len ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->YcVS s(YSV fs)key level len ->w2n level+w2n sl<=w2n len ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->YYK s(w2n sp)fs ->List.Forall(Y0t s h hp live kinds)fs ->evaluate(Ys3 true,s)=(None,t) ->lower<=clock t ->exists q,YcYE t h hp live kinds hdr key len(saved_extension q node seg sl::fs)(theWord(memory s(node+n2w 48)%w))(level+sl)%w q.
Proof.
intros M B Prior Saved At Pool Table Low In Kind Buf Key N S L(Top&K&Lv&Len)Bound Sp Stack Frames E Time.
destruct(YcXe start s t(push_extension_data node seg sl)h hp live kinds hdr sp fs lower M B Prior Saved At Pool Table Low Sp Top Stack Frames(conj N(conj S L))(conj In(conj Kind Buf))E Time)as(q&T&Go&G&Floor&Room&St&P&Tab&Data&Keep).
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&Blocks&Graph&_).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(YcH2 start s(Ys3 true)lower M B Prior Saved eq_refl At ltac:(lia))as(base&fp&sp0& (Heap&Fp&Sp0) &O).
rewrite Hp in Heap;injection Heap as<-;rewrite Sp in Sp0;injection Sp0 as<-.
destruct O as(_&Hcap&Fcap&Space&_);pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[Ydr]in Fit.
pose proof(YcFh s t node seg sl(YSV fs)sp fp(YP _ _(proj1 M)_ _ At)Sp Fp Space Top N S L ltac:(lia)E)as Child.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge.
pose proof(YcE3 s t level sl Lv L E)as Level.
assert(Sum:w2n(level+sl)%w=w2n level+w2n sl)by(rewrite<-(n2w_w2n sl)at 1;apply Yq;pose proof(w2n_lt len);lia).
assert(Stay:forall k w,framed k(Ys3 true)=true ->Ya s k w ->Ya t k w)by(intros k w Frame V;unfold Ya;rewrite(Ybi k _ Frame _ _ _ E I);exact V).
exists q;split;[exact Edge|split;[exact Child|split;[exact Level|split;[lia|split;[exact Go|split;[exact T|split;[exact(Stay(strlit "key")key eq_refl K)|split;[exact(Stay(strlit "klen")len eq_refl Len)|]]]]]]]].
split;[rewrite G,FLOOKUP_UPDATE;reflexivity|exact(conj St(conj P(conj Tab(conj Data(Keep _ _ Key)))))].
Qed.
End QaQX.
Module QaQY.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG.
Import Qa7V QPV QaPT Qk8.
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQC QaQU QaQB Qlb QaPx QaPH.
Lemma YcZ2 {F}(s t:state 64 F)h hp live kinds hdr key len fs node level sp:YcWx s t ->YcYE s h hp live kinds hdr key len fs node level sp ->YcYE t h hp live kinds hdr key len fs node level sp.
Proof.
intros(State&Loc)(In&Nd&Lv&Le&Go&Top&K&Len&Sp&Stack&Pool&Tab&Frames&Buf).
assert(W:forall k w,~List.In k YcWw ->Ya s k w ->Ya t k w)by(intros k w Ne H;unfold Ya;rewrite Loc by exact Ne;exact H).
split;[exact In|split;[apply W;[cbn;intuition discriminate|exact Nd]|split;[apply W;[cbn;intuition discriminate|exact Lv]|split;[exact Le|split;[apply W;[cbn;intuition discriminate|exact Go]|split;[apply W;[cbn;intuition discriminate|exact Top]|split;[apply W;[cbn;intuition discriminate|exact K]|split;[apply W;[cbn;intuition discriminate|exact Len]|]]]]]]]].
rewrite State at 1;split;[exact Sp|]. rewrite State;exact(conj Stack(conj Pool(conj Tab(conj Frames Buf)))).
Qed.
End QaQY.
Module QaQZ.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQC QaQU QaQB Qlb QaPx QaQW QaQX QaQY QaPR QaPu QaPZ.
Theorem YcZ3 {F}(start s t:state 64 F)h hp live kinds hdr key len node level sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start ext_delete_arm s ->Yd3 s h hp live kinds ->YcA s hdr ->w2n hdr<=w2n h ->live node ->kinds node=extension_block ->Ye2 s h hp live kinds key len ->Ya s(strlit "node")node ->Ya s(strlit "go")(n2w 0) ->YcVS s(YSV fs)key level len ->w2n level<=w2n len ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->YYK s(w2n sp)fs ->List.Forall(Y0t s h hp live kinds)fs ->evaluate(ext_delete_arm,s)=(None,t) ->lower<=clock t ->
(Ya t(strlit "go")(n2w 0) /\YcYa t h hdr(w2n sp)fs) \/exists q seg sl,YcYE t h hp live kinds hdr key len(saved_extension q node seg sl::fs)(theWord(memory s(node+n2w 48)%w))(level+sl)%w q.
Proof.
intros M B Prior Saved At Pool T Low In Kind Key Nd Off(Top&K&Lv&Len)Bound Sp Stack Frames E Time.
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;destruct(memory s(node+n2w 40)%w)as[sl]eqn:Sl.
destruct(YcZ0 start s t h hp live kinds hdr node seg sl key level len(YSV fs)(proj1 M)At Pool T Nd Seg Sl K Lv Len Top E)as[(Mem&Gl&R&P&Tab&Loc)|(Fit&u&z&Hit&P&Tab&N&Cursor&S&L&Mem&Gl&D&BE&Run&Post)].
- pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_);destruct(YVR s t h hp live kinds Mem Gl D BE)as(_&Buf).
left;split;[apply Loc;[cbn;tauto|exact Off]|exists hp,live,kinds,node].
split;[exact P|split;[exact Tab|split;[right;exact In|split;[right;rewrite Kind;discriminate|split;[exact R|split;[apply Loc;[cbn;tauto|exact Top]|split]]]]]].
+apply(YcY8 s t _ _ Stack);intros;rewrite Mem;reflexivity.
+eapply List.Forall_impl;[|exact Frames];intros f H;destruct f;cbn[Y0t]in*;intuition.
- destruct(YVR s u h hp live kinds Mem Gl D BE)as(_&Buf).
assert(StackU:YYK u(w2n sp)fs)by(apply(YcY8 s u _ _ Stack);intros;rewrite Mem;reflexivity).
assert(FramesU:List.Forall(Y0t u h hp live kinds)fs)by(eapply List.Forall_impl;[|exact Frames];intros f H;destruct f;cbn[Y0t]in*;intuition).
assert(Old:Ye2 s h hp live kinds seg sl)by(apply(YcXI s h hp live kinds node seg sl Pool In);[right;exact Kind|exact Seg|exact Sl]).
rewrite word_sub_w2n in Fit by(apply WORD_LS;lia).
pose proof(proj1 Post)as St;assert(TimeZ:lower<=clock z)by(rewrite St in Time;exact Time).
destruct(YcZ1 start u z h hp live kinds hdr key len node level seg sl sp fs lower M B Prior Saved Hit P Tab Low In Kind(Buf _ _ Old)(Buf _ _ Key)N S L Cursor ltac:(lia)ltac:(rewrite Gl;exact Sp)StackU FramesU Run TimeZ)as(q&Cur).
right;exists q,seg,sl;apply(YcZ2 z t _ _ _ _ _ _ _ _ _ _ _ Post);rewrite Mem in Cur;exact Cur.
Qed.
End QaQZ.
Module QaQa.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QaLS QNp Qqo QDV QaM3 Qjb QaO QPG QaLz QaM7 Q6q QcE QaZ QZ Qzl QaMH QaMP QaOu QaOv QaPb Qai QaPt QaPp QaPX QaPY QaPa QaPu Qoi Q1H QaQZ QaQY QaPx QaQC QaPH.
Theorem YcZ4 {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yi8 s ->live node ->kinds node=extension_block ->node<>n2w 0 ->w2n hdr<=w2n h ->w2n hp<=w2n sp ->YcYE s h hp live kinds hdr key len fs node level sp ->evaluate(Yi8,s)=(None,t) ->lower<=clock t ->
(Ya t(strlit "go")(n2w 0) /\YcYa t h hdr(w2n sp)fs) \/exists q seg sl child,YcYE t h hp live kinds hdr key len(saved_extension q node seg sl::fs)child(level+sl)%w q.
Proof.
intros M B Prior Saved At In Kind Nz Low HeapBelow(_&N&Lev&Bound&Go&Top&Key&Len&Sp&Stack&Pool&Table&Frames&KeyBuf)E Time.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcWQ start s t node(proj1 M)At N Nz E)as(u&z&Site&Path&Run& ->).
destruct(YcWP s u h hp live kinds hdr node C N Pool In Low Table Path)as(K&Off&Pu&Tu&Buf&Keep).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _(n2w 2)(n2w 1)K)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)K)as T2.
let p:=eval hnf in Y5O in change(evaluate(p,u)=(None,z))in Run;change(reached QG.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l(If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l(If f m n)u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(YnW _ _ _ _ T1),(Yr8 _ _ _ _ T2)in Run.
destruct(YcGO s u node C N Path)as(_&_&W).
destruct(Ybi3(YcGN s(theWord(memory s node)))u node C(YcGP s _(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)W)as(_&Away).
pose proof(Keep(strlit "level")level ltac:(discriminate)ltac:(discriminate)Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate)Len)as Ln.
assert(SpU:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
{ pose proof(YbI(strlit "scratch_ptr")_(Ybx _ 6)YXX eq_refl(YcGN s(theWord(memory s node)))u None C W)as G;rewrite G;exact Sp. }
pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[Ydr]in Fit.
assert(Su:YYK u(w2n sp)fs).
{ apply(YcY8 s u _ _ Stack);intros a Up;apply Away;intros ->;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia. }
assert(Fu:List.Forall(Y0t u h hp live kinds)fs).
{ eapply List.Forall_impl;[|exact Frames];intros f D;destruct f;cbn[Y0t]in*;intuition. }
destruct(YcZ3 start u z h hp live kinds hdr key len node level sp fs lower M B Prior Saved Hit Pu Tu Low In Kind(Buf _ _ KeyBuf)
(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N)Off(conj(Keep YbL _ ltac:(discriminate)ltac:(discriminate)Top)(conj(Keep(strlit "key")key ltac:(discriminate)ltac:(discriminate)Key)(conj Lv Ln)))Bound SpU Su Fu Run Time)as[(Stop&hp1&more&ks&r&P&T&V&Good&R&TopZ&Sz&Data)|(q&seg&sl&Cur)].
- left;split;[apply YcI;[discriminate|exact Stop]|exists hp1,more,ks,r].
split;[exact P|split;[exact T|split;[exact V|split;[exact Good|split;[apply YcI;[discriminate|exact R]|split;[apply YcI;[discriminate|exact TopZ]|exact(conj Sz Data)]]]]]].
- right;exists q,seg,sl,(theWord(memory u(node+n2w 48)%w));eapply YcZ2;[apply YcWz;[cbn;tauto|apply YcWy]|exact Cur].
Qed.
End QaQa.
Module QaQb.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPx QaQI QaQC QaPX QaPY QaPI Qlb QaQa.
Theorem YcZ5 {F}(start:state 64 F)h hp live kinds hdr key len lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n hdr<=w2n h ->forall initial mid initial_fs n l ptr,reached QG.entry_call start YLR initial ->evaluate(YLR,initial)=(None,mid) ->lower<=clock mid ->YcYE initial h hp live kinds hdr key len initial_fs n l ptr ->exists low fs,scratchStart<=low/\YcYa mid h hdr low fs.
Proof.
intros M B Prior Saved Low initial;remember(clock initial)as fuel eqn:Clock;revert initial Clock.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros initial ->mid initial_fs n l ptr Begin E Time C0.
destruct(YcYH start h hp live kinds hdr key len lower M B Prior Saved Low initial mid initial_fs n l ptr Begin E Time C0)as(s&extra&node&lev&sp&At&Loop&Cur&End&_&Down&_).
set(fs:=extra++initial_fs)in*.
pose proof(evaluate_clock _ _ _ _ Loop)as Cs.
pose proof Cur as(_&_&_&_&Go&_&_&_&Sp&_&Pool&_).
destruct(YcX1 start s YLR lower M B Prior Saved(proj1 delete_concat_sites)At ltac:(lia))as(base&fp&scratch& (Heap&_&S) &_&Cap&Fp&SpLo&_).
pose proof Pool as(_&_&_&Hp&_);rewrite Hp in Heap;injection Heap as<-;rewrite Sp in S;injection S as<-.
assert(G:eval s Ye3=Some(ValWord(n2w 1)))by(cbn[Ye3 Yyf eval];rewrite Go;reflexivity).
unfold YLR in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite G in Loop;cbn[ValWord bool_decide]in Loop;destruct(clock s=?0)eqn:Tick;[discriminate Loop|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Loop.
assert(Site:reached QG.entry_call start Yi8(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
destruct(evaluate(Yi8,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfT Yi8 eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate Loop.
- pose proof(evaluate_clock _ _ _ _ Loop)as Cu.
assert(Done:Ya u(strlit "go")(n2w 0) ->YcYa u h hdr(w2n sp)fs ->exists low frames,scratchStart<=low/\YcYa mid h hdr low frames).
{ intros Off Ready;assert(Stop:eval u Ye3=Some(ValWord(n2w 0)))by(cbn[Ye3 Yyf eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite Stop in Loop;injection Loop as ->;exists(w2n sp),fs;split;[lia|exact Ready]. }
destruct(classic(node<>n2w 0/\kinds node=extension_block))as[(Nz&Kind)|Other].
+pose proof(proj1 Cur)as Live;destruct Live as[Z|In];[contradiction|].
destruct(YcZ4 start(dec_clock s)u h hp live kinds hdr node key len lev sp fs lower M B Prior Saved Site In Kind Nz Low ltac:(lia)Cur Row ltac:(lia))as[(Off&Ready)|(q&seg&sl&child&Next)].
*exact(Done Off Ready).
*pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl mid(saved_extension q node seg sl::fs)child(lev+sl)%w q);[eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]|exact Loop|exact Time|exact Next].
+destruct(YcYi start(dec_clock s)u h hp live kinds hdr key len fs node lev sp lower M B Prior Saved Low ltac:(lia)Cap ltac:(lia)Site Cur End ltac:(tauto)Row ltac:(lia))as(Off&Ready);exact(Done Off Ready).
Qed.
End QaQb.
Module QaQc.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQC QaQU QaQB Qlb.
Theorem YcZ6 {F}(start:state 64 F)h hdr low lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n hdr<=w2n h ->scratchStart<=low ->forall fs s t,YcYa s h hdr low fs ->reached QG.entry_call start(While YiT Yp8)s ->evaluate(While YiT Yp8,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "res")r/\path_returned_root t h r/\YcA t hdr.
Proof.
intros M B Prior Saved Low Floor fs;induction fs as[|f fs IH];intros s t Cur At E Time.
- destruct Cur as(hp&live&kinds&r&P&T&V&_&R&Top&_).
change(Ya s YbL(n2w 0))in Top.
assert(G:eval s YiT=Some(ValWord(n2w 0)))by(cbn[YiT Yyf eval];rewrite Top;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;injection E as<-.
exists r;split;[exact R|split;[apply Y59;exists hp,live,kinds;exact(conj P V)|exact T]].
- destruct f as[q node seg len|q node idx].
+pose proof Cur as(hp&live&kinds&r&P&T&V&_&R&Top& ((Lo&Nz&_) &_) &_).
change(Ya s YbL q)in Top;change(q<>n2w 0)in Nz.
assert(G:eval s YiT=Some(ValWord(n2w 1)))by(cbn[YiT Yyf eval];rewrite Top;cbn[ValWord asm.word_cmp];destruct(bool_decide(q=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]).
pose proof(evaluate_clock _ _ _ _ E)as Cs.
destruct(YcYZ start s lower M B Prior Saved At ltac:(lia))as(base&fp&sp& (Heap&_) &_&Cap&_).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E;destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yp8,dec_clock s))as[[o|]mid]eqn:Row.
*pose proof(YfT Yp8 eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
*assert(Site:reached QG.entry_call start Yp8(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
assert(Next:reached QG.entry_call start(While YiT Yp8)mid)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]).
pose proof(evaluate_clock _ _ _ _ E)as Cm.
apply(IH mid t);[apply(YcYy start(dec_clock s)mid h hdr low q node seg len fs lower M B Prior Saved Low Floor Site);[intros hp2 H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp2))in H;rewrite Heap in H;injection H as<-;exact Cap|exact Cur|exact Row|lia]|exact Next|exact E|exact Time].
+destruct(YcYb start h hdr low lower M B Prior Saved Low Floor[saved_branch q node idx]fs s t ltac:(constructor;[exact I|constructor])Cur At E Time)as(mid&Ready&Next&Tail&_).
exact(IH mid t Ready Next Tail Time).
Qed.
End QaQc.
Module QaQd.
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
Import QLM Qcl QaT QcP QaM QHP Qao QqT Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD QrF QL3 QMb QMx Qt9 Qau QfT QLy Qub QbH QvU QMz QII QMw QMq QGN QDV QIr QjP QaG QHW Qfv QaKZ QaL Qah Qa1 Qlb Qec QcX QMW QaKW QbJ Qir QF2 QGt QaKb Qch QM9 QaY Qfu.
Import Qa2 QPV QaFm Qa6G Qa6H Qlf QlR QcD Q0C QaLt QaKy QZo.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qay Qam QaLr QaLs Qaw QaB QaM8 Q6q QPG QaLq QaLu QaMH QRR QaLv QjY QWH QzY QS9 QaOo QcE QaOx Qyk QaOy Qzl Qt9 Qaa Qai QaP3 QaQb QaQc QaPX QaPx QaPY QaPI.
Theorem YcZ7 {F}(start s t:state 64 F)h hp live kinds node hdr key len ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn__mpt_delete_node_body)s ->w2n hdr<=w2n h ->YcA s hdr ->Yd3 s h hp live kinds ->YgI live node ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")(n2w 0) ->Ya s(strlit "klen")len ->Ye2 s h hp live kinds key len ->evaluate(Yi guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcA t hdr.
Proof.
intros M B Prior Saved At Low Table Pool In Nd K Lv Len Buffer E Time.
do 3(let val:=fresh "v" in let fin:=fresh "after" in let Inner:=fresh "Inner" in let Tail:=fresh "Tail" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val&fin&Read&_&Inner&Tail& ->);injection Read as<-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While Ye3 Yi8)(Seq(While YiT Yp8)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Visit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Ye3 Yi8,delete_start s))as[[o|]u]eqn:D.
- injection E as ->_;exact(False_rect _(YfT(While Ye3 Yi8)eq_refl _ _ _ D)).
- pose proof(evaluate_clock _ _ _ _ E)as TailBound;cbn[YcQ set_locals clock]in Time.
pose proof(evaluate_clock _ _ _ _ D)as DescentTime.
destruct(YcX1 start(delete_start s)YLR lower M B Prior Saved(proj1 delete_concat_sites)Visit ltac:(lia))as(base&fp&sp& (_&_&Sp) &_).
assert(Stack:YYK(delete_start s)(w2n sp)[])by(split;[exact I|split;[constructor|exact I]]).
assert(Cur:YcYE(delete_start s)h hp live kinds hdr key len[]node(n2w 0)sp).
{ split;[exact In|];unfold delete_start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat first[assumption|reflexivity|apply N.le_0_l|split;[assumption|]|split;[reflexivity|]|split;[apply N.le_0_l|]|split;[constructor|]]. }
destruct(YcZ5 start h hp live kinds hdr key len lower M B Prior Saved Low(delete_start s)u[]node(n2w 0)sp Visit D ltac:(lia)Cur)as(low&frames&Floor&Ready).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ D))as TailSite.
pose proof(reached_child _ _ _ _ _ _ TailSite(seq_left_run _ _ _))as UnwindSite.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While YiT Yp8,u))as[[o|]finish]eqn:U.
*injection E as ->_;exact(False_rect _(YfT(While YiT Yp8)eq_refl _ _ _ U)).
*pose proof(evaluate_clock _ _ _ _ E)as ReturnBound.
destruct(YcZ6 start h hdr low lower M B Prior Saved Low Floor frames u finish Ready UnwindSite U ltac:(lia))as(r&R&Own&T).
destruct(Yl7 finish _(Var Local(strlit "res"))r ret R E)as(-> & ->).
exists r;auto.
Qed.
End QaQd.
Module QaQe.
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
Import QLM Qcl QaT QcP QaM QHP Qao QqT Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD QrF QL3 QMb QMx Qt9 Qau QfT QLy Qub QbH QvU QMz QII QMw QMq QGN QDV QIr QjP QaG QHW Qfv QaKZ QaL Qah Qa1 Qlb Qec QcX QMW QaKW QbJ Qir QF2 QGt QaKb Qch QM9 QaY Qfu.
Import Qa2 QPV QaFm Qa6G Qa6H Qlf QlR QcD Q0C QaLt QaKy QZo.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qay Qam QaLr QaLs Qaw QaB QaM8 Q6q QPG QaLq QaLu QaMH QRR QaLv QjY QWH QzY QS9 QaOo QcE QH2 Qyk QaOz QaOy QaP0 Qai Qzl QaQd.
Theorem YcZ8 {F}(start s t:state 64 F)h hp live kinds node hdr key len ret lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Y5l s ->w2n hdr<=w2n h ->YcA s hdr ->Yd3 s h hp live kinds ->YgI live node ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")(n2w 0) ->Ya s(strlit "klen")len ->Ye2 s h hp live kinds key len ->evaluate(Y5l,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcA t hdr.
Proof.
intros M B Prior Saved At Low Table Pool In Node K Lv Len Buffer E Time;pose proof(proj1 M)as Cstart;pose proof(YP _ _ Cstart _ _ At)as C.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&mark&z&last& [= <-] &Look&_&Mark&_&Site&Tail& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->;apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail)as(v&fin&Read&_&Next&Body& ->);injection Read as<-;clear Tail Site;rename Body into Tail;rename Next into Site).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run a b caller))as BodySite;destruct(Ydv a b caller end_ ret ltac:(intros x y v R;destruct(YcJr _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
destruct(YcJr _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Visit:reached QG.entry_call start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact BodySite|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact(YcWW _ _ _ caller _ Try)]]]. }
assert(Nd:Ya caller(strlit "node")node)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Ya caller(strlit "key")key/\Ya caller(strlit "klen")len/\Ya caller(strlit "level")(n2w 0)).
{ unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Kc&Lc&Vc).
cbn[OPT_MMAP eval]in A;rewrite Nd,Kc,Lc,Vc in A;injection A as<-.
assert(D:FLOOKUP Yh(strlit "_mpt_delete_node_body")=Some(YNH,(Yi guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yh)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:Ya entry(strlit "key")key/\Ya entry(strlit "level")(n2w 0) /\Ya entry(strlit "klen")len).
{ unfold entry,Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Key as(Ky&Lvl&Ln).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in*;destruct(YaD a b done_ last ret eq_refl End)as(u&Release&Return)end.
pose proof(evaluate_clock _ _ _ _ Release)as ReleaseClock;pose proof(evaluate_clock _ _ _ _ Return)as ReturnClock.
change(clock u<=clock finish)in ReleaseClock;cbn[YcQ set_locals clock]in Time.
destruct(YcZ7 start entry finish h hp live kinds node hdr key len rv lower M B Prior Saved Visit Low Table Pool In N Ky Lvl Ln Buffer Inner ltac:(lia))as(r& -> &Own&Ready).
assert(Cf:code done_=Yh)by(change(code finish=Yh);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcJs done_ u _ Cf Release)as(Loc&Memory&Globals).
assert(Res:Ya u(strlit "res")r)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yl7 u _(Var Local(strlit "res"))r ret Res Return)as(-> & ->).
exists r;split;[reflexivity|split].
- change(path_returned_root u h r);pose proof(evaluate_invariants _ _ _ _ Release)as(Dom&_&Endian&_).
change(path_returned_root done_ h r)in Own.
unfold path_returned_root,Yvs,Ywk,Yx9,YyS,YboC,Yhv;rewrite Dom,Endian,Memory,(Globals(strlit "heap_ptr")ltac:(discriminate)),(Globals(strlit "mpt_hash_scratch")ltac:(discriminate)),(Globals(strlit "mpt_key_scratch")ltac:(discriminate));exact Own.
- change(YcA u hdr).
apply(Yqk done_ u hdr hdr Ready(N.le_refl _));[exact(Globals(strlit "bs")ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
End QaQe.
Module QaQf.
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
Import QLM Qcl QaT QcP QaM QHP Qao QqT Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD QrF QL3 QMb QMx Qt9 Qau QfT QLy Qub QbH QvU QMz QII QMw QMq QGN QDV QIr QjP QaG QHW Qfv QaKZ QaL Qah Qa1 Qlb Qec QcX QMW QaKW QbJ Qir QF2 QGt QaKb Qch QM9 QaY Qfu.
Import Qa2 QPV QaFm Qa6G Qa6H Qlf QlR QcD Q0C QaLt QaKy QZo.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qay Qam QaLr QaLs Qaw QaB QaM8 Q6q QPG QaLq QaLu QaMH QRR QaLv QjY QWH QzY QS9 QaOo QcE Qzl QaP0 QaOy QaMI Qaa Qai QaQe.
Theorem YcZ9 {F}(start s t:state 64 F)h node hdr lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YBy s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YXL s h ->memory s h=Word node ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(YBy,s)=(None,t) ->lower<=clock t ->path_replacement t h/\YcA t hdr.
Proof.
intros M B Prior Saved At H Old Forest Cell Low Table E Time;destruct(YcJz s h Forest)as(key&len&Pair&hp&out&dst&root&sec&live&kinds& (Ptr&Hash&Idx&Room&GLo&KLow&Above& (R&Secure) &Blocks&Graph&Valid&Paths&High) &Buffer).
rewrite Cell in R;injection R as<-.
assert(Pool:Yd3 s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached YBy s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact(reached_root _ _)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YET;exact E]]]. }
change(OPT_MMAP(eval s)Y5k=Some vs)in Args;unfold Y5k in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Ya entry(strlit "key")key/\Ya entry(strlit "level")(n2w 0) /\Ya entry(strlit "klen")len).
{ unfold entry,Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Keys as(Ky&Lv&Ln).
pose proof(Yn _ _ _ _ _ _ At Visit)as Site.
destruct(YcZ8 start entry z h hp live kinds node hdr key len v lower M B Prior Saved Site Low Table Pool Valid N Ky Lv Ln Buffer Run Time)as(r& -> &Ready&T).
split;[|exact T];eapply(YcJw _ h r);[| |exact Ready];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End QaQf.
Module QaQg.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQC QaQU QaQB Qlb QaLW QaPo.
Theorem YcZA(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node ptr len:Yd3 s h hp live kinds ->(Ym3 track)s hdr ->w2n hdr<=w2n h ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YcJE,s)=(None,t) ->Ya t(strlit "r")node/\Yd3 t h hp live kinds/\(Ym3 track)t hdr/\
(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\
(forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a).
Proof.
intros Pool Tab Low In Kind N P L E;destruct(Ya3 _ _ _ _ E)as(u&A&Tail);destruct(Ya3 _ _ _ _ Tail)as(z&B&Save).
destruct((YcY1 track)s u h hp live kinds hdr node 160(Var Local(strlit "vptr"))ptr Pool In Kind(or_introl eq_refl)Tab Low N P A)as(Pu&Tu&Lu&Bu&_&Mu).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact N).
assert(Vu:Ya u(strlit "vlen")len)by(unfold Ya;rewrite Lu;exact L).
destruct((YcY1 track)u z h hp live kinds hdr node 168(Var Local(strlit "vlen"))len Pu In Kind(or_intror eq_refl)Tu Low Nu Vu B)as(Pz&Tz&Lz&Bz&_&Mz).
assert(Nz:Ya z(strlit "node")node)by(unfold Ya;rewrite Lz;exact Nu).
rewrite(YOq _ _ _ _ _ Nz Save);split;[reflexivity|split;[exact Pz|split;[exact Tz|split]]].
- intros k l H;exact(Bz k l(Bu k l H)).
- intros a X Y;change(memory z a=memory s a);rewrite Mz,Mu by assumption;reflexivity.
Qed.
End QaQg.
Module QaQh.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQC QaQU QaQB Qlb QaQg QaLX QaLV QaLW Qw0 Qa6K Qqo QaMP Qah QcD.
Theorem YcZB(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node key len level ptr size:code s=Yh ->Yd3 s h hp live kinds ->(Ym3 track)s hdr ->w2n hdr<=w2n h ->live node ->kinds node=branch_block ->Ye2 s h hp live kinds key len ->Ya s(strlit "node")node ->Ynx s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->evaluate(Yb0x,s)=(None,t) ->Yd3 t h hp live kinds/\(Ym3 track)t hdr/\(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\Ya t(strlit "r")node/\
((Ya t(strlit "go")(n2w 0) /\forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a) \/exists i,i<16/\let slot:=slot_address node i in let child:=theWord(memory s slot)in
Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YgI live child/\memory t=memory s).
Proof.
intros C Pool Tab Low In Kind Buf N Keys Le Go E.
destruct Keys as(K&Len&Lv&P&V).
let p:=eval hnf in Yb0x in change(evaluate(p,s)=(None,t))in E.
pose proof(Yb12 s _ _ level len Lv Len)as G;destruct(bool_decide(level=len))eqn:Side.
- rewrite(Yr8 _ _ _ _ G)in E.
destruct((YcZA track)s t h hp live kinds hdr node ptr size Pool Tab Low In Kind N P V E)as(R&Pt&T&Keep&Writes).
split;[exact Pt|split;[exact T|split;[exact Keep|split;[exact R|left;split;[unfold Ya;rewrite(Ybi(strlit "go")YcJE eq_refl _ _ _ E I);exact Go|exact Writes]]]]].
- rewrite(YnW _ _ _ _ G)in E;change(evaluate(YcJB,s)=(None,t))in E.
assert(Lt:w2n level<w2n len)by(destruct(N.eq_dec(w2n level)(w2n len))as[Eq|Ne];[assert(level=len)by(rewrite<-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity);subst;assert(T:bool_decide(len=len)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
destruct Buf as(([Empty|Slice] &_) &_);[subst len;change(w2n level<0)in Lt;lia|].
destruct(YcJD s t kinds live node key len level(w2n hp)Graph In Kind N K Lv Slice Lt E)as(i&Small&R&Slot&Child&Valid&Mem).
pose proof(Yf7 no_reads(@Yhb F)YcJB eq_refl s t None C E)as Obs.
pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_);pose proof(f_equal snd Obs:globals t=globals s)as Gl.
destruct(YVR s t h hp live kinds Mem Gl D BE)as(Pt&Keep).
split;[exact(Pt Pool)|split;[apply((YcVF track)s t hdr hdr Tab(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Keep|split;[exact R|right;exists i;exact(conj Small(conj(YcJF s t E)(conj Slot(conj Child(conj Valid Mem)))))]]]].
Qed.
End QaQh.
Module QaQi.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaL2 QaMM Qyk QaMN QsA QaMO QaM7 QPV Qfv Qa6G QNp Qqo QaM6 QaP6 QaOo QcE QaMP QaQh Qw0 Qa6K QDV.
Theorem YcZC(track:bool) {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->reached QG.entry_call start Yta s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ye2 s h hp live kinds key len ->Ynx s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(Yta,s)=(None,t) ->Yd3 t h hp live kinds/\(Ym3 track)t hdr/\(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\Ya t(strlit "r")node/\
(Ya t(strlit "go")(n2w 0) \/exists i,i<16/\let slot:=slot_address node i in let child:=theWord(memory t slot)in
Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YgI live child).
Proof.
intros M At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 3)in Tag;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yta in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(YnW _ _ _ _ G)in E;destruct(Yyq _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 3)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yzj s node 0(n2w 3)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya3 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 3))by reflexivity.
destruct(YcGJ en x(n2w 3)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya3 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y59;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcWE track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcL7 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 3))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 3)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)Ku)as T2.
rewrite(YnW _ _ _ _ T1),(YnW _ _ _ _ T2)in Choice.
assert(Args:Ynx u key len level ptr size)by(unfold Ynx,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct((YcZB track)u z h hp live kinds hdr node key len level ptr size Cu Post Tu Low In Kind(KeepBuf _ _ Buf)Nu Args Bound Off Choice)as(Pz&Tz&Bz&R&Arm).
split;[exact Pz|split;[exact Tz|split;[intros k l H;exact(Bz k l(KeepBuf k l H))|split;[apply YcI;[discriminate|exact R]|]]]].
destruct Arm as[(Done&_)|(i&Small&On&S&Ch&Valid&Mem)].
- left;apply YcI;[discriminate|exact Done].
- right;exists i;split;[exact Small|];cbv zeta;change(memory(YcQ s z(strlit "k")))with(memory z);rewrite Mem.
split;[apply YcI;[discriminate|exact On]|split;[apply YcI;[discriminate|exact S]|split;[apply YcI;[discriminate|exact Ch]|exact Valid]]].
Qed.
End QaQi.
Module QaQj.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QaM4 Qzl QaG QaL QaFo.
Theorem YcZD {F}(s t:state 64 F)root:code s=Yh ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")root ->evaluate(YZF,s)=(None,t) ->Ya t(strlit "result")root/\memory t=memory s/\globals t=globals s/\
forall slot child,Ya s(strlit "next_slot")slot ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")slot/\Ya t(strlit "node")child.
Proof.
intros C Zero R E;rewrite insertion_tail_shape in E;destruct(Ya3 _ _ _ _ E)as(u&Put&Rotate).
unfold Y4J in Put;pose proof(branch_guard s _(n2w 0)(n2w 0)Zero)as G;rewrite(Yr8 _ _ _ _ G)in Put.
rewrite(YOq _ _ _ _ _ R Put)in Rotate.
lazymatch type of Rotate with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Yf7 no_reads(@Yhb F)Ybtk eq_refl en t None C Rotate)as Obs.
split;[unfold Ya;rewrite(Ybi(strlit "result")Ybtk eq_refl _ _ _ Rotate I);reflexivity|split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|]]].
intros slot child S N;apply(Ybtt en t slot child);[exact S|exact N|exact Rotate].
Qed.
End QaQj.
Module QaQk.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QPV QaLY QaLX QaQi QaQj QaMP QcE QaMH QPG Qzl Qw0.
Theorem YcZE(track:bool) {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:mapped start ->reached QG.entry_call start Yec s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Ye2 s h hp live kinds key len ->Ynx s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(Yec,s)=(None,t) ->Yd3 t h hp live kinds/\(Ym3 track)t hdr/\Ye2 t h hp live kinds key len/\Ya t(strlit "result")node/\
(Ya t(strlit "go")(n2w 0) \/exists i,i<16/\let slot:=slot_address node i in let child:=theWord(memory t slot)in
Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")slot/\Ya t(strlit "node")child/\YgI live child).
Proof.
intros M At Pool In Kind Nz Node Slot Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(Yyq _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya3 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya3 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcY _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Ynx en key len level ptr size)by(unfold en,Ynx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((YcZC track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz&Tz&Bz&R&Action).
assert(Zero:Ya z(strlit "slot")(n2w 0)).
{ unfold Ya;rewrite(Ybi(strlit "slot")Yta eq_refl _ _ _ Choice I);unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Slot. }
assert(C:code z=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YP _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(YcZD z fin node C Zero R Tail)as(Res&Mem&Gl&Select).
pose proof(evaluate_invariants _ _ _ _ Tail)as(D&_&BE&_);destruct(YVR z fin h hp live kinds Mem Gl D BE)as(Pf&Bf).
split;[exact(Pf Pz)|split;[apply((YcVF track)z fin hdr hdr Tz(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact(Bf _ _(Bz _ _ Buf))|split;[repeat(apply YcI;[discriminate|]);exact Res|]]]].
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybi(strlit "go")YZF eq_refl _ _ _ Tail I);exact H).
destruct Action as[Done|(i&Small&On&S&Ch&Valid)].
- left;repeat(apply YcI;[discriminate|]);exact(Go _ Done).
- destruct(Select _ _ S Ch)as(Sf&Cf);right;exists i;split;[exact Small|];cbv zeta.
change(memory _)with(memory fin);rewrite Mem;split;[repeat(apply YcI;[discriminate|]);exact(Go _ On)|split;[repeat(apply YcI;[discriminate|]);exact Sf|split;[repeat(apply YcI;[discriminate|]);exact Cf|exact Valid]]].
Qed.
Definition YcZF {F} := @YcZE true F.
End QaQk.
Module QaQl.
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
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaOF QcE QaOG QNK QCe QaLq Q6q Qai QaOt QaP1 QaOy QaKg QaKh QaOs QaKX QaKy QfZ QaP2 QEz QaP3 QaPF QaPG QaPH.
Import Qa7V QPV QaPT Qk8.
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQC QaQU QaQB Qlb Qw0 QaQN QaMA QaFm.
Definition Y98(live:word 64->Prop)(kinds:word 64->trie_block_kind)(slot:word 64):=exists parent,live parent/\((kinds parent=extension_block/\slot=(parent+n2w 48)%w) \/
(kinds parent=branch_block/\exists i,i<16/\slot=slot_address parent i)).
Theorem YcZG(track:bool) {F}(s t:state 64 F)h hp live kinds hdr slot r:Yd3 s h hp live kinds ->(Ym3 track)s hdr ->w2n hdr<=w2n h ->Y98 live kinds slot ->YgI live r ->Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->evaluate(Y4J,s)=(None,t) ->Yd3 t h hp live kinds/\(Ym3 track)t hdr/\(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\
locals t=locals s/\globals t=globals s/\memory t slot=panSem.Word r/\(forall a,a<>slot ->memory t a=memory s a).
Proof.
intros P T Low(node&In&Slot)V S R E.
pose proof P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_);pose proof(proj1 Blocks node In)as Fit;pose proof(Above node In)as Lo.
assert(Range:w2n node<w2n slot/\w2n slot<w2n hp).
{ destruct Slot as[(K& ->)|(K&i&Small& ->)];rewrite K in Fit;cbn[Ydr]in Fit;unfold slot_address;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold Y4J in E;pose proof(branch_guard s _ slot(n2w 0)S)as G;destruct(bool_decide(slot=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst slot;change(w2n node<0/\0<w2n hp)in Range;lia|].
rewrite(YnW _ _ _ _ G)in E.
destruct(YbK s t(Var Local(strlit "slot"))(Var Local(strlit "r"))slot r S R E)as(_&Cell&Away);destruct(Ybl _ _ _ _ E)as(L&Gl).
assert(Kept:Yd3 t h hp live kinds/\forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l).
{ destruct Slot as[(Kind& ->)|(Kind&i&Small& ->)].
- destruct((YcYo track)s t h hp live kinds hdr node r(Var Local(strlit "slot"))(Var Local(strlit "r"))P In Kind V T Low S R E)as(Pt&_&Buf&_);auto.
- exact(YcKY s t h hp live kinds node i r(Var Local(strlit "slot"))(Var Local(strlit "r"))P In Kind Small V S R E). }
destruct Kept as(Pt&Buf);split;[exact Pt|split;[apply((YcVF track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ H;apply Away;intros ->;lia]|exact(conj Buf(conj L(conj Gl(conj Cell Away))))]].
Qed.
End QaQl.
Module QaQm.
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
Import QqT QaKy.
Definition YcZH:=[binding_tail;declaration_tail;seq_first;conditional_no].
Example insert_arm_origin:unique_route YcZH(YcEG(strlit "_mpt_insert_node"))setter_body Yx4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcZI {F}(start s:state 64 F):code start=Yh ->(forall st,reached QG.entry_call start setter_body st ->YcEI st) ->reached QG.entry_call start Yx4 s ->YcEJ s.
Proof.
intros C Input At.
destruct(YeG _ _ _ _ _ _ insert_arm_origin C At)as(st&Site&Path).
destruct(Input st Site)as(hp&n&Hp&Lim&K&Fit).
pose proof(YP _ _ C _ _ Site)as Cs.
destruct Path as(p1&st1& [= <-] &Bind&p2&st2& [= <-] &Decl&p3&st3& [= <-] &SeqEdge&p4&st4& [= <-] &Cond&_& <-).
destruct(Yma _ _ _ _ _ _ _ _ _ _ insert_arm_origin Cs Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite K in Args.
destruct(FLOOKUP(locals st)(strlit "m"))as[m|];[|discriminate Args].
destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yh(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yi guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcDo entry z hp n val Cs Hp Lim En Fit Exec)as(mode&_&Eq&_).
destruct Eq as(-> &_&Cap&Slice).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all:try match goal with H: (if ?b then _ else _)=_|- _=>destruct b in H;[discriminate H|]end.
all:eexists;eexists;eexists;split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact(conj Slice Cap)].
Qed.
End QaQm.
Module QaQn.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Q0C QaKy QZo QaLS QaQm QHP QGO QlB.
Definition YcZJ(p:prog 64):=match p with Dec a _ _(Dec b _ _(Dec c _ _(Seq(While _ _)_)))=>bool_decide(a=strlit "result") &&bool_decide(b=strlit "slot") &&bool_decide(c=strlit "go")|_=>false end.
Example insert_body_single_call:YcEL YcZJ(strlit "_mpt_insert_node")Yx4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcZK:=match Yx4 with panLang.Call _ _ es=>es|_=>[]end.
Theorem YcZL {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn__mpt_insert_node)s ->YcES s/\exists ptr len,Ya s(strlit "vptr")ptr/\Ya s(strlit "vlen")len.
Proof.
intros M B At;pose proof(proj1 M)as C.
destruct(YcEM _ _ _(Yi guestFn__mpt_insert_node)start s insert_body_single_call eq_refl C At)as(st&args&ls&rt&Site& (_&A) & (vs&Args&Look&Tick) & ->).
change(YcZK=args)in A;subst args.
destruct(YcZI start st C(fun u=>YcEc start u M B)Site)as(key&len&floor&Pair&Slice&Cap).
change(OPT_MMAP(eval st)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args;cbn[OPT_MMAP eval]in Args.
rewrite Pair in Args;destruct(FLOOKUP(locals st)(strlit "root"))as[root|],(FLOOKUP(locals st)(strlit "vptr"))as[v|],(FLOOKUP(locals st)(strlit "vlen"))as[n|];try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "_mpt_insert_node")=Some(List.map(fun k=>(strlit k,One))["node";"key";"klen";"level";"vptr";"vlen"],(Yi guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _ C _ _ Site),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types;cbn[List.map]in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
assert(V:exists w,v=ValWord w)by(apply Yfh;congruence).
assert(N:exists w,n=ValWord w)by(apply Yfh;congruence).
destruct V as(p& ->);destruct N as(l& ->);split.
- exists key,len,floor;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto.
- exists p,l;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto.
Qed.
End QaQn.
Module QaQo.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QaKu QaKv QlR QaO Qa6S QaQn Qlf QaFt QaFs QaFo QaKY QaLY.
Definition YcZM(p:prog 64):=match p with While _(Dec r _ _(Dec n _ _(Dec k _ _ _)))=>bool_decide(r=strlit "r") &&bool_decide(n=strlit "next_node") &&bool_decide(k=strlit "next_slot")|_=>false end.
Definition YcZN(p:prog 64):=match p with Seq a _=>YcZM a|_=>false end.
Example insert_loop_sites:YzL YcZM(Yi4 YcZM)YlH/\
YeY(Yi4 YcZM)QG.entry_call=[Yb1d;While Ye3 Yec] /\
unique_route[declaration_tail;declaration_tail;declaration_tail]YcZN(Yi guestFn__mpt_insert_node)Yb1d.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcZO {F}(s:state 64 F):=exists key len floor ptr size,Ybu9 s/\Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "vptr")ptr/\
Ya s(strlit "vlen")size/\Yx9 s key len floor/\floor<=w2n Yz.
Lemma YcZP {F}(s t:state 64 F):code s=Yh ->YcZO s ->evaluate(Yec,s)=(None,t) ->inactive(strlit "go")t \/YcZO t.
Proof.
intros C(key&len&floor&ptr&size&Cur&K&L&P&V&Slice&Cap)E.
destruct(YbuJ s t C Cur E)as[Off|(Next&n&slot&N&S&Change)];[left;exact Off|].
right;exists key,len,floor,ptr,size;split;[exact Next|].
assert(Keep:forall k w,framed k Yec=true ->Ya s k w ->Ya t k w).
{ intros k w Fm Old;unfold Ya;rewrite(Ybi k Yec Fm s t None E I);exact Old. }
split;[exact(Keep(strlit "key")_ eq_refl K)|split;[exact(Keep(strlit "klen")_ eq_refl L)|split;[exact(Keep(strlit "vptr")_ eq_refl P)|split;[exact(Keep(strlit "vlen")_ eq_refl V)|split;[|exact Cap]]]]].
apply(YcFj s t _ _ key len floor E);[intro a;rewrite Change;destruct(bool_decide _);auto|exact Slice].
Qed.
End QaQo.
Module QaQp.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Q0C QaKy QZo QaLS QaQm QHP QGO QlB QaQn.
Lemma YcZQ {F}(start s:state 64 F):mapped start ->reached QG.entry_call start(Yi guestFn__mpt_insert_node)s ->exists node,Ya s(strlit "node")node.
Proof.
intros M At;pose proof(proj1 M)as C;destruct(YcEM _ _ _(Yi guestFn__mpt_insert_node)start s insert_body_single_call eq_refl C At)as(st&args&ls&rt&Site&_& (vs&Args&Look&_) & ->).
assert(D:FLOOKUP Yh(strlit "_mpt_insert_node")=Some(List.map(fun k=>(strlit k,One))["node";"key";"klen";"level";"vptr";"vlen"],(Yi guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _ C _ _ Site),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types;cbn[List.map]in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
repeat match goal with H:One=shape_of ?v|- _=>let w:=fresh "word" in destruct(Yfh v(eq_sym H))as(w& ->);clear H end.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity.
Qed.
End QaQp.
Module QaQq.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QaKu QaKv QlR QaO Qa6S Qlf QaFt QaFs QaFo QaKY QaLY QaQo QaQp QaQn QGO Qds Qa2.
Lemma YcZR {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb1d s ->YcZO s.
Proof.
intros M B At;destruct insert_loop_sites as(_&_&Route).
destruct(YeG _ _ _ _ _ _ Route(proj1 M)At)as(entry&Site&p1&x& [= <-] &D1&p2&y& [= <-] &D2&p3&z& [= <-] &D3&_& <-).
destruct(YcZL start entry M B Site)as((key&len&floor&K&L&Lv&Slice&Cap) &ptr&size&P&V).
destruct(YcZQ start entry M Site)as(node&Nd).
inversion D1;subst;inversion D2;subst;inversion D3;subst.
repeat match goal with H:eval _(panLang.Const _)=Some _|- _=>injection H as<- end.
exists key,len,floor,ptr,size;split.
- left;exists(n2w 0),node;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nd|contradiction]].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(conj K(conj L(conj P(conj V(conj Slice Cap))))).
Qed.
Theorem YcZS {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Ye3 Yec)s ->inactive(strlit "go")s \/YcZO s.
Proof.
intros M B Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D&P) &Sites&Route).
destruct(Yf2 _ _ _ D P QG.entry_call start s(While Ye3 Yec) (proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s;right;exact(YcZR start before M B At).
- inversion Edge;subst.
assert(Run:evaluate(Yec,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YEu Yec eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(YaE _ _ _ _ At)as Clock.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as[Off|Input].
+exfalso;assert(Z:eval before Ye3=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Ye3 Yyf eval];rewrite Off;reflexivity).
match goal with G:eval before _=Some(ValWord _) |- _=>rewrite Z in G;injection G as<-;contradiction end.
+exact(YcZP(dec_clock before)s(YP _ _(proj1 M)_ _ At)Input Run).
Qed.
End QaQq.
Module QaQr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ.
Local Opaque evaluate Yh.
Import Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M QQ Qa6O Qa6N Qa6P Qaf Qlb Qd1 Qat QaE.
Definition YcZT {F} (s:state 64 F):=inactive(strlit "go")s \/Yqu s "next_level"<=Yqu s "level".
Lemma YcZU {F} (s t:state 64 F):YA3 cursor_keys s t ->YcZT s ->YcZT t.
Proof.
intros Keep[Off|Less];[left;unfold inactive,Ya in*;rewrite Keep;[exact Off|cbn;tauto]|right].
rewrite(remaining_frame s t "next_level"),(remaining_frame s t "level");try exact Less;apply Keep;cbn;tauto.
Qed.
Lemma YcZV(length level step:word 64):w2n step<=w2n(length-level)%w ->w2n(length-(level+step) )%w<=w2n(length-level)%w.
Proof. intros Bound;rewrite WORD_SUB_PLUS,word_sub_w2n by(rewrite WORD_LS;exact Bound);lia. Qed.
Lemma YcZW {F} d(s t:state 64 F)level length step:Ya s(strlit "level")level ->Ya s(strlit "klen")length ->eval s d=Some(ValWord step) ->w2n step<=w2n(length-level)%w ->evaluate(Yb0h d,s)=(None,t) ->YcZT t.
Proof.
intros L K D B E;destruct(YpV _ _ _ _ E)as(u&A&Tail).
assert(V:eval s(Op Add[Var Local(strlit "level");d])=Some(ValWord(level+step)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite L,D;change(Some(ValWord(level+(step+n2w 0))%w)=Some(ValWord(level+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite V in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate].
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;destruct(is_valid_value _ _ _ _)in Tail;[injection Tail as<-|discriminate].
right;unfold Yqu,YML,YuD;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,K;change(w2n(n2w(w2n length)-(level+step) )%w<=w2n(n2w(w2n length)-level)%w);rewrite n2w_w2n;apply YcZV;exact B.
Qed.
Lemma YcZX {F} p(s t:state 64 F):forallb(fun k=>framed k p)cursor_keys=true ->evaluate(p,s)=(None,t) ->YcZT s ->YcZT t.
Proof.
intros C E;apply YcZU;intros k H;apply forallb_forall with(x:=k)in C;[exact(Ybi k p C s t None E I)|exact H].
Qed.
Lemma YcZY {F} k(s t:state 64 F):Yb0e cursor_keys k=true ->YcZT t ->YcZT(YcQ s t k).
Proof.
intros Good;apply YcZU;intros key H;apply Yb0c;intros ->.
unfold Yb0e in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))cursor_keys=true)by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Lemma YcZZ {F} a b c d(s t:state 64 F)level length step:framed(strlit "level")(Seq a(Seq b c))=true ->framed(strlit "klen")(Seq a(Seq b c))=true ->
(forall u:state 64 F,(forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->eval u d=Some(ValWord step)) ->Ya s(strlit "level")level ->Ya s(strlit "klen")length ->w2n step<=w2n(length-level)%w ->evaluate(Seq a(Seq b(Seq c(Yb0h d))),s)=(None,t) ->YcZT t.
Proof.
intros Fr Fk Delta Lv Kl B E;destruct(YpV _ _ _ _ E)as(u&A&T).
destruct(YpV _ _ _ _ T)as(v&B1&Rest);destruct(YpV _ _ _ _ Rest)as(z&C&Run).
assert(Keep:forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k H;cbn[framed]in H;apply Bool.andb_true_iff in H as[Fa H];apply Bool.andb_true_iff in H as[Fb Fc].
rewrite(Ybi k c Fc v z None C I),(Ybi k b Fb u v None B1 I);exact(Ybi k a Fa s u None A I). }
apply(YcZW d z t level length step);[unfold Ya;rewrite(Keep _ Fr);exact Lv|unfold Ya;rewrite(Keep _ Fk);exact Kl|exact(Delta z Keep)|exact B|exact Run].
Qed.
Lemma YcZa {F} (s t:state 64 F)level length step:Ya s(strlit "level")level ->Ya s(strlit "klen")length ->Ya s(strlit "pl")step ->w2n step<=w2n(length-level)%w ->evaluate(Yb0y,s)=(None,t) ->YcZT t.
Proof.
intros L K P B E;eapply YcZZ in E;[exact E|reflexivity|reflexivity| |exact L|exact K|exact B].
intros u Keep;cbn[eval];rewrite(Keep(strlit "pl")eq_refl);exact P.
Qed.
Theorem YcZb {F} (s t:state 64 F):evaluate(Yb0x,s)=(None,t) ->YcZT s ->YcZT t.
Proof.
intros E Old;let p:=eval hnf in Yb0x in change(evaluate(p,s)=(None,t))in E.
pose proof E as Test;rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
destruct(FLOOKUP(locals s)(strlit "level"))as[[[level]| | ]|]eqn:L;try discriminate Test;destruct(FLOOKUP(locals s)(strlit "klen"))as[[[len]| | ]|]eqn:K;try discriminate Test.
pose proof(Yb12 s _ _ level len L K)as Guard;destruct(bool_decide(level=len))eqn:Eq.
- rewrite(Yr8 _ _ _ _ Guard)in E;eapply YcZX;[|exact E|exact Old];reflexivity.
- rewrite(YnW _ _ _ _ Guard)in E;destruct(YdV _ _ _ _ _ _ E)as(idx&done0&Read&Body& ->).
apply YcZY;[reflexivity|].
eapply YcZZ in Body;[exact Body|reflexivity|reflexivity|intros;reflexivity|apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact K]|].
change(1<=w2n(len-level)%w);apply Yb1B;intro Same;apply Bool.not_true_iff_false in Eq;apply Eq,bool_decide_spec;exact Same.
Qed.
Theorem YcZc {F} (s t:state 64 F):code s=Yh ->evaluate(Yb0w,s)=(None,t) ->YcZT s ->YcZT t.
Proof.
intros Code E Pending.
destruct(YdV _ _ _ _ _ _ E)as(x&u&Read&B& ->).
destruct(Yb1O s 32 x Read)as(node&seg&Node&Seg& ->).
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(YdV _ _ _ _ _ _ B)as(y&v&Read2&Call& ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Len;rewrite(Yzj a node 40 sl y Na Len Read2)in Call.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
pose proof(YIk _ _ _ _ _ b v Call)as Clock.
destruct(Yhf _ _ _ _ _ _ _ Call)as(vs&pc&ls&rt&val&z&done0&Args&Look&Run&Tail& ->).
assert(S:Ya b(strlit "seg")seg)by(unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya b(strlit "sl")sl)by apply YaS.
destruct(Yb1P b vs seg sl S L Args)as(key&level&klen&K&Lv&Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")Yb0t pc ls rt)by(exists vs;auto).
destruct(Yb0u b z pc ls rt val seg sl key level klen Code S L K Lv Kl Site Run)as(w& -> &_&Bound).
set(after:=set_var(strlit "pl")(ValWord w)(set_locals(locals b)z))in*.
assert(Has:Ya after(strlit "pl")w/\ Ya after(strlit "sl")sl/\ Ya after(strlit "level")level).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as(Pl&Sl&Current).
assert(Length:Ya after(strlit "klen")klen)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kl).
apply YcZY;[reflexivity|apply YcZY;[reflexivity|apply YcZY;[reflexivity|]]].
pose proof(Yb12 after _ _ w sl Pl Sl)as Guard;destruct(bool_decide(w=sl))eqn:Eq.
- apply bool_decide_spec in Eq;subst w;rewrite(Yr8 _ _ _ _ Guard)in Tail.
exact(YcZa after done0 level klen sl Current Length Pl Bound Tail).
- rewrite(YnW _ _ _ _ Guard)in Tail;eapply YcZX;[|exact Tail|];[reflexivity|].
apply(YcZU s);[|exact Pending]. intros k H;change(List.In k[strlit "go";strlit "level";strlit "next_level";strlit "klen"])in H.
destruct H as[<-|[<-|[<-|[<-|[]]]]];unfold after,b,a;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Section Remaining.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition YcZd p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->YcZT s ->YcZT t.
Lemma YcZe p:forallb(fun k=>framed k p)cursor_keys=true ->YcZd p.
Proof. intros C s t _;exact(YcZX p s t C). Qed.
Lemma YcZf a b:YcZd a ->YcZd b ->YcZd(Seq a b).
Proof.
intros Left Right s t Site E Pre;destruct(YpV _ _ _ _ E)as(u&A&B).
eapply(Right u t);[eapply reached_child;[exact Site|eapply seq_right_run;exact A]|exact B|].
eapply(Left s u);[eapply reached_child;[exact Site|constructor]|exact A|exact Pre].
Qed.
Lemma YcZg g a b:YcZd a ->YcZd b ->YcZd(If g a b).
Proof.
intros Left Right s t Site E Pre;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run g a b s w G))as Child.
destruct(negb _)in*;[exact(Left s t Child E Pre)|exact(Right s t Child E Pre)].
Qed.
Lemma YcZh k sh e p:Yb0e cursor_keys k=true ->YcZd p ->YcZd(Dec k sh e p).
Proof.
intros Good Body s t Site E Pre;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Val;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Run;injection E as -> <-.
apply(YcZY k s z Good);eapply Body;[eapply reached_child;[exact Site|apply(dec_run k sh e p s v Val Sh)]|exact Run|].
apply(YcZU s);[exact(unshadowed cursor_keys k s s v(proj1(Bool.negb_true_iff _)Good))|exact Pre].
Qed.
Theorem YcZi:code start=Yh ->YcZd Yta.
Proof.
intros C;assert(X:YcZd Yb0w)by(intros s t Here;exact(YcZc s t(YP _ _ C _ _ Here))).
assert(Y:YcZd Yb0x)by(intros s t _;exact(YcZb s t)).
apply YcZg;[apply YcZe;reflexivity|apply YcZh;[reflexivity|]].
apply YcZf;[apply YcZe;reflexivity|apply YcZf;[apply YcZe;reflexivity|]].
apply YcZg;[apply YcZe;reflexivity|apply YcZg;assumption].
Qed.
End Remaining.
Lemma YcZj {F} (s t:state 64 F):YcZT s ->evaluate(Yb0l,s)=(None,t) ->inactive(strlit "go")t \/Yqu t "level"<=Yqu s "level".
Proof.
intros P E;rewrite evaluate_eqn in E;cbn[Yb0l evaluate_body eval]in E.
destruct(FLOOKUP(locals s)(strlit "next_level"))as[v|]eqn:V;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate].
destruct P as[H|H];[left;unfold inactive,Ya in*|right;unfold Yqu,YML,YuD in*;rewrite V in H];cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
Lemma YcZk {F} (s t:state 64 F):YcZT s ->evaluate(YZF,s)=(None,t) ->inactive(strlit "go")t \/Yqu t "level"<=Yqu s "level".
Proof.
intros P E;destruct(YpV _ _ _ _ E)as(u&A&T).
destruct(YpV _ _ _ _ T)as(v&B&T');destruct(YpV _ _ _ _ T')as(z&C&End).
assert(Keep:YA3 cursor_keys s z).
{ intros k H;change(List.In k[strlit "go";strlit "level";strlit "next_level";strlit "klen"])in H.
destruct H as[<-|[<-|[<-|[<-|[]]]]];repeat match goal with|Run:evaluate(?q,?st)=(None,?u)|- FLOOKUP(locals ?u)?key=_=>rewrite(Ybi key q ltac:(reflexivity)st u None Run I)end;reflexivity. }
destruct(YcZj z t(YcZU _ _ Keep P)End)as[H|H];[left;exact H|right].
rewrite(remaining_frame s z "level")in H;try exact H;apply Keep;cbn;tauto.
Qed.
Definition YcZl {F} root(start:state 64 F)p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/Yqu t "level"<=Yqu s "level".
Lemma YcZm {F} root(start:state 64 F)key sh e p:key<>strlit "go" ->key<>strlit "level" ->key<>strlit "klen" ->YcZl root start p ->YcZl root start(Dec key sh e p).
Proof.
intros G L K Body s t Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Val;[|discriminate];destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:T;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Site(dec_run key sh e p s v Val Shape))as R.
destruct(Body _ _ R T)as[H|H];[left;exact(YaEr _ _ s z G H)|right].
change(Yqu(YcQ s z key)"level"<=Yqu s "level").
rewrite(remaining_frame z(YcQ s z key) "level")by(apply Yb0c;assumption).
rewrite(remaining_frame s(set_var key v s) "level")in H;try exact H;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YcZn {F} root(start:state 64 F):
(forall s t,reached root start Yta s ->evaluate(Yta,s)=(None,t) ->YcZT s ->YcZT t) ->YcZl root start Yec.
Proof.
intro Choice;repeat(apply YcZm;[discriminate|discriminate|discriminate|]).
intros s t Site E;destruct(YpV _ _ _ _ E)as(u&Reset&T).
destruct(YpV _ _ _ _ T)as(v&Select&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as R.
assert(Here:reached root start Yta u)by(eapply reached_child;[exact R|apply seq_left_run]).
assert(Old:inactive(strlit "go")u).
{ rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as<-|discriminate].
unfold inactive,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YcZk v t(Choice _ _ Here Select(or_introl Old))End)as[H|H];[left;exact H|right].
rewrite(remaining_frame u v "level"),(remaining_frame s u "level")in H;try exact H;match goal with|- FLOOKUP(locals ?b)?name=FLOOKUP(locals ?a)?name=>match goal with Run:evaluate(?p,a)=(None,b)|-_=>exact(Ybi name p eq_refl a b None Run I)end end.
Qed.
End QaQr.
Module QaQs.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QaKu QaKv QlR QaO Qa6S Qlf QaFt QaFs QaFo QaKY QaLY QaQo QaQp QaQn QGO Qds Qa2 QaQr Qa6L QlV Qdf.
Import lemmas.
Lemma YcZo {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb1d s ->Yqu s "level"<=YML s "klen".
Proof.
intros M B At;destruct insert_loop_sites as(_&_&Route).
destruct(YeG _ _ _ _ _ _ Route(proj1 M)At)as(entry&Site&p1&x& [= <-] &D1&p2&y& [= <-] &D2&p3&z& [= <-] &D3&_& <-).
destruct(YcZL start entry M B Site)as((key&len&floor&K&L&Lv&Slice&Cap) &ptr&size&P&V).
destruct(YcZQ start entry M Site)as(node&Nd).
inversion D1;subst;inversion D2;subst;inversion D3;subst.
repeat match goal with H:eval _(panLang.Const _)=Some _|- _=>injection H as<- end.
unfold Yqu,YML,YuD;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,Lv.
change(w2n((n2w(w2n len):word 64)-n2w 0)%w<=w2n len);rewrite n2w_w2n,WORD_SUB_RZERO;lia.
Qed.
Theorem YcZp {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Ye3 Yec)s ->inactive(strlit "go")s \/Yqu s "level"<=YML s "klen".
Proof.
intros M B Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D&P) &Sites&Route).
destruct(Yf2 _ _ _ D P QG.entry_call start s(While Ye3 Yec) (proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s;right;exact(YcZo start before M B At).
- inversion Edge;subst.
assert(Run:evaluate(Yec,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YEu Yec eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(YaE _ _ _ _ At)as Clock.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as[Off|Input].
+exfalso;assert(Z:eval before Ye3=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Ye3 Yyf eval];rewrite Off;reflexivity).
match goal with G:eval before _=Some(ValWord _) |- _=>rewrite Z in G;injection G as<-;contradiction end.
+assert(SiteRow:reached QG.entry_call start Yec(dec_clock before)).
{ eapply reached_child;[exact At|eapply while_body_run;eassumption]. }
destruct(YcZn QG.entry_call start(YcZi _ _(proj1 M))_ _ SiteRow Run)as[Off|Bound];[left;exact Off|right].
change(Yqu s "level"<=Yqu before "level")in Bound.
assert(K:YML s "klen"=YML before "klen").
{ unfold YML,YuD;rewrite(Ybi(strlit "klen")Yec eq_refl _ _ _ Run I);reflexivity. }
lia.
Qed.
Theorem YcZq {F}(start s:state 64 F)level len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Ye3 Yec)s ->Ya s(strlit "go")(n2w 1) ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->w2n level<=w2n len.
Proof.
intros M B Site Go L K;destruct(YcZp start s M B Site)as[Off|Bound].
- unfold inactive,Ya in Off,Go;rewrite Go in Off;discriminate.
- unfold Yqu,YML,YuD in Bound;rewrite L,K in Bound;cbn[ValWord]in Bound;rewrite ?K in Bound;change(w2n((n2w(w2n len):word 64)-level)%w<=w2n len)in Bound;rewrite n2w_w2n in Bound.
pose proof(WORD_SUB_SUB2 len level)as E;apply(f_equal w2n)in E;rewrite word_sub_w2n in E by(apply WORD_LS;exact Bound);lia.
Qed.
End QaQs.
Module QaQt.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QaKu QaKv QlR QaO Qa6S Qlf QaFt QaFs QaFo QaKY QaQo QaQp QaQn QGO Qds Qa2 QaQq Qpx QaLY QaQs.
Lemma YcZr {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb1d s ->YI7 s(strlit "level")=Some One.
Proof.
intros M B At;destruct insert_loop_sites as(_&_&Route).
destruct(YeG _ _ _ _ _ _ Route(proj1 M)At)as(entry&Site&p1&x& [= <-] &D1&p2&y& [= <-] &D2&p3&z& [= <-] &D3&_& <-).
destruct(YcZL start entry M B Site)as((key&len&floor&K&L&Lv&Slice&Cap) &ptr&size&P&V).
destruct(YcZQ start entry M Site)as(node&Nd).
inversion D1;subst;inversion D2;subst;inversion D3;subst.
repeat match goal with H:eval _(panLang.Const _)=Some _|- _=>injection H as<- end.
unfold YI7;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lv;reflexivity.
Qed.
Theorem YcZs {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Ye3 Yec)s ->YI7 s(strlit "level")=Some One.
Proof.
intros M B Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D&P) &Sites&Route).
destruct(Yf2 _ _ _ D P QG.entry_call start s(While Ye3 Yec) (proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s;exact(YcZr start before M B At).
- inversion Edge;subst.
assert(Run:evaluate(Yec,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YEu Yec eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(YaE _ _ _ _ At)as Clock.
rewrite(YbFR(strlit "level")Yec eq_refl _ _ None Run I).
exact(IH(clock start-clock before)ltac:(lia)before At eq_refl).
Qed.
Theorem YcZt {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Ye3 Yec)s ->Ya s(strlit "go")(n2w 1) ->YcJG s.
Proof.
intros M B At Go;destruct(YcZS start s M B At)as[Off|(key&len&floor&ptr&size&Cur&K&Kl&P&V&Slice&Cap)].
- unfold inactive,Ya in Off,Go;rewrite Go in Off;discriminate.
- pose proof(YcZs start s M B At)as Shape;unfold YI7 in Shape.
destruct(FLOOKUP(locals s)(strlit "level"))as[v|]eqn:L;[|discriminate];injection Shape as Sh.
destruct(Yfh v Sh)as[level ->]. exists key,len,level,floor,ptr,size.
exact(conj K(conj L(conj Kl(conj P(conj V(conj Slice(YcZq start s level len M B At Go L Kl))))))).
Qed.
End QaQt.
Module QaQu.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY QaMH QaL2 QaMM Qyk QaMN QsA Qw0 QaMO QaM7 QPV Qfv QNp Qqo QaM6 QaMP QaLz QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Qa6S Qds Qua QaY Qfu QZo QaLS QaMQ QcE Qai.
Definition YcZu {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds node key len ptr size,reached QG.entry_call start(While Ye3 Yec)s ->Ya s(strlit "node")node ->Ya s(strlit "result")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->Yd3 s h hp live kinds ->live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->Ye2 s h hp live kinds key len ->Ynx s key len(n2w 0)ptr size ->YcA s hdr ->evaluate(While Ye3 Yec,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "result")r/\path_returned_root t h r/\YcA t hdr.
Theorem YcZv {F}(start s t:state 64 F)h hp live kinds node key len ptr size ret hdr lower:YcZu start h hdr lower ->reached QG.entry_call start(Yi guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->Yd3 s h hp live kinds ->live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->Ye2 s h hp live kinds key len ->Ynx s key len(n2w 0)ptr size ->YcA s hdr ->evaluate(Yi guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcA t hdr.
Proof.
intros Body At Nd Pool In Nz Kind Buf Keys Table Run Time;rewrite insertion_prologue_checked in Run,At;unfold Yb1f,Yb1e in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1d in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Ye3 Yec,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfT(While Ye3 Yec)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:Ynx entry key len(n2w 0)ptr size)by(unfold entry,Ynx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;cbn[YcQ set_locals clock]in Time.
destruct(Body entry u hp live kinds node key len ptr size Site N eq_refl eq_refl eq_refl Pool In Nz Kind Buf Args Table Loop ltac:(lia))as(r&R&Ready&Tab).
destruct(Yl7 u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QaQu.
Module QaQv.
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
Import Qa7U Qng QaPU Qyk Qir QcJ Qay Qlk QaMH QaPX QaPY QaQC QaQU QaQB Qlb QaQl QaQj Qa6H QaFm QaFo Qah QcD.
Theorem YcZw(track:bool) {F}(s t:state 64 F)h hp live kinds hdr slot r:code s=Yh ->Yd3 s h hp live kinds ->(Ym3 track)s hdr ->w2n hdr<=w2n h ->Y98 live kinds slot ->YgI live r ->Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->evaluate(YZF,s)=(None,t) ->Yd3 t h hp live kinds/\(Ym3 track)t hdr/\(forall k l,Ye2 s h hp live kinds k l ->Ye2 t h hp live kinds k l) /\
(forall root,Ya s(strlit "result")root ->Ya t(strlit "result")root) /\
memory t slot=panSem.Word r/\(forall a,a<>slot ->memory t a=memory s a) /\
forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next/\Ya t(strlit "node")child.
Proof.
intros C P T Low Slot V S R E;rewrite insertion_tail_shape in E;destruct(Ya3 _ _ _ _ E)as(u&Put&Rotate).
destruct((YcZG track)s u h hp live kinds hdr slot r P T Low Slot V S R Put)as(Pu&Tu&Bu&Loc&_&Cell&Away).
pose proof(Yf7 no_reads(@Yhb F)Ybtk eq_refl u t None ltac:(rewrite(evaluate_code_invariant _ _ _ _ Put);exact C)Rotate)as Obs.
pose proof(f_equal fst Obs:memory t=memory u)as Mem;pose proof(f_equal snd Obs:globals t=globals u)as Gl.
pose proof(evaluate_invariants _ _ _ _ Rotate)as(D&_&BE&_);destruct(YVR u t h hp live kinds Mem Gl D BE)as(Pt&Bt).
split;[exact(Pt Pu)|split;[apply((YcVF track)u t hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[intros k l Buf;exact(Bt _ _(Bu _ _ Buf))|split]]].
- intros root Old;unfold Ya;rewrite(Ybi(strlit "result")Ybtk eq_refl _ _ _ Rotate I),Loc;exact Old.
- rewrite Mem;split;[exact Cell|split;[exact Away|]];intros next child Ns Nc;apply(Ybtt u t next child);[unfold Ya;rewrite Loc;exact Ns|unfold Ya;rewrite Loc;exact Nc|exact Rotate].
Qed.
Definition YcZx {F} := @YcZw true F.
End QaQv.
Module QaQw.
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
Import QNK QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaL2 QaMM Qyk QaMN QsA QaMO QaM7 QPV Qfv Qa6G QNp Qqo QaM6 QaP6 QaOo QcE QaMP QaQh Qw0 Qa6K QDV QaQl QaLZ QaFq.
Lemma YcZy live kinds a:Y98 live kinds a ->YcHy kinds live a.
Proof. intros(n&In& [(K& ->)|(K&i&Small& ->)]);exists n;split;[exact In|right;rewrite K;reflexivity|exact In|right;rewrite K;exists i;auto]. Qed.
Theorem YcZz(track:bool) {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->reached QG.entry_call start Yta s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ye2 s h hp live kinds key len ->Ynx s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(Yta,s)=(None,t) ->Ya t(strlit "go")(n2w 1) ->forall a,Y98 live kinds a ->memory t a=memory s a.
Proof.
intros M At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 3)in Tag;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yta in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(YnW _ _ _ _ G)in E;destruct(Yyq _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 3)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yzj s node 0(n2w 3)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya3 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 3))by reflexivity.
destruct(YcGJ en x(n2w 3)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya3 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y59;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcWE track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcL7 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 3))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 3)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)Ku)as T2.
rewrite(YnW _ _ _ _ T1),(YnW _ _ _ _ T2)in Choice.
assert(Args:Ynx u key len level ptr size)by(unfold Ynx,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct((YcZB track)u z h hp live kinds hdr node key len level ptr size Cu Post Tu Low In Kind(KeepBuf _ _ Buf)Nu Args Bound Off Choice)as(Pz&Tz&Bz&R&Arm).
intros On a Slot;destruct Arm as[(Done&_)|(i&Small&Active&NextS&NextN&Valid&Mem)].
- assert(ExitOff:Ya(YcQ s z(strlit "k"))(strlit "go")(n2w 0))by(apply YcI;[discriminate|exact Done]);unfold Ya in ExitOff,On;pose proof(eq_trans(eq_sym ExitOff)On)as Bad;discriminate Bad.
- change(memory z a=memory s a);rewrite Mem.
destruct(Ybi3 en u node C Ne W)as(_&Away).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(YcJH(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(YcZy _ _ _ Slot))as Out.
apply Away;unfold Ybu4 in Out;tauto.
Qed.
End QaQw.
Module QaQx.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QPV QaLY QaLX QaQi QaQj QaMP QcE QaMH QPG Qzl Qw0 QaQv QaQl QaQw.
Theorem Yca0(track:bool) {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:mapped start ->reached QG.entry_call start Yec s ->Yd3 s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->Y98 live kinds oldslot ->memory s oldslot=Word node ->Ye2 s h hp live kinds key len ->Ynx s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(Yec,s)=(None,t) ->Yd3 t h hp live kinds/\(Ym3 track)t hdr/\Ye2 t h hp live kinds key len/\Ya t(strlit "result")root/\
(Ya t(strlit "go")(n2w 0) \/exists i,i<16/\let slot:=slot_address node i in let child:=theWord(memory t slot)in
Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")slot/\Ya t(strlit "node")child/\YgI live child).
Proof.
intros M At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(Yyq _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya3 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya3 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcY _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Ynx en key len level ptr size)by(unfold en,Ynx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((YcZC track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz&Tz&Bz&R&Action).
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybi(strlit "slot")Yta eq_refl _ _ _ Choice I)|rewrite(Ybi(strlit "result")Yta eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YP _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct((YcZw track)z fin h hp live kinds hdr oldslot node C Pz Tz Low Parent(or_intror In)(proj1 Sz)R Tail)as(Pf&Tf&Bf&Result&Cell&Away&Select).
split;[exact Pf|split;[exact Tf|split;[exact(Bf _ _(Bz _ _ Buf))|split;[repeat(apply YcI;[discriminate|]);exact(Result _(proj2 Sz))|]]]].
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybi(strlit "go")YZF eq_refl _ _ _ Tail I);exact H).
destruct Action as[Done|(i&Small&On&S&Ch&Valid)].
- left;repeat(apply YcI;[discriminate|]);exact(Go _ Done).
- assert(Before:memory z oldslot=Word node).
{ rewrite((YcZz track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice On oldslot Parent);exact Old. }
assert(Mem:forall a,memory fin a=memory z a)by(intros a;destruct(decide(a=oldslot))as[->|Other];[rewrite Cell,Before;reflexivity|exact(Away _ Other)]).
destruct(Select _ _ S Ch)as(Sf&Cf);right;exists i;split;[exact Small|];cbv zeta.
change(memory _)with(memory fin);rewrite Mem;split;[repeat(apply YcI;[discriminate|]);exact(Go _ On)|split;[repeat(apply YcI;[discriminate|]);exact Sf|split;[repeat(apply YcI;[discriminate|]);exact Cf|exact Valid]]].
Qed.
Definition Yca1 {F} := @Yca0 true F.
End QaQx.
Module QaQy.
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
Import QaLY QaQk QaQl QaMP QPG QcE QaQt QaQu Qw0 Q6q Qzl.
Definition Yca2 {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds root slot child key len level ptr size,reached QG.entry_call start(While Ye3 Yec)s ->Ya s(strlit "go")(n2w 1) ->Ya s(strlit "result")root ->Ya s(strlit "slot")slot ->Ya s(strlit "node")child ->memory s slot=Word child ->Yd3 s h hp live kinds ->YcA s hdr ->live root ->YgI live child ->Y98 live kinds slot ->Ye2 s h hp live kinds key len ->Ynx s key len level ptr size ->w2n level<=w2n len ->evaluate(While Ye3 Yec,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "result")r/\path_returned_root t h r/\YcA t hdr.
Theorem Yca3 {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->Yca2 start h hdr lower ->reached QG.entry_call start(While Ye3 Yec)s ->Ya s(strlit "go")(n2w 1) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "node")node ->Yd3 s h hp live kinds ->YcA s hdr ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ye2 s h hp live kinds key len ->Ynx s key len level ptr size ->w2n level<=w2n len ->evaluate(While Ye3 Yec,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "result")r/\path_returned_root t h r/\YcA t hdr.
Proof.
intros M B Low Later At Go Slot N Pool Table In Kind Nz Buf Keys Bound E Time.
assert(G:eval s Ye3=Some(ValWord(n2w 1)))by(cbn[Ye3 Yyf eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yec,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfT Yec eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yec(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YcZF start(dec_clock s)u h hp live kinds hdr node key len level ptr size M Site Pool In Kind Nz N Slot Buf Keys Bound Low Table Row)as(P&T&KeyB&Result&Act).
destruct Act as[Off|(i&Small&On&Sl&Nd&Ch)].
+assert(Stop:eval u Ye3=Some(ValWord(n2w 0)))by(cbn[Ye3 Yyf eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists node;split;[exact Result|split;[apply Y59;exists hp,live,kinds;exact(conj P(or_intror In))|exact T]].
+assert(Next:reached QG.entry_call start(While Ye3 Yec)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcZt start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Yec=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybi name Yec Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
set(slot:=slot_address node i)in*;set(child:=theWord(memory u slot))in*.
apply(Later u t hp live kinds node slot child k l lev v n Next On Result Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact In|exact Ch|exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
Qed.
End QaQy.
Module QaQz.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QZo QaLv Q6q QaLx QC6.
Import asm.
Import QaLy Qzl QaPO QaPW QaMF QaM9 QPG QcE.
Theorem Yca4 {F}(start s t:state 64 F)h hp live kinds hdr key len level dst:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcK6)s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds key len ->w2n hdr<=w2n h ->YcA s hdr ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<=w2n len ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcK6,s)=(None,t) ->Ya t dst hp/\YGD s t h hp live kinds hp leaf_block/\YcA t hdr.
Proof.
intros M B Site Pool Buffer Low Table K L Lv Bound E;destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YET;exact E]]]. }
unfold YcK6 in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
destruct(FLOOKUP(locals s)(strlit "vptr"))as[ptr|],(FLOOKUP(locals s)(strlit "vlen"))as[size|];try discriminate Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ptr;size]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Site),D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
repeat match goal with S:One=shape_of ?val|- _=>let w:=fresh "word" in destruct(Yfh val(eq_sym S))as(w& ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w/\Ya entry(strlit "nlen")(len-level)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Sc(strlit "vptr")ltac:(cbn;tauto))as(p&Pt);destruct(Sc(strlit "vlen")ltac:(cbn;tauto))as(l&Vl).
pose proof(YcKm s h hp live kinds key len level Buffer Bound)as Suffix.
destruct(YcXD start entry z h hp live kinds hdr(key+level)%w(len-level)%w p l v M B At Pool Suffix Low Table(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(R&_&Tab&_).
destruct(YcKW start entry z h hp live kinds(key+level)%w(len-level)%w p l v M B At Pool Suffix(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_&Pz&Bz).
subst v;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[eapply YcXQ;[exact Pool|exact Pz|exact Bz]|exact Tab]].
Qed.
End QaQz.
Module QaR0.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QPV QaLY QaLX QaQi QaQj QaMP QcE QaMH QPG Qzl Qw0 QaQv QaQl QaQw QaQz QaPW QaLy Q6q.
Lemma Yca5(live more:word 64->Prop)(kinds ks:word 64->trie_block_kind)slot:
(forall n,live n ->more n/\ks n=kinds n) ->Y98 live kinds slot ->Y98 more ks slot.
Proof. intros Grow(n&In&Cases);destruct(Grow n In)as(M&K);exists n;rewrite K;auto. Qed.
Theorem Yca6 {F}(start s t:state 64 F)h hp live kinds hdr root slot key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yec s ->Yd3 s h hp live kinds ->live root ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Y98 live kinds slot ->Ye2 s h hp live kinds key len ->Ynx s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yec,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\path_returned_root t h root/\YcA t hdr.
Proof.
intros M Base At Pool In Node Slot Root Parent Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in
destruct(Yyq _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya3 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya3 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcY _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Ynx en key len level ptr size)by(unfold en,Ynx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yr8 _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ en _ Test))as Leaf.
destruct Args as(K&Len&Lv&_).
destruct(Yca4 start en z h hp live kinds hdr key len level(strlit "r")M Base Leaf Pool Buf Low Table K Len Lv Bound Choice)as(R& (nh&more&ks&Pz&Fresh&_&Grow&_) &Tz).
assert(Kept:forall k w,framed k(panLang.Call(Some(Some(Local,strlit "r"),None))(strlit "node_new_leaf")YcK6)=true ->Ya en k w ->Ya z k w).
{ intros k w Fr H;unfold Ya;rewrite(Ybi k _ Fr _ _ _ Choice I);exact H. }
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Kept;[reflexivity|]|split;apply Kept;[reflexivity| |reflexivity|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YP _ _(proj1 M)_ _ Leaf)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(YcZx z fin h nh more ks hdr slot hp C Pz Tz Low(Yca5 _ _ _ _ _ Grow Parent)(or_intror Fresh)Sl R Tail)as(Pf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybi(strlit "go")YZF eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply YcI;[discriminate|]);exact Done|split;[repeat(apply YcI;[discriminate|]);exact(Result _ Rs)|split;[apply Y59;exists nh,more,ks;exact(conj Pf(or_intror(proj1(Grow root In))))|exact Tf]]].
Qed.
End QaR0.
