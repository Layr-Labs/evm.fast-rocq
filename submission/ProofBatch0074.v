From Candidate Require Import ProofBatch0064 ProofBatch0072 ProofBatch0038 ProofBatch0034 ProofBatch0023 ProofBatch0041 ProofBatch0052 ProofBatch0032 ProofBatch0029 ProofBatch0021 ProofBatch0000 ProofBatch0022 ProofBatch0004 ProofBatch0047 ProofBatch0054 ProofBatch0059 ProofBatch0007 ProofBatch0002 ProofBatch0006 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0011 ProofBatch0003 ProofBatch0013 ProofBatch0056 ProofBatch0057 ProofBatch0037 ProofBatch0035 ProofBatch0036 ProofBatch0025 ProofBatch0024 ProofBatch0008 ProofBatch0012 ProofBatch0010 ProofBatch0045 ProofBatch0058 ProofBatch0005 ProofBatch0060 ProofBatch0039 ProofBatch0068 ProofBatch0040 ProofBatch0046 ProofBatch0042 ProofBatch0009 ProofBatch0020 ProofBatch0053 ProofBatch0001 ProofBatch0026 ProofBatch0049 ProofBatch0030 ProofBatch0043 ProofBatch0069 ProofBatch0051 ProofBatch0070 ProofBatch0062 ProofBatch0044 ProofBatch0028 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0065 ProofBatch0073 ProofBatch0061 ProofBatch0063 ProofBatch0071 ProofBatch0019 ProofBatch0067.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.
Module QazL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qaq.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ Qaq QU QiN Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab Qat QQy QEH QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY.
Local Opaque Yi guestAst evaluate.
Definition YeYR:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");Const(n2w 24)]).
Lemma YeYS {F}(s:state 64 F)e w:eval s(Cmp NotEqual e(Const(n2w 0)))=Some(ValWord w) ->w<>n2w 0 ->exists w1,eval s e=Some(ValWord w1) /\w1<>n2w 0.
Proof.
intros G N;cbn[eval]in G;destruct(eval s e)as[[[w1]| |]|];try discriminate G.
cbn in G;injection G as G;exists w1;split;[reflexivity|].
intro E;subst w1;apply N;rewrite<-G;unfold word_cmp;cbn;reflexivity.
Qed.
Lemma YeYT {F}(s:state 64 F)q u:lreach panLang.Skip s q u ->q=panLang.Skip.
Proof. induction 1 as[|p s0 q0 u0 R IH C];[reflexivity|subst p;inversion C]. Qed.
  Lemma YeYU {F}(en u:state 64 F)q f args:lreach(Yh guestFn_frame_epilogue)en q u ->YJ q f args ->u=en/\f=strlit "state_restore" /\args=[YeYR] /\ exists flag,eval en(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 160)]))=Some(ValWord flag) /\flag<>n2w 0.
Proof.
intros L Hc;cbn[Yh guestFn_frame_epilogue body]in L.
apply YdW in L;destruct L as[[E0 _]|[L|(m&_&L)]].
- rewrite E0 in Hc;cbn[YJ]in Hc;destruct Hc.
- apply YEw in L;destruct L as[[E0 _]|(w&G&L)];[rewrite E0 in Hc;cbn[YJ]in Hc;destruct Hc|].
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
+destruct(call_leaf _ _ _ _ _ L)as(-> & ->);cbn[YJ]in Hc;destruct Hc as(<- & <-).
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
apply(YeYS _ _ w G);intro E;subst w;rewrite bool_decide_eq_true_2 in B by reflexivity;discriminate B.
+apply YeYT in L;subst q;cbn[YJ]in Hc;destruct Hc.
- apply YeXL in L;subst q;cbn[YJ]in Hc;destruct Hc.
Qed.
  Lemma YeYV {F}(u:state 64 F)b ls rt:code u=Yi ->QJ.entry_call u(strlit "state_restore")[YeYR]b ls rt ->exists w,eval u YeYR=Some(ValWord w) /\b=Yh guestFn_state_restore/\ Ya(set_locals ls(dec_clock u))(strlit "snap")w/\Yj(set_locals ls(dec_clock u))=Yj u.
Proof.
intros C(vs&Args&Lk&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval u YeYR)as[v|]eqn:A;[|discriminate Args];cbn in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite C,Fn in Lk;destruct(_&&_)%bool eqn:Lc in Lk;[injection Lk as<- <- _|discriminate Lk].
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct v as[[w]| |];cbn in Sh;try discriminate Sh.
exists w;split;[reflexivity|split;[reflexivity|split;[|reflexivity]]].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
  End QazL.
Module QBm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QaJ Qx2 QiN QaE Qbe QbX QjJ Qkm Qe0 QC5 Qaa Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab Qat QQy QaJ QRo QQ4.
Import QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu Qyg QaT QUe QDW QO7 Qve QUx QGH QKe QHX QjJ QCJ QRY QnT QazL QUy QTn QSM QN8 Qks QLU Qau Qx2 Qaa Qby.
Local Opaque Yi guestAst evaluate.
  Definition Ysf {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:=exists rn prior L,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=YbQ/\ YRD x tx floor log kbuf address prior(w2n rn) /\ Yuc x log(w2n rn)(Yx1 x tx address prior) /\ Yak x bs pl rows n bo arr tx log builder msg fence first/\YvC x tx log/\ Yv0 x bs pl rows n bo arr tx log builder msg fence first L/\ (forall p,YgF prior p ->exists q,List.In q L/\Yo q=p).
Lemma Y8G {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:Yj y=Yj x ->Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->Ysf y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros Fr(rn&prior&L&N&Cap&D&T&R&O&E&Cv).
exists rn,prior,L;refine(conj _(conj Cap(conj _(conj _(conj _(conj _(conj _ Cv))))))).
- rewrite<-N;exact(f_equal(fun z=>FLOOKUP(globals z)journal_key)Fr).
- exact(YeL0 x y _ _ _ _ _ _ _ Fr D).
- change(Yuc(Yj y)log(w2n rn)(Yx1(Yj y)tx address prior));rewrite Fr;exact T.
- exact(YeXY x y _ _ _ _ _ _ _ _ _ _ _ _ R Fr).
- exact(YeXr x y _ _ Fr O).
- exact(YeXs x y _ _ _ _ _ _ _ _ _ _ _ _ L Fr E).
Qed.
  Lemma YeYW {F}(x y:state 64 F)(log tx hp i:word 64)off:w2n i<YbQ ->w2n log+YP<=w2n tx ->w2n tx<w2n hp ->off+8<=32 -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Yl y(YhU log i)off=Yl x(YhU log i)off.
Proof.
intros I After Below O Keep;assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YzS log i I Fit)as(Ps&Es);unfold Yl;apply Keep;rewrite Yq by lia;lia.
Qed.
Lemma YeYX {F}(x y:state 64 F)(log tx hp stop:word 64)c r:Ymi x log c hp r ->c<=YbQ ->w2n log+YP<=w2n tx ->w2n tx<w2n hp ->w2n hp<=w2n stop -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Ymi y log c stop r.
Proof.
intros K Cap After Below Grow Keep i I C0.
rewrite(YeYW x y log tx hp i 0 ltac:(lia)After Below ltac:(lia)Keep)in C0.
destruct(K i I C0)as(key&K8&st&A1&A2&B1&B2&Sep).
exists key;split;[rewrite(YeYW x y log tx hp i 8 ltac:(lia)After Below ltac:(lia)Keep);exact K8|].
exists st;refine(conj A1(conj A2(conj B1(conj _ Sep))));lia.
Qed.
  Theorem YeYY {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first:Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->table_heap_frame x y hp stop ->FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysf y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros(rn&prior&L&N&Cap&D&T&R&O&E&Cv)[H Pt Al Span Bs Ts Dom Byt Keep]Kj Kl Kc Before After.
pose proof R as(hq&old&fresh&warm&Hq&_&_&_&TxF&FM&MF&FH&_).
pose proof(Ydo x hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(YeYP x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(Ry&Ey).
assert(Ny:FLOOKUP(globals y)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
pose proof(YeYQ x y bs pl rows n bo arr tx log builder msg fence first hp stop rn R O H Pt(proj1 Span)N Ny Cap Before After Dom Byt Keep)as Oy.
exists rn,prior,L;refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Ydo x hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro&_&Rws&_).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+apply(YeJb x y tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
*intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Ts|exact Kl|exact Kc].
*intros b n0 a Rg Cw;apply Keep;unfold YD in Cw;destruct Rg as[(-> & ->)|[Seg|(r&Ir&Seg)]].
-- lia.
-- pose proof(Yjz x hp outer b n0 Tro Seg);lia.
-- pose proof(Yjz x hp r b n0(proj1(Rws r Ir))Seg);lia.
+intros i I C0 C16.
rewrite(YeYW x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C0.
rewrite(YeYW x y log tx hp i 16 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C16.
destruct(Ptr i I C0 C16)as(ptr&P24&Rp);exists ptr;split;[|exact Rp].
rewrite(YeYW x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep);exact P24.
+exact(YeYX x y log tx hp stop _ outer Keys Cap After ltac:(lia)(proj1 Span)Keep).
+intros r Ir;destruct(Inner r Ir)as(Lo&Rk);split;[exact Lo|exact(YeYX x y log tx hp stop _ r Rk Cap After ltac:(lia)(proj1 Span)Keep)].
- intros i I;destruct(T i I)as(tab&key&o&W0&W8&W24&Kn).
exists tab,key,o;rewrite(YeYW x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(YeYW x y log tx hp i 8 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(YeYW x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
unfold Yl in*;rewrite Keep;[exact Gc|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
  End QBm.
Module QazM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qab QT Qgk.
Open Scope N_scope.
Import Parameters.
Import QjJ.
Lemma YeYZ {F} g p(s s1 t:state 64 F)wv r:eval s g=Some(ValWord wv) ->wv<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,s1) -> (r=None \/r=Some panSem.Continue) ->witer g p s1 t ->witer g p s t.
Proof.
intros G N C E R W;induction W as[|w wv' r' u W IH G' N' C' E' R'].
- exact(wi1 g p s s wv r s1(wi0 g p s)G N C E R).
- exact(wi1 g p s w wv' r' u IH G' N' C' E' R').
Qed.
Lemma while_exit {F} g p(s t:state 64 F):(forall(x y:state 64 F),evaluate(p,x)<>(Some panSem.Break,y)) ->evaluate(While g p,s)=(None,t) ->witer g p s t/\eval t g=Some(ValWord(n2w 0)).
Proof.
intros NB;remember(clock s)as c eqn:Ec;revert s t Ec;induction c as[c IH]using(well_founded_induction N.lt_wf_0);intros s t Ec Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[wv]| |]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(wv=n2w 0)))eqn:B.
- destruct(clock s=?0)eqn:Cz;[discriminate Run|].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s))as[r s1]eqn:E.
assert(N:wv<>n2w 0)by(intro Z;assert(T:bool_decide(wv=n2w 0)=true)by(apply bool_decide_spec;exact Z);rewrite T in B;discriminate B).
apply N.eqb_neq in Cz.
assert(Lt:clock s1<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as K;cbn[dec_clock clock]in K|-*;unfold dec_clock in K;cbn in K;lia).
destruct r as[res|].
+destruct res;try discriminate Run;[exfalso;exact(NB _ _ E)|].
destruct(IH(clock s1)ltac:(lia)s1 t eq_refl Run)as(W&Z);split;[|exact Z].
exact(YeYZ g p s s1 t wv _ G N Cz E(or_intror eq_refl)W).
+destruct(IH(clock s1)ltac:(lia)s1 t eq_refl Run)as(W&Z);split;[|exact Z].
exact(YeYZ g p s s1 t wv _ G N Cz E(or_introl eq_refl)W).
- injection Run as<-;split;[apply wi0|].
destruct(bool_decide(wv=n2w 0))eqn:B2;[apply bool_decide_spec in B2;subst wv;exact G|discriminate B].
Qed.
Import Qf0.
Lemma YeYa {F} g p(s t:state 64 F)r:(forall(x y:state 64 F)r0,evaluate(p,x)=(r0,y) ->YaBY r0) ->evaluate(While g p,s)=(r,t) ->YaBY r.
Proof.
intros Ok;remember(clock s)as c eqn:Ec;revert s t r Ec;induction c as[c IH]using(well_founded_induction N.lt_wf_0);intros s t r Ec Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[wv]| |]|];try(injection Run as<- _;exact Logic.I).
destruct(negb _);[|injection Run as<- _;exact Logic.I].
destruct(clock s=?0)eqn:Cz;[injection Run as<- _;exact Logic.I|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(p,dec_clock s))as[r0 s1]eqn:E.
apply N.eqb_neq in Cz.
assert(Lt:clock s1<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as K;unfold dec_clock in K;cbn in K;lia).
pose proof(Ok _ _ _ E)as O.
destruct r0 as[res|];[destruct res;cbn in O;try contradiction O;injection Run as<- _;exact Logic.I|exact(IH(clock s1)ltac:(lia)s1 t r eq_refl Run)].
Qed.
End QazM.
Module QUD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qak.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QaA QLE QbX QcL QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QU Qx2 QiN Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf QaA Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab Qat QQy QEH QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA Qx2 QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QazL QazM QnT QaA QcL Qdz.
Local Opaque Yi guestAst evaluate.
Lemma restore_shape:Yh guestFn_state_restore=Seq YAu(panLang.Return(Const(n2w 0))).
Proof. vm_compute;reflexivity. Qed.
  Lemma Y6t {F}(e z:state 64 F)ret:evaluate(Yh guestFn_state_restore,e)=(Some(panSem.Return ret),z) ->exists w,witer journal_guard journal_body e w/\eval w journal_guard=Some(ValWord(n2w 0)) /\z=empty_locals w.
Proof.
rewrite restore_shape;intros Run.
destruct(YdO _ _ _ _ _(fun x y v H=>YeYa journal_guard journal_body x y _(YiM journal_body eq_refl)H)Run)as(w&L&R).
destruct(while_exit journal_guard journal_body e w(fun x y H=>YiM journal_body eq_refl x y _ H)L)as(W&G).
exists w;split;[exact W|split;[exact G|]].
rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;destruct(_<=?_)in R;[injection R as _<-;reflexivity|discriminate R].
Qed.
  Theorem Y9Y {F}(mid ep:state 64 F):code mid=Yi ->evaluate(epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid \/exists e w sw,Yj e=Yj mid/\Ya e(strlit "snap")sw/\ eval(set_locals(locals e)mid)YeYR=Some(ValWord sw) /\ witer journal_guard journal_body e w/\eval w journal_guard=Some(ValWord(n2w 0)) /\Yj ep=Yj w.
Proof.
intros C Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock mid))in*.
cbv[Yh guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(YdO _ _ _ _ _(fun x y v H=>YiM p eq_refl x y _ H)Body)as(m&Choose&End)end.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- right;destruct(YbP _ _ _ _ _ Choose Logic.I)as(vs2&b2&ls2&rt2&rv2&z2&Args&L2&Body2&_& ->).
cbn[extra.OPT_MMAP]in Args;match type of Args with context[eval en ?a]=>destruct(eval en a)as[v|]eqn:A end;[|discriminate Args];cbn in Args;injection Args as<-.
assert(Fr:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
assert(Cen:code en=Yi)by exact C.
unfold lookup_code in L2;rewrite Cen,Fr in L2;match type of L2 with context[if ?c then _ else _]=>destruct c eqn:Lc end;[injection L2 as<- <- _|discriminate L2].
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct v as[[w0]| |];cbn in Sh;try discriminate Sh.
destruct(Y6t _ _ _ Body2)as(w&W&G& ->).
exists(set_locals(FEMPTY|++ [(strlit "snap",ValWord w0)])(dec_clock en)),w,w0.
split;[reflexivity|split;[unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact A|split;[exact W|split;[exact G|reflexivity]]]]].
- left;rewrite evaluate_eqn in Choose;injection Choose as<-;reflexivity.
Qed.
End QUD.
Module QK0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qavb Qe2 Qas Qat QeO Qrz QbE Qc2 QbO Qa0 Qbi QaT Qbm Qaz QZ QU Qab QN QT QJ QQ Qae QcH Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qavn Qc7 Qkt Qdq Qzz QcC QhP QhX Qa0 QaQ QLG QF9 Qcx Qa9 Qad.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (YdP(YbE bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Definition YcQ(s:state 64 F) :=Ya6 s bs pl rows count bo arr tx log builder/\ (forall hp,Yn s hp ->forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ (forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp regular(old++fresh) ->forall item,List.In item(old++fresh) ->Yau extra item).
Lemma YeYb(s t:state 64 F) (in_block:bool)row tab key value ret:YcQ s ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,extra b len/\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcQ t/\ forall b len a,extra b len ->YD b len a ->memory t a=memory s a.
Proof.
intros((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart)Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:Yeq s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact R|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,YcI key(record_key_size row)a ->exists b len,combined b len/\YD b len a)by(intros a Q;destruct(Covered a Q)as(b&len&E&C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaL]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaU s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yo item))by(congruence).
destruct(Ycy7 s t hp combined pre item post key value ret Full Unique Range ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,combined b len ->YD b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyX s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yys;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yys;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;left;auto|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[left;right;auto|exact C]]. }
assert(High:w2n stop<=w2n Yy)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(Ycyd pre item post a)as Same;rewrite<-ListEq in Same.
destruct(Ycye old fresh _ Same)as(old' &fresh' &NewList&OldSame&TxSame).
assert(Rest:Yeq t stop regular(old'++fresh')).
{ rewrite<-NewList;split;[|exact(proj2 Kept)];intros item' I;destruct(proj1 Kept item' I)as(R&A).
split;[exact R|intros b len c k Own Seg;exact(A b len c k(or_introl Own)Seg)]. }
assert(B1:List.Forall2(YaU t bs)(block_rows++[YaL])old').
{ refine(Ycyf t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros spec J;apply in_app_or in J as[J|[<-|[]]];[exact(YjB _ _ block_rows_checked _ J)|reflexivity]. }
assert(T1:List.Forall2(YaU t tx)tx_rows fresh').
{ refine(Ycyf t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros spec J;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Final:Ya6 t bs pl rows count bo arr tx log builder).
{ exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B1|split;[exact T1|]].
split;[rewrite<-NewList,map_app;rewrite map_app in Unique;exact Unique|split;[exact Rest|]].
intros b len O;specialize(Bounds b len O);lia.
}
split;[|intros b len x E C;exact(W b len x(or_intror E)C)].
split;[exact Final|split].
- intros h Ht b len E;unfold Yn in Ht,P;rewrite P in Ht;injection Ht as<-.
specialize(Ext hp H b len E);lia.
- intros h os fs Ht B' T' G' r I.
destruct(Yrs t stop h bs tx _ _ old' fresh' os fs regular regular B1 T1 Rest B' T' G')as(<- & <-).
rewrite<-NewList in I;intros b len c k E S;exact(proj2(proj1 Kept r I)b len c k(or_intror E)S).
Qed.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Lemma ordinary_catalog_set(s t:state 64 F) (block:bool)row tab key value ret:YcQ s ->scan s ->List.In row(if block then block_rows++[YaL]else tx_rows) ->Yl s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,extra b len/\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcQ t/\scan t/\forall b len a,extra b len ->YD b len a ->memory t a=memory s a.
Proof.
intros L Catalog In Slot M T K V Fit Query Body.
split;[exact(proj1(YeYb s t block row tab key value ret L In Slot M T K V Fit Query Body))|].
destruct L as(G&Bounds&Apart).
exact(withdrawal_catalog_owned_record_set s t bs pl rows count bo arr tx log buf cell directory floor block row tab key value ret extra G Catalog CellFit BufFit KeyFit In Slot M T K V Fit ltac:(intros h os fs Bl Tr Gr a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_intror(or_introl R))W))Bounds Apart Body).
Qed.
Lemma ordinary_record_mark(s t:state 64 F)addr ret:mapped s ->YcQ s ->scan s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YcQ t/\ scan t/\ forall b len a,extra b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M Layout Catalog Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&Bs&_&Block&_) &_).
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block In)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(ent&fin&v&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
assert(L:YcQ ent)by(change(YcQ(Yj ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yo item))by(change(Yl(Yj ent)bs 72=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(ordinary_catalog_set ent fin true YaL(Yo item)addr(n2w 1)v L(withdrawal_scan_catalog_frame s ent _ _ _ _ _ _ _ _ _ _ _ _ En Catalog)In SlotE Me T K V Fit Query Body)as(Updated&New&Keep).
split;[change(YcQ(Yj t));rewrite Exit;exact Updated|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit New)|].
intros b len a R W;change(memory(Yj t)a=memory(Yj s)a).
rewrite Exit,<-En;exact(Keep b len a R W).
Qed.
Lemma ordinary_transaction_mark(s t:state 64 F)addr:mapped s ->YcQ s ->scan s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yep 8 "addr",s)=(None,t) ->YcQ t/\ scan t/\ forall b len a,extra b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M Layout Catalog Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&_&Ts&_&Tx&_) &_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybv s tx _ fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 8 "addr" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&v&T&K&V&En&Body&Exit).
assert(L:YcQ ent)by(change(YcQ(Yj ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yo item))by(change(Yl(Yj ent)tx 8=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(ordinary_catalog_set ent fin false row(Yo item)addr(n2w 1)v L(withdrawal_scan_catalog_frame s ent _ _ _ _ _ _ _ _ _ _ _ _ En Catalog)In SlotE Me T K V Fit Query Body)as(Updated&New&Keep).
split;[change(YcQ(Yj t));rewrite Exit;exact Updated|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit New)|].
intros b len a R W;change(memory(Yj t)a=memory(Yj s)a).
rewrite Exit,<-En;exact(Keep b len a R W).
Qed.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Local Abbreviation owns_words s t:= (forall b len a,extra b len ->YD b len a ->memory t a=memory s a).
Theorem ordinary_optional_account(s t:state 64 F)addr rv:mapped s ->YcQ s ->scan s ->query_owned extra addr ->Ya s(strlit "addr")addr -> (forall u v r,reached opt s after_block_read u ->YcQ u ->scan u ->evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->YcQ v/\scan v/\owns_words u v) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YcQ t/\scan t/\owns_words s t.
Proof.
intros M L C Q Addr Witness Run.
refine(owned_catalog_optional_observer extra(fun u=>YcQ u/\scan u/\owns_words s u)_ _ _ s t addr rv M(conj L(conj C(fun _ _ _ _ _=>eq_refl)))Q Addr _ Run).
- intros u v Frame(Lu&Cu&W);split.
+change(YcQ(Yj v));rewrite Frame;exact Lu.
+split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
intros b len a E A;change(memory(Yj v)a=memory s a);rewrite Frame;exact(W b len a E A).
- intros u v key Mu(Lu&Cu&W)Covered K Mark.
destruct(ordinary_transaction_mark u v key Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
- intros u v key r Mu(Lu&Cu&W)Covered K Mark.
destruct(ordinary_record_mark u v key r Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
- intros u v r Here(Lu&Cu&W)Body Time.
destruct(Witness u v r Here Lu Cu Body Time)as(Lv&Cv&Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
Qed.
End OrdinaryMarks.
End QK0.
Module Q7C.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar Qwt Qav QG Qlc QiZ QCF Quj QAR Qf7.
Import FrameIterationWork Qa3.
Import QCl Qai Qcc QbY QaX Qnx.
Definition YeYc(p:prog 64):=match p with|Seq(Assign Global k _)(DecCall _ _ name _ _)=>bool_decide(k=strlit "bal_index") &&bool_decide(name=strlit "encode_transaction") |_=>false end.
Example ordinary_after_fresh_observer:forallb(YaD YeYc Ynx)(functions guestAst)=true/\ forallb(YaD YeYc Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeYd {F}(start m:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->lower<=clock m ->YZ m.
Proof.
intros M B U P At Cut;destruct ordinary_after_fresh_observer as(Closed&Init).
refine(Yld YeYc start m(Ydv false)lower Closed Init eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Q7C.
Module QK1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM SiteTracker Qe0 QJ.
Open Scope N_scope.
Import QaW.
Local Lemma selected_lexical_site {F} root(start s:state 64 F)q select:lreach root start q s ->select q=true ->List.In q(collect_sites select root).
Proof.
intros At Mark.
assert(Found:forall p,List.In p(collect_sites select q) ->List.In p(collect_sites select root)).
{ clear Mark;induction At as[|a x b y Prefix IH Edge];[auto|].
intros p InSite;apply IH;destruct Edge;try exact InSite;cbn[collect_sites];try solve[apply in_or_app;right;assumption].
all:try solve[apply in_or_app;right;apply in_or_app;auto].
all:destruct(negb _)in InSite;apply in_or_app;right;apply in_or_app;auto. }
apply Found;destruct q;cbn[collect_sites];apply in_or_app;left;rewrite Mark;left;reflexivity.
Qed.
Fixpoint binding_before_sites(mark select:prog 64->bool)(p:prog 64):option(prog 64):=if mark p then Some p else if select p then None else match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>binding_before_sites mark select q|Seq a b=>match collect_sites select a with[]=>binding_before_sites mark select b|_=>None end|_=>None end.
Theorem YeYe {F} mark select p q(s u:state 64 F)site:binding_before_sites mark select p=Some q ->lreach p s site u ->select site=true ->exists mid,caller_path mark q mid p s/\lreach q mid site u.
Proof.
revert s;induction p;intros entry Check Path Here;cbn[binding_before_sites]in Check;lazymatch type of Check with context[if mark ?cmd then _ else _]=>destruct(mark cmd)eqn:On in Check end;try solve[injection Check as<-;exists entry;split;[apply at_mark;exact On|exact Path]];lazymatch type of Check with context[if select ?cmd then _ else _]=>destruct(select cmd)eqn:Off in Check end;try discriminate Check.
- destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&t&Edge&Way)];[congruence|].
inversion Edge;subst;destruct(IHp _ Check Way Here)as(mid&Cut&Tail);exists mid;split;[eapply after_dec;first[eassumption|reflexivity]|exact Tail].
- destruct(collect_sites select p1)eqn:NoneLeft in Check;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(v&Run&Rest)]];[congruence| |].
+pose proof(selected_lexical_site _ _ _ _ _ Left Here)as Member;rewrite NoneLeft in Member;contradiction.
+destruct(IHp2 _ Check Rest Here)as(mid&Cut&Tail);exists mid;split;[eapply Yxi;eassumption|exact Tail].
- destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&t&Edge&Way)];[congruence|].
inversion Edge;subst;destruct(IHp _ Check Way Here)as(mid&Cut&Tail);exists mid;split;[eapply after_bind;first[eassumption|reflexivity]|exact Tail].
Qed.
End QK1.
Module QXU.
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
Import QN QT QaQ QiF Qef QJ Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import QhI Qdx Qha QbX Qagm QT QN QJ QiB Qav QG Qbe QaQ QgV QaM QaMx.
Import QbB ProtectedGlobal Qdc.
Import words alignment.
Import QT QN QJ Qav QG QiB QaQ Qdc QhI QaM Qdx QbB QgG Qbd Qbe.
Import alist.
Import option.
Import QT QaQ QJ Qab QN QgG Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ybk.
  Import Qdc Qb9.
Import SourceSemantics.
Import Qp1.
Definition YeYf(p:prog 64):=match p with|panLang.Call _ f[_]=>bool_decide(f=strlit "process_withdrawals") |_=>false end.
Example withdrawal_after_block_record:forallb(cut_entry YiI YeYf YwV)(functions guestAst)=true/\ YfA YiI YeYf YwV QG.entry_call=true/\ YfA YiI YeYf YwV Yh8=false/\ forallb(YaD YeYf Qdc.writer_family)(functions guestAst)=true/\ excludes_site YeYf Qdc.writer_family Yup=true/\ forallb(YaD YeYf YRp)(functions guestAst)=true/\excludes_site YeYf YRp Yq9=true/\ YeYf Yaq=false/\YeYf(Seq Yq9 Ytm)=false/\YeYf Yh8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QXU.
Module QT4.
Import Qp9 QhF QdO QeH QeX Qaz Qqh QaQ.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qp1 Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QRu QfU QED QcM.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Definition YeYg {F}(s:state 64 F)(cell:word 64):=exists bo arr idx pl rows n bs,YE9 s bo arr idx/\withdrawal_inputs s pl rows n bs/\ YJT s bs pl rows n bo arr/\ exists hp directory parts records zones keybuf floor,YcW s hp directory parts records zones/\ Y66 s hp bs parts records zones/\ YxE directory records zones floor/\w2n arr+128<=floor<=w2n hp/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\ w2n(YE bs)+64<=w2n arr+128/\ YcP parts records zones bs 80/\ YcP parts records zones cell 8/\ YcP parts records zones keybuf 64/\ YcP parts records zones(YE bs)52.
End QT4.
Module QtR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qcb QT4 Qp1 QlG QbY Qae QU QQ QN QT QJ QeV QeP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Lemma YeYh {F}(s:state 64 F)bo arr pl rows n bs cell:Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->YeYg s cell.
Proof.
intros P(Inputs& (idx&Journal) &Block&Resources).
exists bo,arr,idx,pl,rows,n,bs;exact(conj Journal(conj(conj P Inputs)(conj Block Resources))).
Qed.
Lemma YeYi {F}(s t:state 64 F)bo arr pl rows n bs cell:mapped s ->evaluate(YDJ,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros M Run Catalog;pose proof Catalog as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H;unfold Yn in H;rewrite H in Alloc;injection Alloc as<-.
change YDJ with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
apply(YeAi s(set_global(strlit "bal_index")v s)bo arr pl rows n bs cell hp hp M H ltac:(unfold Yn;cbn[set_global set_globals globals];now rewrite FLOOKUP_UPDATE) (conj(N.le_refl _)(proj2 Range))eq_refl eq_refl).
- intros a _ _;reflexivity.
- assert(No:~List.In(strlit "bal_index")Yha)by(vm_compute;intuition discriminate).
intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst k;contradiction|reflexivity].
- exact Catalog.
Qed.
End QtR.
Module QAV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qcb Qqh QT4 QtR Qp1 QlG QbY Qae QU QQ QN QT QJ QeV QeP QsD QdO Qab QaA QdK Qe8 Qd5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeYj {F}(s t:state 64 F)bo arr pl rows n bs cell:mapped s ->evaluate(YpM,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros M Run C.
pose proof C as((Bs&_)&(idx&Journal)&_&hp&directory&parts&records&zones&keybuf&floor&Dir&_&_&_&_&_&Block&_).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_&_&Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
unfold Yn in H;rewrite H in Alloc;injection Alloc as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->globals last=globals s/\memory last a=memory s a)by(intros a Safe;exact(YYn en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
assert(G:globals last=globals s).
{ apply(proj1(Effects(n2w 0)ltac:(left;change(w2n(n2w 0:word 64))with 0;lia))). }
apply(YeAh s(set_locals(locals s)last)bo arr pl rows n bs cell hp hp M H ltac:(unfold Yn;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));now rewrite G) (conj(N.le_refl _)(proj2 Range))Dom Byte).
- intros a _ _ Safe;exact(proj2(Effects a Safe)).
- intros k _;change(FLOOKUP(globals last)k=FLOOKUP(globals s)k);now rewrite G.
- exact C.
Qed.
End QAV.
Module QM0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai Qa6 Qbz QG.
Import QOO Qcc QB1 QlY Qar QvW ProtectedGlobal Qdc Qt3 Qac.
Import QoV QaZa Qi2 Qaa QZ.
Theorem YeYk {F}(start s t:state 64 F)lower v bo arr idx:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Yln s ->evaluate(Yln,s)=(Some(panSem.Return v),t) ->YLu s bo arr idx ->YLu t bo arr idx.
Proof.
intros M B U P Cut At Run(hp&buf&bs&tab&H&Sk&Low&OutGap&Fields&Rows).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ refine(Yld Ycpt start s Yln lower decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(base&fp&sp&Ptr&Order).
destruct Ptr as(Heap&Fp&Sp);unfold Yn in H;rewrite H in Heap;injection Heap as<-.
assert(Ptr:YaH s hp fp sp)by(exact(conj H(conj Fp Sp))).
pose proof(proj1 Rows)as Bs.
destruct Rows as(_&Slot&Floor&Gap&Fit&Sep&Shape).
destruct(YcqR s t hp fp sp v bs Ms Ptr Order ltac:(lia)Run)as(fin&New&Ordered&Grow&_).
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
exists fin,buf,bs,tab;split;[exact(proj1 New)|split;[rewrite(Yao _ _ Stable(_,s)(proj1 Ms)(eq_refl:keeps_key sk_key YdE Yln=true)_ _ Run);exact Sk|split;[exact Low|split;[exact OutGap|split]]]].
- destruct Fields as(Bo&Ends& (base&Pr&Ext&Hi) &V);rewrite H in Pr;injection Pr as<-.
split;[rewrite(Yao _ _(proj1 output_tail_keeps_record) (_,s)(proj1 Ms)(eq_refl:keeps_key(strlit "bo")YcwF Yln=true)_ _ Run);exact Bo|split;[exact Ends|split]].
+exists fin;split;[exact(proj1 New)|split;[lia|exact(proj1(proj2 Ordered))]].
+intros j w Member;destruct(V _ _ Member)as(Size&Dm&Cell);split;[exact Size|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dm|]].
assert(Room:w2n(bo+n2w j)%w+8<=w2n hp)by(rewrite Yq;[lia|pose proof(w2n_lt hp);lia]).
destruct(YcqR s t hp fp sp v(bo+n2w j)%w Ms Ptr Order Room Run)as(_&_&_&_&Word);unfold Yl;rewrite Word;exact Cell.
- apply(Ycub t hp fin bs tab _);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Qt3.Ycur s t hp bs tab _(conj Bs(conj Slot(conj Floor(conj Gap(conj Fit(conj Sep Shape))))))).
+exact(Yao _ _(proj1 QvW.block_pointer_after_init) (_,s)(proj1 Ms)(eq_refl:keeps_key(strlit "bs")YdE Yln=true)_ _ Run).
+exact Dom.
+exact Byte.
+intros a _ Inside;destruct(YcqR s t hp fp sp v a Ms Ptr Order Inside Run)as(_&_&_&_&Word);exact Word.
Qed.
End QM0.
Module Qh5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG Qcb QtR QAV QoV Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab.
Section Transactions.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Definition YlW(s:state 64 F):=YLu s bo arr(n2w 0) /\forall c,cells c ->catalog s bo arr pl rows n bs c.
End Transactions.
End Qh5.
Module QET.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG Qc4 Qcb QtR QAV Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab Qh5 Qcx Qas Qe2 QaM.
Local Abbreviation builder:=BuilderKeyBuffer.
Section Run.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(YlW bo arr pl rows n bs cells).
Local Abbreviation fresh:=Qc4.fresh_tx_call.
Definition YeYl(mid:state 64 F):=forall c,cells c ->exists tx log keybuf directory floor,w2n arr+128<=floor/\w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\ Ya6 mid bs pl rows n bo arr tx log(builder keybuf) /\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf c directory floor.
End Run.
End QET.
Module QvP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QQ QdK QbY Qp1 QlG Qcb QtR QAV Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab QCg Qh5 Qas QaM QET.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(YlW bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeYl bo arr pl rows n bs cells).
Lemma YeYm(s t:state 64 F):mapped s ->Yj t=Yj s ->inv s ->inv t.
Proof.
intros M E(Out&C);split.
- exact(Ye6Y s t bo arr(n2w 0)(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Out).
- intros c H;exact(Yx6 s t bo arr pl rows n bs c M E(C c H)).
Qed.
End Stages.
End QvP.
Module QFu.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ QbK QaM Qab.
Open Scope N_scope.
Local Opaque evaluate.
  Section Spine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,Yj t=Yj s ->P s ->P t.
Variables(mark:prog 64->bool)(target:prog 64).
Fixpoint spine_ok(p:prog 64):Prop:=if mark p then True else match p with|Seq a b=>Yez root start P a/\spine_ok b|Dec _ _ _ b=>spine_ok b|DecCall k sh f args q=>YcR root start P(DecCall k sh f args q)f args/\spine_ok q|_=>True end.
Theorem YeYn u p s:caller_path mark target u p s ->reached root start p s ->spine_ok p ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];intros At Ok Ps.
- exact Ps.
- cbn[spine_ok]in Ok;rewrite Mk in Ok.
apply IH;[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Ok|].
apply(frame s);[reflexivity|exact Ps].
- cbn[spine_ok]in Ok;rewrite Mk in Ok;destruct Ok as(A&B).
apply IH;[eapply reached_child;[exact At|eapply seq_right_run;exact Ev]|exact B|].
exact(A s None mid(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Ps Ev I).
- cbn[spine_ok]in Ok;rewrite Mk in Ok;destruct Ok as(A&B).
apply IH;[eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact B|].
apply(frame mid);[reflexivity|].
exact(A s pc ls rt _ mid At Ps Enter Ev I).
Qed.
End Spine.
End QFu.
Module QazN.
Import QR2 QaD QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac QhI Qan QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import Qba Qb3 Qhl Qig Qaa Qbr Qm6 QacU QacX Qaca Qch Qap Q2D QMR Qacr Qln QR2 Qacw Qacx QW5 Q2i Qbe Qaiq.
Theorem YeYo input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs -> (Y0W j/\ j<>64/\ j<>184) ->YgY en(child+n2w j)%w ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 136=Yl gate msg 136/\Yl ended child j=Yl gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
destruct J as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YVG start en u ended lower child msg rv a M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:YlO en msg x/\YlO en msg y).
{ split;[left;unfold YD;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdZz en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8X copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8Z input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yda0 en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:YlO en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YJQ owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YVH en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End QazN.
Module QazO.
Import QaD Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QhI Qan Qag QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import QbE Qc7.
Import alignment.
Import Qba Qhl Qig Qaa Qm6 Qch Qap Ql4 Q77 Q2i Q7f QOm QDF QMR Qcu QFM QoG Qln QazN QdU Qaiq.
Theorem YeYp input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->Yn8 j ->YgY en(child+n2w j)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->Yl ended child j=Yl en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd8E input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Safe:Y0W j/\ j<>64/\ j<>184)by(unfold Yn8 in J;unfold Y0W;cbn;intuition lia).
destruct(YeYo input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Safe OrdLink Handle R)as(_&Held).
change(Yl(Yj ended)child j=Yl en child j);rewrite Final,Exit,Z;change(Yl z child j=Yl en child j).
rewrite Held;unfold Yl;apply Obs;right;split;[assert(j<=232)by(unfold Yn8 in J;intuition lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End QazO.
Module QazP.
Import QaD Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QgW QaX QG.
Import SourceSemantics.
Import QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qhl Qig Qaa Qm6 Qch Qap Ql4 QDF Qln QdU Qk0 QazO QbD.
Theorem YeYq input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->YgY en(child+n2w 8)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->Yad en child ->Yad ended child.
Proof.
intros D start Sys Entry U P Time Cells Fr Link Handle Inputs G Order Floor Ord Early Run Buf.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YjP en ended child);[| |exact Buf].
- apply(Yb6h YaN en ended(YdZ false rv));[exact(YN _ _(YN _ _ Cs _ _ Sys)_ _ Entry)|vm_compute;reflexivity|exact Run].
- intros j J;apply(YeYp input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry U P Time Cells Fr Link Handle Inputs G Order Floor Ord J);[|exact Run].
intros p z Site Seen;destruct(Early p z Site Seen)as((fp&sp&Fp&Sp&Bound) &Arenas);split;[|exact Arenas].
exists fp,sp;split;[exact Fp|split;[exact Sp|]];unfold Yn8 in J;rewrite Yq in Bound|- *by(pose proof(proj1 Cells);intuition lia);intuition lia.
Qed.
End QazP.
Module QazQ.
Import Qby QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\(Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24).
End QazQ.
Module QazR.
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
Import QAw.
Open Scope N_scope.
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QbP.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import Qah QbP QiB Qac Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QaN5.
Import QAw Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qah QbP QiB Qac QHK QyN Q0u QZJ Qai QaQ QaM QzZ QS8 QaG QfF Qap QBz Qgk QNY Qs6 Qain QbD.
Theorem YeYr input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\YjK s child rec.
Proof.
intros D start U P Site Time.
destruct(Ydfi input ctxt s0 k lower s D U P Site Time)as(child&rec&Fr&Low&Gap&S).
exists child,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact S|]]]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yd7y start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(YY6 op z ret Run)as Tick;pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(YdZq op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ev Cur K Arg Run)as(ch&Ret&Active&_&Buf).
destruct S as(Es&_);change(YF(Yj s)child)in Es;rewrite End in Es;change(YF z child)in Es.
unfold YF in Es;rewrite Active in Es;injection Es as<-.
change(Yad(Yj s)ch);now rewrite End.
Qed.
End QazR.
Module QazS.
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
Import QAw.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QbP.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import Qah QbP QiB Qac Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QaN5.
Import QAw Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qah QbP QiB Qac QHK QyN Q0u QZJ Qai QaQ QaM QzZ QS8 QaG QfF Qap QBz Qgk QNY Qs6 Qain QbD Qee.
Theorem YeYs input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\YjK s child rec/\ Yl s child 32=panSem.Word(n2w 0).
Proof.
intros D start U P Site Time.
destruct(Ydfi input ctxt s0 k lower s D U P Site Time)as(child&rec&Fr&Low&Gap&S).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yd7y start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(YY6 op z ret Run)as Tick;pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(YdZp op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ev Cur K Arg Run)as(ch&Ret&Active&_&Zero&Buf).
pose proof S as(Es&_);change(YF(Yj s)child)in Es;rewrite End in Es;change(YF z child)in Es.
unfold YF in Es;rewrite Active in Es;injection Es as<-.
exists ch,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[split;[exact S|]|]]]].
- change(Yad(Yj s)ch);now rewrite End.
- change(Yl(Yj s)ch 32=panSem.Word(n2w 0));now rewrite End.
Qed.
End QazS.
Module QazT.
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QbQ Qaa Qab Qap.
Local Opaque guestAst Yi evaluate.
Import ProtectedGlobal.
Import Parameters.
Import QaG Qct Qib Qck QcA QaH QaM QaB.
Lemma YeYt {F}(s u:state 64 F)ev rec:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->caller_path(Ylo "frame_start")Ycj u prepared s ->Ya9 u ev rec.
Proof.
intros C Fr Gap Live Path;pose proof Live as(V&R&B&base&sp&cap&fp&top&Ptr&Sp&Cap&Rest).
destruct(YfS _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YXY s last rec C R Snap)as(G&Keep).
apply(YiU last u ev rec(eq_sym Same)).
assert(W:forall i,i<=232 ->Yl last ev i=Yl s ev i).
{ intros i Small;unfold Yl;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YF in*;now rewrite G|split;[now rewrite G|split;[unfold empty_word in*;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite G;auto 8.
Qed.
End QazT.
Module QazU.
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab Qap.
Local Opaque guestAst Yi evaluate.
Import Qd8 ProtectedGlobal QQ.
Import Parameters.
Import Qct Qib Qck QcA QaH QaM QaB QazT QdU Qs6 QnQ.
Lemma YeYu {F}(s u:state 64 F)ev rec:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->YjK s ev rec ->caller_path(Ylo "frame_start")Ycj u prepared s ->YjK u ev rec.
Proof.
intros C Fr Gap(Stack&Buf)Path;split;[exact(YeYt s u ev rec C Fr Gap Stack Path)|].
destruct Stack as(Ev&R&_);destruct(YfS _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YXY s last rec C R Snap)as(G&Keep).
apply(Yem last u ev(eq_sym Same));apply(YjP s last ev);[now rewrite G| |exact Buf].
intros i I;unfold Yl;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
unfold Yn8 in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
Lemma YeYv {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjK s ev rec ->YkC s ev ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->YjK t ev rec.
Proof.
intros M Fr Gap(Stack&Buf)Quiet Run;split;[exact(YdB5 s t ev rec rv M Fr Gap Stack Quiet Run)|].
destruct Stack as(Ev&Cur&Em&_);exact(Ydcr s t ev rec rv M Em Ev Cur Fr Gap Quiet Run Buf).
Qed.
End QazU.
Module QazV.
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ QbQ Qaa Qab Qap.
Local Opaque guestAst Yi evaluate.
Import Qd8 ProtectedGlobal QQ.
Import Parameters.
Import QfP Qib Qck QcA QaH QaM QaB Qee.
Lemma YeYw {F}(s u:state 64 F)ev rec:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->caller_path(Ylo "frame_start")Ycj u prepared s ->Yl u ev 32=Yl s ev 32.
Proof.
intros C Fr Gap Cur Path;destruct(YfS _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YXY s last rec C Cur Snap)as(G&Keep).
unfold Yl;rewrite<-(f_equal fst Same:memory last=memory u);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YeYx {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YkC s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yl t child 32=Yl s child 32.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run;destruct(Yd8z s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_&Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
apply Fields;auto.
Qed.
End QazV.
Module QazW.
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
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import Qaj Qab QT QN Qa9 Qat Qaa Qag Qav Qca QcK QC2 QfP QgH Qsh QdX QA9 Qh6 Qch QbQ Qd8 QQ QaH Qap QJ.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
  Example frame_start_ws:forallb(Qag.entry_ok(strlit "ws")YmX)(functions guestAst) &&Qag.keeps_key(strlit "ws")YmX(Yh guestFn_frame_start)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YeYy {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(r,t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C Run;pose proof frame_start_ws as Ck;apply andb_true_iff in Ck as[Closed Checked];exact(Yao _ _ Closed(_,s)C Checked _ _ Run). Qed.
Fixpoint fcone(k:nat)(acc:list funname):list funname:=match k with Datatypes.O=>acc|Datatypes.S k=>fcone k(List.fold_left(fun a f=>List.fold_left(fun b g=>if existsb(fun h=>bool_decide(h=g))b then b else g::b)(Qca.callees(Ypj f))a)acc acc)end.
Definition YeYz:=Eval vm_compute in fcone 12[strlit "frame_exception"].
Definition YeZ0 f:=existsb(fun h=>bool_decide(h=f))YeYz.
Example exc_cur_cont:forallb(Qag.entry_ok(strlit "cur_cont")YeZ0)(functions guestAst) &&Qag.keeps_key(strlit "cur_cont")YeZ0 YnY=true.
Proof. vm_compute;reflexivity. Qed.
Example exc_heap:forallb(Qag.entry_ok(strlit "heap_ptr")YeZ0)(functions guestAst) &&Qag.keeps_key(strlit "heap_ptr")YeZ0 YnY=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YeZ1 {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yer child ->YkC s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Run.
destruct(YazN _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Before:(forall a,w2n a+8<=scratchStart ->memory before a=memory s a) /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8x s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
split;[intros a _;exact(f_equal(fun x=>fst x a)D)|rewrite(f_equal snd D:globals before=globals s);split;[exact Cur|reflexivity]].
- destruct(Yiv handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(Yd8x s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
assert(Mmst:memory st=memory s)by exact(f_equal fst Data).
assert(Em:empty_word st)by(unfold empty_word;rewrite Gst;exact Empty).
pose proof(f_equal(@Yx F)Res)as R.
assert(KG:forall key,Qag.keeps_key key YeZ0 YnY=true ->forallb(Qag.entry_ok key YeZ0)(functions guestAst)=true ->FLOOKUP(globals before)key=FLOOKUP(globals s)key).
{ intros key Ck Cl;pose proof(Yao _ _ Cl(_,st)(proj1 Mst)Ck _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)key=FLOOKUP(globals s)key);rewrite Gst;reflexivity. }
split;[|split].
+intros a La.
assert(Act:YczN st child rec a(memory st a))by(split;[rewrite Gst;exact Ev|split;[rewrite Gst;exact Cur|reflexivity]]).
assert(Out:Yfq child rec a).
{ split.
- intros i I Eq0;apply(f_equal w2n)in Eq0;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite Yq in Eq0 by(pose proof(proj1 Cells);lia);lia.
- intro Eq0;apply(f_equal w2n)in Eq0;rewrite Yq in Eq0 by(pose proof(proj1 Cells);lia);lia. }
pose proof(YczP st u child rec err rv a _ Mst Em Act Ord Cells Out Loc Hand)as(_&_&Ma).
rewrite(f_equal fst R:memory before=memory u),Ma,Mmst;reflexivity.
+pose proof exc_cur_cont as Ck;apply andb_true_iff in Ck as[Cl Ck];rewrite(KG _ Ck Cl);exact Cur.
+pose proof exc_heap as Ck;apply andb_true_iff in Ck as[Cl Ck];exact(KG _ Ck Cl). }
destruct Before as(Mb&Cb&Hb).
destruct(YLE before last rec ret Cb Tail)as(Gl&Keep).
split.
- intros a La;rewrite(f_equal fst End:memory t=memory last).
destruct Keep as[Same|(_&Safe)];[rewrite Same;exact(Mb a La)|rewrite Safe;[exact(Mb a La)|]].
intro Eq0;apply(f_equal w2n)in Eq0;rewrite Yq in Eq0 by(pose proof(proj1 Cells);lia);lia.
- rewrite(f_equal snd End:globals t=globals last),Gl;exact Hb.
Qed.
  Definition YeZ2 {F}(x y:state 64 F):=(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) /\ FLOOKUP(globals y)(strlit "heap_ptr")=FLOOKUP(globals x)(strlit "heap_ptr") /\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\ memaddrs y=memaddrs x/\be y=be x.
End QazW.
Module QazX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qasg Qau Qat QaQ QbU Qcv QG QQ QT QN QJ Qaf QY Qab Qac QU Qad Qats Qav2 Qav7 Q2p Qatr Qauw QeX QdO QcH QGx QavI QatG Qef.
Open Scope N_scope.
Lemma YeZ3 {F}(en:state 64 F)hp tab key segments records zones cell:YcW en hp tab segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 -> (forall x,YcI key 20 x ->exists b len,segments b len/\YD b len x) ->YcP segments records zones cell 8 ->Ye8z en(Yjx cell(memory en cell)).
Proof.
intros Cat Al(Lo&Hi)K Fit Q Cell.
destruct(Ye94 en hp tab segments records zones Cat)as(H&Name&Base&Ix&Bounds&Resident).
destruct(YeAP _ _ _ _ _ cell Cell ltac:(unfold YD;lia))as(Covered&Away).
exists hp,tab,key,segments,(YNG records zones);split;[exact H|split;[exact Al|split;[exact Hi|split;[exact Lo|split;[exact Name|split;[exact K|split;[exact Ix|split;[exact Bounds|split;[exact Q|split;[exact Fit|]]]]]]]]]].
split;[|split;intros x ->;assumption].
intros x ->;destruct Covered as(p&n&Known&Range);specialize(Bounds p n Known);unfold YD in Range;lia.
Qed.
Theorem YeZ4 {F}(start en b u z:state 64 F)cell hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\forall x,YcI key 20 x ->exists b len,segments b len/\YD b len x) ->YcP segments records zones cell 8 ->memory z cell=memory u cell.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Operand Region.
set(frame:=Yjx cell(memory u cell)).
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YN _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye5m)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QGx.YLL)by(cbn[QGx.YLL map List.In]in*;tauto).
pose proof(Ye7b f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeD4 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeD5 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeD6 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeD7 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
pose proof(YeZ3 u hp directory key segments records zones cell Dir A Bound K Fit Words Region)as EntryDir.
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Ye8z x frame)by(intros x Here;exact(YeCT cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeCM false)x ->Ye8x x frame)by(intros x Here;apply Ye90;exact(YeCT cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeCb start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At(proj1 Dir) (proj2 Bound)Setup _ Run cell eq_refl).
intros x Here;exact(YeCn cmd start en u x frame Vbody(proj1 M)Root(reached_trans _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End QazX.
Module QazY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qau Qae Qat QaQ QbU Qcv QG QQ QT QN QJ Qab QU QdO QavI Qef.
Open Scope N_scope.
Import QazX QaR QLc Qa0 QaT QbE Qas QaJ Qek QcF QZ.
Theorem YeZ5 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Y7 u bs tx msg fence first owns ->YAv u bs pl rows n bo arr tx log buf cell dir floor packet bytes -> (forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)) ->memory z cell=memory u cell.
Proof.
intros M Base Root Names Look Build At Run Tables Cat Index.
destruct Tables as(hp&os&fs&ws&H&Al&Max&Bl&Tx&Fence&Msg&Top&_).
destruct Cat as(h&seg&rec&zones&old&fresh&ix&Ptr&Dir&Block&Rows&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Regions as(_&_&Protected&_).
refine(YeZ4 start en b u z cell hp dir seg rec zones f vs cmd ls rt rv M Base Root Names Look Build At Run Dir Al ltac:(lia)_ Protected).
intros key K;destruct(Index key K)as(r&h& (Fit&Words) &R&Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybv u tx _ _ spec Rows Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl u tx 16=Word(Yo q))in Field.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Yba u h hp r q R(proj1(proj1 Group q Iq)));congruence).
subst q;rename Iq into In.
split;[exact Fit|intros a W;destruct(Words a W)as(p&l&Piece&C)].
destruct(proj1(Sep r In p l Piece))as(q&cap&Known&Lower&Upper);exists q,cap;split;[exact Known|unfold YD in*;lia].
Qed.
End QazY.
Module QUE.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV QdQ Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC QgU Qau Qek Qp4 Qkk Qde QrA Qth QEf Qnl QCz QaT Qatu QdO QeX QeH Qat.
Definition YeZ6(segments:word 64->N->Prop)(b:word 64)(n:N) (q:word 64)(len:N):=segments q len \/(q=b/\len=n).
Lemma YeZ7 {F}(s:state 64 F)hp tab size stride segments(records:word 64->Prop)b len:w2n b+len<=w2n tab ->Yo6 s hp tab size stride segments(fun _ p=>records p) ->Yo6 s hp tab size stride(YeZ6 segments b len)(fun _ p=>records p).
Proof.
intros Low Old.
assert(Sep:forall ks ns ord pos cap,YdN s tab ks ns ord pos size stride cap ->Yxb segments tab stride ks ns ord cap ->Yxb(YeZ6 segments b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
destruct Layout as((T&NN&O) &K&KN&_);unfold YoY;repeat split;left;lia. }
destruct Old as[(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Apart)|(Pop&Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
exact(conj Ak(conj An(conj Ao(conj End(Sep _ _ _ _ _ Layout Apart))))).
- right;destruct Pop as(ks&ns&ord&half&pos&next&Apart&Ready&Rest).
split;[exists ks,ns,ord,half,pos,next;exact(conj(Sep _ _ _ _ _(proj1(proj1 Ready))Apart)(conj Ready Rest))|].
destruct Rows as(nodes&next0&N0&N1&Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros q n x Q Cell;apply(Same q n x(or_introl Q)Cell).
Qed.
Theorem YeZ8 {F}(s:state 64 F)hp directory segments records zones floor b len:YcW s hp directory segments records zones ->YxE directory records zones floor ->88<=w2n b ->24<=len ->w2n b+len<=floor ->floor<=w2n hp ->let more:=YeZ6 segments b len in YcW s hp directory more records zones/\YcP more records zones b len.
Proof.
intros(H&Name&Base&Bounds&Index&Lists)(Tab&Rs&Zs)Lo Wide End Fit more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+intros q n[Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+split;[exact(YeZ7 s hp directory 20 24 segments records b len ltac:(lia)Index)|].
refine(Ye96 s s hp hp segments more records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
*intros q n Q;exact(proj2(proj2(Bounds q n Q))).
*intros q n x Q Cell;reflexivity.
- split;[exists b,len;split;[right;auto|lia]|split].
+intros ad R;right;specialize(Rs ad R);lia.
+intros ad k q n R Z;right;specialize(Zs ad k q n R Z);lia.
Qed.
End QUE.
Module QNp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QbG QQ Qbw QbN QaX QG.
Import SourceSemantics.
Import Qac QaT QG.
Local Opaque guestAst Yi.
Import Qd5 Qb8 QaI Qe8 QdK Qab Qdb.
Local Definition YeZ9(p:prog 64):=match p with|panLang.Call _ f(Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") &&bool_decide(k=strlit "history_storage_address") |_=>false end.
Local Definition YeZA:=[seq_second;declaration_tail;seq_second;seq_first].
Local Example history_invocation_parent:unique_route YeZA YeZ9 YaM Ygk.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YSJ {F}(start s:state 64 F):mapped start ->reached QG.entry_call start Ygk s ->exists b ret,reached QG.entry_call start YaM b/\evaluate(YjF,b)=(None,ret) /\ reached YaM b Ygk s/\Yj s=Yj ret/\clock s<=clock ret/\ FLOOKUP(locals b)(strlit "pl")=FLOOKUP(locals s)(strlit "pl").
Proof.
intros M At.
destruct(YeX _ _ _ _ _ _ history_invocation_parent(proj1 M)At)as(b&B&Path).
pose proof(YdD _ _ _ _ _ Path)as Whole.
destruct Path as(q&a& [= <-] &E1&q2&b0& [= <-] &E2&q3&c& [= <-] &E3&q4&t& [= <-] &E4&_& <-).
assert(First:evaluate(YjF,b)=(None,a))by(inversion E1;subst;assumption).
assert(Test:evaluate(YCB,b0)=(None,c))by(inversion E3;subst;assumption).
assert(AtC:reached QG.entry_call start(Seq YCB Yja)b0)by(eapply reached_child;[eapply reached_child;[exact B|exact E1]|exact E2]).
assert(Last:t=c).
{ change(child_run(Seq Ygk Yhd)c Ygk t)in E4;destruct(seq_child_cases _ _ _ _ _ E4)as[(_&Eq)|(Bad&_)];[exact Eq|discriminate Bad]. }
subst t.
assert(U:unique_route[seq_second;declaration_tail;seq_second](YLk[seq_first]YeZ9)YaM Yja)by(vm_compute;repeat split;reflexivity).
assert(Pre:follows_route[seq_second;declaration_tail;seq_second]YaM b Yja c)by(exists Yof,a;split;[reflexivity|split;[exact E1|]];exists(Seq YCB Yja),b0;split;[reflexivity|split;[exact E2|]];exists Yja,c;split;[reflexivity|split;[exact E3|split;reflexivity]]).
pose proof(YnB _ _ _ _(strlit "pl")_ _ U eq_refl(proj1(path_mapped _ _ _ _ M B))Pre)as Pl.
pose proof(YCM(fun x:state 64 F=>x)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))b0 _ _(proj1(path_mapped _ _ _ _ M AtC))Test)as Same.
exists b,a;split;[exact B|split;[exact First|split;[exact Whole|split]]].
- inversion E2;subst;exact Same.
- pose proof(YBG _ _ _ _ E2);pose proof(evaluate_clock _ _ _ _ Test);split;[lia|now symmetry].
Qed.
End QNp.
Module QU1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QJ QN QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QUE QeX Qp9 QdO QaQ QeH.
Lemma YeZB parts records zones prefix len b bytes:YcP parts records zones b bytes ->YcP(YeZ6 parts prefix len)records zones b bytes.
Proof.
intros((q&n&Known&Lo&Hi) &Apart);split;[exists q,n;exact(conj(or_introl Known)(conj Lo Hi))|exact Apart].
Qed.
Lemma YeZC {F}(s:state 64 F)hp tab parts records zones floor cell:YcW s hp tab parts records zones ->YxE tab records zones floor ->104<=w2n cell ->w2n cell+8<=floor ->floor<=w2n hp ->let more:=YeZ6 parts(n2w 88) (w2n cell+8-88)in YcW s hp tab more records zones/\YcP more records zones cell 8.
Proof.
intros Dir Floor Low High Limit.
pose(prefix:=n2w 88:word 64);pose(len:=w2n cell+8-88).
assert(P:w2n prefix=88)by reflexivity.
destruct(YeZ8 s hp tab parts records zones floor prefix len Dir Floor ltac:(lia)ltac:(unfold len;lia)ltac:(unfold len;lia)Limit)as(D&Cover).
set(more:=YeZ6 parts prefix len)in*.
assert(Cell:YcP more records zones cell 8).
{ split;[exists prefix,len;split;[right;auto|unfold len;lia]|].
destruct Floor as(_&R&Z);split.
- intros ad I;right;specialize(R ad I);lia.
- intros ad k p cap I Zone;right;specialize(Z ad k p cap I Zone);lia. }
exact(conj D Cell).
Qed.
Theorem YeZD {F}(s:state 64 F)bo arr pl rows n bs pivot cell:YbR s bo arr pl rows n bs pivot ->104<=w2n cell ->w2n cell+8<=w2n arr+128 ->YbR s bo arr pl rows n bs cell.
Proof.
intros(Pay&Journal&Index&hp&tab&parts&records&zones&buf&floor&Dir&Views&Floor&Bound&Key&End&Block&_&Buf&Sk)Low High.
pose(prefix:=n2w 88:word 64);pose(len:=w2n cell+8-88).
set(more:=YeZ6 parts prefix len).
destruct(YeZC s hp tab parts records zones floor cell Dir Floor Low ltac:(lia) (proj2 Bound))as(D&Cell).
assert(V:Y66 s hp bs more records zones).
{ destruct Views as(B&Ix);split.
- intros items Slots Ready r Member q bytes Seg;apply YeZB;exact(B items Slots Ready r Member q bytes Seg).
- intros r Name Ready q bytes Seg;apply YeZB;exact(Ix r Name Ready q bytes Seg). }
split;[exact Pay|split;[exact Journal|split;[exact Index|]]].
exists hp,tab,more,records,zones,buf,floor;split;[exact D|split;[exact V|split;[exact Floor|split;[exact Bound|split;[exact Key|split;[exact End|]]]]]].
exact(conj(YeZB _ _ _ prefix len _ _ Block)(conj Cell(conj(YeZB _ _ _ prefix len _ _ Buf)(YeZB _ _ _ prefix len _ _ Sk)))).
Qed.
End QU1.
Module QazZ.
Import Base Classical.
Import words.
Import panSem.
Import QU1 QUE QeX QlO Qe2 QLc.
Open Scope N_scope.
Lemma YeZE parts records zones bs tx buf pivot cell:let p:=n2w 88:word 64 in let n:=w2n cell+8-88 in let more:=YeZ6 parts p n in YU5 parts records zones bs tx buf pivot ->YcP more records zones cell 8 ->YU5 more records zones bs tx buf cell.
Proof.
intros p n more(B&T&_&Buf&Key)Cell;unfold YU5.
exact(conj(YeZB _ _ _ p n _ _ B)(conj(YeZB _ _ _ p n _ _ T)(conj Cell(conj(YeZB _ _ _ p n _ _ Buf)(YeZB _ _ _ p n _ _ Key))))).
Qed.
Theorem YeZF {F}(s:state 64 F)bs pl rows count bo arr tx log buf pivot dir floor packet bytes cell:YAv s bs pl rows count bo arr tx log buf pivot dir floor packet bytes ->104<=w2n cell ->w2n cell+8<=floor ->YAv s bs pl rows count bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads&IX)Low End.
pose(p:=n2w 88:word 64);pose(n:=w2n cell+8-88);pose(more:=YeZ6 parts p n).
destruct(YeZC s hp dir parts records zones floor cell Dir Floor Low End Bound)as(D&Cell).
exists hp,more,records,zones,old,fresh,ix.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r Member q k Seg;apply YeZB;exact(Sep r Member q k Seg).
- intros q k Seg;apply YeZB;exact(SI q k Seg).
- exact(YeZE _ _ _ _ _ _ pivot cell Regions Cell).
- intros q k Piece;apply Reads;eapply YxF;[exact Dir|intros;reflexivity|exact Piece].
Qed.
End QazZ.
Module Qaza.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qa0 Qdq QbE QaT Qbm QZ QG QJ Qab QU QT QN QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QoC Qek Q86.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q7B Qab QavR QOQ QeN Qawr QaJ.
Theorem YeZG {F}(initial x u:state 64 F)f body addr bs pl rows n bo arr tx log builder msg fence first:code initial=Yi ->reached QG.entry_call initial YbX x ->List.In(f,body)Yqi ->reached YbX x body u ->Ya u(strlit "addr")addr -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log builder msg fence first ->exists hp r,Yn x hp/\Ybl x hp r/\Yl x tx 16=Word(Yo r) /\ Yaw r=20/\Ycg 20(YV r)addr.
Proof.
intros C Start Target At K Captured G.
destruct(YeDi initial x u f body addr C Start Target At K)as(item&finish&aw&i&value&Aw&T&I&Call&Frame).
destruct G as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Rows&_&Group&_).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybv x tx _ _ spec Rows Member)as(xs&r&ys&Eq& (_&Field) &Width&_).
change(Yl x tx 16=Word(Yo r))in Field;change(Yaw r=20)in Width.
assert(In:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group r In))as Ready.
exists hp,r;split;[exact H|split;[exact Ready|split;[exact Field|split;[exact Width|]]]].
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(Yj item)=memaddrs(Yj x));now rewrite Frame).
pose proof(YeGO x hp r Ready item Dom ltac:(intros b len a Seg Cell;change(memory(Yj item)a=memory(Yj x)a);now rewrite Frame))as Classified.
assert(Name:aw=Yo r)by(pose proof(Captured aw Aw);congruence).
destruct(Yblf item finish(Yo r)i _ _ ltac:(now rewrite<-Name)I Classified Call)as[Bad|(key&val&E&Fit&Q)];[discriminate Bad|].
injection E as -> ->;rewrite Width in Fit,Q;exact(conj Fit Q).
Qed.
End Qaza.
Module Q7I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qae Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaR Qa0 QaT QbE Qas QaJ QcF QZ QeN.
Definition YnD {F}(x u:state 64 F)tx:=Yl u tx 16=Yl x tx 16/\forall aw,Yl x tx 16=Word aw ->forall off,List.In off[0;8;32;40;48;80] ->Yl u aw off=Yl x aw off.
Lemma YeZH {F}(x u:state 64 F)bs tx msg fence first owns:Y7 u bs tx msg fence first owns ->YnD x u tx ->forall h r,Yn x h ->Ybl x h r ->Yl x tx 16=Word(Yo r) ->Yaw r=20 ->exists top,Ybl u top r/\Yl u tx 16=Word(Yo r).
Proof.
intros(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Rows&_&Group&_) (Slot&Fields)h r H R Aw Width.
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybv u tx _ _ spec Rows Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl u tx 16=Word(Yo q))in Field.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group q Iq))as Q.
assert(Address:Yo q=Yo r)by congruence.
assert(D:YEc u(Yo r)=YEc x(Yo r)).
{ unfold YEc,YQU;repeat rewrite(Fields _ Aw)by(cbn;tauto);reflexivity. }
assert(q=r)by(rewrite<-(YrX u top q Q),Address,D;exact(YrX x h r R));subst q.
exists top;split;[exact Q|congruence].
Qed.
End Q7I.
Module Qazb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qau Qaa Qat QaQ QT QJ Qab QeX QdO QavI Qef.
Open Scope N_scope.
Import QLc Qa0 QaT QbE Qas QeX QZ.
Lemma YeZI parts records zones base len cell:YcP parts records zones base len ->YD base len cell ->YcP parts records zones cell 8.
Proof.
intros((q&cap&Known&Lower&Upper) &Recs&Lists)(L&H).
split;[exists q,cap;split;[exact Known|split;lia]|split].
- intros ad I;destruct(Recs ad I);unfold YU in*;lia.
- intros ad k p n I Z;destruct(Lists ad k p n I Z);unfold YU in*;lia.
Qed.
Definition YeZJ {F}(s:state 64 F)tx(cell:word 64):=cell=(tx+n2w 16)%w \/exists aw off,Yl s tx 16=Word aw/\List.In off[0;8;32;40;48;80] /\cell=(aw+n2w off)%w.
Lemma YeZK {F}(s:state 64 F)bs pl rows count bo arr tx log buf pivot dir floor packet bytes cell:YAv s bs pl rows count bo arr tx log buf pivot dir floor packet bytes ->YeZJ s tx cell ->YAv s bs pl rows count bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads&IX)Field.
destruct Regions as(Bs&Tx&Pivot&Buf&Key).
assert(Slot:forall b len off,YcP parts records zones b len ->off+8<=len ->YcP parts records zones(b+n2w off)%w 8).
{ intros b len off Protected Fit;apply(YeZI _ _ _ b len _ Protected).
destruct Protected as((q&cap&Known&L&E) &_).
pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known)as(Q&Size&Top).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Region:YcP parts records zones cell 8).
{ destruct Field as[->|(aw&off&Row&Off& ->)];[apply(Slot _ _ _ Tx);lia|].
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybv s tx _ _ spec T Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl s tx 16=Word(Yo q))in Field;rewrite Row in Field;injection Field as ->.
assert(In:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
apply(Slot _ 88 _(Sep q In _ _(or_introl(conj eq_refl eq_refl))));cbn in Off;lia. }
exists hp,parts,records,zones,old,fresh,ix;do 18(split;[shelve|]). Unshelve. all:try assumption.
exact(conj Bs(conj Tx(conj Region(conj Buf Key)))).
Qed.
End Qazb.
Module Qazc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qau Qat QaQ QbU Qcv QG QQ QT QN QJ QY Qab QU Qad QeX QdO QcH QavI QatG Qef.
Open Scope N_scope.
Import QazX QaT Qas QeX Qazb QavJ QOQ QiL.
Theorem YeZL {F}(start en b u z:state 64 F)hp dir parts records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp dir parts records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\forall a,YcI key 20 a ->exists base len,parts base len/\YD base len a) ->exists top more rs zs,w2n hp<=w2n top<=w2n Yy/\YpJ hp parts records zones more rs zs/\ YcW z top dir more rs zs/\ forall base len a,YcP parts records zones base len ->YD base len a ->memory z a=memory u a.
Proof.
intros M Base Root Target Look Build At Run Dir Al Bound Operand.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Yqi));apply in_map_iff;exists(f,cmd);auto. }
assert(Body:List.In cmd YZB).
{ change(List.In cmd(map snd Yqi));apply in_map_iff;exists(f,cmd);auto. }
destruct(YeD8 start en u z cmd hp dir parts records zones rv Body M Base Root(reached_trans _ _ _ _ _ _ Build At)Dir Al(proj2 Bound)ltac:(intros key K;destruct(Operand key K);auto)Run)as(top&more&rs&zs&Grow&Step&End).
exists top,more,rs,zs;split;[exact Grow|split;[exact Step|split;[exact End|]]].
intros p len a Region Within;exact(YeZ4 start en b u z a hp dir parts records zones f vs cmd ls rt rv M Base Root Names Look Build At Run Dir Al Bound Operand(YeZI parts records zones p len a Region Within)).
Qed.
End Qazc.
Module QY3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qld QeB QEf QeX Qau QdO Qae QaQ QQ QJ QiL.
Open Scope N_scope.
Theorem YeZM {F}(s t:state 64 F)hp top tab parts records zones packet bytes:YcW s hp tab parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n hp+24<=w2n top ->w2n hp<=w2n packet ->w2n packet+bytes<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b len,YeW s hp tab parts records zones b len ->forall a,YD b len a ->memory t a=memory s a) ->let more:=YqW parts hp top in YcW t top tab more records zones/\YcP more records zones packet bytes.
Proof.
intros D M Dom End Ptr Grow Low High Name Frame more.
split;[apply(YqC s t hp top tab parts more records zones D M Dom End Ptr ltac:(lia) (or_intror(conj eq_refl Grow))Name Frame)|].
split;[exists hp,(w2n top-w2n hp);split;[right;auto|lia]|].
destruct D as(_&_&_&Bounds&_&Cat);destruct Cat as[_ Rows _ _ _ Lim].
split.
- intros ad I;destruct(Rows ad I)as(q&cap&Known&Lower&Upper);specialize(Bounds q cap Known);left;lia.
- intros ad k q cap I R;specialize(Lim ad k q cap I R);left;lia.
Qed.
Lemma YeZN {F}(s t:state 64 F)hp top tab parts records zones more rs zs packet bytes:YcW s hp tab parts records zones ->YcP parts records zones packet bytes ->YpJ hp parts records zones more rs zs ->YcW t top tab more rs zs ->YcP more rs zs packet bytes/\ forall b len,YeW t top tab more rs zs b len ->YU b len packet bytes.
Proof.
intros D P Step Final.
destruct(proj1 P)as(q&cap&Q&L&U);destruct D as(_&_&_&B&_);specialize(B q cap Q).
pose proof(Y1i hp _ _ _ _ _ _ _ _ P ltac:(lia)Step)as Next.
split;[exact Next|];destruct Next as(Cover&Rows&Zones);destruct Final as(_&_&_&_&_&Cat).
exact(YDN t top tab more rs zs packet bytes Cat Cover Rows Zones).
Qed.
End QY3.
Module Qk3.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qe2 Qat Qbi QbO Qa0 QeX Qc2 Qnr Qau QfS Qae QaJ QaT Qa9 QT QJ QZ QaQ Qb5 QeB Qbh QiN QdO Qbm QbE Qdq QeH Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa QiN QbO Qab QJ QaJ Qau Qae.
Open Scope N_scope.
Import Qbh Qbi Qbm QbE Qdq Qa0 Qa9 Qmu QlO QLc QiL QCf.
Definition YXx {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor packet bytes(extra:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YAR ->Prop):Prop:=let builder:=BuilderKeyBuffer buf in let regular:=YdP(YbE bs pl rows n log bo arr builder tx)tx in exists hp segments records zones old fresh index,Yn s hp/\YcW s hp directory segments records zones/\ List.Forall2(YaU s bs)(block_rows++[YaL])old/\ List.Forall2(YaU s tx)tx_rows fresh/\ Ydn s hp regular(old++fresh) /\ (forall r,List.In r(old++fresh) -> (List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)) ->YaB s hp r) /\ (forall r,List.In r(old++fresh) ->YvK segments records zones r) /\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) /\ Yaw index=28/\w2n arr+128<=w2n(Yo index) /\YaB s hp index/\ Yau(YPu bs tx(old++fresh))index/\Yau(fun b len=>b=buf/\len=64)index/\ YvK segments records zones index/\YxE directory records zones floor/\floor<=w2n hp/\ YU5 segments records zones bs tx buf cell/\extra hp segments records zones/\ (forall b len,YV index b len ->YU b len packet bytes).
Theorem YeZO {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes(extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YAR ->Prop):YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall hp parts records zones old fresh,YcW s hp dir parts records zones ->YU5 parts records zones bs tx buf cell ->List.Forall2(YaU s tx)tx_rows fresh ->Ydn s hp(YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) -> (forall r,List.In r(old++fresh) ->YvK parts records zones r) ->extra hp parts records zones ->exists top more rs zs,w2n hp<=w2n top/\ YpJ hp parts records zones more rs zs/\ YcW t top dir more rs zs/\ (forall base len a,YcP parts records zones base len ->YD base len a ->memory t a=memory s a) /\ ending top more rs zs) ->YXx t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads&IX)Dom Byte Global Advance.
destruct(Advance hp parts records zones old fresh Dir Regions T Group Sep Reads)as(top&more&rs&zs&Grow&Step&End&Keep&Next).
assert(Below:forall b len,YcP parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,YcP parts records zones b len ->YcP more rs zs b len).
{ intros b len R;exact(Y1i hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
assert(Move:forall r,YaB s hp r ->YvK parts records zones r ->YaB t top r).
{ intros r(Base&W&Wide&Live)S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a(S b len Seg)Inside). }
pose proof Regions as(Bs&Tx&Cell&Buf&Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep tx 72 a Tx))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*eapply YlZ;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a(Sep r I b len Seg)).
*split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|exact(Sep r I)].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(Keep tx 72 _ Tx).
unfold YD;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready Safe)|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(YeA1 hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
Definition YnC {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes:=YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun _ parts records zones=>YcP parts records zones packet bytes).
Lemma YeZP {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes:YnC s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX).
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[|exact IX];destruct Packet as(Cover&Rows&Zones);destruct Dir as(_&_&_&_&_&Cat).
exact(YDN s hp dir parts records zones packet bytes Cat Cover Rows Zones).
Qed.
End Qk3.
Module QWs.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QiN QeR Qab QJ QaJ Qae Qad.
Open Scope N_scope.
Import Qbh Qbi Qbm QbE Qdq Qa0 Qa9 QaR QaT.
Theorem YBr {F}(s:state 64 F)bs tx msg fence first hp owns:Y7 s bs tx msg fence first owns ->Yn s hp ->exists old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old/\ List.Forall2(YaU s tx)tx_rows fresh/\List.Forall2(YaU s msg)message_access_rows warm/\ Ydn s hp owns((old++fresh)++warm) /\forall(t:state 64 F)stop,Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists old,fresh,warm;refine(conj Block(conj Tx(conj Warm(conj Gr _)))).
intros t stop Stop Al Span BG TG Dom Byte Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QWs.
Module Qw6.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qat Qbi QeX Qau QfS QaJ QaD QaT Qa9 QT QJ QaQ QiN QdO QbE Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QiN Qab QJ QaJ Qau.
Open Scope N_scope.
Import Qbi QbE Qa9 QqA Qmu QlO QiL QCf Qpl.
Definition YC0 {F}(s:state 64 F)hp parts records zones msg:=YcP parts records zones msg 176/\ exists warm,List.Forall2(YaU s msg)message_access_rows warm/\ forall r,List.In r warm ->Ybl s hp r/\YvK parts records zones r.
Lemma YeZQ {F}(s:state 64 F)hp parts records zones msg:YC0 s hp parts records zones msg ->forall warm,List.Forall2(YaU s msg)message_access_rows warm -> (forall r,List.In r warm ->Ybl s hp r) ->forall r,List.In r warm ->YvK parts records zones r.
Proof.
intros(_&ws&W&Group)warm B Ready r I.
assert(ws=warm)by(exact(Yif s hp hp msg _ _ _ W B(fun r J=>proj1(Group r J))Ready));subst warm;exact(proj2(Group r I)).
Qed.
Theorem YeZR {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:YcW s hp dir parts records zones ->YpJ hp parts records zones more rs zs ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YC0 s hp parts records zones msg -> (forall b len a,YcP parts records zones b len ->YD b len a ->memory t a=memory s a) ->YC0 t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte(Msg&warm&Bind&Items)Keep.
assert(Below:forall b len,YcP parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,YcP parts records zones b len ->YcP more rs zs b len).
{ intros b len R;exact(Y1i hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base&W&Wide&Live) &Sep);split.
+split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte(fun b len a Seg=>Keep b len a(Sep b len Seg))).
+intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End Qw6.
Module Qazd.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qat Qbi Qa0 QeX Qau QfS Qae QaJ QaD QaT Qa9 QT QJ QaQ QaR QiN QdO Qbm Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QiN Qab QJ QaJ Qau Qae Qad.
Open Scope N_scope.
Import Qbi Qbm Qa0 Qa9 QaR QqA Qmu QlO QCf QWs.
Theorem YeZS {F}(s t:state 64 F)bs tx msg fence first hp stop owns reg parts records zones old fresh:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Ydn s hp reg(old++fresh) -> (forall r,List.In r(old++fresh) ->YvK parts records zones r) ->YcP parts records zones bs 80 ->YcP parts records zones tx 72 ->YcP parts records zones msg 176 -> (forall warm,List.Forall2(YaU s msg)message_access_rows warm -> (forall r,List.In r warm ->Ybl s hp r) ->forall r,List.In r warm ->YvK parts records zones r) -> (forall b len a,YcP parts records zones b len ->YD b len a ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros Tables H Top Al Grow BG TG Dom Byte B T Group Sep Bs Tx Msg Heat Keep.
destruct(YBr s bs tx msg fence first hp owns Tables H)as(os&fs&ws&Block&Tr&W&Gr&Recover).
assert(Part:forall r,List.In r(os++fs) ->Ybl s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(Eb:old=os).
{ apply(Yif s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Part;apply in_or_app;now left]. }
assert(Et:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Part;apply in_or_app;now right]. }
subst os fs;apply(Recover t stop Top Al Grow BG TG Dom Byte).
intros a[C|[C|[C|(r&b&len&I&Seg&C)]]];[exact(Keep _ _ a Bs C)|exact(Keep _ _ a Tx C)|exact(Keep _ _ a Msg C)|].
apply(Keep b len a);[|exact C];apply in_app_or in I as[A|Hot];[exact(Sep r A b len Seg)|].
exact(Heat ws W(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r Hot b len Seg).
Qed.
End Qazd.
Module Qaze.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qau Qae Qat QaQ QbU Qcv QG QQ QT QN QJ Qaf QY Qab QU QeX QdO QcH QavI Qef.
Open Scope N_scope.
Import QaR Qa0 Qbi QaT Qas QeX Qbm QaJ QOQ Qazc QeN Qazd Qmu QaD Qag QhB Qaq Qci Qce QG QvW Qa6 Qy0.
Theorem YeZT {F}(start en b u z:state 64 F)bs tx msg fence first hp dir parts records zones owns reg old fresh f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Y7 u bs tx msg fence first owns ->YcW u hp dir parts records zones ->sourceBase<=w2n hp ->List.Forall2(YaU u bs)(block_rows++[YaL])old ->List.Forall2(YaU u tx)tx_rows fresh ->Ydn u hp reg(old++fresh) -> (forall r,List.In r(old++fresh) ->YvK parts records zones r) ->YcP parts records zones bs 80 ->YcP parts records zones tx 72 ->YcP parts records zones msg 176 -> (forall warm,List.Forall2(YaU u msg)message_access_rows warm -> (forall r,List.In r warm ->Ybl u hp r) ->forall r,List.In r warm ->YvK parts records zones r) -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\ forall a,YcI key 20 a ->exists base len,parts base len/\YD base len a) ->Y7 z bs tx msg fence first owns.
Proof.
intros M Base Root Target Look Build At Run Tables Dir Low B T G Sep Bs Tx Msg Heat Operand.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build At))as Here.
pose proof(YN _ _(proj1 M)_ _ Here)as Code.
assert(Safe:Yg8 cmd=true/\keeps_key(strlit "bs")YdE cmd=true/\keeps_key(strlit "ts")YBV cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;repeat split;reflexivity. }
destruct Safe as(Pure&Block&Tr).
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&TxEnd&Fence&After&Top&_).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YeZL start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(stop&more&rs&zs&Grow&Step&End&Keep).
assert(Range:YgZ u).
{ exists hp;split;[exact Ptr|exact(conj Low(conj Max Al))]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(cmd,u)Here Pure _ _ Run Logic.I(N.le_0_l _)Range)as(h&P&_&_&Align).
pose proof(proj1 End)as Final;unfold Yn in Final;rewrite Final in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(YeZS u z bs tx msg fence first hp stop owns reg parts records zones old fresh Tables Ptr Final Align Grow(Yao _ _(proj1 block_pointer_after_init)(cmd,u)Code Block _ _ Run) (Yao _ _(proj1 message_transaction_pointer)(cmd,u)Code Tr _ _ Run)Dom Byte B T G Sep Bs Tx Msg Heat Keep).
Qed.
End Qaze.
Module QfO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qau Qae Qat QaQ QbU Qcv QG QQ QT QN QJ Qaf QY Qab QU QeX QdO QcH QavI Qef.
Open Scope N_scope.
Import QaR QLc Qa0 Qbi QaT QbE Qas QeX QaJ Qek QcF QZ Q7I QOQ Qk3 QY3 Qazc Qav8 QeN Qb5 Qaza Qag Qw6 Qaze Qmu.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=Y7 s bs tx msg fence first owns/\YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcP parts records zones packet bytes/\YC0 s hp parts records zones msg).
Lemma YeZU {F}(u:state 64 F)tx hp old fresh reg parts records zones:List.Forall2(YaU u tx)tx_rows fresh ->Ydn u hp reg(old++fresh) -> (forall r,List.In r(old++fresh) ->YvK parts records zones r) -> (forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)) ->forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\ forall a,YcI key 20 a ->exists base len,parts base len/\YD base len a.
Proof.
intros Rows Group Sep Index. intros key K;destruct(Index key K)as(r&h0& (Fit&Words) &R&Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybv u tx _ _ spec Rows Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl u tx 16=Word(Yo q))in Field.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Yba u h0 hp r q R(proj1(proj1 Group q Iq)));congruence).
subst q;split;[exact Fit|intros a W;destruct(Words a W)as(p&l&Piece&C)].
destruct(proj1(Sep r Iq p l Piece))as(q&cap&Known&Lower&Upper);exists q,cap;split;[exact Known|unfold YD in*;lia].
Qed.
Theorem YeZV {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)) ->registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M Base Root Target Look Build At Run Low(Tables&Cat)Index.
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
pose(Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>YeZU u tx hp old fresh reg parts records zones Rows Group Sep Index).
split.
- destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Packet&Heat) &IX).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Regions as(Bs&Tr&_).
eapply YeZT;[exact M|exact Base|exact Root|exact Target|exact Look|exact Build|exact At|exact Run|exact Tables|exact Dir|lia|exact B|exact T|exact G|exact Sep|exact Bs|exact Tr|exact(proj1 Heat)|exact(YeZQ _ _ _ _ _ _ Heat)|exact(Operand _ _ _ _ _ _ _ T G Sep)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key(Yag false)YeCq cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
eapply YeZO;[exact Cat|exact Dom|exact Byte|exact(Yao _ _ vector_index_closed(cmd,u)Code Key _ _ Run)|].
intros hp parts records zones old fresh Dir Regions T G Sep(Packet&Heat).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeZL start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))as(top&more&rs&zs&Grow&Step&End&Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
+exact(proj1(YeZN u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+exact(YeZR u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Heat Keep).
Qed.
Theorem YeZW {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M Base Root Target Look Build Scan At Run Low Cat Rx Capture Retained.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
refine(YeZV start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build Here Run Low Cat _).
intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&Width&Words).
destruct(YeZH x u bs tx msg fence first owns(proj1 Cat)Retained h r Ptr Row Field Width)as(top&Now&Slot);exists r,top;auto.
Qed.
Theorem YZg {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Y7 s bs tx msg fence first owns/\YAv s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|apply YeZP];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End QfO.
Module Qazf.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qat QbV Qa0 QeX Qau QfS Qae QaT Qa9 QQ QT QJ QZ QaQ Qld QeB Qbh QaR QiN QdO Qbm QbE Qdq Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa QiN QQ Qab QJ Qau Qae.
Open Scope N_scope.
Import Qbh Qbm QbE Qdq Qa0 Qa9 QaR QqA QlO QCf QfO Qw6 QWs Qpl.
Theorem YeZX {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (p=buf/\len=64 \/p=YE bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)Choice Before After Own G Dom Byte Write.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YU b n p len ->YD b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YBr s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yif s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yif s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YD b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:YcP parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcW t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(YqC s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YDN s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YV r b k ->YD b k a ->memory t a=memory s a) ->YaB t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Ydw s hp index b k Ready S);lia. }
assert(HeatT:YC0 t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeZQ s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YlZ;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YD;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj Packet HeatT).
Qed.
End Qazf.
Module Qazg.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat Qa0 QfS QaT Qa9 QT QJ QZ QaQ Qbh QaR QiN QdO QbE Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa QiN Qab QJ.
Open Scope N_scope.
Import Qbh QbE Qa0 Qa9 QaR QlO QCf.
Definition YeZY {F}(s t:state 64 F)tx(row:record_table):=Yl t tx(record_offset row)=Yl s tx(record_offset row) /\forall tab,Yl s tx(record_offset row)=Word tab ->forall off,List.In off[0;8;32;40;48;80] ->Yl t tab off=Yl s tab off.
Lemma YeZZ {F}(s t:state 64 F)tx spec:Yj t=Yj s ->YeZY s t tx spec.
Proof. intros E;split;[exact(f_equal(fun z=>Yl z tx(record_offset spec))E)|intros tab _ i _;exact(f_equal(fun z=>Yl z tab i)E)]. Qed.
Lemma YeZa {F}(s u t:state 64 F)tx spec:YeZY s u tx spec ->YeZY u t tx spec ->YeZY s t tx spec.
Proof. intros(A&B)(C&D);split;[exact(eq_trans C A)|intros tab T i I;exact(eq_trans(D tab(eq_trans A T)i I)(B tab T i I))]. Qed.
Lemma YMI spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. unfold tx_rows;intros I;repeat destruct I as[<-|I];cbn;try lia;contradiction. Qed.
Lemma YeZb {F}(s t:state 64 F)bs tx msg fence first owns p len spec:List.In spec tx_rows ->Y7 s bs tx msg fence first owns ->owns p 64 ->len<=64 ->w2n p+len<=w2n tx -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YeZY s t tx spec.
Proof.
intros Ms;pose proof(YMI spec Ms)as Fit;intros(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&_&_&_&Rows&_&Group&_)Own Size Low Write.
split;[unfold Yl;apply Write;right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I.
destruct(Ybv s tx _ _ spec Rows Ms)as(xs&q&ys&Eq& (_&Field) &Width&Str).
change(Yl s tx(record_offset spec)=Word(Yo q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base&W&Wide&Live) &Apart).
assert(Seg:YV q(Yo q)88)by(left;auto).
pose proof(YcE s hp _ _ _ _ Live Base Wide _ _ Seg)as(_&_&End).
unfold Yl;apply Write;assert(off+8<=88)by(cbn in I;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(Apart p 64 _ _ Own Seg);[right|left];lia.
Qed.
End Qazg.
Module Qazh.
Import Base.
Import words.
Import panSem.
Import QaT Qat QbE Qcx Qau Qa9 Qaa QZ Qae Qazg Qa0 Qab.
Open Scope N_scope.
Definition YeZc {F}(ref s:state 64 F)tx spec p:=Yl s tx(record_offset spec)=Word p/\ forall a,YD p 88 a ->memory s a=memory ref a.
Lemma YeZd {F}(ref s t:state 64 F)tx spec p:Yj t=Yj s ->YeZc ref s tx spec p ->YeZc ref t tx spec p.
Proof.
intros Same;change(YeZc ref(Yj s)tx spec p ->YeZc ref(Yj t)tx spec p);now rewrite Same.
Qed.
Lemma YeZe {F}(ref s t:state 64 F)tx spec p:List.In spec tx_rows ->w2n tx+72<=dimword 64 -> (forall a,YD tx 72 a \/YD p 88 a ->memory t a=memory s a) ->YeZc ref s tx spec p ->YeZc ref t tx spec p.
Proof.
intros Mem Bound Keep(Slot&Seen);split.
- unfold Yl in*;rewrite Keep;[exact Slot|left;unfold YD].
pose proof(YMI _ Mem);rewrite Yq by lia;lia.
- intros a C;rewrite(Keep a(or_intror C));exact(Seen a C).
Qed.
Lemma YeZf {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp spec p:Ya6 s bs pl rows n bo arr tx log builder ->Yn s hp ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word p ->w2n tx+72<=w2n hp/\w2n p+88<=w2n hp.
Proof.
intros(h&os&fs&Ptr&_&_&_&TxFit&_&_&Bl&Tr&_&Gr&_)H Mem Slot.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split;[exact TxFit|].
destruct(Ybv s tx _ _ spec Tr Mem)as(xs&q&ys&Eq& (_&Q) &_).
rewrite Slot in Q;injection Q as ->.
assert(Member:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1(proj1 Gr q Member))as(L&_&Wide&Live).
exact(proj2(proj2(Yh1 s hp _ _ _ _ Live L Wide(Yo q)88(or_introl(conj eq_refl eq_refl))))).
Qed.
End Qazh.
Module Q6E.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qdr QxH QaE QZ QaL QaT Qa0 Qcx Qazh Qaa Qae.
Import ListNotations.
Open Scope N_scope.
Definition YNN {F}(s:state 64 F)tx log address:=w2n tx+72<=w2n address/\w2n log+YP<=w2n tx/\ FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ Yl s tx 32=Word address/\Yan s address 24(n2w 0) /\ forall off,List.In off[16;24;48;64] ->exists p,Yl s tx off=Word p/\YeB s p.
Theorem YeZg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp address:Ya6 s bs pl rows n bo arr tx log builder ->Yn s hp ->memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YNN s tx log address ->YNN t tx log address.
Proof.
intros Group Heap Dom Keep Keys(Addr&Before&Zero&Journal&Cap&Slot&Num&Owners).
set(outer:=Build_record_table 32 20 24 8).
assert(Outer:List.In outer tx_rows)by(apply(List.nth_error_In _ 3%nat);reflexivity).
destruct(YeZf s bs pl rows n bo arr tx log builder hp outer address Group Heap Outer Slot)as(Tx&Out).
assert(Cell:forall b off,w2n b+off+8<=w2n hp ->Yl t b off=Yl s b off).
{ intros b off Fit;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
refine(conj Addr(conj Before(conj _(conj _(conj _(conj _(conj _ _))))))).
- rewrite Keys by(cbn;tauto);exact Zero.
- rewrite Keys by(cbn;tauto);exact Journal.
- rewrite Keys by(cbn;tauto);exact Cap.
- rewrite Cell by lia;exact Slot.
- split;[rewrite Dom;exact(proj1 Num)|rewrite Cell by lia;exact(proj2 Num)].
- intros off Member;destruct(Owners off Member)as(p&P&Root).
assert(Binding:exists spec,List.In spec tx_rows/\record_offset spec=off).
{ destruct Member as[<-|[<-|[<-|[<-|[]]]]]; [exists(Build_record_table 16 20 24 32)|exists(Build_record_table 24 52 56 32)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;cbn;tauto. }
destruct Binding as(spec&InR&E).
assert(Head:w2n p+88<=w2n hp).
{ apply(proj2(YeZf s bs pl rows n bo arr tx log builder hp spec p Group Heap InR ltac:(now rewrite E))). }
assert(Fit:off+8<=72)by(destruct Member as[<-|[<-|[<-|[<-|[]]]]];lia).
exists p;split;[rewrite Cell by lia;exact P|unfold YeB in*;rewrite Cell by lia;exact Root].
Qed.
End Q6E.
Module Qazi.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbB QBI QyH QnL Qkf Qel QqE Qvl QER Qg6 QaX QaM QgM Qbb Qae Qby Qb5 Qji QaH QZ QUd QU Qad QN QT QJ Qaf QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QavW QxH Qag.
Local Example wrapper_result_rollback_globals:forallb(fun k=>forallb(Qag.entry_ok k YdMb)(functions guestAst)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeZh {F}(s t:state 64 F)msg ptr packet:code s=Yi ->Ya s(strlit "msg")msg ->Yqk s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybk,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame post last stop,reached Ybk s Ycq en/\evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\ reached Ybk s Ylp post/\Yj post=Yj mid/\ Ya post(strlit "out")packet/\evaluate(Ylp,post)=(Some(panSem.Return(ValWord packet)),last) /\ Yj t=Yj last/\Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\ table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(Yhh _ _ _ _(proj1 Ysu)_ _ _ _ _(reached_root Ybk s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y9w _ _ _ _ _ Path)as Steps;change(follows_route YpR YhO s Yd9 route)in Steps.
destruct(YTc s route Yd9 msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQp(strlit "out")Yd9 ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
destruct(YeDy route last packet msg(YN _ _ C _ _ Visit)Out Arg(YczF route last msg ptr _ Arg Read Low E)E)as(en&mid&frame&post&Enter&Body&EnFrame&Message&At&Frame&Bind&Results).
destruct(Ykq _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YzA s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yn in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(YN5 s route Yd9 packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yac packet(n2w 96))in*.
pose proof(reached_trans _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:Yn en stop)by(change(Yn(Yj en)stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_result_rollback_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yj en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(YCm key(Reflected key In)s route Yd9 packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbH _ _ _ _ Full).
- exact(QUd.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(Yj en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At) (conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qazi.
Module Q96.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qava QaX QaH QbB Qkf Qas Qby Qdw Qb3 Qacp QaD QxE QvB QZ QU Qab Qac QQ QJ Q6E Qazi.
Open Scope N_scope.
Theorem YeZi {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->Yqk s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YNN s tx log address ->evaluate(Ybk,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,YNN en tx log address/\ reached Ybk s Ycq en/\evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\ YaV en bs tx msg fence first(Yai owns packet stop) /\ YgU en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (YaV mid bs tx msg fence first(Yai owns packet stop) ->YgU mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV t bs tx msg fence first(Yai owns packet stop) /\ YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(YeZh s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(YpP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeDw s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(Ycyh s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YeZg s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
intros Mt Mc.
assert(Pt:YaV post bs tx msg fence first(Yai owns packet stop)).
{ change(YaV(Yj post)bs tx msg fence first(Yai owns packet stop));rewrite Post;exact Mt. }
pose proof(YCs mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(YeE8 post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yai owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own)) (or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia) (path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaV(Yj t)bs tx msg fence first(Yai owns packet stop));rewrite Final;exact Lt.
- exact(YCs last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Q96.
Module Qazj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qca QcK QxH Qag QN QT QJ.
Import ListNotations.
Local Fixpoint expand_callees(rounds:nat)(names:list funname):list funname:=match rounds with|O=>names|S n=>expand_callees n(List.fold_left(fun seen f=>List.fold_left(fun acc g=>if existsb(fun h=>bool_decide(h=g))acc then acc else g::acc) (callees(Ypj f))seen)names names)end.
Local Definition YeZj:=Eval vm_compute in expand_callees 12[strlit "ext_code_of"].
Local Definition in_lookup f:=existsb(fun h=>bool_decide(h=f))YeZj.
Local Lemma YeZk:List.Forall(fun k=>forallb(entry_ok k in_lookup)(functions guestAst)=true/\ keeps_key k in_lookup(Yh guestFn_ext_code_of)=true) [journal_key;strlit "journal";strlit "journal_cap"].
Proof. repeat constructor;vm_compute;reflexivity. Qed.
Theorem YeZl {F}(s t:state 64 F)res key:code s=Yi ->evaluate(Yh guestFn_ext_code_of,s)=(res,t) ->List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C E InK;destruct(proj1(List.Forall_forall _ _)YeZk key InK)as(Entries&Body).
exact(Yao _ _ Entries(_,s)C Body _ _ E).
Qed.
Theorem YeZm {F}(s t:state 64 F)res:code s=Yi ->evaluate(Yh guestFn_ext_code_of,s)=(res,t) ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof. intros C E;exact(YeZl s t res journal_key C E(or_introl eq_refl)). Qed.
End Qazj.
Module Qazk.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab QaM QaX QaE QaQ Qat.
Import QnT QaCs ProtectedGlobal Qag QaW.
Definition YeZn(p:prog 64):=negb(YbfY p)&&negb(keeps_key journal_key(fun _=>true)p).
Definition YeZo:prog 64:=Assign Global journal_key(Const(n2w 0)).
Definition YeZp:prog 64:=Assign Global journal_key(Op asm.Add[Var Global journal_key;Const(n2w 1)]).
Definition YeZq:prog 64:=Assign Global journal_key(Op asm.Sub[Var Global journal_key;Const(n2w 1)]).
Lemma YeZr:forall p,List.In p(Ye1 YeZn QG.entry_call) ->p=YeZo \/p=YeZp \/p=YeZq.
Proof.
change(forall p,List.In p ltac:(let xs:=eval vm_compute in(Ye1 YeZn QG.entry_call)in exact xs) ->p=YeZo \/p=YeZp \/p=YeZq).
intros p I;repeat destruct I as[<-|I];try contradiction;first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Definition YeZs(g:fmap mlstring(panSem.v 64)):=exists n,FLOOKUP g journal_key=Some(ValWord n) /\w2n n<=YbQ.
Theorem YeZt {F}(start:state 64 F):code start=Yi ->YeZs(globals start) -> (forall s,reached QG.entry_call start YeZp s ->YeZs(globals s) ->exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbQ) -> (forall s,reached QG.entry_call start YeZq s ->YeZs(globals s) ->exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\0<w2n n) ->forall p s,reached QG.entry_call start p s ->YeZs(globals s).
Proof.
intros C Init Inc Dec;apply(Ybfa[journal_key]YeZs).
- intros g h H(n&N&Le);exists n;rewrite(H _(or_introl eq_refl));auto.
- exact C.
- intros p s R Simple;destruct(keeps_key journal_key(fun _=>true)p)eqn:Keeps.
{ left;intros x[<-|[]];exact Keeps. }
right;assert(M:YeZn p=true)by(unfold YeZn;rewrite Simple,Keeps;reflexivity).
destruct(YeZr p(Yc7 YeZn _ _ _ _ C R M))as[->|[->| ->]];intros r t E Good Low Inv.
+rewrite evaluate_eqn in E;cbn[YeZo evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n2w 0);split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate].
+destruct(Inc s R Inv)as(n&N&Fit);rewrite evaluate_eqn in E;cbn[YeZp evaluate_body]in E.
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n+n2w 1)%w;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;change(YbQ)with 524288 in*;change(dimword 64)with 18446744073709551616;lia.
+destruct(Dec s R Inv)as(n&N&Pos);rewrite evaluate_eqn in E;cbn[YeZq evaluate_body]in E.
assert(V:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n-n2w 1)%w;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);destruct Inv as(m&Q&Fit);rewrite N in Q;injection Q as<-;change(w2n n-1<=YbQ);lia.
- exact Init.
Qed.
End Qazk.
Module Qazl.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab QaM QaX QaE QaQ Qat.
Import QaCs ProtectedGlobal Qag QaW.
Import Qmf Qazk.
Definition cap_key:=strlit "journal_cap".
Definition YeZu(p:prog 64):=negb(YbfY p)&&negb(keeps_key cap_key(fun _=>true)p).
Definition YeZv:prog 64:=Assign Global cap_key(Const(n2w YbQ)).
Example capacity_writer:Ye1 YeZu QG.entry_call=[YeZv].
Proof. vm_compute;reflexivity. Qed.
Definition YeZw(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\w2n w<=YbQ.
Lemma YeZx {F}(start:state 64 F):code start=Yi ->YeZw(globals start) ->forall p s,reached QG.entry_call start p s ->YeZw(globals s).
Proof.
intros C Seed;apply(Ybfa[cap_key]YeZw).
- intros g h H(n&N&Le);exists n;rewrite(H _(or_introl eq_refl));auto.
- exact C.
- intros p s R Simple;destruct(keeps_key cap_key(fun _=>true)p)eqn:Keeps.
{ left;intros x[<-|[]];exact Keeps. }
right;assert(M:YeZu p=true)by(unfold YeZu;rewrite Simple,Keeps;reflexivity).
pose proof(Yc7 YeZu _ _ _ _ C R M)as Site;rewrite capacity_writer in Site;destruct Site as[<-|[]].
intros r t E Good Low Inv;rewrite evaluate_eqn in E;cbn[YeZv evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n2w YbQ);split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|apply N.le_refl].
- exact Seed.
Qed.
Theorem YeZy {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->YeZs(globals t) /\YeZw(globals t).
Proof.
intro D;split;exists(n2w 0);split;try solve[vm_compute;discriminate].
all:eapply(YbfV _ _ guestAst s t false);[discriminate|exact D|vm_compute;reflexivity].
Qed.
End Qazl.
Module Qazm.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaQ Qa9 Qab QnT.
Import ProtectedGlobal.
Import QaB.
Import QaT.
Import Parameters.
Import Qc4 QcL Qax QaB Qbj.
Definition YeZz {F}(p:prog 64):=forall(s t:state 64 F)rv,evaluate(p,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n2w 0)).
Lemma Yea0 {F} p q:falls_through p=true ->@YeZz F q ->@YeZz F(Seq p q).
Proof. intros Fall IH s t rv E;destruct(YaG p q s t rv Fall E)as(u&_&Run);exact(IH u t rv Run). Qed.
Lemma Yea1 {F} x sh f es q:@YeZz F q ->@YeZz F(DecCall x sh f es q).
Proof.
intros IH s t rv E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&Args&Look&Call&Rest& ->);exact(IH _ u rv Rest).
Qed.
Lemma Yea2 {F}:@YeZz F(Yh guestFn_state_fresh_tx).
Proof.
unfold Yh;cbn[guestFn_state_fresh_tx body].
assert(End:@YeZz F(Seq(Assign Global journal_key(Const(n2w 0)))(panLang.Return(Const(n2w 0))))).
{ intros st fin rv E;destruct(YaG(Assign Global journal_key(Const(n2w 0)))_ st fin rv eq_refl E)as(u&A&B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _<-;cbn[empty_locals set_locals set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity. }
repeat first[exact End|apply Yea1|apply Yea0;[reflexivity|]].
Qed.
Lemma Yea3 {F}(s t:state 64 F):code s=Yi ->evaluate(fresh_tx_call,s)=(None,t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n2w 0)).
Proof.
intros C Run;destruct(Ydh s t None _ _ Run)as(b&ls&rt&rv&fin&En&E&Frame&Loc).
destruct En as(vs&Args&L&Tick).
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact(Yea2 _ fin rv E).
Qed.
End Qazm.
Module Qazn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJR Qe2 Qxc Qw5 QeH QeB QdO Qas Qcx Qaz QEC QeO QHD Qkt Qc7 QaU Qab Qic QaY QyJ Qb9 Qah Qan Qrq Qai QaB QN QT QJ QU QQ QG Qac QY QFD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHA bs pl rows count bo arr tx log buf cell directory floor).
Theorem Yea4 {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop): (forall x y,Yj y=Yj x ->observe x ->observe y) -> (forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->evaluate(YeEI block,x)=(None,y) ->observe x ->observe y) ->mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t/\observe t.
Proof.
intros Frames ObserveMark M W Seen Lo Hi A Witness Run.
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->evaluate(YeEI block,x)=(None,y) ->active_catalog y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YeEK x y bs pl rows count bo arr tx log buf cell directory floor block addr Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(ObserveMark x y block Map(conj Tables Catalog)Addr Mark SeenX)). }
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
destruct(YaG(YeEI true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(Ykz _ _ _ _ Returned))as Before.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem Yea5 input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out opt s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,Yj y=Yj x ->observe x ->observe y) -> (forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->evaluate(YeEI block,x)=(None,y) ->observe x ->observe y) ->observe s -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Frames ObserveMark Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Yea4 s t addr rv observe Frames ObserveMark(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd6P input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,YeW en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Ywb en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeDK input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeDN input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End Qazn.
Module Qazo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFD QxE Qu2 Qfv Qaw QbC QJR Qe2 Qby QdO Qas Qcx Qaz QEC Qc7 Qab Qic Qb9 Qah Qan Qai QaB QN QT QJ QU QQ QG Qac QY Qazn Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHA bs pl rows count bo arr tx log buf cell directory floor).
Theorem Yea6 input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,Yj y=Yj x ->observe x ->observe y) -> (forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->evaluate(YeEI block,x)=(None,y) ->observe x ->observe y) -> (forall x y hp,active_catalog x ->Yn x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Frames ObserveMark ObserveHeap Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YxI in Run,Site,Witness.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(Yea5 bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P Frames ObserveMark(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykz _ _ _ _ End))as Result.
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yaq out Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(Yaa _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(YeDx start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
exact(ObserveHeap b mid hp B Ptr Keep SeenB).
Qed.
End ActiveAccountLookup.
End Qazo.
Module Qazp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLA QFD Qfv QJR Qe2 QdO Qas Qcx Qaz QEC Qc7 Qab Qic Qb9 Qah Qan Qai QN QT QJ QU QQ QG Qac QY Qazo Qr5 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHA bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Ytw:= (Yh guestFn_get_code).
Theorem Yea7 input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,Yj y=Yj x ->observe x ->observe y) -> (forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->evaluate(YeEI block,x)=(None,y) ->observe x ->observe y) -> (forall x y hp,active_catalog x ->Yn x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->observe x ->observe y) -> (forall x y v,reached Yaq out Ytw x ->active_catalog x ->evaluate(Ytw,x)=(Some(panSem.Return v),y) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Frames ObserveMark ObserveHeap ObserveCode Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(Yea6 bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)input ctxt s0 k out account_entry mid addr lower a observe D Out(reached_trans _ _ _ _ _ _ Site Account) (AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Frames ObserveMark ObserveHeap(Frames s account_entry eq_refl Seen) (fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(YeER bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(ObserveCode code_entry post v(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End Qazp.
Module Qazq.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qbi Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import Qc2 QbO QhP QbE Qcx QkW.
Theorem Yea8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret:let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ya6 t bs pl rows n bo arr tx log builder/\ (forall peer p a,List.In peer tx_rows ->Yl s tx(record_offset peer)=Word p ->p<>tab ->YD p 88 a ->memory t a=memory s a) /\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros owns G Member Slot M T K V Fit Query Run.
pose proof(proj1(Ycz8 s t bs pl rows n bo arr tx log builder in_block row tab key value ret G Member Slot M T K V Fit Query Run))as Done.
destruct G as(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds).
set(specs:=if in_block then block_rows++[YaL]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaU s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yo item))by(congruence).
destruct(Ycy7 s t hp owns pre item post key value ret Group Unique Bounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YD b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
split.
2:{ split;[|exact W]. intros peer p x Mem Cell Diff InWord.
destruct(Ybv s tx _ _ peer Tx Mem)as(xs&q&ys&Eq& (_&Sl) &_).
change(Yl s tx(record_offset peer)=Word(Yo q))in Sl.
rewrite Sl in Cell;injection Cell as<-.
assert(Hq:List.In q(pre++item::post)).
{ rewrite<-ListEq;apply in_or_app;right;rewrite Eq;apply in_elt. }
apply(Keep(Yo q)88 x);[right;exists q;split;[|left;auto]|exact InWord].
apply in_app_or in Hq as[A|[E|B]];[apply in_or_app;auto|subst q;congruence|apply in_or_app;auto]. }
exact Done.
Qed.
End Qazq.
Module Qazr.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qhy QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qaz Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import Qc2 QbO QeO QbE Qcx Qio Qaz.
Import alignment.
Import Qazq.
Lemma Yea9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ (forall peer p target a,List.In peer tx_rows ->Yl s tx(record_offset peer)=Word p ->Yl s tx 40=Word target ->p<>target ->YD p 88 a ->memory t a=memory s a) /\ forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcI addr(record_key_size row)a ->exists b len,YdP(YbE bs pl rows n log bo arr builder tx)tx b len/\YD b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YD;rewrite(YoW addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(Yea8 en fin bs pl rows n bo arr tx log builder false row(Yo item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done&Peers&Words).
split;[change(Ya6(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split.
- intros peer p tar a Ip At Tar Diff C.
pose proof(proj2 Slot)as Field;change(Yl s tx 40=Word(Yo item))in Field.
rewrite Field in Tar;injection Tar as<-.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
apply(Peers peer p a Ip);[change(Yl(Yj en)tx(record_offset peer)=Word p);now rewrite Entry|exact Diff|exact C].
- intros b len a O C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qazr.
Module Qazs.
Import Base.
Import words.
Import panSem pan_commonProps.
Import Qcx QayF Qa0 Qbm QZ QaT Qat.
Open Scope N_scope.
Theorem YeaA {F}(s:state 64 F)bs pl rows n bo arr tx log builder i j a b p q:Ya6 s bs pl rows n bo arr tx log builder ->List.nth_error tx_rows i=Some a ->List.nth_error tx_rows j=Some b ->i<>j ->Yl s tx(record_offset a)=Word p ->Yl s tx(record_offset b)=Word q ->p<>q.
Proof.
intros(h&os&fs&_&_&_&_&_&_&_&Bl&Tr&Unique&_)A B Diff Slot Cell.
destruct(YFv _ _ _ i a Tr A)as(u&U& (_&Su) &_).
destruct(YFv _ _ _ j b Tr B)as(v&V& (_&Sv) &_).
rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
rewrite map_app in Unique;apply NoDup_app_remove_l in Unique.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i j).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.
Theorem YeaB {F}(s:state 64 F)bs pl rows n bo arr tx log builder a b p q:Ya6 s bs pl rows n bo arr tx log builder ->List.In a(block_rows++[YaL]) ->List.In b tx_rows ->Yl s bs(record_offset a)=Word p ->Yl s tx(record_offset b)=Word q ->p<>q.
Proof.
intros(h&os&fs&_&_&_&_&_&_&_&Bl&Tr&Unique&_)A B Slot Cell.
destruct(List.In_nth_error _ _ A)as(i&I);destruct(List.In_nth_error _ _ B)as(j&J).
destruct(YFv _ _ _ i a Bl I)as(u&U& (_&Su) &_).
destruct(YFv _ _ _ j b Tr J)as(v&V& (_&Sv) &_).
rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
pose proof(List.nth_error_In _ _ U)as Ou;pose proof(List.nth_error_In _ _ V)as Fv.
apply List.in_split in Ou as(xs&ys&Eq);rewrite Eq,<-app_assoc,map_app in Unique;cbn[map]in Unique.
intro Same;apply(List.NoDup_remove_2(map Yo xs)(map Yo(ys++fs))(Yo u)Unique).
rewrite<-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;right;exact Fv.
Qed.
End Qazs.
Module Qazt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qauj Qio Qazr Qcx Qac QQ QT QJ QZ Qaa Qa0 Qau Qbe Qaz QaT Qat Qazs Qazg QayF.
Open Scope N_scope.
Theorem YeaC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder i peer p rv:let buf:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->List.nth_error tx_rows i=Some peer ->i<>4%nat ->Yl s tx(record_offset peer)=Word p ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->forall a,YD tx 72 a \/YD p 88 a ->memory t a=memory s a.
Proof.
intros buf M G Sk Before End Ix Diff Slot Run a C.
pose proof(List.nth_error_In _ _ Ix)as Member;pose proof(YMI _ Member)as Off.
destruct(YeBm s t buf rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&_)|(u&mid&At&Key&Gl&Dom&Byte&Around&Write&Final&_)].
- now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Y9m s u bs pl rows n bo arr tx log builder G Before End Gl Dom Byte Around)as Gu.
pose proof G as(h&old&fresh&_&_&_&_&TxFit&_&_&_&Tx&_&Gr&_).
set(codeSpec:=Build_record_table 40 52 56 8).
destruct(YFv _ _ _ 4%nat codeSpec Tx eq_refl)as(row&AtCode& (_&Mark) &_).
change(Yl s tx 40=Word(Yo row))in Mark.
pose proof(YeaA s bs pl rows n bo arr tx log builder i 4%nat peer codeSpec p _ G Ix eq_refl Diff Slot Mark)as Ne.
destruct(YFv _ _ _ i peer Tx Ix)as(q&AtPeer& (_&Pq) &_).
rewrite Slot in Pq;injection Pq as Pq.
assert(Seg:YV q p 88)by(rewrite Pq;left;auto).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;eapply List.nth_error_In;exact AtPeer).
pose proof(proj2(proj1 Gr q InQ)buf 64 p 88(active_key_region bs pl rows n bo arr tx log builder)Seg)as Apart.
assert(Bound:w2n tx+72<=dimword 64)by(pose proof(w2n_lt h);lia).
assert(Cell:forall off,off+8<=72 ->Yl u tx off=Yl s tx off).
{ intros off H;unfold Yl;apply Around;right;rewrite Yq by lia;lia. }
pose proof(Yea9 u mid bs pl rows n bo arr tx log builder Mu Gu ltac:(fold buf;pose proof(w2n_lt tx);lia)Key Write)as(_&Peers&Records).
rewrite(f_equal fst Final:memory t=memory mid).
destruct C as[Rec|C].
+rewrite(Records tx 72 a(or_intror(conj eq_refl eq_refl))Rec);apply Around;right;unfold YD in Rec;lia.
+rewrite(Peers peer p(Yo row)a Member(eq_trans(Cell _ Off)Slot) (eq_trans(Cell 40 ltac:(lia))Mark)Ne C).
apply Around;unfold YD in C;unfold YU in Apart;lia.
Qed.
End Qazt.
Module Qazu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QEC Qcx Qa0 Qbm QaT QbO Qas Qab QaA QQ QN QT QJ QZ Qat QbE Qc2 QaL QU QcH Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QJR Qazq Qazs.
Theorem YeaD {F}(s t:state 64 F)bs pl rows n bo arr tx log buf(block:bool)addr i peer p:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->List.nth_error tx_rows i=Some peer ->i<>0%nat ->Yl s tx(record_offset peer)=Word p ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(YeEI block,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ (forall a,YD p 88 a ->memory t a=memory s a) /\ (forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->memory t a=memory s a).
Proof.
intros builder M Group Ix Diff Peer Lo Near Addr Run.
set(row:=if block then YaL else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaL]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yan s base(record_offset row)(Yo r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybv s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybv s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YGo kind)=Some(ValWord(Yo r))).
{ destruct block;cbn[kind base row]in*.
- exact(YEi s "bs" bs 72(Yo r)Bs Slot).
- exact(YEi s "ts" tx 8(Yo r)Ts Slot). }
change(evaluate(YGm kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YGo kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yj en=Yj s)by(reflexivity).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(exact Group).
assert(De:Yl en base(record_offset row)=Word(Yo r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcI addr(record_key_size row)a ->exists b len,owns b len/\YD b len a).
{ intros a In;rewrite Width in In.
refine(Yzg bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yo r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(Yea8 en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Headers&Keep).
split;[exact Tables|split;[|exact Keep]].
intros a Within.
pose proof(List.nth_error_In _ _ Ix)as InP.
assert(Ne:p<>Yo r).
{ destruct block.
- intros E;apply(YeaB s bs pl rows n bo arr tx log builder row peer(Yo r)p Group Member InP(proj2 Slot)Peer);symmetry;exact E.
- exact(YeaA s bs pl rows n bo arr tx log builder i 0%nat peer row p(Yo r)Group Ix eq_refl Diff Peer(proj2 Slot)). }
exact(Headers peer p a InP Peer Ne Within).
Qed.
End Qazu.
Module Qazv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLA Qu4 QFD Qe2 QdO Qas Qcx Qaz QEC Qab QyJ Qb9 Qah Qan Qai QN QT Qaf QJ QU QQ QG Qac QY Qazo Qr5 Qazp Qazh Qazt Qazu QaT Qat Qa0 QZ Qau Qa9 Qh9 QhW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHA bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Ytw:= (Yh guestFn_get_code).
Theorem YeaE input ctxt s0 k out s t addr lower rv i spec p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->w2n bs<=w2n tx ->w2n bs<=w2n p ->Yl s tx(record_offset spec)=Word p ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YeZc s t tx spec p.
Proof.
intros D start Out Site Catalog Bound Front Lo Near Addr U P Ix Nr Nc TxAfter PeerAfter Slot Run Time.
pose proof(List.nth_error_In _ _ Ix)as Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
refine(proj2(Yea7 bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv(fun x=>YeZc s x tx spec p)D Out Site Catalog Bound Front Lo Near Addr U P _ _ _ _ _ _ Run Time)).
- intros x y Same;exact(YeZd s x y tx spec p Same).
- intros x y block Map(G&_)A E Seen.
destruct(YeaD x y bs pl rows count bo arr tx log buf block addr i spec p Map G Ix Nr(proj1 Seen)Lo Near A E)as(_&Head&Record).
pose proof G as(h&os&fs&_&_&_&_&TxFit&_).
apply(YeZe s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
intros a[C|C];[exact(Record tx 72 a(or_intror(conj eq_refl eq_refl))C)|exact(Head a C)].
- intros x y hp(G&_)H Keep Seen.
destruct(YeZf x bs pl rows count bo arr tx log builder hp spec p G H Member(proj1 Seen))as(Tr&Head).
apply(YeZe s x y tx spec p Member ltac:(pose proof(w2n_lt hp);lia));[|exact Seen].
intros a[C|C];apply Keep;unfold YD in C;lia.
- intros x y val Here(G&_)E Seen.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Here))as Map.
destruct(Yo3 input ctxt s0 k out _ x D Out Here)as(owner&Bs&Sk).
pose proof G as(h&os&fs&_&_&_&_&TxFit&B&_);rewrite B in Bs;injection Bs as<-.
pose proof(YwG input ctxt s0 k out _ x _ _ D Out Here B Sk)as Low.
apply(YeZe s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
exact(YeaC x y bs pl rows count bo arr tx log builder i spec p val Map G Sk ltac:(lia)ltac:(lia)Ix Nc(proj1 Seen)E).
- split;[exact Slot|intros;reflexivity].
- intros x y val Here(G&_)Ct E Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Out Visit)as Root.
destruct(YGE input ctxt s0 k out _ x D Out Visit)as(owner&nib&B&Nib&Nlo).
pose proof G as(h&os&fs&H&_&High&_&_&Bs&_);rewrite Bs in B;injection B as<-.
destruct(YeZf x bs pl rows count bo arr tx log builder h spec p G H Member(proj1 Seen))as(Tr&Head).
apply(YeZe s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
intros a C;apply(YkW x y a val(YN _ _(proj1 M)_ _ Root));[|exact E].
assert(Loc:w2n bs<=w2n a/\w2n a+8<=w2n h)by(destruct C as[C|C];unfold YD in C;lia).
exact(initialized_witness_word input ctxt s0 k x y h nib a lower val D Root H High ltac:(lia)Nib ltac:(lia)ltac:(lia)U P E Ct).
Qed.
End ExternalCode.
End Qazv.
Module Qazw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLA QFD Qe2 QdO Qas Qcx Qaz QEC Qab Qb9 Qan Qai QN QT QJ QU QG Qazo Qr5 Qazp QaT Qat Qa0 QZ Qau Qa9 Qaa Qazv Qei QeZ Qdr QaL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHA bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Ytw:= (Yh guestFn_get_code).
Theorem YeaF input ctxt s0 k out s t addr lower rv lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs<=w2n tx ->w2n tx+72<=w2n lo ->records_in_order s tx lo hi tx_rows ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yl t tx(record_offset spec)=Word p/\YeB t p/\Yan t p 24(n2w 0).
Proof.
intros D start Out Site Cat Bound Front Lo Near Addr U P TxAfter First Fresh Run Time i spec Ix Nr Nc.
destruct(YcRs s tx lo hi tx_rows spec(List.nth_error_In _ _ Ix)Fresh)as(p&stop&After& (Slot&Fit&keys&nodes&ord&half&Lay&_&Empty&_) &End).
destruct(YeaE bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv i spec p D Out Site Cat Bound Front Lo Near Addr U P Ix Nr Nc TxAfter ltac:(lia) (proj2 Slot)Run Time)as(Found&Words).
assert(Word:forall off,off+8<=88 ->Yl t p off=Yl s p off).
{ intros off H;unfold Yl;apply Words;unfold YD;rewrite Yq by(pose proof(w2n_lt stop);lia);lia. }
exists p;split;[lia|split;[exact Found|split]].
- unfold YeB in*;rewrite Word by lia;exact Empty.
- destruct Lay as(_&_&_&_&_&_&_&_&_& (Dom&Zero) &_).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|rewrite Word by lia;exact Zero].
Qed.
End ExternalCode.
End Qazw.
Module Qazx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnx Qr5 QFD Qcb Qe2 Qcx Qas QaiF QJh QkI Qc4 QAo Qfv Qavd Qave QaY Qan Qb9 QG QN QT QJ Qaf QQ Qac QY Qai QU Qab Qah Qaw Qu4 Qba Qa6 Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Import QxH Qazj Qazm Qag Qa6 QZ Qazw Qaz9 Qei Qdq Qa0 QaE QeA Qdr QaL QaT.
Theorem YeaG input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last tx log buf directory floor,w2n log+YP<=w2n tx/\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ (forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yl ready tx(record_offset spec)=Word p/\ YeB ready p/\Yan ready p 24(n2w 0)) /\ FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0)) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Yml ready/\ evaluate(Yml,ready)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock ready/\w2n YG<=w2n bs/\Yaj bs tx/\w2n arr+128<=floor/\ w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog ready bs pl rows n bo arr tx log buf cell directory floor/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeEG start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(YyN,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YyN mid)in Mid.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yil _ _ _ _ Fresh)in Target;exact Target. }
destruct(Ycv4 input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y6U start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo3 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(YwG input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YSp true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(YeEV start sys mid lower bs pl rows n bo arr M Base FreshSite U P ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed: (Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YeET bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out(reached_trans _ _ _ _ _ _ Site Visit) (YHA bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeEW input ctxt s0 k sys u finish hp target lower res D At(reached_trans _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(YeZm ent post _(proj1 Mm)Call).
exact(Yea3 sys mid(YN _ _(proj1 M)_ _ At)Fresh). }
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as Root;change(reached QG.entry_call start(YSp true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap&groupOld&groupFresh&_&_&_&GroupOrder&_&_&TxName&_).
destruct(YPJ start sys mid M Base FreshSite Fresh)as(tx0&stop&_&Begin&Tname&_&_&_&Rows0).
rewrite TxName in Tname;injection Tname as<-.
destruct(YeWe start sys mid M Base FreshSite Fresh)as(key0&tx0&endp&log0&outer0&_&_&_&_&LogOrder&_&_& (Tname&_&_&_&_&_&J0&Cap0&_) &_).
rewrite TxName in Tname;injection Tname as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yao _ _ Fixed(_,sys)(YN _ _(proj1 M)_ _ At) (eq_refl:keeps_key(strlit "journal")YdE Qc4.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as<-.
exists ready,last,tx,log,buf,directory,floor;split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(YeZl ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto)).
change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
rewrite(Yao _ _ Fixed(_,sys)(YN _ _(proj1 M)_ _ At) (eq_refl:keeps_key(strlit "journal")YdE Qc4.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbQ))).
rewrite(YeZl ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
split.
{ exact(YeaF bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev _ stop D Out(reached_trans _ _ _ _ _ _ Site Visit) (YHA bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia) (YboS mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime). }
split;[exact Zero|];split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yaj bs tx)by(unfold Yaj;lia).
destruct(YHA bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.
End Qazx.
Module Qazy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavf Qr5 Qcb QxE Qcx Qas QaD QFb Qb5 Qba Qb9 QSn QMq QQx QRc Qbw QkI Qd7 QaX Qbb QUd QG QN QT QJ QQ Qac QY Qah Qai QU Qab Qae Qaw Qan QvB QaL QZ Qahj Qd5 QbN Qaij Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Q9v Qazx Qazh QaE QxH Qdr Qa0 QaT Qazg Qaa.
Local Example system_constructor_rollback_globals:forallb(fun k=>tail_key_check k 6 YIB Yml) [journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeaH input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first, (exists address,w2n tx+72<=w2n address/\w2n log+YP<=w2n tx/\ FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ Yl wrapper tx 32=Word address/\Yan wrapper address 24(n2w 0) /\ forall off,List.In off[16;24;48;64] ->exists p,Yl wrapper tx off=Word p/\YeB wrapper p) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Yh5 wrapper/\ evaluate(Yh5,wrapper)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\ w2n YG<=w2n bs/\Yaj bs tx/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgU wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan wrapper msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeaG input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(ready&extlast&tx&log&buf&directory&floor&LogOrder&Journal&Cap&Headers&Zero&JournalName&Ready&Ext&Exit&Cl&_&Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd6U YIB Yml Yh5 ready extlast rv returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdD _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
destruct(Y28 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6Y start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YcyA input ctxt s0 k wrapper msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbH _ _ _ _ From).
pose proof(QUd.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YKc _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(YeDo ready hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(YeDw ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(YcyF ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdXx _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(parent&Self&Path).
pose proof(Ycu4 sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(YnB _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdZl start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals as Checks;rewrite List.forallb_forall in Checks.
exact(YKc _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yl wrapper tx(record_offset spec)=Word p/\YeB wrapper p/\Yan wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p&Pos&Slot&Root&Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(YeZf ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp spec p Group Ptr Mem Slot)as(_&Limit).
assert(KeepField:forall off,off+8<=88 ->Yl wrapper p off=Yl ready p off).
{ intros off H;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold Yl in*;rewrite Keep;[exact Slot|pose proof(YMI spec Mem);rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold YeB in*;rewrite KeepField by lia;exact Root|split].
+rewrite Dom;exact(proj1 Count).
+rewrite KeepField by lia;exact(proj2 Count). }
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split.
{ destruct(Empty 3%nat(Build_record_table 32 20 24 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(address&Pos&Slot&_&Count).
exists address;refine(conj Pos(conj LogOrder(conj _(conj _(conj _(conj Slot(conj Count _))))))).
- rewrite Js by(cbn;tauto);exact Zero.
- rewrite Js by(cbn;tauto);exact Journal.
- rewrite Js by(cbn;tauto);exact Cap.
- intros off[<-|[<-|[<-|[<-|[]]]]].
+destruct(Empty 1%nat(Build_record_table 16 20 24 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 2%nat(Build_record_table 24 52 56 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 5%nat(Build_record_table 48 32 32 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 7%nat(Build_record_table 64 52 56 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1). }
split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End Qazy.
Module Qazz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdw Qb3 Q9v Qcb QaD Qcx Qas Qqs QLa Qof QDF Qba QBu QbU QbB QaH Qgi QcZ Qfv Qbg Qan Qb9 Qai QaB Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qby Qaa QbX QaU QvB QaL Qt5 Q6E Q96 Qazy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YeaI input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first, (exists address,YNN process tx log address) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Ybk wrapper/\ evaluate(Ybk,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybk wrapper Ycq process/\ evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys Yec before/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YhR process msg te/\ Yaj bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgJ process msg bs/\ YgU process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaV process bs tx msg fence first owns/\ (YaV mid bs tx msg fence first owns ->YgU mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV returned bs tx msg fence first owns/\ YgU returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeaH input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&Fields) &JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YKb start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd2J input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6h input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfI val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YeZi wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YCs call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)Fields R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y92 wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YEs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YRW wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y4C wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yan process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yl process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yl in*;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:YhR process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned, (set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
assert(ExitFrame:Yj fin=Yj last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|].
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\ memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
End Qazz.
Module Qb00.
Import Qby Qae QPY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qak QbB QfX QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QcZ QBz QdR Qkd Qaf Qgk Qez QY Qah Qai QaH QgE QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qof QyH QaX QZ Qcx QMq Qa4 Qac Qavj Q6E QxH.
Local Definition YeaJ:=YeEe++[journal_key;strlit "journal";strlit "journal_cap"].
Local Example rollback_open_names_kept:forallb opening_group_key YeaJ=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbv QacM Qm6 QacN QaD Qaw Qrr Qlr QzZ Qji Qfv.
Lemma YeaK input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->YhR s msg te ->Ya6 s bs pl rows n bo arr tx log builder ->YNN s tx log address ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\YhR after msg te/\Ya6 after bs pl rows n bo arr tx log builder/\exists hp,YNN after tx log address/\table_heap_frame s after hp hp/\(forall key,List.In key YeaJ ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,Ydg s bs pl rows n bo arr tx log builder msg fence first ->YdH after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Old Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yhh _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycq s)Run)as(b&z&Path&At&_&E).
destruct(YsJ _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Ykq _ _ _ _ _ Path _ _ E)as(post2&Same2&Frame2);rewrite Run in Same2;injection Same2 as<-.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(YN _ _ C _ _ Root)as Cb;pose proof(Yal _ _ _ _ _ _ _ _ _ Cb Ybqp L)as ->.
destruct(YfI v(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQs 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y2h _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbSM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YDr _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y3K input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd2I s b msg Path Msg)as(Bm&Mem).
assert(Fb:YhR b msg te)by(unfold YhR,Yl in*;now rewrite Mem).
destruct(Yd2G input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg te Bm Fb)as(Link&Env&Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YY6 e mid _ Body)as Spent.
pose proof(Y8d start e(lower+1)M(Yaa _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YIz e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h&fp&sp& (_&_&S) &_&_&Lo&Bound&Hi&_).
pose proof(proj1(YbqZ e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y9w _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycq s root_open b)in Steps.
assert(Keys:forall key,List.In key YeaJ ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof rollback_open_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbU key _(YbM key 10)Yf3 Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YKc _ _ _ _ _ _ _(YN _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
pose proof G as(hp&old&fresh&H&Al&Hi&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite<-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(Y92 s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[|split;[exact Fr|split;[exact Keys|]]]].
{ apply(YeZg s after bs pl rows n bo arr tx log builder hp address G H(table_memory_domain _ _ _ _ Fr) (table_older_words _ _ _ _ Fr));[|exact Old].
intros key I;apply Keys;apply in_or_app;right;exact I. }
intros fence first Warm;set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yd7F s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold load_table;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl b msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
exact(Yd7E input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab(proj1 Fb)Bm Slot Tabs).
Qed.
End Qb00.
Module Q8o.
Import Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qf0 QgI Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL QbB QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QBz Qgk QaH QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QaX QMq Qa4.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycq&&call_global_check k(preserves_key k 10)Yf3.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qby Qase Qavi QaM.
Definition packet_read_layout {F}(s:state 64 F)bs bo out tab:=Ye5h s bs bo out tab/\YeEd s bs bo out tab.
End Q8o.
Module Qb01.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbI QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qbf Qaj Qdx QbK Qbk Qaq Qac Qaf Qgu Qbb.
Definition YqZ leaf allow:=Yfm(fun q=>(arithmetic_read_only(arithmetic_reader 5)q||leaf q)%bool)(YFY allow).
Local Opaque arithmetic_reader arithmetic_read_only Yfm Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Variable leaf:prog 64->bool.
Hypothesis sites:forall q,leaf q=true ->Yez root start P q.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YcR root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YeaL p:YqZ leaf allow p=true ->Yez root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YI q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:Yez root start Lift p).
{ refine(YAr root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;apply orb_true_iff in Pass as[Pure|Write].
+apply(Same x t);[exact(YdJ _(Yb3 5)q Pure x t r(YN _ _(proj1 mapped_start)_ _ At)E)|exact L].
+assert(Px:P x)by(apply Get;[exact(YbH _ _ _ _ At)|exact(reached_byte_order _ _ _ _ At)|exact L]).
destruct(Run q x r t At E)as(D&B);exists t;split;[exact(sites q Write x r t At Px E Flow)|auto].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(Yb3 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qb01.
Module Qb02.
Import Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qf0 QgI Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL QbB QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QBz Qgk QaH QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QaX QMq Qa4.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycq&&call_global_check k(preserves_key k 10)Yf3.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qby QaM Q8o.
End Qb02.
Module Qb03.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qasc Qef QgV QhA QgM QaH Qby Qap.
Import QFM Qig QpM ProtectedGlobal.
Definition YeaM(q:prog 64):=match q with Store a e=>YbRx a e|_=>false end.
Local Opaque YaN evaluate Yi.
End Qb03.
Module Qb04.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qasc Qef QgV QhA QgM QaH Qap QpM.
Import ProtectedGlobal Qby.
Import QJ Qgk QfF.
Lemma YeaN {F}(s:state 64 F):reached YaA s preparation s.
Proof.
assert(Site:reached YaA s(Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
eapply reached_child;[exact Site|apply seq_left_run].
Qed.
End Qb04.
Module QZD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QaB Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QaJ QJZ QLT QaA QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb Qox QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN QQ SiteTracker QJ QU QaJ Qx2 QiN QaE Qad Qbe QbX QJr QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf QaA Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import QaA Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT QnT QjJ QCJ SiteTracker Qac.
Import QJr Qab Qat QcU QQy QaJ QiN QQ QaB QRo QsA QQ4 QLU QSM QlN Qx2 QJ2 QDW Qve QO7 QaQ QPU QKw QuP QTc QQ9 QSH QS5 QTj QQq QRY QTn QTu QSp QTz QTH QNo QS0 QpN QRw.
Local Opaque Yi guestAst evaluate.
  Theorem YeaO {F}(s t:state 64 F)r hp key value ret:YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpU(Yo r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yde(table_arrays_at r))(table_stride r)key(Yaw r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop r',Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo r'=Yo r/\Yaw r'=Yaw r/\table_stride r'=table_stride r/\YaT t stop r' /\ (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X r').
Proof.
intros R H Al Limit JK M T K V Run.
destruct(YqA s t hp ret M H Al Limit Run)as(_&stop&Ptr&Ast&Span).
destruct(YeIx s t hp r key value ret R H Al Limit JK M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- exists stop,r;refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _))))))); [exact(YrR t hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))));intros X AX BX;exact(YeXW t X r hp stop ns ord AX BX Grown).
Qed.
Import QS1 QTA Qx2.
  Theorem YeaP {F}(Q:state 64 F->Prop)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->YvC s tx log ->mapped s ->Yn s hp ->FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (exists top z fin,evaluate(YH1,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ w2n hp<=w2n top<=w2n Yy/\aligned 3 top/\Yn z top/\ (forall outer,YaT s hp outer ->Ymi s log(w2n nj)hp outer ->Ymi z log(w2n nj+1)top outer) /\ Yy8 s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord top) /\ code z=Yi/\Ya z(strlit "t")tab/\Ya z(strlit "key")key/\Ya z(strlit "value")value) -> (forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) -> (forall(en u:state 64 F)v,Yy8 s en hp log ->memaddrs en=memaddrs s ->be en=be s -> (exists top,Yn en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Yak en bs pl rows n bo arr tx log builder msg fence first ->YvC en tx log ->FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After(top&z&fin&Ev&Frame&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&Cz&Tz&Kz&Vz)QEq SetStep.
pose proof Rs as(hq&_&_&_&Hq&Al&Lim&_&TxF&FM&MF&FH&_).
pose proof(Ydo s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:Yak z bs pl rows n bo arr tx log builder msg fence first).
{ refine(YeVf s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold YH1 in Ev.
destruct(YaG(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1&A1&Rest).
destruct(YeYA z z1 nj Nz A1)as(Fz1&Lz1&Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m&Em&Er).
destruct(YbP _ _ z1 m None Em Logic.I)as(vs&p&ls&rt&v&u&Args&Lk&Run2&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold Ya in Tz,Kz,Vz;rewrite Tz,Kz,Vz in Args;injection Args as<-.
unfold lookup_code in Lk;rewrite Cz1,Cz,YeXI in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "t",One);(strlit "key",One);(strlit "value",One)],[ValWord tab;ValWord key;ValWord value]))(dec_clock z1))in*.
assert(FrEn:Yj en=Yj(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:Yak en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+YP<=w2n tx)by exact After.
assert(OHen:YvC en tx log).
{ refine(YeY6 s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(Yj en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals Yj set_clock set_locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:Ya en(strlit "t")tab)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:Ya en(strlit "key")key)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Vn:Ya en(strlit "value")value)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(YeY8 en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:Yy8 s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,Yn en top0/\aligned 3 top0/\w2n hp<=w2n top0<=w2n Yy).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(Yj en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals Yj set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(SetStep en u v OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Vn Run2 Cu)as Qu.
destruct(YeXJ _ _ _ _ Er)as(Mu&Gu&Du&Bu&_).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem YeaQ {F}(Q:state 64 F->Prop)root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:mapped start ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YvC s tx log ->Yn s hp ->aligned 3 hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) -> (forall(en u:state 64 F)v,Yy8 s en hp log ->memaddrs en=memaddrs s ->be en=be s -> (exists top,Yn en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Yak en bs pl rows n bo arr tx log builder msg fence first ->YvC en tx log ->FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K V At Run Before After QEq SetStep.
pose proof Rs as(hq&_&_&_&Hq&_&Lim&_&TxF&FM&MF&FH&_).
pose proof(Ydo s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(YeYI root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)as(top&z&fin&Site&Ev&Frame&_&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&PA).
apply(YeaP Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret Rs OH Ms Hs Cn Fit Before After);[|exact QEq|exact SetStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold Ya in*;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)),(PA(strlit "value")ltac:(cbn;tauto)).
exact(conj T(conj K V)).
Qed.
End QZD.
Module Qb05.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QaJ QiN QaE Qad Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab Qat QQy QaJ QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QjJ QCJ QRY QUy QBm QRw Qau Qby.
Local Opaque Yi guestAst evaluate.
  Definition YeaR {F}(s:state 64 F)(bs tx msg log a:word 64):=YD bs 80 a \/YD tx 72 a \/YD msg 176 a \/YD log YP a \/exists hp r b len,Yn s hp/\Ybl s hp r/\YV r b len/\YD b len a.
Section Foot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YeaR s bs tx msg log a ->memory t a=memory s a.
  End Foot.
End Qb05.
Module QTo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QaJ QiN QaE Qad Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QeR QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz QaD Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker QBA.
Import Qab Qat QaD QcU QQy QaJ QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QjJ QCJ QRY Qb05 QUy QBm QRw Qau Qby QeR Qbh.
Local Opaque Yi guestAst evaluate.
  Definition live_row {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first kbuf:word 64)(r:table_instance):= (exists hp old fresh warm L,Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ Yv0 s bs pl rows n bo arr tx log builder msg fence first L/\List.In r(L++(old++fresh)++warm)) \/ (exists hp off,Yn s hp/\List.In off[16;48;64] /\Yl s tx off=Word(Yo r) /\YaT s hp r) \/ (exists hp outer rws,YnR s tx hp log kbuf outer rws/\(r=outer \/List.In r rws)).
  Definition YeaS {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first kbuf a:word 64):=YD bs 80 a \/YD tx 72 a \/YD msg 176 a \/YD log YP a \/exists r b len,live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r/\YV r b len/\YD b len a.
Section WFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YeaS s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a.
Lemma YeaT r b len a:live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->YV r b len ->YD b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem YeaU L:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yv0 s bs pl rows n bo arr tx log builder msg fence first L ->Yak t bs pl rows n bo arr tx log builder msg fence first/\ Yv0 t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq&old&fresh&warm&Lay)Ext.
pose proof Lay as(Hq&_).
pose proof(Ydo s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Layt:Yhe t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r&b&len&I&Sg&C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(YeaT r b len a);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:Ydn t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(YeaT r b len x);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydo t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yz4 t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yz4 t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yz4 t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
  End WFoot.
End QTo.
Module Qb06.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qad Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker QBA.
Import Qab Qat QcU QQy QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QjJ QCJ QRY QTo Qb05 QUy QBm QRw Qau Qby.
Local Opaque Yi guestAst evaluate.
  Definition YeaV {F}(s:state 64 F)(tx log kbuf:word 64)(r:table_instance):= (exists hp off,Yn s hp/\List.In off[16;48;64] /\Yl s tx off=Word(Yo r) /\YaT s hp r) \/ (exists hp outer rws,YnR s tx hp log kbuf outer rws/\(r=outer \/List.In r rws)).
Section AFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YD bs 80 a \/YD tx 72 a \/YD msg 176 a \/YD log YP a ->memory t a=memory s a.
Hypothesis KeepRow:forall r b len a,YeaV s tx log kbuf r ->YV r b len ->YD b len a ->memory t a=memory s a.
  End AFoot.
End Qb06.
Module Qb07.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QbE Qau Qa0 Qbm QaT Qbi Qat QMa QaM QaX QhI QbY Qa9 Qdq QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb Qox QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QaJ QiN Qad Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QeR QaQ Qwr Qqf Qbe QJk Qbm.
Import QFl QKZ QKm QD2 Qmz QaD Qap QpM QME QCJ QN FirstDirectRows Qhl Qa0 QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab Qat QaD Qbh QcF QQy QRo Qau QQ4 QSM Qbi QJ2 QPU.
Import QQ9 QSH QbE.
Import QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT Qa0 QUe QO7 Qve QeR QUx QUy QjJ QCJ QRY QS5 QDW QaJ.
Local Opaque Yi guestAst evaluate.
  Theorem YeaW {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in let items:=(old++fresh)++warm in Yhe en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydn en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yo q<>Yo m) ->List.In r items ->Yn fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs fin=memaddrs en ->be fin=be en -> (forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YU b len c k) ->YD b len x ->memory fin x=memory en x) ->Yo r'=Yo r ->Yaw r'=Yaw r ->table_stride r'=table_stride r ->Ybl fin stop r' -> (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X r') ->Yak fin bs pl rows n bo arr tx log builder msg fence first/\ Yv0 fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_&_&_&_&_&FM&MF&_&_&_&Bl&Tl&Wl&_&ND&Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready&ApO).
assert(Uq:forall q,List.In q items ->Yo q=Yo r ->q=r).
{ intros q I E;exact(Yba en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(Yo q=Yo r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yo q<>Yo r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I&Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YV q b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L&W&Wide&Rep);exact(YcE en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:Ydn fin stop owns others).
{ apply(YlZ en fin hp stop owns others(YxY en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' &Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1&L2&L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:Ydn fin stop owns(r'::others)).
{ apply(YeXe fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' &Nq').
pose proof(ApT(YV q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,YD bs 80 x \/YD tx 72 x \/YD msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len/\YD b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold YD in*;lia]. }
destruct Ow as(b&len&O&Cell);destruct(Bnd b len O)as(L1&L2&L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
pose proof Layen as(H&_&_&BsTx&TxF&FM2&MF2&FH&_).
assert(Bo:List.Forall2(YaU fin bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaU fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaU fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=YeXk r r').
assert(UqO:forall q,List.In q old ->Yo q=Yo r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->Yo q=Yo r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->Yo q=Yo r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q& <- &Iq).
unfold rp,YeXk;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,YeXk;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:Yhe fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(YeXn en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts(YeXm fin bs r r' _ old Bo UqO Ea Eb Es)(YeXm fin tx r r' _ fresh To UqF Ea Eb Es)(YeXm fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(YxY fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>Yo(rp x))Yo(fun q=>YeXl r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_&_&_&_&_&_&_&_&_&_&Bl' &Tl' &Wl' &_).
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo2&To2&Wo2&Gr2&_).
pose proof(Ydo fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->Ybl fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybl fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(Yz4 fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(Yz4 fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(Yz4 fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(YxY fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0& <- &Im0).
unfold rp;rewrite(YeXl r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
Import QBm Qb06 QTo Qau Qat Qae QeR Qbh Qwr.
      Theorem YeaX {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in let items:=(old++fresh)++warm in Yhe en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydn en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yo q<>Yo m) ->List.In r items ->Yn fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs fin=memaddrs en ->be fin=be en -> (forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q(inners++items) /\Yo q<>Yo r/\YV q b len) ->YD b len x ->memory fin x=memory en x) ->Yo r'=Yo r ->Yaw r'=Yaw r ->table_stride r'=table_stride r ->Ybl fin stop r' -> (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X r') ->Yak fin bs pl rows n bo arr tx log builder msg fence first/\ Yv0 fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_&_&_&_&_&FM&MF&_&_&_&Bl&Tl&Wl&_&ND&Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready&ApO).
assert(Uq:forall q,List.In q items ->Yo q=Yo r ->q=r).
{ intros q I E;exact(Yba en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(Yo q=Yo r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yo q<>Yo r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I&Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YV q b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L&W&Wide&Rep);exact(YcE en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:Ydn fin stop owns others).
{ apply(YlZ en fin hp stop owns others(YxY en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' &Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I'(conj Nq Seg))))))Cell). }
assert(Gnew:Ydn fin stop owns(r'::others)).
{ apply(YeXe fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' &Nq').
pose proof(ApT(YV q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,YD bs 80 x \/YD tx 72 x \/YD msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YD in*;lia. }
pose proof Layen as(H&_&_&BsTx&TxF&FM2&MF2&FH&_).
assert(Bo:List.Forall2(YaU fin bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaU fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaU fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=YeXk r r').
assert(UqO:forall q,List.In q old ->Yo q=Yo r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->Yo q=Yo r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->Yo q=Yo r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q& <- &Iq).
unfold rp,YeXk;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,YeXk;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:Yhe fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(YeXn en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts(YeXm fin bs r r' _ old Bo UqO Ea Eb Es)(YeXm fin tx r r' _ fresh To UqF Ea Eb Es)(YeXm fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(YxY fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>Yo(rp x))Yo(fun q=>YeXl r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_&_&_&_&_&_&_&_&_&_&Bl' &Tl' &Wl' &_).
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo2&To2&Wo2&Gr2&_).
pose proof(Ydo fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->Ybl fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybl fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(Yz4 fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(Yz4 fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(Yz4 fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(YxY fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0& <- &Im0).
unfold rp;rewrite(YeXl r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
End Qb07.
Module Qb08.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qad Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker QBA.
Import Qab Qat QcU QQy QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn Qyg QaT QUe QDW QO7 Qve QUx QjJ QCJ QRY QTo Qb05 QUy QBm QRw Qau Qby Qb06.
Local Opaque Yi guestAst evaluate.
  Section AFoot3.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YD bs 80 a \/YD tx 72 a \/YD msg 176 a \/YD log YP a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->Yl s tx off=Word(Yo r) ->YaT s hp r ->YV r b len ->YD b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,YgF rws ptr<->YgF prior ptr) ->Yo outer=address ->YnR s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->YV r b len ->YD b len a ->memory t a=memory s a.
  End AFoot3.
End Qb08.
Module Qb09.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaQ Qae Qks Qab Qbh QBA.
Import QaZ ProtectedGlobal.
Import QaT.
Import QHX Qaxq QaR Qa0 Qa9.
Lemma YeaY {F}(s:state 64 F)bs tx hp log buf outer rows msg fence first owns:Y7 s bs tx msg fence first owns ->YnR s tx hp log buf outer rows ->forall tab key,Yx1 s tx(Yo outer)rows tab key ->w2n tab+88<=w2n hp.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds) (_&_&_&_&H&_&_&_& (R&_&Inner&_) &_)tab key Cases;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Cases as[(off&I&Slot)|[->|(src&I& <- &_)]].
- assert(Entry:exists spec,List.In spec tx_rows/\record_offset spec=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;[cbn;tauto|reflexivity|cbn;tauto|reflexivity|cbn;tauto|reflexivity]. }
destruct Entry as(spec&Isp& <-);destruct(YeK9 s tx _ _ spec tab Tr Isp Slot)as(r&Ir& <-).
assert(Member:List.In r((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1(proj1 Group r Member))as(Base&Width&Wide&Contents).
exact(proj2(proj2(YcE s hp _ _ _ _ Contents Base Wide _ _(or_introl(conj eq_refl eq_refl))))).
- exact(Yjz s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
- exact(Yjz s hp src _ _(proj1(Inner src I))(or_introl(conj eq_refl eq_refl))).
Qed.
End Qb09.
Module Qb0A.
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
Import QQ Qaj Qbf QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaM QaB QaX QaE QaQ Qx2 Qat.
Import QnT QaCs ProtectedGlobal.
Import Qazl Qab0 Qaxw QiN Qfv Qqb Qbf Qaxt Qaj.
Definition YeaZ(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\(w=n2w 0 \/w=n2w YbQ).
Definition Yeaa {F}(s:state 64 F):=FLOOKUP(globals s)cap_key=Some(ValWord(n2w YbQ)) /\exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbQ.
Lemma Yeab {F}(s u:state 64 F)(deleting:bool):code s=Yi ->YeaZ(globals s) ->evaluate((if deleting then YeKL else Qx2.journal_guard),s)=(None,u) ->Yeaa s.
Proof.
intros C(cap&Cap&Values)Run;assert(Live:exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<w2n cap).
{ destruct deleting;[exact(proj2(YeKM s u cap C Cap Run))|exact(proj2(Yd34 s u cap C Cap Run))]. }
destruct Live as(n&N&Lt);destruct Values as[->| ->];[change(w2n n<0)in Lt;lia|].
split;[exact Cap|exists n;exact(conj N Lt)].
Qed.
Lemma Yeac {F}(s t:state 64 F)rv:mapped s ->YeaZ(globals s) ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return rv),t) ->Yeaa s.
Proof.
intros M Cap Run;pose proof(reached_root(Yh guestFn_jset)s)as At;rewrite journal_set_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaG Qx2.journal_guard Y7X b last rv eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
unfold Yeaa;rewrite<-G;exact(Yeab b u false(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.
Lemma Yead {F}(s t:state 64 F)rv:mapped s ->YeaZ(globals s) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return rv),t) ->Yx t=Yx s \/Yeaa s.
Proof.
intros M Cap Run;pose proof(reached_root(Yh guestFn_jdel)s)as At;rewrite journal_delete_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YeKP _ _ b last rv Next Body)as[Same|(Visit&Work)].
- left;change(Yx(Yj t)=Yx s);rewrite End,Same;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity.
- right;destruct(YaG YeKL Y2Z b last rv eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
unfold Yeaa;rewrite<-G;exact(Yeab b u true(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.
End Qb0A.
Module Qb0B.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat Qbj QT QU QQ QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef QEH.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QJO QPc Qfn Qag.
Lemma Yeae:forallb(entry_ok(strlit "journal_n")YVF)(functions guestAst) &&keeps_key(strlit "journal_n")YVF(YeGr(strlit "inner"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yeaf {F}(s t:state 64 F)r value key target query val:mapped s ->Ya s target(Yo r) ->Ya s query key ->Ya s val value ->evaluate(YeIs target query val,s)=(None,t) ->exists en fin rv,reached(YeIs target query val)s(Yh guestFn_jset)en/\Yj en=Yj s/\Yj t=Yj fin/\ Ya en(strlit "t")(Yo r) /\Ya en(strlit "key")key/\Ya en(strlit "value")value/\ evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin).
Proof.
intros M T K V Run.
destruct(Ydh s t None _ _ Run)as(body&ls&rt&rv&fin&Entry&Body&Frame&_).
pose proof Entry as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T,K,V;rewrite T,K,V in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin,rv;split;[eapply reached_child;[constructor|eapply called_run;exact Entry]|];exact(conj eq_refl(conj Frame(conj eq_refl(conj eq_refl(conj eq_refl Body))))).
Qed.
End Qb0B.
Module Qb0C.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ Qx2 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qad QaQ Qae Qab QBA QLU QaE.
Import QaZ ProtectedGlobal.
Import QKe.
Import QaT.
Import QHX QaR Qa9 Qb09 Qay7 Qay2.
Theorem Yeag {F}(s en fin:state 64 F)bs tx hp log buf outer rows msg fence first owns n fresh alloc next ret:Y7 s bs tx msg fence first owns ->YnR s tx hp log buf outer rows ->Yuc s log(w2n n)(Yx1 s tx(Yo outer)rows) ->Yo fresh=hp -> (forall i,w2n i<w2n n ->forall off,off=0 \/off=8 \/off=24 ->Yl en(YhU log i)off=Yl s(YhU log i)off) ->mapped en ->Yn en alloc ->w2n alloc<=w2n Yy ->w2n log+YP<=w2n alloc ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) ->Ya en(strlit "t")(Yo outer) ->88<=w2n log ->YCJ(Yh guestFn_jset)en log ->evaluate(Yh guestFn_jset,en)=(Some(panSem.Return ret),fin) ->Ymi fin log(w2n n+1)next fresh.
Proof.
intros Group Dir Hist Id Keep M H Fit Bound J Cap Count T Low Updates Run.
set(A:=fun(tab key:word 64)=>tab<>hp).
assert(Good:A(Yo outer)alloc).
{ pose proof(YeaY s bs tx hp log buf outer rows msg fence first owns Group Dir(Yo outer)alloc(or_intror(or_introl eq_refl))).
unfold A;intro E;rewrite E in*;lia. }
assert(Past:Yuc en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab&Key&Saved&Allowed).
exists a,k,v;split;[rewrite Keep by tauto;exact Tab|];split;[rewrite Keep by tauto;exact Key|];split;[rewrite Keep by tauto;exact Saved|].
pose proof(YeaY s bs tx hp log buf outer rows msg fence first owns Group Dir a k Allowed).
unfold A;intro E;subst a;lia. }
destruct(YeKl en fin alloc log n(Yo outer)ret A M H Fit Bound J Cap Count T Good Past Low Updates Run)as(top&z&Site&Hp&Grow&Al&After).
intros i Lt E;destruct(After i Lt)as(a&k&v&Tab&_&_&Distinct);rewrite E in Tab;injection Tab as<-;exact(False_rect _(Distinct Id)).
Qed.
End Qb0C.
Module Qb0D.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab QaM QaX QaQ Qx2 Qat.
Import QbW Qazk QnT.
Definition Yeah(p:prog 64):=match p with Assign Global k(Op asm.Sub _) =>bool_decide(k=journal_key)|_=>false end.
Definition Yeai(p:prog 64):=match p with Seq a _=>Yeah a|_=>false end.
Example decrement_origins:Yq5 Yeah journal_body/\Yq5 Yeai YAu.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yeaj {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YeZq s ->exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\0<w2n n.
Proof.
intros C At;destruct decrement_origins as(A&B).
destruct(YkM _ _ _ _ _ A C At eq_refl)as(body&AtBody&Step).
destruct(YkM _ _ _ _ _ B C AtBody eq_refl)as(head&AtHead&Enter).
change(child_run(Seq YeZq journal_tail)body YeZq s)in Step;inversion Step;subst.
change(child_run(While QnT.journal_guard journal_body)head journal_body s)in Enter;inversion Enter;subst.
match goal with G:eval _ QnT.journal_guard=Some(ValWord _),Nz:_<>n2w 0|- _=>destruct(Yapn _ _ G Nz)as(snap&n&S&N&Less);exists n;split;[exact N|lia]end.
Qed.
End Qb0D.
Module Qb0E.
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
Import Qaf QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab QaM QaX QaE QaQ Qx2 Qat.
Import QnT QaCs ProtectedGlobal Qag QaW.
Import Qaxw Qazl.
Definition Yeak(p:prog 64):=match p with Assign Global k(Op asm.Add _)=>bool_decide(k=journal_key)|_=>false end.
Definition Yeal(p:prog 64):=match p with If(Cmp asm.NotLower(Var Global k)(Var Global c))_ _=>bool_decide(k=journal_key)&&bool_decide(c=cap_key)|_=>false end.
Definition Yeam(f:funname):=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "memcpy")||bool_decide(f=strlit "trap_with").
Definition Yean live p:=Yeal p||(live&&keeps_key journal_key Yeam p).
Fixpoint checks_room(live:bool)(p:prog 64):bool:= (negb(Yeak p)||live) &&match p with|Seq a b=>checks_room live a&&checks_room(Yean live a)b|If _ a b=>checks_room live a&&checks_room live b|Dec _ _ _ a=>checks_room live a|DecCall _ _ f _ a=>checks_room(live&&Yeam f)a|While _ a=>checks_room false a|Call(Some(_,Some(_,(_,a))))_ _=>checks_room false a|_=>true end.
Definition Yeao(d:funname*(list(varname*shape)*(prog 64*shape))):=checks_room false(fst(snd(snd d))).
Example room_checks:forallb Yeao(functions guestAst)=true/\ forallb(entry_ok journal_key Yeam)(functions guestAst)=true/\ Ye1 Yeal QG.entry_call=[Qx2.journal_guard;YeKL].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst checks_room Yeao.
Lemma Yeap {F}(s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->checks_room false b=true.
Proof.
intros C(vs&A&L&Tick);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
assert(Table:forall fs,forallb Yeao fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(q,rt)) ->checks_room false q=true).
{ intros fs T Found;rewrite FLOOKUP_FUPDATE_LIST in Found;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate Found];injection Found as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;apply forallb_forall with(x:=(f,(ps,(q,rt))))in T;assumption. }
apply(Table(functions guestAst));[exact(proj1 room_checks)|unfold Yi in D;exact D].
Qed.
Local Opaque Yi guestAst.
Definition has_room {F}(s:state 64 F):=exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbQ.
Lemma Yeaq {F}(start s t:state 64 F)live a:code start=Yi ->YeZw(globals start) ->reached QG.entry_call start a s ->evaluate(a,s)=(None,t) ->(live=true ->has_room s) ->Yean live a=true ->has_room t.
Proof.
intros C Seed At E Was H;unfold Yean in H;apply orb_true_iff in H as[G|Old].
- pose proof(Yc7 Yeal _ _ _ _ C At G)as Sites;rewrite(proj2(proj2 room_checks))in Sites.
destruct(YeZx start C Seed _ _ At)as(cap&V&Size);pose proof(YN _ _ C _ _ At)as Cs.
destruct Sites as[<-|[<-|[]]];[destruct(Yd34 s t cap Cs V E)as(-> &n&N&L)|destruct(YeKM s t cap Cs V E)as(-> &n&N&L)];exists n;split;[exact N|lia|exact N|lia].
- apply andb_true_iff in Old as[On Keep];destruct(Was On)as(n&N&Size);exists n;split;[|exact Size].
rewrite(Yao _ _(proj1(proj2 room_checks))(a,s)(YN _ _ C _ _ At)Keep _ _ E);exact N.
Qed.
End Qb0E.
Module Qb0F.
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
Import Qaf QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab QaM QaX QaQ Qat.
Import QnT QaCs ProtectedGlobal Qag.
Import Qb0E Qazl.
Local Opaque guestAst Yi.
Lemma Year {F}(start:state 64 F):code start=Yi ->YeZw(globals start) ->forall p s,reached QG.entry_call start p s ->exists live,checks_room live p=true/\(live=true ->has_room s).
Proof.
intros C Seed p s At;induction At as[|p u q z At IH Step].
{ exists false;split;[reflexivity|discriminate]. }
destruct IH as(live&Check&Room);pose proof(YN _ _ C _ _ At)as Cu.
destruct Step;cbn[checks_room Yeak negb orb andb]in Check;repeat rewrite andb_true_iff in Check.
- exists live;split;[exact Check|exact Room].
- exists live;split;[tauto|exact Room].
- eexists;split;[exact(proj2 Check)|eapply Yeaq;[exact C|exact Seed|eapply reached_child;[exact At|apply seq_left_run]|eassumption|exact Room]].
- exists live;destruct(negb _);split;tauto.
- exists false;split;[eapply Yeap;eassumption|discriminate].
- exists false;split;[eapply Yeap;eassumption|discriminate].
- exists false;split;[exact Check|discriminate].
- exists false;split;[exact Check|discriminate].
- exists false;split;[exact Check|discriminate].
- exists(live&&Yeam f);split;[exact Check|].
intros Flag;apply andb_true_iff in Flag as[On Allowed];destruct(Room On)as(n&N&Size);exists n;split;[|exact Size].
pose proof(YCw journal_key Yeam(proj1(proj2 room_checks))_ _ _ _ _ _ Cu H Allowed)as K.
lazymatch type of H0 with evaluate(?b,?en)=(_,?fin)=>change(FLOOKUP(globals fin)journal_key=Some(ValWord n));rewrite(Yao _ _(proj1(proj2 room_checks))(b,en)Cu K _ _ H0);exact N end.
Qed.
End Qb0F.
Module Qb0G.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaQ Qa9 Qab.
Import ProtectedGlobal.
Import QaT.
Import Qb0F Qazl Qazk Qb0D.
Lemma Yeas {F}(before initial:state 64 F)ticks p s:evaluate_decls before guestAst=Some initial ->code initial=Yi ->reached QG.entry_call(set_clock ticks initial)p s ->YeZs(globals s).
Proof.
intros D C At;set(start:=set_clock ticks initial)in*;destruct(YeZy before initial D)as(Count&Cap).
refine(YeZt start C Count _(fun u R _=>Yeaj start u C R)p s At).
intros en R _;destruct(Year start C Cap _ _ R)as(live&Check&Room);apply Room;destruct live;[reflexivity|discriminate Check].
Qed.
End Qb0G.
Module Qb0H.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaM QaB QaX QaQ Qx2 Qat.
Import QnT QaCs ProtectedGlobal.
Import Qazk QLK QiN Qqb Qaxt.
Definition append_tail(deleting:bool):prog 64:=match(if deleting then YOb else YH1)with Seq _ tail=>tail|_=>Skip end.
Lemma Yeat {F}(s t:state 64 F)(deleting:bool)rv n:code s=Yi ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate((if deleting then YOb else YH1),s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w).
Proof.
intros C N E.
assert(Shape:(if deleting then YOb else YH1)=Seq YeZp(append_tail deleting))by(destruct deleting;reflexivity).
rewrite Shape in E.
destruct(YaG YeZp(append_tail deleting)s t rv eq_refl E)as(u&Inc&Tail).
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite evaluate_eqn in Inc;cbn[YeZp evaluate_body]in Inc;rewrite V in Inc;destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-|discriminate Inc].
assert(Q:globals_check journal_key(routine_keeps_global journal_key 16)(append_tail deleting)=true)by(destruct deleting;vm_compute;reflexivity).
rewrite(globals_check_sound journal_key _(@Yuj F journal_key 16)_ Q(set_global journal_key(ValWord(n+n2w 1)%w)s)t _ C Tail).
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb0H.
Module Qb0I.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qad QaQ Qae Qks Qab Qag QBA QaE.
Import ProtectedGlobal.
Import QY.
Import QaT.
Import Qa9 Qay2 Qb0A.
Import Parameters.
Import Qb0B QPc QHq QBA Qag.
Theorem Yeau {F}(s t:state 64 F)tx hp log buf outer rows n addr:mapped s ->YnR s tx hp log buf outer rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")addr ->YCJ Yq6 s log ->evaluate(Yq6,s)=(None,t) ->exists en fin top rv,mapped en/\reached Yq6 s(Yh guestFn_jset)en/\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\ Yn en top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbQ/\ Ya en(strlit "t")(Yo outer) /\Ya en(strlit "key")addr/\Ya en(strlit "value")hp/\ YCJ(Yh guestFn_jset)en log/\memaddrs en=memaddrs s/\be en=be s/\ (forall x,w2n x+8<=w2n hp ->memory en x=memory s x).
Proof.
intros M Dir Count Low T K(Sets&Dels)Run.
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(Yjz s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yq6 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeH4,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGs s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YI _ _ _ _ Alloc M)as Mm.
destruct(Yeaf mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Yq6 s(Yh guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YCJ(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
pose proof Yeae as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(Yeac en fin rv Me ltac:(exists(n2w YbQ);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
assert(He:Yn en top)by(change(Yn(Yj en)top);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
exists en,fin,top,rv;refine(conj Me(conj At(conj Body(conj Exit(conj He(conj Align(conj Grow(conj _(conj C(conj N(conj Room(conj Target(conj Key(conj Value(conj U _))))))))))))))).
- rewrite Ge,G by(cbn;tauto);exact J.
- change(memaddrs(Yj en)=memaddrs s/\be(Yj en)=be s/\forall x,w2n x+8<=w2n hp ->memory(Yj en)x=memory s x);rewrite Entry;exact(conj Dom(conj Byte Old)).
Qed.
End Qb0I.
Module Qb0J.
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
Import QU Qbg QaE QaZo Qaav Qx2 QaM QQ QJ Qab QN Qa1 Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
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
Import Qbf QaB QT Qaaz QU QaE QiN Qx2 QQ QbX QJ Qab Qfv QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxu Qat QcU.
Import Qab0 Qaxz.
Lemma Yeav {F} root(start s t:state 64 F)hp log n outer x y ret:YaT s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->w2n log+YP<=dimword 64 ->Ya s(strlit "t")(Yo outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start Y7X s ->evaluate(Y7X,s)=(Some(panSem.Return ret),t) ->exists z fin,let next:=Yac hp(n2w(Yaw outer))in reached root start YH1 z/\evaluate(YH1,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\ YUo s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(YczD _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=Yo outer)in*.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Yd37 root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
assert(Bsize:w2n bytes=Yaw outer)by exact(YeKZ s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite<-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yeaw {F} root(start s t:state 64 F)hp log outer ret:YaT s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")(Yo outer) ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists z fin n,let next:=Yac hp(n2w(Yaw outer))in reached root start YH1 z/\evaluate(YH1,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\aligned 3 next/\ w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbQ/\globals z=globals s|+(strlit "heap_ptr",ValWord next) /\ memaddrs z=memaddrs s/\be z=be s/\YUo s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIa v(YUQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaG journal_guard Y7X b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd34 b u(n2w YbQ)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
change(w2n n<YbQ)in Room.
assert(V:reached root start Y7X b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
set(tab:=Yo outer)in*.
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0&_&B0&_).
assert(Rb:YaT b hp outer)by(exact(Yh6 s b hp outer Mem D0 B0 Row)).
destruct(Yeav root start b last hp log n outer(Word x)(Word y)ret Rb Mb ltac:(unfold Yn;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)as(z&fin&Site&Pub&Last&Clock&Al&Size&Gz&Dz&Bz&OldMem&Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm&_&Bm&_).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite<-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb0J.
Module Qb0K.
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
Import QQ QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaA QaZp QaM QaB QaX QaE QaQ Qad Qqb Qr7 Qae Qbe.
Import QiN QbX Qdi.
Import alignment.
Import QlH QcU Qad Qb0J Qat.
Theorem Yeax {F} root(start s t:state 64 F)hp log outer key val ret:YaT s hp outer ->let tab:=Yo outer in mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists en fin rv n,let next:=Yac hp(n2w(Yaw outer))in reached root start(Yh guestFn_htab_set)en/\ evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\ aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\w2n n<YbQ/\ globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\ memaddrs en=memaddrs s/\be en=be s/\YUo s en hp next log.
Proof.
intros Row tab M H Fit Bound J Cap T K V At Run.
set(next:=Yac hp(n2w(Yaw outer))).
destruct(Yeaw root start s t hp log outer ret Row M H Fit Bound J Cap T At Run)as(z&last&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L).
destruct(YaG journal_increment(Seq Yd3O(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yd3O u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaG Yd3O _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached root start(Yh guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Call)]]]. }
exists en,fin,rv,n;fold next;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End Qb0K.
Module Qb0L.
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
Import Qbf QaB QT Qaaz QU QaE QiN Qx2 QQ QbX QJ Qab Qfv QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qab0 Qaxu Qat QcU QZ QLU Qaxz Qay5 Qay2 Qaxy.
Theorem Yeay {F} root(start s t:state 64 F)hp log n ret outer:let tab:=Yo outer in mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaT s hp outer ->aligned 3 hp ->Ymi s log(w2n n)hp outer ->88<=w2n log ->YCJ root start log ->mapped start ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ymi t log(w2n n+1)(Yac hp(n2w(Yaw outer)))outer.
Proof.
intros tab M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIa v(YUQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaG journal_guard Y7X b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd34 b u(n2w YbQ)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbQ)in Room.
assert(V:reached root start Y7X b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:Ymi b log(w2n n)hp outer).
{ unfold Ymi,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaT b hp outer)by(exact(Yh6 s b hp outer Mem Dom Byte Row)).
destruct(YeKa root start b last false YH1 hp log n tab(Word x)(Word y)ret outer Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)as(bytes&z&fin&Read&Next' &Pub&Fz&Range&Heap&Safe).
assert(Bsize:w2n bytes=Yaw outer)by exact(YeKZ b hp outer bytes Rb Tb Read).
rewrite<-Bsize,n2w_w2n.
exact(YeKh root start z fin t YH1 log(w2n n+1)(Yac hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qb0L.
Module Qb0M.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import Qdr QiN QaE QZ QaQ.
Import QcU Qpa Qyg QpN QaxQ Qks Qfu QNP QjR Qac Qb0K Qb0L Qay2 Qay9 QLU.
Theorem Yeaz {F}(s t:state 64 F)hp log outer src prior key n ret:let a:=table_arrays_at outer in let bits:=(n2w(Yaw outer)*n2w 8)%w in YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yo src) ->Yaw src=32 ->Yhr s(Yo outer)bits(YgF prior) ->aligned 3 hp ->88<=w2n log ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ymi s log(w2n n)hp outer ->YCJ(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yo row=Yo outer/\ YaT t top row/\Yhr t(Yo row)bits(YgF(src::prior)) /\YYY t row(src::prior) /\Ymi t log(w2n n+1)top row.
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Al Low Space Count Past Updates Run.
set(next:=Yac hp(n2w(Yaw outer))).
destruct(Yeax _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&m&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,YV outer b len ->YD b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjz s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YD in Cell;unfold YU in*;[left;lia|lia]. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:YeB en(Yo outer) \/YpU(Yo outer)next(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)).
{ destruct Query as[Empty|Query].
- left;unfold YeB,Yl in*;rewrite(Old(Yo outer)88);[exact Empty|left;auto|].
pose proof(Yjz s hp outer(Yo outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(YeIq en fin next outer src prior key rv(Ysp en hp next outer(Yfc s en hp outer Row Dom Byte Old)(proj1 Grow))P A(proj2 Grow)Q Me Te Ke Ve W(Y0q s en hp outer _ _ Row Dom Old Values)SetRun)as(stop&r&Choice&Ready&Own&Index).
destruct(YIQ(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(Y2t en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
fold next in A,Grow,Names,Mem.
pose proof Choice as Form.
assert(Order:w2n stop<=w2n top/\Yo r=Yo outer).
{ destruct Choice as[(-> & ->)|(ns&ord& -> &Ps&_)];[auto|unfold Yn in Ps;rewrite Pt in Ps;injection Ps as<-;split;[lia|reflexivity]]. }
exists top,r;split;[change(Yn(Yj t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(YiZ fin t top r Frame);exact(Ysp fin stop top r Ready(proj1 Order))|].
split;[change(Yhr(Yj t)(Yo r)bits(YgF(src::prior)));rewrite Frame;exact Own|].
split;[change(YYY(Yj t)r(src::prior));rewrite Frame;exact Index|].
pose proof(Yeay _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
assert(Line:YeKo next outer top r).
{ destruct Form as[(-> &_)|(ns&ord& -> &_)].
- unfold YeKo;repeat split;intros;auto;lia.
- apply(YeKq fin next outer top ns ord(Ysp fin stop top _ Ready(proj1 Order)));lia. }
apply(YOf t t log(w2n n+1)(w2n n+1)next top outer r(N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(YeKp next outer top r k Line)|exact Keys].
Qed.
End Qb0M.
Module Qb0N.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ Qx2 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcU QpN Qdr Qaa QaQ Qae Qks Qab QDL QBA QNP Qfu QNc QLU.
Import QaZ ProtectedGlobal.
Import Qau.
Import QaT.
Import Qa9 Qay2.
Import Parameters.
Import QHq QBA QDL Qb0I Qb0M Qapu QNP QNc.
Theorem Yeb0 {F}(s t:state 64 F)tx hp log buf outer rows n addr:mapped s ->YnR s tx hp log buf outer rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")addr -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(Yde(table_arrays_at outer))(table_stride outer)addr(Yaw outer)) ->YCJ Yq6 s log ->evaluate(Yq6,s)=(None,t) ->Ymi s log(w2n n)hp outer ->forall next row fresh,Yn t next ->YaT t next row ->Yo row=Yo outer ->Yo fresh=hp ->Yaw fresh=32 ->Ymi t log(w2n n+1)next row.
Proof.
intros M Dir Count Low T K Query U Run Past next row fresh Nt Rt Id FId FW.
destruct(Yeau s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)as(en&fin&top&rv&Me&Site&Ev&Exit&H&A&Grow&J&Cap&N&Room&Tab&Key&V&Updates&Dom&Byte&Old).
destruct Dir as(_&_&_&_&_&_&_&_& (R&L&_) &Owned).
assert(Header:=Yjz s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,YV outer b len ->YD b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yjz s hp outer _ _ R S);unfold YD in Cell;lia. }
assert(Re:YaT en top outer)by(exact(Ysp en hp top outer(Yfc s en hp outer R Dom Byte Seg)ltac:(lia))).
assert(Pre:Ymi en log(w2n n)top outer).
{ apply(YOf s en log(w2n n)(w2n n)hp top outer outer(N.le_refl _)eq_refl);[|intros k Reg;apply(YeJi hp outer k top Reg);lia|exact Past].
intros i off Lt Off;unfold Yl;apply Old;destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yq by(pose proof(w2n_lt hp);destruct Off;lia);destruct Off;lia. }
assert(Q:YeB en(Yo outer) \/YpU(Yo outer)top(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(Yde(table_arrays_at outer))(table_stride outer)addr(Yaw outer)).
{ destruct Query as[Z|Q];[left|right].
- unfold YeB,Yl in*;rewrite(Seg(Yo outer)88);[exact Z|left;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated&Fit' &Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(Yeaz en fin top log outer fresh rows addr n rv Re H ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)J Cap(YLf s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V)FW(Y0q s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia)N Pre Updates Ev)as(q&target&Ptr&_&_&Id2&Shape&_&_&Keys).
assert(E:Yn fin next)by(change(Yn(Yj fin)next);rewrite<-Exit;exact Nt).
unfold Yn in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
assert(Ident:target=row)by(exact(Ydw8 t next next target row(proj1(YiZ fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(Ymi(Yj t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End Qb0N.
Module Qb0O.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ Qx2 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaQ Qae Qks Qab Qag QBA QLU QaE.
Import QaZ ProtectedGlobal.
Import QY.
Import QKe.
Import QaT.
Import QHX QaR Qa9 Qay2 Qb0A.
Import Parameters.
Import Qb0B QPc QHq QBA Qb0C Qag.
Theorem Yeb1 {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->Y7 s bs tx msg fence first owns ->YnR s tx hp log buf outer rows ->Yuc s log(w2n n)(Yx1 s tx(Yo outer)rows) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")addr ->YCJ Yq6 s log ->evaluate(Yq6,s)=(None,t) ->forall fresh next,Yo fresh=hp ->Ymi t log(w2n n+1)next fresh.
Proof.
intros M Group Dir Hist Count Low T K(Sets&Dels)Run fresh next Id.
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(Yjz s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yq6 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeH4,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGs s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YI _ _ _ _ Alloc M)as Mm.
destruct(Yeaf mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Yq6 s(Yh guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YCJ(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
pose proof Yeae as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(Yeac en fin rv Me ltac:(exists(n2w YbQ);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
change(Ymi(Yj t)log(w2n n+1)next fresh);rewrite Exit.
apply(Yeag s en fin bs tx hp log buf outer rows msg fence first owns n fresh top next rv Group Dir Hist Id).
- intros i Lt off Off;unfold Yl;change(memory(Yj en)(YhU log i+n2w off)%w=memory s(YhU log i+n2w off)%w);rewrite Entry;apply Old.
destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L&R).
rewrite Yq by(destruct Off as[->|[->| ->]];pose proof(w2n_lt hp);lia);destruct Off as[->|[->| ->]];lia.
- exact Me.
- change(Yn(Yj en)top);rewrite Entry;exact Ptr.
- lia.
- lia.
- rewrite Ge,G by(cbn;tauto);exact J.
- exact C.
- exact N.
- exact Target.
- exact Low.
- exact U.
- exact Body.
Qed.
End Qb0O.
Module Qb0P.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ Qx2 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaQ Qae Qks Qab Qag QBA QNc QLU QaE.
Import QaZ ProtectedGlobal.
Import QY.
Import QKe.
Import QaT.
Import QGH QHX QaR Qa9 Qay7 Qay2 Qb0A.
Import Parameters.
Import Qb0B QPc QHq QBA Qag Qb0O.
Theorem Yeb2 {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->Y7 s bs tx msg fence first owns ->YnR s tx hp log buf outer rows ->Yuc s log(w2n n)(Yx1 s tx(Yo outer)rows) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")addr ->YCJ Yq6 s log ->evaluate(Yq6,s)=(None,t) ->Y0b s tx log(w2n n)hp rows ->forall fresh next,Yo fresh=hp ->w2n hp<=w2n next ->Y0b t tx log(w2n n+1)next(fresh::rows).
Proof.
intros M Group Dir Hist Count Low T K Updates Run Prev fresh next Id GrowTo r[<-|I].
- split.
+destruct Group as(h&_&_&_&P&_&_&_&Tx&Fence&Msg&Bound&_);pose proof Dir as(_&_&_&_&Hp&_);unfold Yn in Hp,P;rewrite Hp in P;injection P as<-;rewrite Id;lia.
+exact(Yeb1 s t bs tx hp log buf outer rows msg fence first owns n addr M Group Dir Hist Count Low T K Updates Run fresh next Id).
- destruct(Prev r I)as(Order&Keys);split;[exact Order|];destruct Updates as(Sets&Dels).
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(Yjz s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yq6 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeH4,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGs s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YI _ _ _ _ Alloc M)as Mm.
destruct(Yeaf mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Yq6 s(Yh guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YCJ(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
pose proof Yeae as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(Yeac en fin rv Me ltac:(exists(n2w YbQ);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&Inner&_) &_).
destruct(Inner r I)as(_&_&_&Apart).
assert(Dist:Yo outer<>Yo r).
{ intro E;destruct(Apart _ _ _ _(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as[L|L];rewrite E in L;lia. }
set(A:=fun(tab k:word 64)=>tab=Yo r ->Y1C next r k).
assert(Past:Yuc en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab&Key' &Saved&Allowed).
assert(Keep:forall off,off+8<=32 ->Yl en(YhU log i)off=Yl s(YhU log i)off).
{ intros off Size;unfold Yl;change(memory(Yj en)(YhU log i+n2w off)%w=memory s(YhU log i+n2w off)%w);rewrite Entry;apply Old.
destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L&R).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _)by lia;refine(conj Tab(conj Key'(conj Saved _))).
intro E;rewrite E in Tab;destruct(Keys i Lt Tab)as(kk&Eq&Region);rewrite Key' in Eq;injection Eq as<-.
destruct Region as(z&B&C' &W&Z&Protect);exists z;refine(conj B(conj C'(conj W(conj _ Protect))));lia. }
assert(He:Yn en top)by(change(Yn(Yj en)top);rewrite Entry;exact Ptr).
destruct(YeKl en fin top log n(Yo outer)rv A Me He ltac:(lia)ltac:(lia)ltac:(rewrite Ge,G by(cbn;tauto);exact J)C N Target ltac:(intro E;contradiction)Past Low U Body)as(_&_&_&_&_&_&After).
change(Ymi(Yj t)log(w2n n+1)next r);rewrite Exit;intros i Lt Target'.
destruct(After i Lt)as(a&k&v&Tab&Key' &_&Region).
change(Yl fin(YhU log i)0=Word(Yo r))in Target';rewrite Target' in Tab;injection Tab as<-;exists k;exact(conj Key'(Region eq_refl)).
Qed.
End Qb0P.
Module Qb0Q.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ Qx2 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaQ Qae Qks Qab Qag QBA QaE QnT.
Import QaZ ProtectedGlobal.
Import Qaf QY.
Import QKe.
Import QaT.
Import QHX QaR Qa9 Qay7 Qay2 Qb0A.
Import Parameters.
Import Qb0B QPc QHq QBA Qag Qb0H Qab0.
Theorem Yeb3 {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->Y7 s bs tx msg fence first owns ->YnR s tx hp log buf outer rows ->Yuc s log(w2n n)(Yx1 s tx(Yo outer)rows) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")addr ->YCJ Yq6 s log ->evaluate(Yq6,s)=(None,t) ->FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbQ/\ Yuc t log(w2n n+1)(Yx1 s tx(Yo outer)rows).
Proof.
intros M Group Dir Hist Count Low T K(Sets&Dels)Run.
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(Yjz s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yq6 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeH4,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGs s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YI _ _ _ _ Alloc M)as Mm.
destruct(Yeaf mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Yq6 s(Yh guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YCJ(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
pose proof Yeae as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(Yeac en fin rv Me ltac:(exists(n2w YbQ);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
assert(He:Yn en top)by(change(Yn(Yj en)top);rewrite Entry;exact Ptr).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Ge,G by(cbn;tauto);exact J).
split.
- destruct(Yd3N _ _ en fin top log(Yo outer)rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C Target(reached_root _ _)Body)as(z&last&next&len&R&E&Fr&_&_&_&_&_&Names&_).
change(FLOOKUP(globals(Yj t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(Yj fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(Yeat z last false rv n(YN _ _(proj1 Me)_ _ R));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|].
assert(Past:Yuc en log(w2n n)(Yx1 s tx(Yo outer)rows)).
{ intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab&Key' &Saved&Allowed).
assert(Keep:forall off,off+8<=32 ->Yl en(YhU log i)off=Yl s(YhU log i)off).
{ intros off Size;unfold Yl;change(memory(Yj en)(YhU log i+n2w off)%w=memory s(YhU log i+n2w off)%w);rewrite Entry;apply Old.
destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L&R).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _)by lia;auto. }
destruct(YeKl en fin top log n(Yo outer)rv(Yx1 s tx(Yo outer)rows)Me He ltac:(lia)ltac:(lia)Je C N Target(or_intror(or_introl eq_refl))Past Low U Body)as(_&_&_&_&_&_&Out).
change(Yuc(Yj t)log(w2n n+1)(Yx1 s tx(Yo outer)rows));rewrite Exit;exact Out.
Qed.
End Qb0Q.
Module Qb0R.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ Qx2 QaxM Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaQ Qks Qab QBA QNP Qfu.
Import QaZ ProtectedGlobal.
Import Qau.
Import QaT.
Import Qa9 Qay2.
Import Parameters.
Import QHq QBA Qb0I.
Theorem Yeb4 {F}(s t:state 64 F)tx hp log buf outer rows n addr:mapped s ->YnR s tx hp log buf outer rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")addr ->YCJ Yq6 s log ->evaluate(Yq6,s)=(None,t) ->Yzi s log(w2n n)outer rows ->forall row fresh,Yo row=Yo outer ->Yzi t log(w2n n+1)row(fresh::rows).
Proof.
intros M Dir Count Low T K U Run Past row fresh Id.
destruct(Yeau s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)as(en&fin&top&rv&Me&Site&Ev&Exit&H&A&Grow&J&Cap&N&Room&Tab&Key&V&Updates&Dom&Byte&Old).
destruct Dir as(_&_&_&_&_&_&_&_& (R&L&_) &Owned).
assert(Header:=Yjz s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,YV outer b len ->YD b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yjz s hp outer _ _ R S);unfold YD in Cell;lia. }
assert(Pre:Yzi en log(w2n n)outer rows).
{ intros i Lt;assert(Keep:forall off,off+8<=32 ->Yl en(YhU log i)off=Yl s(YhU log i)off).
{ intros off Size;unfold Yl;apply Old.
destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite !(Keep _)by lia;exact(Past i Lt). }
pose proof(YeKd en fin top log n(Yo outer)addr rv outer rows Me H ltac:(lia)ltac:(lia)J Cap N Tab Key(Ysp en hp top outer(Yfc s en hp outer R Dom Byte Seg)ltac:(lia)) (Y0q s en hp outer _ _ R Dom Seg Owned)Pre Low Updates Ev)as Done.
change(Yzi(Yj t)log(w2n n+1)row(fresh::rows));rewrite Exit;apply(YeHx fin log(w2n n+1)outer rows row(fresh::rows)Done Id).
intros ptr(r&I&E&W);exists r;split;[right;exact I|auto].
Qed.
End Qb0R.
Module Qb0S.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import Qdr QiN QaE QaQ.
Import QHq QcU Qpa Qyg QpN QJO Qapu Qaxg QaxV.
Theorem Yeb5 {F}(s t:state 64 F)hp log outer src prior key:let a:=table_arrays_at outer in let bits:=(n2w(Yaw outer)*n2w 8)%w in YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")(Yo src) ->YaT s hp src ->YeB s(Yo src) ->Yau(YV src)outer ->Yau(fun b n=>b=log/\n=YP)src ->w2n log+YP<=w2n hp ->Yaw src=32 ->Yhr s(Yo outer)bits(YgF prior) ->evaluate(YeH3,s)=(None,t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yo row=Yo outer/\ YaT t top row/\Yhr t(Yo row)bits(YgF(src::prior)) /\YYY t row(src::prior) /\ Yaw row=Yaw outer/\YaT t top src/\YeB t(Yo src) /\ Yau(fun b n=>b=log/\n=YP)row/\Yau(YV row)src/\ (forall peer,YaT s hp peer ->Yau(fun b n=>b=log/\n=YP)peer ->Yau(YV peer)outer ->YaT t top peer/\Yau(YV peer)row).
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(YeIt s t outer(Yo src)key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:YeB en(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)).
{ destruct Query as[Z|Q];[left;change(YeB(Yj en)(Yo outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YeJQ s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)as(top&row&P&A&Size&Id&R&O&I&Width&Src&Z&Out&Pair).
destruct(YeJ1 en fin hp log outer key(Yo src)rv(YiZ s en hp outer Entry Row)ltac:(unfold Yn;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q ltac:(change(mapped(Yj en));rewrite Entry;exact M)Te Ke Ve Body)as(stop&target&Hp&_&_&Id2&_&Shape&Peers).
assert(Frame:Yj fin=Yj t)by exact(eq_sym Exit).
assert(Top:Yn t stop)by(change(Yn(Yj t)stop);rewrite Exit;exact Hp).
unfold Yn in Top,P;rewrite P in Top;injection Top as<-.
assert(Eq:target=row)by exact(Ydw8 t top top target row(proj1(YiZ fin t top target Exit Shape))(proj1 R)ltac:(congruence));subst target.
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj R(conj O(conj I(conj Width(conj Src(conj Z(conj Out(conj Pair _)))))))))))).
intros peer Before Away Disj.
destruct(Peers peer(YiZ s en hp peer Entry Before)Away Disj)as(Done&Sep).
exact(conj(YiZ fin t top peer Exit Done)Sep).
Qed.
End Qb0S.
Module Qb0T.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QbV Qa9 Qat QaJ Qbj QaL Qad QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import Qdr QiN QaE QZ QaQ.
Import QHq QcU Qpa Qyg QpN Qks Qfu QNP QPc Qaxf QQ3 Qb0S.
Theorem Yeb6 {F}(s t:state 64 F)hp log outer prior key owns peers:let a:=table_arrays_at outer in let bits:=(n2w(Yaw outer)*n2w 8)%w in sourceBase<=w2n hp ->aligned 3 hp ->Ydn s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->owns log YP -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")key ->Yhr s(Yo outer)bits(YgF prior) ->evaluate(Yq6,s)=(None,t) ->exists top row src,Yo src=hp/\Yaw src=32/\Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\Yo row=Yo outer/\ YaT t top row/\Yhr t(Yo row)bits(YgF(src::prior)) /\YYY t row(src::prior) /\Yaw row=Yaw outer/\YaT t top src/\YeB t(Yo src) /\ Yau(fun b n=>b=log/\n=YP)row/\Yau(fun b n=>b=log/\n=YP)src/\Yau(YV row)src/\ Ya t(strlit "inner")(Yo src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ (forall peer,YaT s hp peer ->Yau(fun b n=>b=log/\n=YP)peer ->Yau(YV peer)outer ->YaT t top peer/\Yau(YV peer)row/\Yau(YV peer)src).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold Yq6 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeH4,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGs s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)as(Loc&G&Keep&next&src&Ptr&A&Grow&Name&Addr&Width&_&Ready&Others&Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
assert(Old:forall b n x,YV outer b n ->YD b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(Yjz s hp outer b n Row Seg);unfold YD in Cell;lia. }
assert(Q:YeB mid(Yo outer) \/YpU(Yo outer)next(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)).
{ destruct Query as[Z|Q].
- left;unfold YeB,Yl in*;rewrite(Old(Yo outer)88);[exact Z|left;auto|].
pose proof(Yjz s hp outer(Yo outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yau(fun b n=>b=log/\n=YP)outer).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:Yau(fun b n=>b=log/\n=YP)src).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:Yan mid(Yo src)24(n2w 0))by(rewrite Addr;exact(YeJ4 s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeJP mid next src Ready Z)as(Src&Empty&_).
assert(Apart:Yau(YV src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(Yeb5 mid t next log outer src prior key(Ysp mid hp next outer(Yfc s mid hp outer Row Dom Byte Old)ltac:(lia))Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)Outside Q(YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width(Y0q s mid hp outer _ _ Row Dom Old Owned)Run)as(top&row&P&Align&Size&Id&R&O&I&W&Linked&E&Out&Pair&Remain).
destruct(Ydh mid t None _ _ Run)as(fn&ls&rt&rv&fin&_&_&_&Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold Ya;rewrite Locals,Addr;exact Name|].
split;[intros k Ne;rewrite Locals;apply Loc;exact Ne|].
intros peer Before LogApart TableApart.
assert(Peer:YaT mid next peer).
{ apply(Ysp mid hp next peer);[|lia];apply(Yfc s mid hp peer Before Dom Byte).
intros b n x Seg Cell;apply Keep;pose proof(Yjz s hp peer b n Before Seg);unfold YD in Cell;lia. }
destruct(Remain peer Peer LogApart TableApart)as(End&SeparateRow).
refine(conj End(conj SeparateRow _));intros b n c k Bs Cs.
pose proof(Yjz s hp peer b n Before Bs).
pose proof(Ydw mid next src c k Ready Cs)as Range;rewrite Addr in Range;left;lia.
Qed.
End Qb0T.
Module Qb0U.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdr QiN QaE QaQ.
Import QHq QcU QpN Qks QJO QaxU QaxW.
Theorem Yeb7 {F}(s t:state 64 F)hp log outer ptr key b n:let a:=table_arrays_at outer in YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun c len=>c=log/\len=YP)outer -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")ptr ->88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yo outer) ->YU b n log YP ->evaluate(YeH3,s)=(None,t) ->forall x,YD b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(YeIt s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:YeB en(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)).
{ destruct Query as[Z|Q];[left;change(YeB(Yj en)(Yo outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YeJ0 en fin hp log outer key ptr rv(YiZ s en hp outer Entry Row)ltac:(unfold Yn;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q ltac:(change(mapped(Yj en));rewrite Entry;exact M)Te Ke Ve Body)as(stop&target&_&_&_&_&_&_&_&Keep).
pose proof(Yjz s hp outer(Yo outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(Yj t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(YeJ2 s hp outer b n Row Older)Cell).
- change(memory(Yj en)x=memory s x);rewrite Entry;reflexivity.
Qed.
End Qb0U.
Module Qb0V.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat QaJ Qad QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdr QiN QaE QZ QaQ.
Import QHq QcU QpN Qks Qfu QNP QPc Qb0U.
Theorem Yeb8 {F}(s t:state 64 F)hp log outer key owns peers b n:let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->Ydn s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->owns log YP -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")key ->88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yo outer) ->YU b n log YP ->evaluate(Yq6,s)=(None,t) ->forall x,YD b n x ->memory t x=memory s x.
Proof.
intros a Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Low Len Older LogApart Run.
unfold Yq6 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeH4,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGs s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)as(Loc&G&Keep&next&src&Ptr&A&Grow&Name&Addr&Width&_&Ready&Others&Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
assert(Old:forall b n x,YV outer b n ->YD b n x ->memory mid x=memory s x).
{ intros base len x Seg Cell;apply Keep;pose proof(Yjz s hp outer base len Row Seg);unfold YD in Cell;lia. }
assert(Q:YeB mid(Yo outer) \/YpU(Yo outer)next(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)).
{ destruct Query as[Z|Q].
- left;unfold YeB,Yl in*;rewrite(Old(Yo outer)88);[exact Z|left;auto|].
pose proof(Yjz s hp outer(Yo outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yau(fun b n=>b=log/\n=YP)outer).
{ intros base len c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(Yjz s hp outer(Yo outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(Yeb7 mid t next log outer hp key b n(Ysp mid hp next outer(Yfc s mid hp outer Row Dom Byte Old)ltac:(lia))Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)Outside Q(YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold YD in Cell;lia.
Qed.
End Qb0V.
Module Qzh.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat QbV QbO Qa0 Qc2 Qau QfS Qae QBX QaT Qa9 QQ QT QJ QZ QaQ Qb5 Qld QeB Qbh QaR QiN QdO Qbm QbE Qdq QoW QeH Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN QeR QQ QbO Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qbh Qbm QbE Qdq Qa0 Qa9 QaR.
Theorem YHm {F}(s t:state 64 F)bs tx msg fence first hp stop owns:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r&b&n&I&Seg&Cell)]]];apply Write;unfold YD in*;try lia.
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
}
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
Theorem Yeb9 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:mapped s ->YFP s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n tx ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YFP t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcE s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
apply Write;lia. }
assert(Parts:forall b len,YeW s hp dir parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(Ywb s hp dir parts records zones floor Cat Floor b len Piece).
destruct(Yon s hp dir parts records zones Dir b len Piece)as(_&_&End);apply Write;lia. }
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Ydw s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YqC s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YlZ s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeDn s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qzh.
Module Qb0W.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ QaxM Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaQ Qks Qab QDL Qag QBA QeA QLU QaE.
Import QaZ ProtectedGlobal.
Import Qau.
Import QKe.
Import QaT QaL.
Import QGH QHX QaR Qa9 Qay2.
Import Parameters.
Import QHq QBA QDL QaJ Qag Qaxa Qb0N Qb0P Qb0Q Qb0R Qb0T Qaxi Qb0V Qy0 QeA.
Theorem YebA {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->Y7 s bs tx msg fence first owns ->YnR s tx hp log buf outer rows ->Yuc s log(w2n n)(Yx1 s tx(Yo outer)rows) ->Yzi s log(w2n n)outer rows ->Ymi s log(w2n n)hp outer ->Y0b s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->w2n tx+72<=w2n(Yo outer) ->YU tx 72 log YP ->w2n buf+128<=w2n hp ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")addr ->YPd s hp outer addr ->YCJ Yq6 s log ->evaluate(Yq6,s)=(None,t) ->exists fresh,Yo fresh=hp/\Yaw fresh=32/\Ya t(strlit "inner")hp/\ FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbQ/\ YRD t tx hp log buf(Yo outer)(fresh::rows)(w2n n+1) /\ Yuc t log(w2n n+1)(Yx1 t tx(Yo outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Updates Run.
pose proof Dir as(Ts&Slot&Base&Al&H&Fit&J&Cap&SD&Owned).
pose proof SD as(Row&L&_);pose proof(Yjz s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(YLf s hp log outer Row L)as Away;set(P:=fun(b:word 64)(n:N)=>b=log/\n=YP).
assert(G:Ydn s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 Row)Away)|intros r q[<-|[]][<-|[]];congruence]. }
assert(Bd:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(Yeb6 s t hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Owned Run)as(top&row&src&Addr&Width&Pt&A&Grow&Id&R&O&I&W&Linked&Empty&Out&Inside&Sep&Name&Locals&Rest).
assert(Keep:forall x,YD tx 72 x ->memory t x=memory s x).
{ exact(Yeb8 s t hp log outer addr P[]tx 72 Base Al G ltac:(intros c len[-> ->];lia)Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Tlow ltac:(lia)Older Apart Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Slots:forall off tab,off+8<=72 ->Yan s tx off tab ->Yan t tx off tab).
{ intros off tab Range(Access&Cell);split;[rewrite Dom;exact Access|].
unfold Yl;rewrite Keep;[exact Cell|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(Yao _ _(proj1 message_transaction_pointer) (Yq6,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _(proj2 Jf) (Yq6,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _(proj2 Cf) (Yq6,s)(proj1 M)eq_refl _ _ Run)]. }
assert(Dt:YnR t tx top log buf row(src::rows)).
{ refine(conj _(conj _(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
- rewrite Stable by(cbn;tauto);exact Ts.
- rewrite Id;exact(Slots 32 _ ltac:(lia)Slot).
- lia.
- lia.
- rewrite Stable by(cbn;tauto);exact J.
- rewrite Stable by(cbn;tauto);exact Cap.
- exact(YeJZ s t hp top log buf outer rows row src SD Lbuf Addr Width Id R Linked Sep Rest).
- rewrite W;exact O. }
destruct(Yeb3 s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run)as(Nt&Room&Ct).
exists src;refine(conj Addr(conj Width(conj _(conj Nt(conj Room(conj _ _)))))).
- rewrite<-Addr;exact Name.
- exists top,row,(src::rows);refine(conj _(conj _(conj Id(conj Dt(conj _(conj _ _))))));[tauto|lia| | |].
+exact(Yeb4 s t tx hp log buf outer rows n addr M Dir Count Low T K Updates Run Ptr row src Id).
+exact(Yeb0 s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+exact(Yeb2 s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a&k&v&Tab&Key&Saved&Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off&Ix&Sl)|[E|(r&Ir&Eq&Size)]].
+left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+right;left;exact E.
+right;right;exists r;split;[right;exact Ir|auto].
Qed.
End Qb0W.
Module Qb0X.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ Qae QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef QEH.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QaWh QdV QaO QaB Qax QLs Qb0B.
Lemma YebB {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->exists en fin,reached YKg s YeIu en/\mapped en/\locals en=locals s|+(strlit "v",ValWord hp) /\globals en=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\memaddrs en=memaddrs s/\be en=be s/\ (forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(YeIu,en)=(None,fin) /\Yj t=Yj fin.
Proof.
intros M H Fit Run;unfold YKg in Run.
destruct(YTq _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&body&ls&rt&val&z&last& [= <-] &Look&_&Call&Continuation&Body& ->).
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(Yd8 entry z(n2w 32)val(proj1 M)eq_refl Call)as(p&P&Room&Limit& -> &Mem&G).
change(Yn s p)in P;unfold Yn in H,P;rewrite H in P;injection P as<-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaG value_store _ _ _ _ eq_refl Body)as(en&Store&Rest).
destruct(YaG YeIu _ _ _ _ eq_refl Rest)as(fin&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybr _ _ _ _ Store)as(L&Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&Byte&_);destruct(evaluate_invariants _ _ _ _ Call)as(D' &_&Byte' &_).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(YI _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(YtE b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|auto].
Qed.
Theorem YebC {F}(s t:state 64 F)hp row key ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "inner")(Yo row) ->Ya s(strlit "key")key ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->exists en fin rv,reached YKg s(Yh guestFn_jset)en/\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\ Yj t=Yj fin/\mapped en/\Ya en(strlit "t")(Yo row) /\Ya en(strlit "key")key/\Ya en(strlit "value")hp/\ globals en=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\ memaddrs en=memaddrs s/\be en=be s/\forall x,w2n x<w2n hp ->memory en x=memory s x.
Proof.
intros M H Fit T K Run;destruct(YebB s t hp ret M H Fit Run)as(u&last&Site&Mu&Loc&G&Span&Dom&Byte&Old&Write&End).
destruct(Yeaf u last row hp key(strlit "inner")(strlit "key")(strlit "v")Mu ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en&fin&rv&Deep&Entry&Exit&Te&Ke&Ve&Body).
exists en,fin,rv;refine(conj(QY.reached_trans _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _(conj _ _))))))))))).
- change(mapped(Yj en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal(@globals 64 F)Entry)G).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
- intros x B;change(memory(Yj en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End Qb0X.
Module Qb0Y.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdr QiN QaE QZ QaQ.
Import QcU QuP QpN QIc Qks Qfu QNP QjR Qac QKw Qb0K Qb0L Qay2 Qay9 QLU.
Theorem YebD {F}(s t:state 64 F)hp log outer key value n ret:let a:=table_arrays_at outer in YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->aligned 3 hp ->88<=w2n log ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ymi s log(w2n n)hp outer ->YCJ(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n(Yac hp(n2w(Yaw outer)))<=w2n top<=w2n Yy/\Yo row=Yo outer/\ YaT t top row/\Ymi t log(w2n n+1)top row.
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Al Low Space Count Past Updates Run.
set(next:=Yac hp(n2w(Yaw outer))).
destruct(Yeax _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&m&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,YV outer b len ->YD b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjz s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YD in Cell;unfold YU in*;[left;lia|lia]. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:YeB en(Yo outer) \/YpU(Yo outer)next(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)).
{ destruct Query as[Empty|Query].
- left;unfold YeB,Yl in*;rewrite(Old(Yo outer)88);[exact Empty|left;auto|].
pose proof(Yjz s hp outer(Yo outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:YaT en next outer)by exact(Ysp en hp next outer(Yfc s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YIQ(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(Y2t en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(After:exists r,YeKo next outer top r/\YaT fin top r).
{ assert(Same:YeKo next outer top outer)by(unfold YeKo;repeat split;intros;auto;lia).
destruct Q as[Z|Res].
- exists outer;split;[exact Same|apply(Ysp fin next top outer);[exact(proj2(Yd4u en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia]].
- destruct(YeIx en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Keep|(ns&ord&ht&Ht&_&Moved)].
+exists outer;exact(conj Same(Ysp fin next top outer Keep More)).
+unfold Yn in Ht,Pt;rewrite Pt in Ht;injection Ht as<-.
exists(relocated_row outer next ns ord);exact(conj(YeKq fin next outer top ns ord Moved More)Moved). }
destruct After as(r&Line&Ready).
exists top,r;refine(conj _(conj Aq(conj _(conj(proj1 Line)(conj _ _)))));[change(Yn(Yj t)top);rewrite Frame;exact Pt|fold next;lia|exact(YiZ fin t top r Frame Ready)|].
pose proof(Yeay _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
apply(YOf t t log(w2n n+1)(w2n n+1)next top outer r(N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(YeKp next outer top r k Line)|exact Keys].
Qed.
End Qb0Y.
Module Qb0Z.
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
Import Qbf QaB QT Qaaz QU QaE QiN Qx2 QQ QbX QJ Qab Qfv QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qab0 Qaxu Qat QcU QZ QLU Qaxz Qay5 Qay2 Qaxy.
Theorem YebE {F} root(start s t:state 64 F)hp log n ret target outer:let tab:=Yo target in YaT s hp target ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaT s hp outer ->aligned 3 hp ->Ymi s log(w2n n)hp outer ->88<=w2n log ->YCJ root start log ->mapped start ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ymi t log(w2n n+1)(Yac hp(n2w(Yaw target)))outer.
Proof.
intros tab TargetRow M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIa v(YUQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaG journal_guard Y7X b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd34 b u(n2w YbQ)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbQ)in Room.
assert(V:reached root start Y7X b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:Ymi b log(w2n n)hp outer).
{ unfold Ymi,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaT b hp outer)by(exact(Yh6 s b hp outer Mem Dom Byte Row)).
destruct(YeKa root start b last false YH1 hp log n tab(Word x)(Word y)ret outer Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)as(bytes&z&fin&Read&Next' &Pub&Fz&Range&Heap&Safe).
assert(TargetB:YaT b hp target)by exact(Yh6 s b hp target Mem Dom Byte TargetRow).
assert(Bsize:w2n bytes=Yaw target)by exact(YeKZ b hp target bytes TargetB Tb Read).
rewrite<-Bsize,n2w_w2n.
exact(YeKh root start z fin t YH1 log(w2n n+1)(Yac hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qb0Z.
Module Qb0a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdr QiN QaE QaQ.
Import QcU QpN Qay2 QLU QNc Qb0Y Qb0Z QGH QDL Qapu.
Theorem YebF {F}(s t:state 64 F)hp log outer key value n ret tx rows:let a:=table_arrays_at outer in YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer -> (YeB s(Yo outer) \/YpU(Yo outer)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->aligned 3 hp ->88<=w2n log ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->List.In outer rows ->(forall r,List.In r rows ->YaT s hp r) ->Y0b s tx log(w2n n)hp rows ->YCJ(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall top row,Yn t top ->YaT t top row ->Yo row=Yo outer ->Y0b t tx log(w2n n+1)top(row::YeJU row rows).
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count I Ready Hist Updates Run top row Pt Rt Id.
destruct(Hist outer I)as(Order&Keys).
destruct(YebD s t hp log outer key value n ret Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count Keys Updates Run)as(stop&target&P&A&Grow&Target&R&Done).
unfold Yn in Pt,P;rewrite Pt in P;injection P as<-.
assert(Eq:target=row)by(exact(Ydw8 t top top target row(proj1 R)(proj1 Rt)ltac:(congruence)));subst target.
intros q[<-|Other];[split;[rewrite Id;exact Order|exact Done]|].
apply YeJV in Other as(In&Diff);destruct(Hist q In)as(OldOrder&OldKeys);split;[exact OldOrder|].
pose proof(YebE _ s s t hp log n ret outer q Row M H Fit Space J Cap Count T(Ready q In)Al OldKeys Low Updates M(reached_root _ _)Run)as Peer.
apply(YOf t t log(w2n n+1)(w2n n+1)(Yac hp(n2w(Yaw outer)))top q q(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(YeJi _ q k top Reg);lia|exact Peer].
Qed.
End Qb0a.
Module Qb0b.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ Qx2 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcU Qdr Qad Qaa QaQ Qae Qks Qab QDL QBA QNP Qfu QNc QLU QaE.
Import QaZ ProtectedGlobal.
Import Qau QY.
Import QaT.
Import QGH Qa9 Qay2.
Import Parameters.
Import QBA QDL Qaxa QLs Qb0X Qb0a Qb0Y Qb0Z.
Theorem YebG {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:mapped s ->YnR s tx hp log buf outer rows ->List.In src rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->88<=w2n log ->Ya s(strlit "inner")(Yo src) ->Ya s(strlit "key")addr ->YPd s hp src addr ->YCJ YKg s log ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->Ymi s log(w2n n)hp outer ->Y0b s tx log(w2n n)hp rows ->forall top row,Yn t top ->YaT t top row ->Yo row=Yo src ->Ymi t log(w2n n+1)top outer/\Y0b t tx log(w2n n+1)top(row::YeJU row rows).
Proof.
intros M Dir Ix Count Room Low T K Q(Sets&Dels)Run Outer Prior top row Pt Rt Id.
destruct Dir as(_&_&_&_&H&Fit&J&Cap& (R&L&Rows&_) &_).
destruct(YebC s t hp src addr ret M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yac hp(n2w 32))in*;pose proof(Yjz s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Ready:forall r,YaT s hp r ->YaT en h r).
{ intros r Row;apply(Ysp en hp h r);[apply(Yfc s en hp r Row Dom Byte)|lia].
intros b len x Seg Cell;apply Old;pose proof(Yjz s hp r b len Row Seg);unfold YD in Cell;lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl en(YhU log i)off=Yl s(YhU log i)off).
{ intros i off Lt Size;unfold Yl;apply Old;destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall r,Ymi s log(w2n n)hp r ->Ymi en log(w2n n)h r).
{ intros r Past;apply(YOf s en log(w2n n)(w2n n)hp h r r(N.le_refl _)eq_refl);[intros i off Lt Off;apply Record;[exact Lt|destruct Off;lia]|intros k Reg;apply(YeJi hp r k h Reg);lia|exact Past]. }
assert(U:YCJ(Yh guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply reached_trans;eassumption).
destruct(Rows src Ix)as(Src&_&Log&_);assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(Qe:YPd en h src addr).
{ destruct Q as[Z|(Alloc&F' &Sep)];[left|right].
- unfold YeB,Yl in*;rewrite Old;[exact Z|].
pose proof(Yjz s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Sep]]. }
assert(P:Yn fin top)by(change(Yn(Yj fin)top);rewrite<-Exit;exact Pt).
assert(Rf:YaT fin top row)by(exact(YiZ t fin top row(eq_sym Exit)Rt)).
assert(A:aligned 3 h)by(unfold h,Yac;apply aligned_align).
destruct(Prior src Ix)as(_&OldSrc).
destruct(YebD en fin h log src addr hp n rv(Ready src Src)He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C(YLf s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia)N(Move src OldSrc)U Ev)as(stop&updated&Hs&_&More&_).
unfold Yn in Hs;rewrite P in Hs;injection Hs as<-.
change(Ymi(Yj t)log(w2n n+1)top outer/\Y0b(Yj t)tx log(w2n n+1)top(row::YeJU row rows));rewrite Exit;split.
- pose proof(YebE _ en en fin h log n rv src outer(Ready src Src)Me He ltac:(lia)ltac:(lia)Je C N Tab(Ready outer R)A(Move outer Outer)Low U Me(reached_root _ _)Ev)as Other.
apply(YOf fin fin log(w2n n+1)(w2n n+1)(Yac h(n2w(Yaw src)))top outer outer(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(YeJi _ outer k top Reg);lia|exact Other].
- refine(YebF en fin h log src addr hp n rv tx rows(Ready src Src)He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C(YLf s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia)N Ix _ _ U Ev top row P Rf Id).
Unshelve.
+intros q I;exact(Ready q(proj1(Rows q I))).
+intros q I;destruct(Prior q I)as(OldOrder&Keys);exact(conj OldOrder(Move q Keys)).
Qed.
End Qb0b.
Module Qb0c.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ Qx2 QaxM Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qad Qaa QaQ Qae Qks Qab QBA QNP Qfu QaE QnT.
Import QaZ ProtectedGlobal.
Import Qaf Qau QY.
Import QKe.
Import QaT.
Import QHX Qa9 Qay7 Qay2 Qb0A.
Import Parameters.
Import QBA Qb0H Qab0 QLs Qb0X.
Theorem YebH {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:mapped s ->YnR s tx hp log buf outer rows ->List.In src rows ->Yaw src=32 ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "inner")(Yo src) ->Ya s(strlit "key")addr ->YCJ YKg s log ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->Yzi s log(w2n n)outer rows ->Yuc s log(w2n n)(Yx1 s tx(Yo outer)rows) ->FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbQ/\ Yzi t log(w2n n+1)outer rows/\Yuc t log(w2n n+1)(Yx1 s tx(Yo outer)rows).
Proof.
intros M Dir Ix Width Count Low T K(Sets&Dels)Run Past Hist.
destruct Dir as(_&_&_&_&H&Fit&J&Cap& (R&L&_) &Owned).
destruct(YebC s t hp src addr ret M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yac hp(n2w 32))in*;pose proof(Yjz s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(U:YCJ(Yh guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply reached_trans;eassumption).
destruct(Yeac en fin rv Me ltac:(exists(n2w YbQ);split;[exact C|right;reflexivity])Ev)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
assert(Keep:forall i off,w2n i<w2n n ->off+8<=32 ->Yl en(YhU log i)off=Yl s(YhU log i)off).
{ intros i off Lt Size;unfold Yl;apply Old;destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- destruct(Yd3N _ _ en fin h log(Yo src)rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C Tab(reached_root _ _)Ev)as(z&last&next&len&Rz&E&Fr&_&_&_&_&_&Names&_).
change(FLOOKUP(globals(Yj t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(Yj fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(Yeat z last false rv n(YN _ _(proj1 Me)_ _ Rz));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|];split.
+assert(Seg:forall b len a,YV outer b len ->YD b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yjz s hp outer _ _ R S);unfold YD in Cell;lia. }
assert(Pre:Yzi en log(w2n n)outer rows)by(intros i Lt;rewrite !(Keep _)by lia;exact(Past i Lt)).
change(Yzi(Yj t)log(w2n n+1)outer rows);rewrite Exit.
exact(YeKd en fin h log n(Yo src)addr rv outer rows Me He ltac:(lia)ltac:(lia)Je C N Tab Key(Ysp en hp h outer(Yfc s en hp outer R Dom Byte Seg)ltac:(lia)) (Y0q s en hp outer _ _ R Dom Seg Owned)Pre Low U Ev).
+set(A:=Yx1 s tx(Yo outer)rows).
assert(Pre:Yuc en log(w2n n)A)by(intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab' &Key' &Saved&Allowed);exists a,k,v;rewrite !(Keep _)by lia;auto).
assert(Good:A(Yo src)h)by(right;right;exists src;auto).
destruct(YeKl en fin h log n(Yo src)rv A Me He ltac:(lia)ltac:(lia)Je C N Tab Good Pre Low U Ev)as(_&_&_&_&_&_&Done).
change(Yuc(Yj t)log(w2n n+1)A);rewrite Exit;exact Done.
Qed.
End Qb0c.
Module Qb0d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat QaJ Qbh Qad QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import Qdr QiN QaE QZ QaQ.
Import QcU Qpa Qyg QpN Qks Qfu QNP QLs QJO QaxT QaxV Qapu.
Theorem YebI {F}(s t:state 64 F)hp log outer inner pre post key ret:let bits:=(n2w(Yaw outer)*n2w 8)%w in YaT s hp outer ->YaT s hp inner ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer ->Yau(fun b n=>b=log/\n=YP)inner ->Yau(YV outer)inner ->mapped s ->Ya s(strlit "inner")(Yo inner) ->Ya s(strlit "key")key -> (YeB s(Yo inner) \/YpU(Yo inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(Yde(table_arrays_at inner))(table_stride inner)key(Yaw inner)) ->Yhr s(Yo outer)bits(YgF(List.app pre(inner::post))) ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->exists top updated,Yn t top/\aligned 3 top/\w2n hp+32<=w2n top<=w2n Yy/\YaT t top outer/\ Yo updated=Yo inner/\Yaw updated=Yaw inner/\YaT t top updated/\ Yhr t(Yo outer)bits(YgF(List.app pre(updated::post))) /\YYY t outer(List.app pre(updated::post)) /\ (forall peer,YaT s hp peer ->Yau(fun b n=>b=log/\n=YP)peer ->Yau(YV peer)inner ->YaT t top peer/\Yau(YV peer)updated).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K Q Owned Run.
destruct(YeIv s t hp ret M H Fit Run)as(u&last&Mu&Loc&Gl&Span&Dom&Byte&Old&Write&End).
set(next:=Yac hp(n2w 32))in*.
destruct(YeIt u last inner hp key(strlit "inner")(strlit "key")(strlit "v")Mu ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Words:forall r,Ybl s hp r ->forall b len x,YV r b len ->YD b len x ->memory en x=memory s x).
{ intros r(Base&W&Wide&Rep)b len x S Cell.
change(memory(Yj en)x=memory s x);rewrite Entry;apply Old;pose proof(YcE s hp _ _ _ _ Rep Base Wide b len S);unfold YD in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
assert(Names:globals en=globals s|+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal(@globals 64 F)Entry)Gl).
assert(Ri:YaT en next inner)by exact(Ysp en hp next inner(Yfc s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:YeB en(Yo inner) \/YpU(Yo inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(Yde(table_arrays_at inner))(table_stride inner)key(Yaw inner)).
{ destruct Q as[Z|Res].
- left;unfold YeB,Yl in*;rewrite(Words inner(proj1 Inner)(Yo inner)88);[exact Z|left;auto|].
pose proof(Yjz s hp inner(Yo inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc&Fit' &Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
pose proof(Words outer(proj1 Row))as Keep.
destruct(YeIz en fin next log outer inner pre post key hp rv(Ysp en hp next outer(Yfc s en hp outer Row De Be Keep)ltac:(lia))Ri ltac:(unfold Yn;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Outside Inside Apart ltac:(change(mapped(Yj en));rewrite Entry;exact Mu)Te Ke Ve Qe(Y0q s en hp outer _ _ Row De Keep Owned)Body)as(top&updated&Pt&A&Grow&R&Id&Width&Done&O&I).
destruct(YeJ1 en fin next log inner key hp rv Ri ltac:(unfold Yn;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe ltac:(change(mapped(Yj en));rewrite Entry;exact Mu)Te Ke Ve Body)as(stop&target&Hp&_&_&Id2&_&Linked&Peers).
unfold Yn in Hp,Pt;rewrite Pt in Hp;injection Hp as<-.
assert(Eq:target=updated)by exact(Ydw8 fin top top target updated(proj1 Linked)(proj1 Done)ltac:(congruence));subst target.
pose proof(eq_trans End Exit)as Frame.
exists top,updated;split;[change(Yn(Yj t)top);rewrite Frame;exact Pt|].
assert(Range:w2n hp+32<=w2n top<=w2n Yy)by lia;refine(conj A(conj Range(conj(YiZ fin t top outer Frame R)(conj Id(conj Width(conj(YiZ fin t top updated Frame Done)_)))))).
split;[change(Yhr(Yj t)(Yo outer)bits(YgF(List.app pre(updated::post))));rewrite Frame;exact O|].
split;[change(YYY(Yj t)outer(List.app pre(updated::post)));rewrite Frame;exact I|].
intros peer Peer LogAway InnerAway.
destruct(Peers peer(Ysp en hp next peer(Yfc s en hp peer Peer De Be(Words peer(proj1 Peer)))ltac:(lia))LogAway InnerAway)as(Preserved&ApartUpdated).
exact(conj(YiZ fin t top peer Frame Preserved)ApartUpdated).
Qed.
End Qb0d.
Module Qb0e.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ QaxM Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaQ Qks Qab QaxW QDL Qag QBA QeA QLU QaE.
Import QaZ ProtectedGlobal.
Import Qau.
Import QKe.
Import QaT QaL.
Import QayA.
Import QGH QHX Qa9 Qay2.
Import Parameters.
Import QBA QDL Qag Qaxa Qaxi Qy0 QeA Qb0b Qb0c QLs Qb0d.
Theorem YebJ {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:mapped s ->YnR s tx hp log buf outer rows ->List.In src rows ->Yuc s log(w2n n)(Yx1 s tx(Yo outer)rows) ->Yzi s log(w2n n)outer rows ->Ymi s log(w2n n)hp outer ->Y0b s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->YU tx 72 log YP ->Ya s(strlit "inner")(Yo src) ->Ya s(strlit "key")addr ->YPd s hp src addr ->YCJ YKg s log ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbQ/\ YRD t tx hp log buf(Yo outer)rows(w2n n+1) /\ Yuc t log(w2n n+1)(Yx1 t tx(Yo outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Query Updates Run.
pose proof Dir as(Ts&Slot&Base&Al&H&Fit&J&Cap&SD&Owned).
pose proof SD as(Row&L&Rs&_);destruct(Rs src Ix)as(Src& (Width&_) &Log&Sep).
pose proof(Yjz s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(Yjz s hp src _ _ Src(or_introl(conj eq_refl eq_refl)))as SH.
assert(Bd:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YLf s hp log src Src Log)as Away.
destruct(YebH s t tx hp log buf outer rows n src addr ret M Dir Ix Width Count Low T K Updates Run Ptr Targets)as(Nt&Room&Ptr' &Hist').
destruct(List.in_split _ _ Ix)as(pre&post&Split).
destruct(YebI s t hp log outer src pre post addr ret Row Src H Fit Bd J Cap(YLf s hp log outer Row L)Away Sep M T K Query ltac:(rewrite<-Split;exact Owned)Run)as(top&row&Pt&A&Grow&R&Id&W&Linked&Own&Index&Rest).
assert(Registry:=YeKs rows src row Ix Id ltac:(congruence)Width).
destruct(YebG s t tx hp log buf outer rows n src addr ret M Dir Ix Count Room Low T K Query Updates Run Keys Inner top row Pt Linked Id)as(EndOuter&EndInner).
pose proof(proj1(Inner src Ix))as Older.
pose proof(YeJ3 s t hp log src addr ret tx 72 Src H Fit Bd J Cap Away M T K Query Tlow ltac:(lia)Older Apart Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Slots:forall off tab,off+8<=72 ->Yan s tx off tab ->Yan t tx off tab).
{ intros off tab Range(Access&Cell);split;[rewrite Dom;exact Access|].
unfold Yl;rewrite Keep;[exact Cell|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(Yao _ _(proj1 message_transaction_pointer) (YKg,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _(proj2 Jf) (YKg,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _(proj2 Cf) (YKg,s)(proj1 M)eq_refl _ _ Run)]. }
refine(conj Nt(conj Room(conj _ _))).
- exists top,outer,(row::YeJU row rows);refine(conj Registry(conj _(conj eq_refl(conj _(conj _(conj EndOuter EndInner))))));[lia| |].
+refine(conj _(conj(Slots 32 _ ltac:(lia)Slot)(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
*rewrite Stable by(cbn;tauto);exact Ts.
*lia.
*lia.
*rewrite Stable by(cbn;tauto);exact J.
*rewrite Stable by(cbn;tauto);exact Cap.
*exact(YeJW s t hp top log buf outer rows src row SD Ix Id ltac:(congruence)R Linked Rest).
*rewrite Split;eapply YeHv;[intros v Prev;exact(YeJY pre src post row v ltac:(congruence)Prev)|exact Own].
+eapply YeHx;[exact Ptr'|reflexivity|intros v Prev;exact(proj2(Registry v)Prev)].
- intros i Lt;destruct(Hist' i Lt)as(a&k&v&Tab&Key&Saved&Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off&Ix' &Sl)|[E|Rest']];[left|right;left;exact E|right;right;exact Rest'].
exists off;split;[exact Ix'|apply(Slots off a);[destruct Ix' as[<-|[<-|[<-|[]]]];lia|exact Sl]].
Qed.
End Qb0e.
Module Qb0f.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT QJ QaxM Qyg Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaQ Qks Qab QDL QBA QLU QaE.
Import ProtectedGlobal.
Import QaB Qau QY.
Import QKe.
Import QaT.
Import QGH QHX QaR Qa9 Qay2.
Import Parameters.
Import QHq QBA QDL QaJ Qaxa Qb0T Qb0W Qb0e QH6 QLs.
Theorem YebK {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:mapped s ->Y7 s bs tx msg fence first owns ->YnR s tx hp log buf outer rows ->Yuc s log(w2n n)(Yx1 s tx(Yo outer)rows) ->Yzi s log(w2n n)outer rows ->Ymi s log(w2n n)hp outer ->Y0b s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->w2n tx+72<=w2n(Yo outer) ->YU tx 72 log YP ->w2n buf+128<=w2n hp ->Ya s(strlit "outer")(Yo outer) ->Ya s(strlit "addr")addr ->YPd s hp outer addr ->Ya s(strlit "key")key ->eval s YFV=Some(ValWord(n2w 1)) ->YCJ YrQ s log ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->exists fresh,Yo fresh=hp/\Yaw fresh=32/\ FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord((n+n2w 1)+n2w 1)%w) /\w2n n+2<=YbQ/\ YRD t tx hp log buf(Yo outer)(fresh::rows)(w2n n+2) /\ Yuc t log(w2n n+2)(Yx1 t tx(Yo outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Value Guard Updates Run.
destruct(YaG YCp _ s t ret eq_refl Run)as(u&Sel&Tail).
assert(Rsel:reached YrQ s YCp s)by(eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Rtail:reached YrQ s YKg u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(Rmiss:reached YrQ s Yq6 s).
{ pose proof(branch_run YFV Yq6(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))))s(n2w 1)Guard)as Step.
exact(reached_child _ _ _ _ _ _ Rsel Step). }
assert(Sub:forall q st,reached YrQ s q st ->YCJ q st log).
{ destruct Updates as(Sets&Dels);intros q st Site;split;intros x At;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
unfold YCp in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yq6,s)=(None,u))in Sel.
destruct(YebA s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query(Sub _ _ Rmiss)Sel)as(fresh&FId&Width&Name&Nu&Room& (mid&row&srcs&Reg&Grow&Id&Du&Pu&Ku&Iu) &Hu).
assert(Fresh:YgF srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src&Ix&Addr&Size).
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (R&L&_) &O).
pose proof(Yjz s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun(b:word 64)(n:N)=>b=log/\n=YP).
assert(G:Ydn s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 R)(YLf s hp log outer R L))|intros r q[<-|[]][<-|[]];congruence]. }
destruct(Yeb6 s u hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)R H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap(conj eq_refl eq_refl)Query M T K O Sel)as(_&_&created&Created&_&_&_&_&_&_&_&_&_&_&Empty&_&_&_&_&Loc&_).
assert(Next:w2n(n+n2w 1)%w=w2n n+1).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.mod_small;change(YbQ)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Actual:Yuc u log(w2n n+1)(Yx1 u tx(Yo row)srcs)).
{ intros i Lt;destruct(Hu i Lt)as(a&k&v&Tab&Key' &Saved&Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj2(Reg a)C)]. }
rewrite<-Next in Actual,Pu,Ku,Iu.
destruct(YebJ u t tx mid log buf row srcs(n+n2w 1)%w src key ret(YI _ _ _ _ Sel M)Du Ix Actual Pu Ku Iu Nu Low Tlow Apart ltac:(rewrite Addr;exact Name)ltac:(unfold Ya;rewrite Loc by discriminate;exact Value)ltac:(left;rewrite Addr,<-Created;exact Empty) (Sub _ _ Rtail)Tail)as(Nt&Room2& (stop&out&last&Reg' &More&Id' &D' &P' &K' &I') &Hist).
exists fresh;refine(conj FId(conj Width(conj Nt(conj _(conj _ _)))));[lia| |].
- exists stop,out,last;refine(conj _(conj _(conj(eq_trans Id' Id)(conj D'(conj _(conj _ _))))));[intros a;specialize(Reg a);specialize(Reg' a);tauto|lia| | |];replace(w2n n+2)with(w2n(n+n2w 1)%w+1)by lia;assumption.
- intros i Lt;destruct(Hist i ltac:(lia))as(a&k&v&Tab&Key' &Saved&Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite<-Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj1(Reg a)C)].
Qed.
End Qb0f.
Module Qb0g.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT QJ QaxM Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaQ Qab QBA QLU QaE Qaxk.
Import ProtectedGlobal.
Import QaB Qau QY.
Import QKe.
Import QaT.
Import QGH QHX Qa9 Qay2.
Import Parameters.
Import QBA Qaxa Qb0b QLs QbC Qb0e QH6.
Theorem YebL {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:mapped s ->YnR s tx hp log buf outer rows ->List.In src rows ->Yuc s log(w2n n)(Yx1 s tx(Yo outer)rows) ->Yzi s log(w2n n)outer rows ->Ymi s log(w2n n)hp outer ->Y0b s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->YU tx 72 log YP ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yo src)]) ->Ya s(strlit "key")addr ->YPd s hp src addr ->YCJ YrQ s log ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbQ/\ YRD t tx hp log buf(Yo outer)rows(w2n n+1) /\ Yuc t log(w2n n+1)(Yx1 t tx(Yo outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart Pair Key Q(Sets&Dels)Run.
destruct(YaG YCp _ s t ret eq_refl Run)as(u&Sel&Tail).
assert(At:reached YrQ s YKg u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(U:YCJ YKg u log)by(split;intros x R;[apply Sets|apply Dels];eapply reached_trans;eassumption).
unfold YCp in Sel;rewrite evaluate_eqn in Sel;cbn[YFV evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(Yc5 _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yo src))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yo src))s)in*.
assert(T:Ya u(strlit "inner")(Yo src))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya u(strlit "key")addr)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
exact(YebJ u t tx hp log buf outer rows n src addr ret M(YeJl s u _ _ _ _ _ _ eq_refl Dir)Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Q U Tail).
Qed.
End Qb0g.
Module QLj.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaQ Qae Qab.
Import ProtectedGlobal.
Import QaT.
Import QaR Qa9.
Import Parameters.
Import Qzh.
Lemma Ywg {F}(s t:state 64 F)bs tx msg fence first owns:Yj t=Yj s ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros Frame Runtime;pose proof Runtime as(h&_&_&_&H&A&Fit&_).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)Frame).
apply(YHm s t bs tx msg fence first h h owns Runtime H);[unfold Yn;rewrite G;exact H|exact A|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|intros x _;rewrite(f_equal(@memory 64 F)Frame:memory t=memory s);reflexivity].
Qed.
End QLj.
Module Qb0h.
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
Import QU Qbg QaE QaZo QaM QQ QJ Qab QN Qa1 Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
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
Import Qbf QaB QT Qaaz QU QaE QiN QQ QbX QJ Qab Qfv QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxu Qat QcU.
Import Qaxz Qaj QLK Qaxt Qaxw.
Lemma YebM {F} root(start s t:state 64 F)hp log n outer x y ret:YaT s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->w2n log+YP<=dimword 64 ->Ya s(strlit "t")(Yo outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start Y2Z s ->evaluate(Y2Z,s)=(Some(panSem.Return ret),t) ->exists z fin,let next:=Yac hp(n2w(Yaw outer))in reached root start YOb z/\evaluate(YOb,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\ YUo s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(YczD _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=Yo outer)in*.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Ye2y root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
assert(Bsize:w2n bytes=Yaw outer)by exact(YeKZ s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite<-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YebN {F} root(start s t:state 64 F)hp log outer ret:YaT s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")(Yo outer) ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists z fin n,let next:=Yac hp(n2w(Yaw outer))in reached root start YOb z/\evaluate(YOb,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\aligned 3 next/\ w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbQ/\globals z=globals s|+(strlit "heap_ptr",ValWord next) /\ memaddrs z=memaddrs s/\be z=be s/\YUo s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_delete_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIa v(YUQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YeKP root start b last ret Next Body)as[Early|(Visit&Work)].
{ left;change(Yx(Yj t)=Yx s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(YaG YeKL Y2Z b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeKM b u(n2w YbQ)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
change(w2n n<YbQ)in Room.
assert(V:reached root start Y2Z b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
set(tab:=Yo outer)in*.
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0&_&B0&_).
assert(Rb:YaT b hp outer)by(exact(Yh6 s b hp outer Mem D0 B0 Row)).
destruct(YebM root start b last hp log n outer(Word x)(Word y)ret Rb Mb ltac:(unfold Yn;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)as(z&fin&Site&Pub&Last&Clock&Al&Size&Gz&Dz&Bz&OldMem&Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm&_&Bm&_).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite<-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb0h.
Module Qb0i.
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
Import Qbf QaB QT Qaaz QU QaE QiN QQ QbX QJ Qab Qfv QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxu Qat QcU Qaf QZ QLU Qaxz Qay5 Qay2 Qaxy Qb0h Qaxw Qaxt QLK Qb0H QnT Qaj.
Theorem YebO {F} root(start s t:state 64 F)hp log n ret target outer:let tab:=Yo target in YaT s hp target ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaT s hp outer ->aligned 3 hp ->Ymi s log(w2n n)hp outer ->88<=w2n log ->YCJ root start log ->mapped start ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbQ/\Ymi t log(w2n n+1)(Yac hp(n2w(Yaw target)))outer).
Proof.
intros tab Target M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_delete_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIa v(YUQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YeKP root start b last ret Next Body)as[Early|(Visit&Work)].
{ left;change(Yx(Yj t)=Yx s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(YaG YeKL Y2Z b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeKM b u(n2w YbQ)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbQ)in Room.
assert(V:reached root start Y2Z b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:Ymi b log(w2n n)hp outer).
{ unfold Ymi,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaT b hp outer)by(exact(Yh6 s b hp outer Mem Dom Byte Row)).
destruct(YeKa root start b last true YOb hp log n tab(Word x)(Word y)ret outer Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)as(bytes&z&fin&Read&Next' &Pub&Fz&Range&Heap&Safe).
assert(Rt:YaT b hp target)by exact(Yh6 s b hp target Mem Dom Byte Target).
assert(Bsize:w2n bytes=Yaw target)by exact(YeKZ b hp target bytes Rt Tb Read).
split.
- destruct(YebM root start b last hp log n target(Word x)(Word y)ret Rt Mb ltac:(unfold Yn;rewrite G;exact H)Fit ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room ltac:(pose proof(w2n_lt hp);lia)Tb Old V Tail)as(z' &fin' &Seen&Pub' &Last&Cl' &Az&Sp&Names&_).
rewrite(f_equal(@globals 64 F)(eq_trans End Last):globals t=globals fin').
apply(Yeat z' fin' true ret n(YN _ _(proj1 Mstart)_ _ Seen));[|exact Pub'].
unfold journal_key;rewrite Names,FLOOKUP_UPDATE,G;exact Count.
- split;[exact Room|]. rewrite<-Bsize,n2w_w2n.
exact(YeKh root start z fin t YOb log(w2n n+1)(Yac hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1(proj2 journal_control_checked))Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qb0i.
Module Qb0j.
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
Import QU QaE QaM QQ QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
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
Import QT QU QaE QiN QQ QbX QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxu Qat QcU Qaf.
Import Qaxz Qaj QLK Qaxt.
Import Qb0h ProtectedGlobal.
Theorem YebP {F}(s t:state 64 F)hp log outer ret:YaT s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")(Yo outer) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/Yn t(Yac hp(n2w(Yaw outer))).
Proof.
intros Row M H Fit Bound J Cap T Run.
destruct(YebN _ s s t hp log outer ret Row M H Fit Bound J Cap T(reached_root _ _)Run)as[Same|(z&last&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L)];[left;exact Same|right].
set(k:=strlit "heap_ptr").
assert(Q:globals_check k(routine_keeps_global k 16)YOb=true)by(vm_compute;reflexivity).
unfold Yn;rewrite(f_equal(@globals 64 F)Frame:globals t=globals last).
change(FLOOKUP(globals last)k=Some(ValWord(Yac hp(n2w(Yaw outer))))).
rewrite(globals_check_sound k _(@Yuj F k 16)_ Q z last _(YN _ _(proj1 M)_ _ Site)Pub),G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb0j.
Module Qb0k.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QZ QT QU Qaa QaE QiN Qaxw QLK QQ Qac QgY Qab Qaj Qaf QJ QlH Qbj Qic QJr QaJ QN Qae Qak Qad.
Open Scope N_scope.
Local Definition delete_call:prog 64:=panLang.Call(Some(None,None))(strlit "htab_del") [Var Local(strlit "t");Var Local(strlit "key")].
Local Example delete_publication_shape:YOb=Seq journal_increment(Seq delete_call(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Example delete_decl:exists proto,FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,proto)).
Proof. eexists;vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma YebQ {F}(s t:state 64 F):evaluate(journal_increment,s)=(None,t) ->exists v,t=set_global(strlit "journal_n")v s.
Proof.
unfold journal_increment;intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[x|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as<-;exists x;reflexivity.
Qed.
Import Qb5.
Theorem YebR {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:let R:=fun z=>Yak z bs pl rows n bo arr tx log builder msg fence first in mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists en last value,reached root start(Yh guestFn_htab_del)en/\ evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\ Yj t=Yj last/\ R en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ (forall off,off+8<=72 ->Yl en tx off=Yl s tx off) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory s a) /\ exists hp next,Yn s hp/\Yn en next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\ FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\ FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ FLOOKUP(globals en)(Yag false)=FLOOKUP(globals s)(Yag false) /\ memaddrs en=memaddrs s/\be en=be s/\YUo s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YeKR root start s t hp log ret Ms Ptr Hi ltac:(pose proof(w2n_lt tx);lia)Log Cap Visit Run)as[Early|(z&finish&next&Here&Pub&Exit&Al&Span&Names&Domain&Byte&Frame&Locals)].
- left;exact Early.
- right;rewrite delete_publication_shape in Here,Pub.
destruct(YaG journal_increment(Seq delete_call(panLang.Return(Const(n2w 0))))z finish ret eq_refl Pub)as(u&Inc&Tail).
pose proof(reached_child _ _ _ _ _ _ Here(seq_right_run _ _ _ _ Inc))as AtSeq.
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_left_run _ _ _))as AtCall.
destruct(YaG delete_call(panLang.Return(Const(n2w 0)))u finish ret eq_refl Tail)as(after&Call&End).
destruct(YebQ z u Inc)as(count& ->).
set(u:=set_global(strlit "journal_n")count z)in*.
assert(NamesU:globals u=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count)).
{ change(globals z|+(strlit "journal_n",count)= (globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count));now rewrite Names. }
assert(Stop:Yn u next).
{ unfold Yn;rewrite NamesU,!FLOOKUP_UPDATE;reflexivity. }
assert(In:R u).
{ refine(YeVf s u bs pl rows n bo arr tx log builder msg fence first hp next Tables Ptr Stop Al Span Before After _ _ Domain Byte _).
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
destruct(Ydh u after None(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]Call)as(body&ls&rt&value&last&Entry&Body&Return&_).
pose proof Entry as(vs&Args&Look&Clock).
assert(ArgsExact:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(Locals _(or_introl eq_refl)),(Locals _(or_intror(or_introl eq_refl))),Tab,Key in Args.
now injection Args. }
subst vs;destruct delete_decl as(proto&Decl).
pose proof(YN _ _(proj1 Map)_ _ AtCall)as Code.
pose proof(Yal u _ _ _ _ _ _ _ _ Code Decl Look)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(At:reached root start(Yh guestFn_htab_del)en)by exact(reached_child _ _ _ _ _ _ AtCall(called_run _ _ _ _ _ _ _ Entry)).
assert(Inputs:Ya en(strlit "t")tab/\Ya en(strlit "key")key).
{ unfold lookup_code in Look;rewrite Code,Decl in Look.
lazymatch type of Look with context[if ?guard then _ else _]=>destruct guard in Look end; [injection Look as<- <-;split;reflexivity|discriminate Look]. }
pose proof(Ycu u en bs pl rows n bo arr tx log builder msg fence first eq_refl In)as Live.
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
exists en,last,value;split;[exact At|split;[exact Body|]].
split;[exact(eq_trans Exit(eq_trans(Ykz _ _ _ _ End)Return))|].
split;[exact Live|split;[exact(proj1 Inputs)|split;[exact(proj2 Inputs)|split]]].
+intros off Fit;unfold Yl;change(memory z(tx+n2w off)%w=memory s(tx+n2w off)%w).
apply Frame.
*left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+split.
*intros a High;change(memory z a=memory s a);apply Frame;[right|];lia.
*exists hp,next;split;[exact Ptr|split;[exact Stop|split;[exact Al|split;[exact Span|]]]].
split;[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(Yag false)=FLOOKUP(globals s)(Yag false));now rewrite NamesU,!FLOOKUP_UPDATE|].
exact(conj Domain(conj Byte Frame)).
Qed.
Theorem YebS {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:let R:=fun z=>Yak z bs pl rows n bo arr tx log builder msg fence first in mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists en last value,reached root start(Yh guestFn_htab_del)en/\ evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\ Yj t=Yj last/\ R en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ (forall off,off+8<=72 ->Yl en tx off=Yl s tx off) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory s a) /\ exists hp next,Yn s hp/\Yn en next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\ FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\ memaddrs en=memaddrs s/\be en=be s/\YUo s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(YebR root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)as[Early|(en&last&value&At&Body&End&Live&Table&Operand&Fields&Keep&hp&top&Ptr&Stop&Al&Span&Bs&Ts&_&_&Dom&Byte&Frame)].
- now left.
- right;exists en,last,value;split;[exact At|split;[exact Body|split;[exact End|split;[exact Live|split;[exact Table|split;[exact Operand|split;[exact Fields|split;[exact Keep|]]]]]]]].
exists hp,top;exact(conj Ptr(conj Stop(conj Al(conj Span(conj Bs(conj Ts(conj Dom(conj Byte Frame)))))))).
Qed.
Theorem YebT {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:let R:=fun z=>Yak z bs pl rows n bo arr tx log builder msg fence first in mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists en last value,reached root start(Yh guestFn_htab_del)en/\ evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\ Yj t=Yj last/\ R en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ (forall off,off+8<=72 ->Yl en tx off=Yl s tx off) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory s a).
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(YebS root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)as[Early|(en&last&value&At&Eval&End&Live&Table&Operand&Fields&Keep&_)].
- left;exact Early.
- right;exists en,last,value;repeat first[assumption|split].
Qed.
End Qb0k.
Module Qb0l.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat QaJ Qad QT QU QQ QN Qha Qab QaT QJ Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import QiN QaE QaQ.
Import QcU Qpa Qyg QaxQ Qks Qfu QNP Qac Qb0k QqV Qaj.
Theorem YebU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first outer prior key ret:let bits:=(n2w(Yaw outer)*n2w 8)%w in Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")key -> (forall hp,Yn s hp ->YaT s hp outer) ->Yhr s(Yo outer)bits(YgF prior) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top,Yn t top/\aligned 3 top/\w2n top<=w2n Yy/\YaT t top outer/\ Yhr t(Yo outer)bits(YgF prior) /\YYY t outer prior.
Proof.
intros bits Tables Lo Hi J Cap Away M T K Row Owned Run.
destruct(YebR _ s s t bs pl rows n bo arr tx log builder msg fence first _ key ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Frame&_&Te&Ke&_&_&hp&top&H&Ptr&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;destruct Tables as(hp&xs&ys&zs&H&A&Fit&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);specialize(Row hp H).
pose proof(Yh6 s t hp outer Same D B Row)as R.
pose proof(Y0q s t hp outer bits _ Row D ltac:(intros;rewrite Same;reflexivity)Owned)as V.
exists hp;split;[unfold Yn;rewrite Names;exact H|exact(conj A(conj Fit(conj R(conj V(YeHZ t hp outer prior R V))))) ].
- specialize(Row hp H).
assert(Old:forall b len x,YV outer b len ->YD b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjz s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YD in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YeIr en fin top outer prior rv(Ysp en hp top outer(Yfc s en hp outer Row Dom Byte Old)(proj1 Grow)) (Y0q s en hp outer _ _ Row Dom Old Owned)(proj1 Me)Te Del)as(R&V&Index).
assert(P:Yn fin top)by(unfold Yn;rewrite(QqV.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Del);exact Ptr).
exists top;split;[change(Yn(Yj t)top);rewrite Frame;exact P|].
refine(conj A(conj(proj2 Grow)(conj(YiZ fin t top outer Frame R)_))).
change(Yhr(Yj t)(Yo outer)bits(YgF prior) /\YYY(Yj t)outer prior);rewrite Frame;exact(conj V Index).
Qed.
End Qb0l.
Module Qb0m.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat QaJ Qad QT QU QQ QN Qha Qab QaT QJ Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import QiN QaE QaQ.
Import QcU Qpa Qyg Qks Qfu QNP Qac Qb0k QqV Qaj Qb0l QDL Qm5.
Theorem YebV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:let bits:=(n2w(Yaw outer)*n2w 8)%w in Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")addr ->Yn s hp ->YeJT s hp log key outer prior ->Yhr s(Yo outer)bits(YgF prior) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\YeJT t top log key outer prior/\ Yhr t(Yo outer)bits(YgF prior) /\YYY t outer prior.
Proof.
intros bits Tables Lo Hi J Cap M T K H Dir Owned Run;pose proof Dir as(R&JL&Old&Pair).
destruct(YebU s t bs pl rows n bo arr tx log builder msg fence first outer prior addr ret Tables Lo Hi J Cap(YLf s hp log outer R JL)M T K ltac:(intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-;exact R)Owned Run)as(top&Pt&Al&Fit&Row&Own&Index).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Finish:w2n hp<=w2n top -> (forall r,List.In r prior ->YaT t top r) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\YeJT t top log key outer prior/\ Yhr t(Yo outer)bits(YgF prior) /\YYY t outer prior).
{ intros Grow Frame;exists top;refine(conj Pt(conj Al(conj(conj Grow Fit)(conj _(conj Own Index))))).
refine(conj Row(conj JL(conj _ Pair)));intros r In;exact(conj(Frame r In)(proj2(Old r In))). }
destruct(YebR _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;unfold Yn in Pt,H;rewrite Names,H in Pt;injection Pt as<-.
apply Finish;[lia|intros r In;exact(Yh6 s t hp r Same D B(proj1(Old r In)))].
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Same:Yn t next)by(change(Yn(Yj t)next);rewrite Exit;change(Yn fin next);unfold Yn;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Del);exact Pn).
unfold Yn in Same,Pt;rewrite Pt in Same;injection Same as<-.
assert(Prefix:forall r,YaT s hp r ->w2n log+YP<=w2n(Yo r) ->YaT en top r).
{ intros r Before Low;apply(Ysp en hp top r);[|lia];apply(Yfc s en hp r Before Dom Byte).
intros b len x Seg Cell;pose proof(Yjz s hp r b len Before Seg).
pose proof(YLf s hp log r Before Low log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YD in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(Ywu en fin outer top rv(proj1(Prefix outer R JL))(proj1 Me)Te Del)as Writes.
destruct(evaluate_invariants _ _ _ _ Del)as(Df&_&Bf&_).
apply Finish;[lia|intros r In];destruct(Old r In)as(Q&_&L&Sep).
apply(YiZ fin t top r Exit);apply(Yfc en fin top r(Prefix r Q L)Df Bf).
intros b len x Seg Cell;apply Writes;intros(c&k&Cs&Start&End).
specialize(Sep c k b len Cs Seg);unfold YD in Cell;unfold YU in Sep;lia.
Qed.
End Qb0m.
Module Qb0n.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat QaJ QT QU QQ QN Qha Qab QaT QJ Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaE QaQ.
Import QcU Qks Qfu QNP Qac Qb0k Qaj QDL Qm5 QaxW QBA.
Theorem YebW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n(Yo outer) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")addr ->YnR s tx hp log key outer prior ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->forall x,YD tx 72 x ->memory t x=memory s x.
Proof.
intros Tables Lo Hi Order M T K(Ts& (Valid&Slot) &Base&Align&H&Fit&J&Cap&Dir&Owned)Run.
intros x[Lower UpperWord].
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(Yjz s hp outer(Yo outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
destruct(YebR _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ri:YaT en next outer).
{ apply(Ysp en hp next outer);[|lia];apply(Yfc s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(Yjz s hp outer b len R Seg).
pose proof(YLf s hp log outer R JL log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YD in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(Ywu en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(Yj t)x=memory s x);rewrite Exit;transitivity(memory en x).
+apply Writes;intros(b&len&Seg&Start&Finish).
pose proof(YeJ2 s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YU in Apart;destruct Apart;lia.
+apply Mem;[left;lia|lia].
Qed.
End Qb0n.
Module QUm.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdt QZ QT QU Qav Qam QcT Qbs Qeh QbX Qaf Qaq QJ Qab QiB QN Qa9u.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition clear_tail:=match clear_storage with Dec _ _ _ p=>p|_=>panLang.Skip end.
Local Example clear_outer_shape:clear_storage=Dec(strlit "outer")One(Ybc(strlit "ts")32)clear_tail.
Proof. reflexivity. Qed.
Local Definition YebX(p:prog 64):bool:=match p with DecCall k _ f[Var Local tab;Var Local key] (Seq(If(Cmp asm.Equal _ _) (panLang.Return _)panLang.Skip) (Seq(If(Cmp asm.NotLower _ _)_ _)_))=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")&&bool_decide(tab=strlit "t")&&bool_decide(key=strlit "key") |_=>false end.
Local Definition YebY f:=bool_decide(f=strlit "jdel").
Local Definition YebZ:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Local Definition Yeba(xs:list(exp 64)):bool:=match xs with[Var Local tab;Var Local key]=>bool_decide(tab=strlit "outer")&&bool_decide(key=strlit "addr") |_=>false end.
Definition Yebb(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YebY f|_=>false end.
Local Definition Yebc(p:prog 64):bool:=match p with panLang.Call _ f xs|DecCall _ _ f xs _=>YebY f&&negb(Yeba xs) |_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000[](Qeh.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.
Local Definition Yebd(p:prog 64):bool:=match p with Seq a b=>Yebb a&&negb(Yebb b)|_=>false end.
Local Example delete_parent_checked:forallb(Yrq Yebb(fun _=>false))(functions guestAst)=true/\ forallb(YaD(Yiw Yebb Yebd)(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw Yebb Yebd)(fun _=>true)clear_tail=true/\ Yebb clear_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma Yebe {F}(en s:state 64 F)site:code en=Yi ->reached clear_tail en site s ->Yebb site=true ->exists p,reached clear_tail en p s/\Yebd p=true.
Proof.
intros Code Visit Mark.
destruct delete_parent_checked as(Decl&Parents&Root&Off).
destruct(Ygm Yebb Yebd(fun _=>false)Decl Parents clear_tail en s site Code Root Off Visit Mark)as(p&u&Path&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[Yebd]in Good;apply andb_true_iff in Good as(Left&Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold Yebd;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
Local Example storage_clear_delete_checked:forallb(Yrq YebX YebY)(functions guestAst)=true/\ forallb(YaD(Yiw YebX(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw YebX(fun _=>false))(fun _=>true)clear_storage=true/\ YebX clear_storage=false/\YebX journal_del=true/\ forallb(YaD Yebc clear_callee)(functions guestAst)=true/\ excludes_site Yebc clear_callee clear_storage=true/\ forallb(YaD Yebd clear_callee)(functions guestAst)=true/\ scoped_slot(strlit "outer")Yebd clear_callee clear_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example journal_del_decl:FLOOKUP Yi(strlit "jdel")=Some( [(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma Yebf xs:Yeba xs=true ->xs=YebZ.
Proof.
unfold Yeba;intro Good;solve_mark_match Good;apply andb_true_iff in Good as[Tab Key].
apply bool_decide_spec in Tab,Key;subst;reflexivity.
Qed.
Theorem YZP {F}(en s:state 64 F)tx:code en=Yi ->reached clear_storage en journal_del s ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->exists tab key,memaddrs en(tx+n2w 32)%w/\Yl en tx 32=Word tab/\ Ya s(strlit "t")tab/\Ya s(strlit "key")key.
Proof.
intros Code Visit Tx.
destruct storage_clear_delete_checked as(Decl&Parents&Root&Off&Mark&Closed&Safe&NoOther&Pres).
destruct(Ygm YebX(fun _=>false)YebY Decl Parents clear_storage en s journal_del Code Root Off Visit Mark)as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaR Yebc clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=YebZ).
{ apply Yebf;destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->];change(negb(Yeba args)=false)in Good;apply Bool.negb_false_iff;exact Good. }
subst args.
assert(Site:Yebb site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
pose proof(YN _ _ Code _ _ Path)as Cs.
rewrite clear_outer_shape in Path.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Within)];[rewrite<-Bad in Site;discriminate Site|].
inversion Edge;subst.
match goal with Read:eval en(Ybc(strlit "ts")32)=Some ?v|-_=>destruct(YcOa en(strlit "ts")32 v Read)as(holder&tab&G&Access&Cell& ->)end.
rewrite Tx in G;injection G as<-.
destruct(Yebe(set_var(strlit "outer")(ValWord tab)en)caller site Code Within Site)as(parent_site&ReachedParent&Parent).
pose proof(YbRJ(strlit "outer")Yebd clear_callee NoOther clear_tail Pres(set_var(strlit "outer")(ValWord tab)en)caller parent_site Code ReachedParent Parent)as Stable.
assert(Outer:Ya caller(strlit "outer")tab).
{ unfold Ya;rewrite Stable;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct Entry as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "outer");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Outer in Args.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[key|]in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Lookup;rewrite Cs,journal_del_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end; [injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst;inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(YfI key(eq_sym B))as(k& ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.
Theorem Yebg {F}(en s:state 64 F):code en=Yi ->reached clear_storage en journal_del s ->exists site caller,reached clear_storage en site caller/\Yebb site=true/\ Yj s=Yj caller.
Proof.
intros Code Visit.
destruct storage_clear_delete_checked as(Decl&Parents&Root&Off&Mark&_).
destruct(Ygm YebX(fun _=>false)YebY Decl Parents clear_storage en s journal_del Code Root Off Visit Mark)as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exists site,caller;split;[exact Path|split].
- destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->];reflexivity.
- rewrite Eq;reflexivity.
Qed.
End QUm.
Module Qb0o.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat QaJ QaL QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import QaxA.
Import lemmas.
Import QiN QaE QZ QaQ.
Import QcU Qks Qfu QNP Qac Qb0k Qaj QDL Qm5 QaxW Qb0m QBA Qy0 QeA Qag.
Theorem Yebh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n(Yo outer) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")addr ->YnR s tx hp log key outer prior ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top,w2n hp<=w2n top/\YnR t tx top log key outer prior/\YYY t outer prior.
Proof.
intros Tables Lo Hi Order M T K(Ts& (Valid&Slot) &Base&Align&H&Fit&J&Cap&Dir&Owned)Run.
destruct(YebV s t bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret Tables Lo Hi J Cap M T K H Dir Owned Run)as(top&Pt&Al&Size&Done&Own&Index).
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(Yjz s hp outer(Yo outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
set(x:=(tx+n2w 32)%w).
assert(Pos:w2n x=w2n tx+32)by(unfold x;rewrite Yq by lia;reflexivity).
assert(Word:memory t x=memory s x).
{ destruct(YebR _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ri:YaT en next outer).
{ apply(Ysp en hp next outer);[|lia];apply(Yfc s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(Yjz s hp outer b len R Seg).
pose proof(YLf s hp log outer R JL log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YD in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(Ywu en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(Yj t)x=memory s x);rewrite Exit;transitivity(memory en x).
+apply Writes;intros(b&len&Seg&Start&Finish).
pose proof(YeJ2 s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YU in Apart;destruct Apart;lia.
+apply Mem;[left;lia|lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(SlotT:Yan t tx 32(Yo outer)).
{ split;[rewrite Dom;exact Valid|unfold Yl in*;change(memory t x=panSem.Word(Yo outer));rewrite Word;exact Slot]. }
destruct journal_globals_fixed as(Jf&Cf).
exists top;refine(conj(proj1 Size)(conj _ Index)).
refine(conj _(conj SlotT(conj _(conj Al(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done Own))))))))).
- rewrite(Yao _ _(proj1 message_transaction_pointer)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Ts.
- lia.
- rewrite(Yao _ _(proj2 Jf)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact J.
- rewrite(Yao _ _(proj2 Cf)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Cap.
Qed.
Import QUm.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
End Qb0o.
Module Qb0p.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QN QT QJ Qx2 QaxM Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qaa QaQ Qab QLU QaE.
Import QaZ ProtectedGlobal.
Import Qau.
Import QKe.
Import QaT.
Import QM5.
Import Qay8.
Import Qay9.
Import QGH QHX Qa9.
Import Parameters.
Theorem Yebi {F}(s t:state 64 F)tx hp top log outer rows count:w2n tx+72<=dimword 64 ->w2n log+YP<=dimword 64 ->count<=YbQ ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->YeK7 s t tx log ->Yuc s log count(Yx1 s tx(Yo outer)rows) ->Yzi s log count outer rows ->Ymi s log count hp outer ->Y0b s tx log count hp rows ->Yuc t log count(Yx1 t tx(Yo outer)rows) /\ Yzi t log count outer rows/\Ymi t log count top outer/\Y0b t tx log count top rows.
Proof.
intros Room Fit Cap Grow Domain Frame Hist Ptr Keys Inner.
assert(Word:forall i off,w2n i<count ->off+8<=32 ->Yl t(YhU log i)off=Yl s(YhU log i)off).
{ intros i off Lt Size;destruct(YzS log i ltac:(lia)Fit)as(Pos&End).
unfold Yl;apply Frame;right;unfold YD;rewrite Yq by lia;lia. }
assert(Move:forall r,YeKo hp r top r)by(intro r;split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]]).
split.
- intros i Lt;destruct(Hist i Lt)as(tab&key&old&T&K&V&Cases).
exists tab,key,old;rewrite !(Word _)by lia;refine(conj T(conj K(conj V _))).
destruct Cases as[(off&Ix&Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|].
exact(YeKn s t tx log off tab Room ltac:(destruct Ix as[<-|[<-|[<-|[]]]];lia)Domain Frame Slot).
- split;[intros i Lt;rewrite !(Word _)by lia;exact(Ptr i Lt)|split].
+apply(YOf s t log count count hp top outer outer(N.le_refl _)eq_refl);[|intro key;exact(YeKp hp outer top outer key(Move outer))|exact Keys].
intros i off Lt[->| ->];apply Word;lia.
+refine(YeKr s t tx log count count hp top rows rows(N.le_refl _)Cap Fit Frame Inner _).
intros r I;exists r;auto.
Qed.
End Qb0p.
Module Qb0q.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ QaxM Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcU Qad Qaa QaQ Qae Qks Qab QBA QLU QaE QnT.
Import QaZ ProtectedGlobal.
Import Qau.
Import QKe.
Import QaT.
Import QGH QHX Qa9 Qay7 Qay2.
Import Parameters.
Import QBA QaJ Qb0i Qb0j Qb0n Qb0o Qay7 Qaj Qb0p.
Theorem Yebj {F}(s t:state 64 F)bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret count:Yak s bs pl blockrows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n(Yo outer) ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")addr ->YnR s tx hp log key outer rows ->FLOOKUP(globals s)journal_key=Some(ValWord count) ->w2n count<=YbQ ->Yuc s log(w2n count)(Yx1 s tx(Yo outer)rows) ->Yzi s log(w2n count)outer rows ->Ymi s log(w2n count)hp outer ->Y0b s tx log(w2n count)hp rows ->88<=w2n log ->YCJ(Yh guestFn_jdel)s log ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top c,Yn t top/\w2n hp<=w2n top/\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbQ/\ ((c=count/\top=hp) \/(w2n c=w2n count+1/\top=Yac hp(n2w(Yaw outer)))) /\ YnR t tx top log key outer rows/\Yuc t log(w2n c)(Yx1 t tx(Yo outer)rows) /\ Yzi t log(w2n c)outer rows/\Ymi t log(w2n c)top outer/\Y0b t tx log(w2n c)top rows.
Proof.
intros Active Lo Hi Offset M T K D C Cap Hist Ptr Keys Inner Low Updates Run.
destruct(Yebh s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run)as(top&Grow&Dt&Index).
pose proof D as(_&_&_&Al&H&Fit&Log&Limit& (Row&Jbefore&Members&Pair) &Owned).
pose proof Dt as(_&_&_&_&Ht&_).
pose proof(Yjz s hp outer(Yo outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
destruct(classic(Yx t=Yx s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold Yn in H,Ht;rewrite G,H in Ht;now injection Ht);subst top.
exists hp,count;refine(conj Ht(conj Grow(conj _(conj Cap(conj(or_introl(conj eq_refl eq_refl))(conj Dt _)))))).
+rewrite G;exact C.
+refine(Yebi s t tx hp hp log outer rows(w2n count)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Cap Grow Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(Final:top=Yac hp(n2w(Yaw outer))).
{ destruct(YebP s t hp log outer ret Row M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T Run)as[Bad|Heap];[contradiction|].
unfold Yn in Ht,Heap;rewrite Ht in Heap;now injection Heap. }
subst top. set(top:=Yac hp(n2w(Yaw outer)))in*.
assert(Save:forall r,YaT s hp r ->Ymi s log(w2n count)hp r ->FLOOKUP(globals t)journal_key=Some(ValWord(count+n2w 1)%w) /\w2n count<YbQ/\Ymi t log(w2n count+1)top r).
{ intros r R Past;destruct(YebO _ s s t hp log count ret outer r Row M H Fit ltac:(lia)Log Limit C T R Al Past Low Updates M(reached_root _ _)Run);tauto. }
destruct(Save outer Row Keys)as(End&Room&Ks).
set(c:=(count+n2w 1)%w).
assert(Number:w2n c=w2n count+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbQ with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
assert(BoundC:w2n c<=YbQ)by lia.
exists top,c;refine(conj Ht(conj Grow(conj End(conj BoundC(conj(or_intror(conj Number eq_refl))(conj Dt _)))))).
rewrite Number;split.
+destruct(YeKm s t hp log count(Yo outer)ret(Yx1 s tx(Yo outer)rows)M H Fit ltac:(lia)Log Limit C T(or_intror(or_introl eq_refl))Hist Low Updates Run)as[Bad|(_&_&_&_&_&_&Done)];[contradiction|].
intros i I;destruct(Done i I)as(tab&copied&old&W1&W2&W3&Cases).
exists tab,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off&Ix&Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid&Word);split;[rewrite Dom;exact Valid|].
unfold Yl;rewrite(YebW s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run);[exact Word|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+split.
*destruct(YeKe s t hp log count(Yo outer)addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low Updates Run);tauto.
*split;[exact Ks|]. intros r I;destruct(Inner r I)as(B&Past);split;[exact B|exact(proj2(proj2(Save r(proj1(Members r I))Past)))].
Qed.
End Qb0q.
Module Qb0r.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QcU.
Lemma Yebk {F}(s:state 64 F)hp r b n:YaT s hp r ->YV r b n ->w2n(Yo r)<=w2n b.
Proof.
intros((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qb0r.
Module Qb0s.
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
Import QU QaE QaM QQ QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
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
Import QT QU QaE QiN QQ QbX QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxu Qat Qaf.
Import Qab0 Qaxz Qaj Qaxt Qaxw Qb0H QnT.
Import Qb0h ProtectedGlobal.
Import Qb0A.
Lemma Yebl {F}(s t:state 64 F)hp log n tab ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbQ.
Proof.
intros M H Fit Bound J Cap Count T Run.
destruct(Yd3N _ s s t hp log tab ret M H Fit Bound J Cap T(reached_root _ _)Run)as(z&fin&top&m&Site&Ev&Exit&Cl&A&Range&Nm&Room&G&_).
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as<-.
split;[|exact Room]. rewrite(f_equal(@globals 64 F)Exit:globals t=globals fin).
apply(Yeat z fin false ret n(YN _ _(proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
Lemma Yebm {F}(s t:state 64 F)hp log n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbQ).
Proof.
intros M H Fit Bound J Cap Count Run.
destruct(Yead s t ret M ltac:(exists(n2w YbQ);split;[exact Cap|right;reflexivity])Run)as[Same|(_&m&Nm&Room)];[left;exact Same|].
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as<-.
destruct(YeKR _ s s t hp log ret M H Fit Bound J Cap(reached_root _ _)Run)as[Same|(z&fin&top&Site&Ev&Exit&A&Range&G&_)];[left;exact Same|right].
split;[|exact Room]. rewrite(f_equal(@globals 64 F)Exit:globals t=globals fin).
apply(Yeat z fin true ret n(YN _ _(proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
End Qb0s.
Module Qb0t.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdt QZ QT QU Qav Qam QcT Qeh QbX Qab Qaf Qaq QJ QN QiB.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Definition Yebn(p:prog 64):bool:=match p with Dec a _ _(Dec b _ _(DecCall c _ f _(Dec _ _ _ _)))=>bool_decide(a=strlit "klen")&&bool_decide(b=strlit "stride")&&bool_decide(c=strlit "leaf")&&bool_decide(f=strlit "htab_find_leaf") |_=>false end.
Local Definition is_set f:=bool_decide(f=strlit "htab_set").
Local Definition Yebo:=[Ybc(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)].
Local Definition Yebp(xs:list(exp 64)):bool:=match xs with[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v]=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 24)&&bool_decide(k=strlit "k")&&bool_decide(v=n2w 1) |_=>false end.
Local Definition Yebq(p:prog 64):bool:=match p with panLang.Call _ f xs|DecCall _ _ f xs _=>is_set f&&negb(Yebp xs) |_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000[](Qeh.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.
Local Example storage_clear_set_checked:forallb(Yrq Yebn is_set)(functions guestAst)=true/\ forallb(YaD(Yiw Yebn(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw Yebn(fun _=>false))(fun _=>true)clear_storage=true/\ Yebn clear_storage=false/\Yebn setter=true/\ forallb(YaD Yebq clear_callee)(functions guestAst)=true/\ excludes_site Yebq clear_callee clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example table_set_decl:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma Yebr xs:Yebp xs=true ->xs=Yebo.
Proof.
unfold Yebp;intro Good;solve_mark_match Good;rewrite !andb_true_iff in Good.
destruct Good as(((G&Off) &Name) &Value).
apply bool_decide_spec in G,Off,Name,Value;subst;reflexivity.
Qed.
Theorem Y2V {F}(en s:state 64 F)tx:code en=Yi ->reached clear_storage en setter s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->exists tab key,memaddrs s(tx+n2w 24)%w/\Yl s tx 24=Word tab/\ Ya s(strlit "t")tab/\Ya s(strlit "key")key/\Ya s(strlit "value")(n2w 1).
Proof.
intros Code Visit Tx.
destruct storage_clear_set_checked as(Decl&Parents&Root&Off&Mark&Closed&Safe).
destruct(Ygm Yebn(fun _=>false)is_set Decl Parents clear_storage en s setter Code Root Off Visit Mark)as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaR Yebq clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=Yebo).
{ apply Yebr;destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->];change(negb(Yebp args)=false)in Good;apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[Ybc(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybc(strlit "ts")24))as[ptr|]eqn:E;[|discriminate Args].
destruct(YcOa caller(strlit "ts")24 ptr E)as(holder&tab&T&Access&Cell& ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as<-.
destruct(eval caller(Var Local(strlit "k")))as[key|]in Args;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ Path),table_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end; [injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(YfI key(eq_sym B))as(k& ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.
End Qb0t.
