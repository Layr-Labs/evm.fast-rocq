From Candidate Require Import ProofBatch0022 ProofBatch0021 ProofBatch0009 ProofBatch0003 ProofBatch0006 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0002 ProofBatch0004 ProofBatch0001 ProofBatch0012 ProofBatch0007 ProofBatch0010 ProofBatch0005 ProofBatch0013 ProofBatch0011 ProofBatch0020 ProofBatch0017 ProofBatch0019.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.

Module QeZ.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ QaX Qep Qac Qbm Qat QaD.
Import extra.
Import Qep Qbm Qat QaE QFt Qac Qbe Qc4 Qdh QmG Qx4 Qaw QaK Qc2.
Local Opaque Yi Yh evaluate.
Lemma YayN(nm:mlstring)(v:panSem.v 64):
list.LIST_REL(fun p e=>snd p=shape_of e) [(nm,One)] [v] ->exists w,v=ValWord w.
Proof.
intros Sh;inversion Sh as[|x y xs ys Eq Tail];subst x y xs ys.
destruct v as[[w]|fs|name fs];[exists w;reflexivity|discriminate Eq|discriminate Eq].
Qed.
Lemma Yhs {F} (s t:state 64 F)exn:
code s=Yi ->FLOOKUP(locals s)(strlit "err")=Some exn ->
evaluate(YvR,s)=(None,t) ->
exists err ls u rv,exn=ValWord err/\FLOOKUP ls(strlit "err")=Some(ValWord err) /\
evaluate(Yh guestFn_frame_exception,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\Yl t=Yl u.
Proof.
intros C Err Call;destruct(QaE.YaN YI YvR s)as(h&H).
destruct(YCu _ _ _ _ h Call H)as(vs&b&ls&sh&rv&z&j&Args&L&Body&_& -> &_).
cbn[YvR extra.OPT_MMAP eval]in Args;rewrite Err in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:A;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
destruct(YayN _ _ Shape)as[err ->].
lazymatch type of Body with evaluate(_,set_locals ?ls _) =_=>exists err,ls,z,rv end;repeat split;exact Body||reflexivity.
Qed.
End QeZ.

Module QTw.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QQ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QGx Qa63 QmG.
Lemma YQQ {F} (s t:state 64 F)n:globals t=globals s ->memory t=memory s ->Yft s n ->Yft t n.
Proof.
intros G M(ev&rec&fs&E&C&Ch& ->);exists ev,rec,fs;rewrite G;split;[exact E|split;[exact C|split]].
- apply(Ypy s t ev rec fs(fun _=>True)Ch);[intros f I i J;exact Logic.I|intros a _;rewrite M;reflexivity].
- symmetry;apply(Y6o s t fs(fun _=>True));[intros f I;split;intros j J;exact Logic.I|intros a _;rewrite M;reflexivity].
Qed.
Definition YayO {F} (s:state 64 F):=forall n,Yft s n ->exists ev rec empty reg spill spent tail,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) /\w2n rec+104<=w2n ev/\w2n ev+280<=dimword 64/\
Yj s ev 64=panSem.Word reg/\Yj s ev 192=panSem.Word spill/\Yj s ev 184=panSem.Word spent/\
(forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w) /\spill_chain s ev rec((ev,rec)::tail) /\
YayL ev rec tail/\Yhd s ev rec=1.
Lemma YayP {F} (s t:state 64 F)n err ret:
code s=Yi ->YayO(Yl s) ->Ya s(strlit "err")err ->Yft s n ->
evaluate(Ymy,s)=(Some(panSem.Return ret),t) ->exists m,Yft t m/\m<n.
Proof.
intros C Ready Err Pot E.
destruct(Ready n(YQQ s(Yl s)n eq_refl eq_refl Pot))
as(ev&rec&empty&reg&spill&spent&tail&Ev&Cur&Empty&Sep&Room&R&S&P&Dom&Ch&Layout&On).
assert(Chain:spill_chain s ev rec((ev,rec)::tail)).
{ apply(Ypy(Yl s)s ev rec _(fun _=>True)Ch);[intros f I j J;exact Logic.I|auto]. }
destruct(YayM s t ev rec empty err reg spill spent ret tail C Ev Cur Empty Sep Room Err R S P Dom Chain Layout On E)as(m&Next&Less).
assert(Weight:Yft s(Ygz s((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto).
rewrite(YJr s n _ Pot Weight);exists m;auto.
Qed.
Import QeZ.
Theorem YayQ {F} (s t:state 64 F)b n:
code s=Yi ->YayO(Yl s) ->Yft s n ->
Yaxi b=true ->YayJ s t b ->exists m,Yft t m/\m<n.
Proof.
intros C Layout Initial Invalid(pc&u&z&exn&Run&Handler&End).
set(at_call:=Ybm(Ya5 s)pc)in*.
set(disp:=Ya0 at_call(w2w b))in*.
assert(Op:Ya disp(strlit "op")(w2w b))by reflexivity.
pose proof(YayI disp z b _ exn Op Invalid Run)as Frame.
change(Yl z=Yl s)in Frame.
set(caught:=set_var(strlit "err")exn(set_locals(locals at_call)z))in*.
assert(Cz:code caught=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)).
assert(Ex:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yhs caught u exn Cz Ex Handler)as(err&ls&fin&rv&_&Slot&Body&Output).
set(inner:=set_locals ls(dec_clock caught))in*.
assert(Fr:Yl inner=Yl s)by exact Frame.
assert(Entry:Yft inner n).
{ apply(YQQ s inner n(f_equal(@globals 64 F)Fr) (f_equal(@memory 64 F)Fr)Initial). }
assert(Ready:YayO(Yl inner))by(rewrite Fr;exact Layout).
destruct(YayP inner fin n err rv Cz Ready Slot Entry Body)as(m&Gas&Pay).
exists m;split;[|exact Pay];pose proof(eq_trans End Output)as Final.
exact(YQQ fin t m(f_equal(@globals 64 F)Final) (f_equal(@memory 64 F)Final)Gas).
Qed.
End QTw.

Module QCC.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba Qjv QBW QBX Qbe QFt QGd QjQ Qye QJ QQ QiN QQa Qa63 QTw.
Definition YayR e:=match e with
|opcode_returned b _=>Yaxi b=false/\b<>n2w 0/\b<>n2w 91
|opcode_failed b _ _=>Yaxi b=false
|frame_cleanup _=>True end.
End QCC.

Module QUl.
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

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac QbL Qba Qb4 QaX Qye Qep Qc4.
Lemma YayS {F} (s t:state 64 F)g p k:
evaluate(If g YahI p,s)=(None,t) ->source_work YI(If g YahI p)s=Some k ->
(t=set_var(strlit "done")(ValWord(n2w 1))s/\k=1+operand_steps g+2) \/
(eval s g=Some(ValWord(n2w 0)) /\exists j,evaluate(p,s)=(None,t) /\source_work YI p s=Some j/\k=1+operand_steps g+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybb in W;cbn[work_layer]in W.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:Br in E,W.
- destruct(YcX _ _ _ _ E)as(v& [= <-] & ->);left;split;[reflexivity|injection W as<-;change(1+operand_steps g+(2+0)=1+operand_steps g+2);lia].
- apply Bool.negb_false_iff in Br;apply bool_decide_spec in Br;subst w;right;split;[reflexivity|].
destruct(YaN YI p s)as(j&J);rewrite<-Ybb,J in W;exists j.
split;[exact E|split;[exact J|injection W as<-;reflexivity]].
Qed.
Definition zero_guard(equal:bool)key off:=Cmp(if equal then asm.Equal else asm.NotEqual)(Yba key off)(Const(n2w 0)).
Lemma YayT {F} (s:state 64 F)equal key base off:
FLOOKUP(globals s)key=Some(ValWord base) ->eval s(zero_guard equal key off)=Some(ValWord(n2w 0)) ->
(Ybi s base off=?0)=negb equal.
Proof.
intros Ptr;unfold zero_guard;cbn[eval];unfold Yba;cbn[eval];rewrite(Ydx _ _ _ _ Ptr).
cbn[ValWord mem_load mem_load_f is_wf_shape];unfold Ybi,Yj;destruct(classical_dec _);[|discriminate].
destruct(memory s(base+n2w off)%w)as[w];destruct equal;cbn[word_cmp];unfold bool_decide;destruct(decide(w=n2w 0))as[->|Z];try discriminate;try reflexivity.
intros _;apply N.eqb_neq;intro H;apply Z;rewrite<- (n2w_w2n w)at 1;rewrite H;reflexivity.
Qed.
Lemma YayU {F} (s t:state 64 F)k:
evaluate(YfU,s)=(None,t) ->source_work YI YfU s=Some k ->
(t=set_var(strlit "done")(ValWord(n2w 1))s/\(k=9 \/k=16)) \/
forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yhd s ev rec=1.
Proof.
intros E W;destruct(YayS _ _ _ _ _ E W)as[(-> & ->)|(Done&j&Next&J& ->)].
- left;split;[reflexivity|left;reflexivity].
- destruct(YayS _ _ _ _ _ Next J)as[(-> & ->)|(Run&h&More&H& ->)].
+left;split;[reflexivity|right;reflexivity].
+right;intros ev rec Ev Rec;unfold Yhd;rewrite(YayT s false(strlit "cur_cont")rec 32 Rec Done),(YayT s true(strlit "ev")ev 104 Ev Run);reflexivity.
Qed.
Theorem YHZ {F} (s t:state 64 F)k:
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some k ->
YbS s t k \/forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yhd s ev rec=1.
Proof.
intros E W;destruct(YahK _ _ _ _ _ _ _ E W)as(v&u&n& [= <-] &Body&N& -> &K).
destruct(YahQ _ _ _ _ _ Body N)as(mid&j&h&Sel&J&Fin&H& ->).
destruct(YayU(Ya5 s)mid j Sel J)as[(-> &Cases)|Live];[left|right;exact Live].
exists(set_var(strlit "done")(ValWord(n2w 1))(Ya5 s)),u,h.
split;[exact Sel|split;[apply Qbf.YaS|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
Qed.
End QUl.

Module QbY.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba Qjv QBW QBX Qbe QFt QGd QjQ Qye QJ QQ QiN QQa Qa63 QTw QCC QUl QbF QGx.
Definition YaK {F} (s:state 64 F)ev rec tail:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\spill_chain s ev rec((ev,rec)::tail).
Definition YayV {F} (s:state 64 F):=forall ev rec tail,YaK s ev rec tail ->
w2n ev+280<=dimword 64/\Yaxe ev rec tail.
Definition YayW {F} (s:state 64 F):=Ybh s/\forall ev rec tail,YaK s ev rec tail ->
w2n rec+104<=w2n ev/\w2n ev+280<=dimword 64/\
(forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w) /\YayL ev rec tail.
Definition YayX {F} (s:state 64 F):=forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yhd s ev rec=1.
Lemma YayY {F} (s:state 64 F):YayX s ->YayV s ->YayF s.
Proof.
intros Flags Geo ev rec tail E R Ch;destruct(Geo ev rec tail(conj E(conj R Ch)))as[Room Sep];auto.
Qed.
Lemma YayZ {F} (s:state 64 F):YayX s ->YayW s ->YayO s.
Proof.
intros Flags((empty&Emp) &Geo)n Pot;destruct(YayG s n Pot)as(ev&rec&tail&E&R&Ch&W).
destruct(Geo ev rec tail(conj E(conj R Ch)))as(Sep&Room&Dom&Stack).
destruct(Yj s ev 64)as[reg]eqn:Reg;destruct(Yj s ev 192)as[spill]eqn:Sp;destruct(Yj s ev 184)as[spent]eqn:Spent.
exists ev,rec,empty,reg,spill,spent,tail;repeat first[assumption|split|exact(Flags ev rec E R)].
Qed.
End QbY.

Module Qbn.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba Qjv QBW QBX Qbe QFt QGd QjQ Qye QJ QQ QiN QQa Qa63 QTw QCC QUl QbF QGx.
Import alignment.

Import Parameters SourceSemantics.
Import QZ Qap QbY Qd3.
Lemma Ycf {F} (s:state 64 F)parent i:
mapped s ->YH parent ->i<280 ->i mod 8=0 ->memaddrs s(parent+n2w i)%w.
Proof.
intros[_ D] (Low&Hi&Al)Off Div;rewrite D.
change(2952790016<=w2n parent)in Low;change(w2n parent+280<=2965299200)in Hi.
apply aligned_iff in Al;change(w2n parent mod 8=0)in Al.
pose proof(Yq parent i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n parent+i-sourceBase)/8);split.
- change((parent+n2w i)%w=(n2w sourceBase+n2w((w2n parent+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(parent+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n parent+i-2701131776)/8<3888119741);lia.
Qed.
Definition Yjf(ev rec:word 64)tail:=
YH ev/\w2n rec+104<=w2n ev/\YVG tail(fun a=>YaxR ev a/\w2n rec+104<=w2n a).
Definition Yaya {F} (s:state 64 F):=forall ev rec tail,YaK s ev rec tail ->Yjf ev rec tail.
Lemma Yayb fs(P Q:word 64->Prop):(forall a,P a->Q a) ->YVG fs P ->YVG fs Q.
Proof.
intros Imp Chain f In;destruct(Chain f In)as[E R];split;intros i I;apply Imp;[apply E|apply R];exact I.
Qed.
Lemma Yayc ev rec tail:Yjf ev rec tail ->w2n ev+280<=dimword 64/\Yaxe ev rec tail.
Proof.
intros((_&End&_) &Below&Stack);change(w2n ev+280<=2965299200)in End.
assert(Room:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split;[exact Room|split].
- intros i I;left;assert(i<=40)by(cbn[YaxV List.In]in I;intuition lia);rewrite Yq by lia;lia.
- refine(Yayb _ _ _ _ Stack);intros a H;exact(proj1 H).
Qed.
Lemma Yayd {F} (s:state 64 F):mapped s ->Ybh s ->Yaya s ->YayW s.
Proof.
intros M Empty L;split;[exact Empty|intros ev rec tail Ch].
pose proof(L _ _ _ Ch)as Place;pose proof(proj1(Yayc _ _ _ Place))as Room;destruct Place as(Frame&Bound&Stack).
split;[exact Bound|split;[exact Room|split]].
- intros i In;apply(Ycf s ev i M Frame);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- unfold YayL;refine(Yayb _ _ _ _ Stack);intros a(Sep&Above);split.
+intros i I;apply(YTL ev a i Sep Room);cbn[List.In]in I;intuition lia.
+intro Eq;subst a;rewrite Yq in Above by lia;lia.
Qed.
End Qbn.

Module QIs.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ.
Theorem Yaye {F} (s t:state 64 F)ev rec tail err ret:
mapped s ->Ybh s ->YaK s ev rec tail ->Yjf ev rec tail ->
Ya s(strlit "err")err ->evaluate(Ymy,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)+Yhd s ev rec<=Ygz s((ev,rec)::tail).
Proof.
intros M[empty Empty] (Ev&Rec&Ch)Place Err Run.
pose proof(proj1 M)as C;pose proof(proj1(Yayc _ _ _ Place))as Room.
destruct Place as(Frame&Sep&Anc).
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i In;apply(Ycf _ _ _ M Frame);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yj s ev 64)as[reg]eqn:R;destruct(Yj s ev 192)as[spill]eqn:S;destruct(Yj s ev 184)as[spent]eqn:P.
pose proof(YeI s ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeI s ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
pose proof(YayC s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run)as Safe.
destruct(YKF s t ev rec ret C Ev Rec Run)as(Et&Ct&Off).
assert(Head:forall i,List.In i YayD ->Yj t rec i=Yj s rec i).
{ intros i In;unfold Yj;apply Safe;split.
+intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[<-|[]]]]];destruct J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !YvQ in Eq by lia;lia.
+intros Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !YvQ in Eq by lia;lia.
}
assert(Tail:YVG tail(fun a=>memory t a=memory s a)).
{ refine(Yayb _ _ _ _ Anc);intros a(Outside&Above);apply Safe;split.
- intros i I;apply(YTL ev a i Outside Room);cbn[List.In]in I;intuition lia.
- intro Eq;subst a;rewrite Yq in Above by lia;lia. }
split.
- split;[exact Et|split;[exact Ct|]].
apply(Ypy s t ev rec _(fun a=>memory t a=memory s a)Ch);[|auto].
intros f[<-|I]i J;[exact(Head i J)|apply(proj2(Tail f I));destruct J as[<-|[<-|[<-|[<-|[]]]]];cbv[YaxV List.In];tauto].
- change(YGA t(ev,rec)+Ygz t tail+Yhd s ev rec<=YGA s(ev,rec)+Ygz s tail).
rewrite(Y6o _ _ _ _ Tail(fun a H=>H));unfold YGA;cbn[fst snd];rewrite Off.
pose proof(Yaxv s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run)as Bound.
rewrite<-(Yay6 s ev _ _ R S)in Bound;unfold spendable in Bound;lia.
Qed.
End QIs.

Module Qa64.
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
Import QNk Qll QFo QvU QQ Qa5s.
Lemma Yayf(fs:list(N*N)) (e msg a:word 64)mem:
(forall d i,List.In(d,i)fs ->a<>(e+n2w d)%w) ->YavB e msg fs mem a=mem a.
Proof.
revert mem;induction fs as[|[d i]rest IH];intros mem Sep;[reflexivity|].
change(YavB e msg rest(fun x=>if decide(x=(e+n2w d)%w)then mem(msg+n2w i)%w else mem x)a=mem a).
rewrite IH by(intros d' i' In;apply(Sep d' i');right;exact In).
destruct(decide _);[exfalso;apply(Sep d i(or_introl eq_refl));assumption|reflexivity].
Qed.
Theorem Yayg {F} (s t:state 64 F)e msg sm fm ret:
code s=Yi ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
Ya s(strlit "mem_mark")fm ->Yj s e 208=panSem.Word sm ->w2n e+280<=dimword 64 ->
evaluate(YavS,s)=(Some(panSem.Return ret),t) ->
exists u last,Yj u e 208=panSem.Word sm/\Yj u e 224=panSem.Word fm/\
Yj u e 192=Yj s e 192/\(mapped s ->mapped u) /\Ya u(strlit "e")e/\Ya u(strlit "msg")msg/\YavU s u/\
(forall addr,(w2n addr<w2n e \/w2n e+280<=w2n addr) ->memory u addr=memory s addr) /\
t=YcQ s last(strlit "mem") /\evaluate(Y0u,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Mark Stack Bounds E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&A&L&Call&Body&Finish).
injection A as<-;unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ E)as Ct;pose proof(proj1(evaluate_invariants _ _ _ _ E))as Dt.
apply YavQ in Call;[|exact C];destruct Call as(p&q& -> &Prev&M&Gl&sp&High&Order).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Bind:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "mem")p)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as(De0&Sr0&Mk&Mp).
destruct(YcO _ _ _ _ _ _ Body)as(v&Put&T1).
destruct(Ybj _ _ _ _ Put)as[Lv Gv].
destruct(YbH entry v _(local_arg "mem_mark")_ fm(Ybd _ _ _(n2w 224)De0)Mk Put)as(_&W224&Ov).
assert(Dev:Ya v(strlit "e")e/\ Ya v(strlit "mem")p)by(unfold Ya;rewrite Lv;auto).
destruct Dev as(Dev&Pv).
destruct(YavT 24(local_arg "mem")_ _ _ e p ret Dev Pv T1)as(w&Lw&Gw&Ow&T2).
assert(Dew:Ya w(strlit "e")e)by(unfold Ya;rewrite Lw;exact Dev).
destruct(YavT 40(panLang.Const(n2w 1024))_ _ _ e(n2w 1024)ret Dew eq_refl T2)as(y&Ly&Gy&Oy&T3).
assert(Keys:Ya y(strlit "e")e/\ Ya y(strlit "msg")msg)by(unfold Ya;rewrite Ly,Lw,Lv;auto).
destruct Keys as[DeY SrY].
change(evaluate(YavE,y)=(Some(panSem.Return ret),last))in T3;rewrite YavG in T3.
destruct(YavD YavF Y0u y last e msg ret DeY SrY T3)as(u&Lu&Gu&Mu&Tail).
assert(Off:forall i,i<=232 ->w2n(e+n2w i)%w=w2n e+i)by(intros;apply Yq;lia).
assert(DistinctSlots:forall a b,a<=232 ->b<=232 ->a<>b ->(e+n2w a)%w<>(e+n2w b)%w)
by(intros a b Ha Hb N Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia).
assert(C208:Yj y e 208=panSem.Word sm).
{ unfold Yj in*;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);change(memory z(e+n2w 208)%w=panSem.Word sm);rewrite M;exact Stack. }
assert(C224:Yj y e 224=panSem.Word fm).
{ unfold Yj;rewrite Oy,Ow by(apply DistinctSlots;lia);exact W224. }
assert(K:forall j,j=208 \/j=224 \/j=192 ->memory u(e+n2w j)%w=memory y(e+n2w j)%w).
{ intros j J;rewrite Mu;apply Yayf;intros d i In.
cbn[YavF List.In]in In;destruct In as[H|[H|[H|[H|[]]]]];injection H as<- <-;apply DistinctSlots;lia. }
assert(Map:mapped s ->mapped u).
{ intros[Code Dom];rewrite Finish in Ct,Dt;change(code last=code s)in Ct;change(memaddrs last=memaddrs s)in Dt.
pose proof(evaluate_code_invariant _ _ _ _ Tail)as Lc;pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Ld;split;congruence. }
assert(Change:YavU s u)by(exists q,sp;rewrite Gu,Gy,Gw,Gv;repeat split;assumption).
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) ->memory u a=memory s a).
{ intros a Outside;assert(Diff:forall n,n<=224 ->a<>(e+n2w n)%w)by(intros n Lim Eq;subst a;rewrite Off in Outside by lia;lia).
rewrite Mu,Yayf.
- rewrite Oy,Ow,Ov by(apply Diff;lia);exact(f_equal(fun m=>m a)M).
- intros d i In;cbn[YavF List.In]in In;destruct In as[H|[H|[H|[H|[]]]]];injection H as<- <-;apply Diff;lia. }
exists u,last;repeat first[assumption|split];try solve[unfold Ya;rewrite Lu;assumption].
- unfold Yj;rewrite K by auto;exact C208.
- unfold Yj;rewrite K by auto;exact C224.
- unfold Yj;rewrite K by auto;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);exact(f_equal(fun m=>m(e+n2w 192)%w)M).
Qed.
End Qa64.

Module Qa65.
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
Import QT QN QU Qaw QaZ Qnu Q0P QOF QQ Qdd Qag QcD QdY Qqg Qak Qap QaK QiS QFo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QTe QaG QY QiG QbD QdU QbF.
Definition release_slot(e a:word 64):=w2n e+280<=dimword 64/\(a=(e+n2w 208)%w \/a=(e+n2w 224)%w \/a=(e+n2w 192)%w).
Lemma slot_above e a:release_slot e a ->w2n e<=w2n a.
Proof. intros(Room& [->|[->| ->]]);rewrite Yq by lia;lia. Qed.
Definition tail_keeps_marks {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,
mapped s ->scratch_below s fp e ->Ybh s ->Ya s(strlit "e")e ->
word_locals keys s ->release_slot e a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma mark_field_tail {F} keys off rhs p: (w2n off<280/\w2n off<>208/\w2n off<>224/\w2n off<>192) ->scalar_field keys rhs ->@tail_keeps_marks F keys p ->
@tail_keeps_marks F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Store&Tail).
destruct(YtD _ _ _ _ Store)as(v&V).
destruct(YawW _ _ _ _ K Empty Field V)as(w& ->).
destruct(YbH _ _ _ _ _ _(Ybd s _ _ off Ptr)V Store)as(_&_&Other).
destruct(Ybj _ _ _ _ Store)as(L&G).
rewrite(Next u t fp e a ret(YQ _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold Ybh;rewrite G;exact Empty)
ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;destruct Sep as(Room& [->|[->| ->]]);intro Eq;apply(f_equal w2n)in Eq;unfold word_add in Eq;rewrite !w2n_n2w in Eq;rewrite !N.mod_small in Eq;cbn in Eq;lia.
Qed.

Lemma returned_mark_field_tail {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v:
k<>strlit "e" ->@YawR F f args ->@tail_keeps_marks F(k::keys)p ->
mapped s ->scratch_below s fp e ->Ybh s ->Ya s(strlit "e")e ->
word_locals keys s ->release_slot e a ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty(slot_above _ _ Sep)V L B)as(Au&Eu&Mem&w& ->).
set(st:=set_var k(ValWord w)(set_locals(locals s)u))in*.
assert(Ke:Ya st(strlit "e")e)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr).
assert(Kw:word_locals(k::keys)st).
{ intros key H;unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|D];[exists w;reflexivity|destruct H as[Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret(YQ _ _ _ _ B M)Au Eu Ke Kw Sep Tail)Mem).
Qed.
Lemma bind_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@YawR F f args ->
@tail_keeps_marks F(k::keys)p ->@tail_keeps_marks F keys(DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Tail& ->).
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@YawR F f args ->
@tail_keeps_marks F(k::keys)p ->@tail_keeps_marks F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(Ymh c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem Yayh {F}:@tail_keeps_marks F[strlit "msg"]after_bitmap.
Proof.
apply(bind_mark_field_tail _(strlit "logs")_ _ _ ltac:(discriminate) (@YawT F)).
do 3(apply mark_field_tail;[vm_compute;intuition discriminate|cbn;auto 10|]).
apply(bind_mark_field_tail _(strlit "del")_ _ _ ltac:(discriminate) (@YawU F)).
do 3(apply mark_field_tail;[vm_compute;intuition discriminate|cbn;auto 10|]).
apply(bind_mark_field_tail _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YawV F _)).
apply mark_field_tail;[vm_compute;intuition discriminate|cbn;auto|].
apply(assign_mark_field_tail _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YawV F _)).
do 4(apply mark_field_tail;[vm_compute;intuition discriminate|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YK1 in Run;subst;reflexivity.
Qed.
End Qa65.

Module Qa66.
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
Import QNk Qll QFo QvU Qa5u Qa5r Qa5t.
Definition after_bitmap:=match Y0u with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ Qa65 QbF QTe.
Theorem Yayi {F} (s t:state 64 F)e msg fp sp len ret:
mapped s ->Ybh s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(Y0u,s)=(Some(panSem.Return ret),t) ->
forall i,i=208 \/i=224 \/i=192 ->Yj t e i=Yj s e i.
Proof.
intros Map Empty De Sr Fp Sp Order Below Room Len Fit E;pose proof(proj1 Map)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybd s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;unfold Yj in Len;rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(Y2z entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)
as(bm& -> &Low&Size&Gl&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e/\ Ya next(strlit "msg")msg/\ Ya next(strlit "jd")bm)
by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcO _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbH next u _(local_arg "jd")_ bm(Ybd next _ _(n2w 80)En)Jd Put)as(_&New&Other).
destruct(Ybj _ _ _ _ Put)as(Lu&Gu).
assert(Ar:scratch_below u fp e).
{ exists bm;rewrite Gu;change(globals next)with(globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity||lia. }
assert(Em:Ybh u).
{ destruct Empty as[v V];exists v;rewrite Gu;change(globals next)with(globals z);rewrite Gl,FLOOKUP_UPDATE;exact V. }
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact En).
assert(K:word_locals[strlit "msg"]u)by(intros k[<-|[]];exists msg;unfold Ya;rewrite Lu;exact Mn).
assert(MapU:mapped u)by(exact(YQ _ _ _ _ Put(YQ _ _ _ _ Call Map:mapped next))).
intros i I;assert(Slot:release_slot e(e+n2w i)%w)by(split;[exact Room|destruct I as[->|[->| ->]];auto]).
unfold Yj;change(memory last(e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(Yayh u last fp e _ ret MapU Ar Em Eu K Slot End),Other.
- change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite Yq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Theorem returned_frame_marks {F} (s t:state 64 F)e msg fp sp len sm fm ret:
mapped s ->Ybh s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s e 208=panSem.Word sm ->Yj s e 224=panSem.Word fm ->
evaluate(Y0u,s)=(Some(panSem.Return ret),t) ->
Yj t e 208=panSem.Word sm/\Yj t e 224=panSem.Word fm.
Proof.
intros M Em E S Fp Sp O B Room Len Fit A B' Run.
pose proof(Yayi _ _ _ _ _ _ _ _ M Em E S Fp Sp O B Room Len Fit Run)as K.
rewrite !K by auto;auto.
Qed.
End Qa66.

Module Qa67.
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
Import QNk Qll QFo QvU Qa5s QQt QQ Qk4 Qa64 Qa66 QbF Qa5o Qa5n.
Lemma Yayj {F} (s z:state 64 F)base pc ls sh value:
code s=Yi ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+280<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->Yj z base 192=panSem.Word(n2w 0).
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,YWj in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
refine(Yaug 280 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A Room E 24 ltac:(vm_compute;reflexivity)).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa67.

Module Qa68.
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
Import QNk Qll QFo QvU Qa5s QQt QQ Qk4 Qa64 Qa66 QbF Qa67.
Theorem Yayk {F} (s t:state 64 F)e msg sm fm len ret:
mapped s ->Ybh s ->child_arena s e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
Ya s(strlit "stack_mark")sm ->Ya s(strlit "mem_mark")fm ->
aligned 3 e ->w2n e+280<=dimword 64 ->(w2n msg+176<=w2n e \/w2n e+280<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(YaMc,s)=(Some(panSem.Return ret),t) ->
Yj t e 208=panSem.Word sm/\Yj t e 224=panSem.Word fm/\Yj t e 192=panSem.Word(n2w 0).
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds Sep Room Len Fit E;pose proof(proj1 Map)as C.
destruct(Yql _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&A&L&Clear&Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as<-.
pose proof(Yayj _ _ _ _ _ _ _ C L Align Bounds Clear)as Fresh.
destruct(Y4L s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz&Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&pc2&ls2&sh2&ptr&v&endstate&A2&L2&Alloc&Stores& ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as<-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YzF in L2.
destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(YyT(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi&low&Hi&Low&Avail&Cap& -> &Mem&Gl).
set(stack:=Yp4(n2w 1024)hi)in*.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\
Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "stack_mark")sm/\ Ya entry(strlit "stk")stack)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0&Sr0&Fm0&Sm0&Stk).
destruct(YcO _ _ _ _ _ _ Stores)as(x&Put&T1).
destruct(Ybj _ _ _ _ Put)as[Lx Gx].
destruct(YbH entry x _(local_arg "stack_mark")_ sm(Ybd _ _ _(n2w 208)De0)Sm0 Put)as(_&W208&Ox).
assert(Kx:Ya x(strlit "e")e/\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(YavT 8(local_arg "stk")_ _ _ e stack ret Ex Sx T1)as(y&Ly&Gy&Oy&T2).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(YavT 232(panLang.Const(n2w 32))_ _ _ e(n2w 32)ret Ey eq_refl T2)as(w&Lw&Gw&Ow&Tail).
assert(Keys:Ya w(strlit "e")e/\ Ya w(strlit "msg")msg/\ Ya w(strlit "mem_mark")fm)
by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew&Sw&Fw).
assert(Cell:Yj w e 208=panSem.Word sm).
{ unfold Yj;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Cw:code w=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Tail)as Last.
pose proof(evaluate_code_invariant _ _ _ _ Stores)as Earlier.
rewrite Last in Earlier;exact(eq_trans Earlier(eq_trans Cv(eq_trans Cz C))). }
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) ->memory w a=memory s a).
{ intros a Above;rewrite Ow,Oy,Ox;[|..];try solve[intro Eq;subst a;rewrite !Yq in Above by lia;lia].
change(memory v a=memory s a);rewrite Mem;apply Clean;exact Above. }
assert(Mw:mapped w)by(exact(YawL _ _ _ _ Tail(YQ _ _ _ _ E Map))).
destruct(Yayg _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)
as(u&last&R208&R224&U192&MapU&Eu&Mu& (q&sp&Gu&Spw&Order) &Out& -> &End).
assert(Au:child_arena u e).
{ destruct Arena as(oldfp&oldsp&Gfp&Gsp&Ordered&Below).
change(FLOOKUP(globals z) (strlit "scratch_ptr")=Some(ValWord hi))in Hi.
change(FLOOKUP(globals z) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Gsp in Hi;injection Hi as<-;rewrite Gz,Gfp in Low;injection Low as<-.
specialize(Cap Ordered);change(w2n stack+1024<=w2n oldsp)in Cap.
assert(Gs:globals w=globals z|+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as<-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:Ybh u).
{ destruct Empty as[v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals z);rewrite Gz;exact V0. }
assert(Outside:w2n(msg+n2w 120)%w<w2n e \/w2n e+280<=w2n(msg+n2w 120)%w)by(rewrite Yq by lia;lia).
assert(LenU:Yj u msg 120=panSem.Word len)by(unfold Yj;rewrite Out,Far by exact Outside;exact Len).
destruct Au as(lowF&hiF&Fptr&Sptr&Ord&Bound).
assert(W192:Yj w e 192=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 192)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
pose proof(Yayi _ _ _ _ _ _ _ _(MapU Mw)EmptyU Eu Mu Fptr Sptr Ord Bound Bounds LenU Fit End)as K.
change(Yj last e 208=panSem.Word sm/\Yj last e 224=panSem.Word fm/\Yj last e 192=panSem.Word(n2w 0)).
rewrite !K by auto;rewrite U192;auto.
Qed.
End Qa68.

Module Qa69.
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
Import QNk Qll QFo QvU Qa5s QQt QQ Qk4 Qa68 QbF.
Theorem Yayl {F} (s t:state 64 F)msg fp sp len ret:
mapped s ->Ybh s ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\w2n fp<=w2n child/\w2n child+280<=w2n sp/\
Yj t child 208=panSem.Word sp/\Yj t child 224=panSem.Word fp/\Yj t child 192=panSem.Word(n2w 0).
Proof.
intros Map Empty Msg Fp Sp Order Sep Bound Len Fit E;pose proof(proj1 Map)as C.
assert(SM:FLOOKUP(code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&m&u&last&Args&Look&M&Tail& ->).
injection Args as<-;pose proof(YawN s _ _ _ _ _ _ _ SM Look M)as Mu.
destruct(YaMe _ _ _ _ _ _ _ _ _ SM Sp Look M)as(Gu&Cu& ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs&pc' &ls' &sh' &m&v&last' &Args&Look' &M' &Tail' & ->).
injection Args as<-.
lazymatch type of Look' with lookup_code(code ?st)_ _=_=>set(mid:=st)in Look' end.
assert(FM:FLOOKUP(code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(change(code mid)with(code u);rewrite Cu,C;vm_compute;reflexivity).
pose proof(YawN mid _ _ _ _ _ _ _ FM Look' M')as Mv.
assert(FpM:FLOOKUP(globals mid) (strlit "frame_mem_ptr")=Some(ValWord fp))by(change(globals mid)with(globals u);rewrite Gu;exact Fp).
destruct(YaMe _ _ _ _ _ mid _ _ _ FM FpM Look' M')as(Gv&Cv& ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail')as(vs&pc'' &ls'' &sh'' &ptr&z&last'' &Args&Look'' &Alloc&Rest& ->).
injection Args as<-;change(code v=code u)in Cv.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YzF in Look''.
destruct(_&&_)%bool in Look'';[injection Look'' as<- <- <-|discriminate Look''].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YyT(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(p&low&S0&F0&Above&Room& -> &Mz&Gz).
change(globals v=globals u)in Gv.
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu,Sp in S0;rewrite Gv,Gu,Fp in F0;injection S0 as<-;injection F0 as<-.
specialize(Room Order);set(e:=Yp4(n2w 280)sp)in*;change(w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "stack_mark")sp/\ Ya entry(strlit "mem_mark")fp)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De&Sr&Stack&Mark).
assert(Al:aligned 3 e=true)by(unfold e,Yp4;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
change(memory z=memory v)in Mz;change(memory v=memory u)in Mv.
assert(Memory:memory entry=memory s)by(change(memory z=memory s);rewrite Mz,Mv,Mu;reflexivity).
assert(Ret:ret=ValWord e)by(eapply(YYc _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert(A0:child_arena entry e).
{ exists fp,e;change(globals entry)with(globals z);rewrite Gz,!FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption||lia. }
assert(Ma:mapped entry)by(exact(YawL _ _ _ _ Rest(YQ _ _ _ _ E Map))).
assert(Em:Ybh entry).
{ destruct Empty as[w W];exists w;change(globals entry)with(globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;exact W. }
assert(L:Yj entry msg 120=panSem.Word len)by(unfold Yj;rewrite Memory;exact Len).
destruct(Yayk entry last'' e msg sp fp len ret Ma Em A0 De Sr Stack Mark Al ltac:(pose proof(w2n_lt sp);lia)
ltac:(change(w2n fp<=w2n e)in Above;lia)Bound L Fit Rest)as(S&Fm&Zero).
exists e;repeat split;assumption||reflexivity.
Qed.
End Qa69.

Module QVi.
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
Import QNk Qll QFo QvU Qa5s QQt QQ Qk4 Qa68 QbF Qnu Qgp QX0 Qa3 Qa69 QcZ.
Theorem Yaym {F} (s t:state 64 F)parent kind msg fp sp len gas bank ret:
mapped s ->Ybh s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
Yj t child 208=panSem.Word sp/\Yj t child 224=panSem.Word fp/\Yj t child 192=panSem.Word(n2w 0).
Proof.
intros Map Empty Ev Cont K Msg Fp Sp Order Sep Room Len Fit Gas Bank E.
destruct(YaXd s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(Yawe entry u msg fp sp len gas bank val Map eq_refl Fp Sp Order Sep Room Len Fit Gas Bank New)as(child& -> &Gap&Ptr&Reg&Reserve&Arena).
destruct(Yayl entry u msg fp sp len(ValWord child)Map Empty eq_refl Fp Sp Order Sep Room Len Fit New)as(actual&Eq&_&_&Smark&Fmark&Zero);injection Eq as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYc _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a ->memory z a=memory u a)).
{ apply(Yawi v z child parent kind msg ret Cv Arena(YaXb _ _ _ _(Cont:Yqb entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(Position&Keep).
exists child;split;[exact Result|split;[exact Global|]];split;[|split];
[change(memory z(child+n2w 208)%w=panSem.Word sp)|change(memory z(child+n2w 224)%w=panSem.Word fp)|change(memory z(child+n2w 192)%w=panSem.Word(n2w 0))];
rewrite Keep;try assumption;rewrite Yq by(pose proof(w2n_lt sp);lia);lia.
Qed.
Theorem Yayn {F} (s t:state 64 F)parent kind msg fp sp len gas bank ret:
mapped s ->Ybh s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
Yj t child 208=panSem.Word sp/\Yj t child 224=panSem.Word fp.
Proof.
intros Map Em Ev C K Msg Fp Sp O Sep Room Len Fit Gas Bank Run.
destruct(Yaym _ _ _ _ _ _ _ _ _ _ _ Map Em Ev C K Msg Fp Sp O Sep Room Len Fit Gas Bank Run)as(c&R&Active&S&Fm&_).
exists c;auto.
Qed.
End QVi.

Module Qxi.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi.
Definition Y39:prog 64:=match Yh guestFn_frame_start with Dec _ _ _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Lemma YJD {F} (s t:state 64 F)rec ret:
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(Y39,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\ ((memory t=memory s) \/
(Yj t rec 32=panSem.Word(n2w 1) /\forall a,a<>(rec+n2w 32)%w ->memory t a=memory s a)).
Proof.
intros Rec E;cbv[Y39 Yh guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| | ]|]in E;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))in E.
- lazymatch type of E with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[r u]eqn:Put end.
assert(NoneR:r=None).
{ destruct r as[out|];[injection E as ->_;lazymatch type of Put with evaluate(?p,_) =_=>exact(False_rect _(Yio p eq_refl _ _ _ Put))end|reflexivity]. }
subst r;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate E;injection E as _<-.
destruct(Ybj _ _ _ _ Put)as[_ G];split;[exact G|right].
destruct(YbH _ _ _ _ _ _(Ydx s _ rec 32 Rec) (eq_refl:eval s(panLang.Const(n2w 1))=_)Put)as(_&Cell&Keep);auto.
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate E;injection E as _<-;auto.
Qed.
Import Qbn QGd Qi8 Qba Qjv QbY QBX QBW QGx.
Theorem Yayo {F} (s t:state 64 F)ev rec tail ret:
YaK s ev rec tail ->Yjf ev rec tail ->
evaluate(Y39,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail).
Proof.
intros(Ev&Cur&Ch)Place Run.
pose proof(proj1(Yayc _ _ _ Place))as Room.
destruct Place as(_&Gap&Anc).
destruct(YJD _ _ _ _ Cur Run)as(G&Effect).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory s a).
{ destruct Effect as[->|[_ Safe]];auto. }
assert(RecOff:forall i,List.In i YayD -> (rec+n2w i)%w<>(rec+n2w 32)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia. }
assert(Tail:YVG tail(fun a=>a<>(rec+n2w 32)%w)).
{ refine(Yayb _ _ _ _ Anc);intros a(_&Bound) ->;rewrite Yq in Bound by lia;lia. }
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
refine(Ypy _ _ _ _ _ _ Ch _ Keep).
intros f[<-|I]i J;[exact(RecOff i J)|apply(proj2(Tail f I));destruct J as[<-|[<-|[<-|[<-|[]]]]];cbv[YaxV List.In];tauto].
- change(YGA t(ev,rec)+Ygz t tail<=YGA s(ev,rec)+Ygz s tail).
rewrite(Y6o _ _ _ _ Tail Keep);unfold YGA;cbn[fst snd].
assert(Same:forall i,i<280 ->Ybi t ev i=Ybi s ev i).
{ intros i I;unfold Ybi,Yj;rewrite Keep;[reflexivity|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]. }
rewrite !Same by lia.
assert(Bit:Yhd t ev rec<=Yhd s ev rec).
{ destruct Effect as[Mem|[Done _]];unfold Yhd,Ybi,Yj;[rewrite Mem;lia|unfold Yj in Done;rewrite Done;apply N.le_0_l]. }
lia.
Qed.
End Qxi.

Module QdG.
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
Import QNk Qll Qag Qgp QQ Qnu Qgu Qc0.
Definition prologue:=Yh guestFn_frame_prologue.
Definition YuK:=match prologue with Seq _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Definition Ykh:=match prologue with Seq _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Definition YCK {F} (s:state 64 F)msg:=set_var(strlit "msg")(ValWord msg)s.






Lemma YWs {F} (s:state 64 F)ev msg:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->memaddrs s(ev+n2w 112)%w ->
Yj s ev 112=panSem.Word msg ->
eval s(Yba(strlit "ev")112)=Some(ValWord msg).
Proof. exact(YeI s ev 112 msg). Qed.
Lemma Yayp {F} (s:state 64 F)msg:
memaddrs s(msg+n2w 136)%w ->Yj s msg 136=panSem.Word(n2w 0) ->
evaluate(YuK,YCK s msg)=(None,YCK s msg).
Proof.
intros Domain Cell;set(st:=YCK s msg).
assert(Read:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite(Ybd st(strlit "msg")msg(n2w 136)eq_refl);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 136)%w))=Some(ValWord(n2w 0)));unfold Yj in Cell;rewrite Cell;reflexivity|contradiction]. }
assert(Guard:eval st(Cmp NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ change(match eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))with Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord(n2w 0:word 64)));rewrite Read;reflexivity. }
rewrite evaluate_eqn;cbn[YuK prologue Yh guestFn_frame_prologue body evaluate_body];unfold QU.increment in Guard;rewrite Guard.
change(evaluate(panLang.Skip,st)=(None,st));rewrite evaluate_eqn;reflexivity.
Qed.
Theorem Yayq {F} (s t:state 64 F)ev msg r:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
memaddrs s(ev+n2w 112)%w ->Yj s ev 112=panSem.Word msg ->
memaddrs s(msg+n2w 136)%w ->Yj s msg 136=panSem.Word(n2w 0) ->
evaluate(prologue,s)=(r,t) ->
exists last,evaluate(Ykh,YCK s msg)=(r,last) /\Yy t=Yy last.
Proof.
intros Ev D Ptr T Zero E.
assert(Read:=YWs s ev msg Ev D Ptr).
rewrite evaluate_eqn in E;cbn[prologue Yh guestFn_frame_prologue body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold Yba,Yfn in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq YuK Ykh,YCK s msg)with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(Yayp s msg T Zero)in E.
destruct(evaluate(Ykh,YCK s msg))as[out last]eqn:Run;injection E as -> <-;exists last;auto.
Qed.

Lemma Yayr {F} (s:state 64 F)e p:eval s e=Some(ValWord p) ->~memaddrs s p ->
eval s(panLang.Load One e)=None.
Proof. intros A Out;cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. Qed.

Lemma Yays {F} (s t:state 64 F)ev msg r:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=panSem.Word msg ->
evaluate(prologue,s)=(r,t) ->r<>Some Error ->
memaddrs s(ev+n2w 112)%w/\memaddrs s(msg+n2w 136)%w.
Proof.
intros Ev Ptr E Good.
rewrite evaluate_eqn in E;cbn[prologue Yh guestFn_frame_prologue body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(classical_dec(memaddrs s(ev+n2w 112)%w))as[DP|Out].
2:{ pose proof(Yayr s _ _(Ydx s _ _ 112 Ev)Out)as Bad;unfold Yfn in Bad;rewrite Bad in E;injection E as<- _;contradiction. }
split;[exact DP|].
pose proof(YWs s ev msg Ev DP Ptr)as Read;unfold Yba,Yfn in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq YuK Ykh,YCK s msg)with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
destruct(classical_dec(memaddrs s(msg+n2w 136)%w))as[DT|Out];[exact DT|].
set(st:=YCK s msg)in*.
pose proof(Yayr st _ _(Ybd st(strlit "msg")msg(n2w 136)eq_refl)Out)as Bad.
assert(Err:evaluate(YuK,st)=(Some Error,st)).
{ rewrite evaluate_eqn;cbn[YuK prologue Yh guestFn_frame_prologue body evaluate_body].
unfold QU.increment in Bad.
lazymatch goal with|-context[eval st(Cmp NotEqual ?e ?z)]=>assert(Fail:eval st(Cmp NotEqual e z)=None)by(change(match eval st e with Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=None:>option(panSem.v 64));rewrite Bad;reflexivity);rewrite Fail end;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Err in E;injection E as<- _;contradiction.
Qed.








Import QbF.
End QdG.

Module QzB.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi Qxi QdG QeZ QaJ Qac.
Definition Y0d:prog 64:=Call(Some(None,None)) (strlit "frame_exception") [Var Local(strlit "err")].
Theorem Yayt {F} (s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists(entry z before last:state 64 F),Yl entry=Yl s/\code entry=Yi/\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\Yy before=Yy z) \/
(exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err/\Yl handler=Yl z/\code handler=Yi/\evaluate(Y0d,handler)=(None,before))) /\
evaluate(Y39,before)=(Some(panSem.Return ret),last) /\Yy t=Yy last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_&&_)%bool in B2;[|discriminate B2].
destruct(clock _=?0)in B2;[discriminate B2|].
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] =>destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[left;exists v;auto|auto]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y0d in B2 end.
destruct(evaluate(Y0d,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(Yio Y0d eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
End QzB.

Module QbI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QJ QT QbF QcZ.
Open Scope N_scope.

Definition YhL {F} (s:state 64 F)key:=exists w,FLOOKUP(globals s)key=Some(ValWord w).
Fixpoint declared_word key(prior:bool) (ds:list(decl 64)):=match ds with
| []=>prior
|panLang.Decl sh name _::tail=>declared_word key(if decide(key=name)then match sh with One=>true|_=>false end else prior)tail
|_::tail=>declared_word key prior tail end.
Lemma Y08 {F} key ds(s t:state 64 F)prior:
(prior=true ->YhL s key) ->evaluate_decls s ds=Some t ->declared_word key prior ds=true ->YhL t key.
Proof.
revert s prior;induction ds as[|d ds IH];intros s prior Before E Quote.
- injection E as<-;exact(Before Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn[declared_word]in Quote;
try solve[destruct(andb _ _)in E;[refine(IH _ _ _ E Quote);exact Before|discriminate E]|exact(IH s prior Before E Quote)].
destruct(eval _ _)as[v|]eqn:V in E;[|discriminate E].
destruct(bool_decide _)eqn:Shape in E;[apply bool_decide_spec in Shape|discriminate E].
refine(IH _ _ _ E Quote);cbn[set_globals globals];unfold YhL;cbn[set_globals globals].
destruct(decide _)as[->|Diff].
*rewrite Shape;intro OneShape.
destruct v as[[w]|fs|ty fs];try discriminate OneShape.
exists w;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Yes|No];[reflexivity|contradiction No;reflexivity].
*intro P;destruct(Before P)as[w W];exists w;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ytf {F} p(s t:state 64 F)r key:
YhL s key ->evaluate(p,s)=(r,t) ->YhL t key.
Proof. intros[old P]E;destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj E P))as([[w]|fs|nm fs] &G&Sh);try discriminate Sh;exists w;exact G. Qed.
Lemma YqJ {F} root(s t:state 64 F)p key:
reached root s p t ->YhL s key ->YhL t key.
Proof.
intros R B;induction R;[exact B|];destruct H;try exact IHR;
match goal with E:evaluate(_,?entry)=(_,?mid) |- _=>exact(Ytf _ entry mid _ key IHR E)end.
Qed.
Example frame_word_declarations:List.forallb(fun key=>declared_word key false guestAst)
[strlit "evm_empty";strlit "cur_cont";strlit "ev";strlit "frame_mem_ptr";strlit "scratch_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeE input ctxt s0 k root p u key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached root(set_clock k s0)p u ->
List.In key[strlit "evm_empty";strlit "cur_cont";strlit "ev";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->
YhL u key.
Proof.
intros D R Key;apply(YqJ _ _ _ _ key R);change(YhL s0 key).
refine(Y08 key guestAst _ s0 false _ D _);[discriminate|].
exact((proj1(List.forallb_forall _ _))frame_word_declarations key Key).
Qed.
End QbI.

Module Qt7.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI.
Lemma Yr7 {F} (s t:state 64 F)ev rec tail:
Yy t=Yy s ->YaK s ev rec tail ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)=Ygz s((ev,rec)::tail).
Proof.
intros Eq(Ev&Cur&Ch).
pose proof(f_equal fst Eq)as M;change(memory t=memory s)in M.
pose proof(f_equal snd Eq)as G;change(globals t=globals s)in G.
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
apply(Yaxa s t ev rec _(fun _=>True)Ch);[intros f H i In;exact I|intros;rewrite M;reflexivity].
- apply(Y6o s t _(fun _=>True));[intros f H;split;intros i In;exact I|intros;rewrite M;reflexivity].
Qed.
End Qt7.

Module Q6r.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qbe QaX Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa.
Definition Yayu:N:=200000000+2.




Import Qc9 QtP Qyo QpD.
End Q6r.

Module QqN.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qbe QaX Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Q6r Qc9 QtP Qyo QpD.
Definition Yayv {F} (s:state 64 F):=exists ev rec,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
Yj s rec 16=panSem.Word(n2w 0) /\Ybi s ev 64+Ybi s ev 192<=200000000.
End QqN.

Module Qax.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Section Exclusion.
Variable marked:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint excludes_site(p:prog 64):bool:=negb(marked p) &&
match p with
|Seq a b|If _ a b=>excludes_site a&&excludes_site b
|While _ b|Dec _ _ _ b=>excludes_site b
|DecCall _ _ f _ b=>allowed f&&excludes_site b
|Call(Some(_,Some(_,(_,b))))f _=>allowed f&&excludes_site b
|Call _ f _=>allowed f
|_=>true end.
Definition YaG(item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allowed(fst item)) ||excludes_site(fst(snd(snd item))).
Lemma Yayw fs f ps body sh:
forallb YaG fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(body,sh)) ->
allowed f=true ->excludes_site body=true.
Proof.
intros Closed D A;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite forallb_forall in Closed;specialize(Closed _ H).
unfold YaG in Closed;cbn[fst snd]in Closed;rewrite A in Closed;exact Closed.
Qed.
Hypothesis table_closed:forallb YaG(functions guestAst)=true.
Lemma Yayx f ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->
allowed f=true ->excludes_site body=true.
Proof. exact(Yayw(functions guestAst)f ps body sh table_closed). Qed.
Local Opaque guestAst Yi.
Lemma Yeq {F} (s:state 64 F)f args b ls rt:
code s=Yi ->entry_call s f args b ls rt ->allowed f=true ->excludes_site b=true.
Proof.
intros C(vs&_&L&_)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yayx f ps body sh D A).
Qed.
Local Opaque Yi.
Lemma YC7 {F} p(s:state 64 F)q u:code s=Yi ->
child_run p s q u ->excludes_site p=true ->excludes_site q=true.
Proof.
intros C Step;destruct Step;cbn[excludes_site];intros Q;
try exact Q;apply andb_true_iff in Q as[_ Q];try exact Q.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- eapply Yeq;[exact C|eassumption|].
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- eapply Yeq;[exact C|eassumption|];apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem YaT {F} root(start:state 64 F)q u:code start=Yi ->
excludes_site root=true ->reached root start q u ->marked q=false.
Proof.
intros C Root R;assert(Q:excludes_site q=true).
{ induction R;[exact Root|eapply YC7;[exact(YP _ _ C _ _ R)|exact H|exact IHR]]. }
destruct q;cbn[excludes_site]in Q;apply andb_true_iff in Q as[Q _];apply Bool.negb_true_iff;exact Q.
Qed.
End Exclusion.
Definition Y0f(p:prog 64):=match p with
|Seq(Call(Some(Some(Global,k),None))f _)_=>bool_decide(k=strlit "ws") &&bool_decide(f=strlit "alloc")
|_=>false end.
Definition Yayy:=map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"state_init"].
Definition Ynj f:=negb(existsb(fun k=>bool_decide(f=k))Yayy).
Example state_init_signature:Y0f(Yh guestFn_state_init)=true.
Proof. reflexivity. Qed.
Example state_init_exclusions:forallb(YaG Y0f Ynj)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qax.

Module Qah.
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


Section ClosedGlobal.
Variable key:mlstring.
Variable allow:funname->bool.
Definition Yayz(dst:option(varkind*varname)):=match dst with
|Some(Global,k)=>bool_decide(k<>key)|_=>true end.
Fixpoint keeps_key(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>keeps_key a&&keeps_key b
|While _ b|Dec _ _ _ b=>keeps_key b
|DecCall _ _ f _ b=>allow f&&keeps_key b
|Call kind f _=>allow f&&match kind with
|Some(dst,h)=>Yayz dst&&match h with Some(_,(_,b))=>keeps_key b|None=>true end
|None=>true end
|Primitive _ _ _|ShMemLoad _ Local _ _=>true
|_=>elementary_global_frame key p end.
Definition entry_ok(item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allow(fst item)) ||keeps_key(fst(snd(snd item))).
Lemma Yaz0 fs f xs b rt:
List.forallb entry_ok fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(xs,(b,rt)) ->allow f=true ->keeps_key b=true.
Proof.
intros T B A;rewrite FLOOKUP_FUPDATE_LIST in B;destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate B].
injection B as ->;apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite List.forallb_forall in T;specialize(T _ H);unfold entry_ok in T;cbn[fst snd]in T;rewrite A in T;exact T.
Qed.
Lemma Yaz1 f xs b rt:
List.forallb entry_ok(functions guestAst)=true ->FLOOKUP Yi f=Some(xs,(b,rt)) ->allow f=true ->keeps_key b=true.
Proof. exact(Yaz0(functions guestAst)f xs b rt). Qed.
Local Opaque guestAst Yi.
Hypothesis closed:List.forallb entry_ok(functions guestAst)=true.
Lemma Yz8 {F} (s:state 64 F)f args p ls sh:
code s=Yi ->entry_call s f args p ls sh ->allow f=true ->keeps_key p=true.
Proof.
intros C(vs&_&L&_)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[xs[b rt]]|]eqn:B;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yaz1 f xs b rt closed B A).
Qed.
Local Opaque Yi evaluate.
Lemma Yaz2 {F} p(s:state 64 F)q u:child_run p s q u ->code s=Yi ->keeps_key p=true ->keeps_key q=true.
Proof.
intros Step C Q;destruct Step;try exact Q;cbn[keeps_key]in Q;apply Bool.andb_true_iff in Q as[A B];try assumption;try solve[eapply Yz8;eassumption].
- destruct(negb _);assumption.
- apply Bool.andb_true_iff in B;tauto.
Qed.
Lemma Yap {F} (x:prog 64*state 64 F):code(snd x)=Yi ->keeps_key(fst x)=true ->
forall r t,evaluate x=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals(snd x))key.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Cs Q r t E.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->FLOOKUP(globals v)key=FLOOKUP(globals u)key).
{ intros q u Step;exact(IH(q,u) (YL9 _ _ _ _ Step)
(YP _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step)) (Yaz2 _ _ _ _ Step Cs Q)). }
clear IH;destruct p;try solve[exact(elementary_globals key _ Q _ _ _ Cs E)|discriminate Q].
all:try lazymatch type of E with evaluate(ShMemLoad ?op ?vk ?k ?a,_)=_=>destruct vk;[rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval st a)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity];
destruct(lookup_kvar Local k st)as[[[old]| | ]|];try solve[injection E as<- <-;reflexivity];
unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;reflexivity|discriminate Q]end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[destruct(OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as<- <-;reflexivity].
- destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;reflexivity];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ B).
- destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)_ _ L)as D.
destruct o;[injection E as<- <-;exact D|rewrite(Desc _ _(seq_right_run _ _ _ _ L)_ _ E);exact D].
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as<- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
all:refine(eq_trans(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)_ _ E)D);auto.
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)_ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;exact D].
+destruct(negb _)in E;[injection E as<- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as<- <-;exact D].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try exact D.
destruct k;[exact D|]. cbn[keeps_key Yayz]in Q;apply Bool.andb_true_iff in Q as[_ H];apply Bool.andb_true_iff in H as[Ne _];apply bool_decide_spec in Ne.
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Diff];try exact D;exfalso;apply Ne;first[exact Eq|symmetry;exact Eq].
+destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as<- <-;exact D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)_ _ E)D).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)_ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(eq_trans(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)_ _ Tail)D).
Qed.
Theorem Yak {F} root(start:state 64 F)p s:
code start=Yi ->keeps_key root=true ->reached root start p s ->
keeps_key p=true/\ FLOOKUP(globals s)key=FLOOKUP(globals start)key.
Proof.
intros C Good Path;induction Path;[auto|].
destruct IHPath as[Safe At];pose proof(YP _ _ C _ _ Path)as Cs.
split;[exact(Yaz2 _ _ _ _ H Cs Safe)|rewrite<-At].
destruct H;try reflexivity.
- exact(Yap(p,s)Cs(proj1(proj1(Bool.andb_true_iff _ _)Safe))_ _ H).
- exact(Yap(p,dec_clock s)Cs Safe _ _ H2).
- pose proof(Yaz2 _ _ _ _(called_run _ _ _ _ _ _ _ H)Cs Safe)as B.
exact(Yap(_,set_locals ls(dec_clock s))Cs B _ _ H0).
- pose proof(Yaz2 _ _ _ _(bound_run _ _ _ _ _ _ _ _ _ H)Cs Safe)as B.
exact(Yap(_,set_locals ls(dec_clock s))Cs B _ _ H0).
Qed.
End ClosedGlobal.
End Qah.

Module Qr4.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alist.
Import Qah QN QbX QT.
Open Scope N_scope.
Import Qa3 ProtectedGlobal Qav Qaf.
Local Opaque evaluate Yi.
Fixpoint no_throw_leaf(p:prog 64):bool:=match p with
|Assign _ _ _|panLang.Return _|Skip=>true
|Seq x y|If _ x y=>no_throw_leaf x&&no_throw_leaf y
|Dec _ _ _ x=>no_throw_leaf x
|_=>false end.
Lemma Yaz3 {F} p:no_throw_leaf p=true ->forall(st t:state 64 F)tag thrown,evaluate(p,st)<>(Some(Exception tag thrown),t).
Proof.
induction p;cbn[no_throw_leaf];try discriminate;intros Q st t tag thrown E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
all:try solve[discriminate|destruct(eval st e);try discriminate;destruct(_<=?_);discriminate|destruct(eval st e);try discriminate;destruct(is_valid_value _ _ _ _);discriminate].
- destruct(eval st e)as[x|];[|discriminate];destruct(bool_decide _);[|discriminate];destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(IHp Q _ _ _ _ B).
- apply Bool.andb_true_iff in Q as[A B];rewrite fix_clock_evaluate in E;destruct(evaluate(p1,st))as[[r|]u]eqn:R;[injection E as ->_;exact(IHp1 A _ _ _ _ R)|exact(IHp2 B _ _ _ _ E)].
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|];try discriminate;destruct(negb _);[exact(IHp1 A _ _ _ _ E)|exact(IHp2 B _ _ _ _ E)].
Qed.
Definition Yaz4 k p:=call_global_check k(preserves_key k 2)p.
Lemma Yaz5 {F} k p:Yaz4 k p=true ->@global_frame k F p.
Proof. apply(YbG k _(Ybx k 2)). Qed.
Local Opaque Yaz4 no_throw_leaf.
Definition Yaz6 {F} k p:=forall(st t:state 64 F)tag val,code st=Yi ->evaluate(p,st)=(Some(Exception tag val),t) ->
FLOOKUP(globals t)k=FLOOKUP(globals st)k.
Lemma Yaz7 {F} k p:(no_throw_leaf p||Yaz4 k p)%bool=true ->@Yaz6 F k p.
Proof.
intros OK st t tag val C E;apply Bool.orb_true_iff in OK as[No|Keep].
- exfalso;exact(@Yaz3 F p No st t tag val E).
- exact(@Yaz5 F k p Keep st t _ C E).
Qed.
Fixpoint before_exception(fuel:nat)k(p:prog 64):bool:=
if no_throw_leaf p||Yaz4 k p then true else match fuel with
|O=>false
|S remaining=>match p with Dec _ _ _ b=>before_exception remaining k b
|Seq a b=>Yaz4 k a&&before_exception remaining k b|_=>false end end.
Lemma Yaz8 {F} fuel k p:before_exception fuel k p=true ->@Yaz6 F k p.
Proof.
revert p. induction fuel as[|d IH].
- intro p. cbn[before_exception]. destruct(no_throw_leaf p||Yaz4 k p)%bool eqn:Base.
+intro Q;exact(@Yaz7 F k p Base).
+intros Q;discriminate Q.
- intro p. cbn[before_exception]. destruct(no_throw_leaf p||Yaz4 k p)%bool eqn:Base.
+intro Q;exact(@Yaz7 F k p Base).
+
destruct p;try solve[intros H;discriminate H].
*intros Q st t tag val C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[x|];[|discriminate];destruct(bool_decide _);[|discriminate];destruct(evaluate(p,_))as[r u]eqn:B;injection E as -> <-;exact(IH p Q(set_var m x st)u tag val C B).
*intros Q st t tag val C E;apply Bool.andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]u]eqn:R;pose proof(Yaz5 k _ A st u _ C R)as G;[injection E as -> <-;exact G|].
rewrite(IH p2 B u t tag val(eq_trans(evaluate_code_invariant _ _ _ _ R)C)E);exact G.
Qed.
Definition YIe:=map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"].
Definition Yaz9:=map strlit["mem_init";"alloc";"heap_release";"scratch_alloc";"scratch_release";"frame_mem_alloc";"frame_mem_release"].
Definition YazA f:=match FLOOKUP Yi f with Some(_, (p,_))=>forallb(fun k=>before_exception 8 k p)YIe|None=>false end.
Example writer_exceptions_checked:forallb YazA Yaz9=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YazB {F} (st t:state 64 F)f ps p rt tag x:
List.In f Yaz9 ->FLOOKUP Yi f=Some(ps,(p,rt)) ->code st=Yi ->Y8 st ->
evaluate(p,st)=(Some(Exception tag x),t) ->Y8 t.
Proof.
intros I L C(hp&fp&sp& (Hp&Fp&Sp) &Order)E.
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact I].
unfold YazA in All;rewrite L in All;rewrite forallb_forall in All.
assert(Kept:forall k,List.In k YIe ->FLOOKUP(globals t)k=FLOOKUP(globals st)k)
by(intros k In;exact(Yaz8 8 k p(All k In)st t tag x C E)).
exists hp,fp,sp;split;[unfold YaL;rewrite !Kept by(cbv[YIe List.map List.In];tauto);auto|exact Order].
Qed.
End Qr4.

Module QjW.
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
Import QNk Qll QFo QvU QQ Qav Qae.
Import Parameters.
Import Qdy.
Definition YazC(fp m:word 64):=w2n fp<=w2n m/\ w2n m<=scratchEnd/\ aligned 3 m.
Definition YWC(sp m:word 64):=scratchStart<=w2n m/\ w2n m<=w2n sp/\aligned 3 m.
Theorem YazD {F} (s t:state 64 F)hp fp sp m rv:
YaL s hp fp sp ->YbI hp fp sp ->Ya s(strlit "m")m ->YazC fp m ->
evaluate(Yh guestFn_scratch_release,s)=(Some(panSem.Return rv),t) ->
YaL t hp fp m/\YbI hp fp m.
Proof.
intros(Hp&Fp&Sp)Ord M Safe Run;pose proof(YavI s t(strlit "scratch_ptr")m rv M Run)as G.
split;[unfold YaL;rewrite G,!FLOOKUP_UPDATE;auto|unfold YbI,YazC in*;tauto].
Qed.
Theorem YazE {F} (s t:state 64 F)hp fp sp m rv:
YaL s hp fp sp ->YbI hp fp sp ->Ya s(strlit "m")m ->YWC sp m ->
evaluate(Yh guestFn_frame_mem_release,s)=(Some(panSem.Return rv),t) ->
YaL t hp m sp/\YbI hp m sp.
Proof.
intros(Hp&Fp&Sp)Ord M Safe Run;pose proof(YavI s t(strlit "frame_mem_ptr")m rv M Run)as G.
split;[unfold YaL;rewrite G,!FLOOKUP_UPDATE;auto|unfold YbI,YWC in*;tauto].
Qed.
End QjW.

Module QV7.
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
Import QNk Qll QFo QvU QQ Qav Qae.
Import Parameters.
Lemma YazF p n sp:w2n p<=w2n sp ->w2n sp<=scratchEnd ->w2n n<=w2n(sp-p)%w ->
w2n p+w2n n<=w2n(Yab p n).
Proof.
intros P Top Bytes;rewrite word_sub_w2n in Bytes by(apply WORD_LS;assumption).
change scratchEnd with 2965299200 in Top;unfold Yab;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n n+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n+7))8 ltac:(discriminate));lia.
Qed.
Theorem YazG {F} (s t:state 64 F)val:code s=Yi ->Y8 s ->
evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->Y8 t.
Proof.
intros C(hp&fp&sp& (Hp&Fp&Sp) &Low&Hcap&Floor&Order&End&Ah&Af&As0)E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P&First& ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in P;rewrite Fp in P;injection P as<-.
apply Y2m in First;[|exact C];destruct First as(Test&Next).
destruct(YOa _ _ _ Test)as(avail&n&Diff&Narg&Enough).
destruct(Ya8X _ _ _ _ Diff)as(lim&p&High&Plocal& ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as<-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as<-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(qv&v&Calc&Second& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Narg in Calc.
assert(Q:qv=ValWord(Yab fp n))by(unfold Yab;rewrite align_bitwise_and;injection Calc as<-;reflexivity).
subst qv;apply Y2m in Second;[|exact C];destruct Second as(Test2&Done).
destruct(YOa _ _ _ Test2)as(z&q&High2&Qlocal&Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z))in High2;rewrite Sp in High2;injection High2 as<-.
cbn[eval set_var set_locals locals]in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as<-.
apply(YavJ _ _ _ fp(Yab fp n)_)in Done;
try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(_&Mem&G);exists hp,(Yab fp n),sp;split.
- unfold YaL;cbn[globals set_locals];rewrite G,!FLOOKUP_UPDATE;auto.
- pose proof(YazF fp n sp Order End Enough)as Grow.
unfold YbI;repeat split;try assumption;try lia;unfold Yab;apply aligned_align.
Qed.
End QV7.

Module QbJ.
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
Import QNk Qll QFo QvU QQ Qav Qae.
Import Parameters.
Import Qdy Qr4 QjW QV7.
Definition YazH {F} f(s:state 64 F) :=
forall hp fp sp m,YaL s hp fp sp ->Ya s(strlit "m")m ->
(f=strlit "heap_release" ->Ytn m) /\
(f=strlit "frame_mem_release" ->YWC sp m) /\
(f=strlit "scratch_release" ->YazC fp m).
Import QeZ.
Lemma Yd1 f name(vs:list(panSem.v 64))pc ls sh expected rt:
FLOOKUP Yi f=Some([(name,One)],(expected,rt)) ->
lookup_code Yi f vs=Some(pc,(ls,sh)) ->
exists m,vs=[ValWord m] /\ FLOOKUP ls name=Some(ValWord m) /\ pc=expected.
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:A;[|discriminate].
intros[= <- <- <-];apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
destruct vs as[|v[|v' vs]];try discriminate A.
- inversion Shape.
- destruct(YayN _ _ Shape)as[m ->];exists m;repeat split.
change(FLOOKUP(FEMPTY|+ (name,ValWord m))name=Some(ValWord m));rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence.
- inversion Shape as[|x y xs ys E Tail];subst x y xs ys;inversion Tail.
Qed.
Theorem YazI {F} f vs pc ls sh(s t:state 64 F)value:
List.In f Yaz9 ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->code s=Yi ->
base_addr s=n2w sourceBase ->Y8 s ->YazH f(set_locals ls s) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->Y8 t.
Proof.
intros Listed L C Base Arenas Marks Run;cbn[Yaz9 List.map List.In]in Listed.
destruct Listed as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- assert(D:FLOOKUP Yi(strlit "mem_init")=Some([],(Yh guestFn_mem_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YaBi(set_locals ls s)t value Base Run).
- assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ D L)as(n&_&Arg& ->).
exact(YaBj(set_locals ls s)t n value Arenas C Arg Run).
- destruct(Yd1 _ _ _ _ _ _ _ _ YafI L)as(m& -> &Arg&Body).
destruct Arenas as(hp&fp&sp&P&O).
exact(YafK _ _ _ s t m value L(proj1(Marks hp fp sp m P Arg)eq_refl) (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj P O))))Run).
- assert(D:FLOOKUP Yi(strlit "scratch_alloc")=Some([(strlit "n",One)],(Yh guestFn_scratch_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ D L)as(n&_&Arg& ->).
exact(YaBk(set_locals ls s)t n value Arenas C Arg Run).
- assert(D:FLOOKUP Yi(strlit "scratch_release")=Some([(strlit "m",One)],(Yh guestFn_scratch_release,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ D L)as(m&_&Arg& ->).
destruct Arenas as(hp&fp&sp&P&O);exists hp,fp,m.
exact(YazD(set_locals ls s)t hp fp sp m value P O Arg(proj2(proj2(Marks hp fp sp m P Arg))eq_refl)Run).
- assert(D:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ D L)as(n&_&Arg& ->).
exact(YazG(set_locals ls s)t value C Arenas Run).
- assert(D:FLOOKUP Yi(strlit "frame_mem_release")=Some([(strlit "m",One)],(Yh guestFn_frame_mem_release,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ D L)as(m&_&Arg& ->).
destruct Arenas as(hp&fp&sp&P&O);exists hp,m,sp.
exact(YazE(set_locals ls s)t hp fp sp m value P O Arg(proj1(proj2(Marks hp fp sp m P Arg))eq_refl)Run).
Qed.
End QbJ.

Module Qa6A.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ.
Definition YazJ:exp 64:=panLang.Const(n2w 1).
Definition YMk:=While YazJ YD6.


Definition YazK:=YI YMk+(YI YMk+pass_cost)*14.
Lemma YazL {F} (s:state 64 F):YVW s<=13.
Proof. unfold YVW;destruct(FLOOKUP(locals s)(strlit "r1"))as[[[b]|fields|name fields]|];try solve[cbn;lia].
apply YaiL;intros j k J K;lia.
Qed.


Local Opaque YD6 YI source_work evaluate YVW.
End Qa6A.

Module Qa6B.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Fixpoint normal_tail(mark:prog 64->bool) (key:mlstring) (p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Dec k _ _ q|DecCall k _ _ _ q=>if bool_decide(key=k)then None else normal_tail mark key q
|Seq _ q=>normal_tail mark key q
|_=>None end.
Lemma YazM {F} mark key p target:normal_tail mark key p=Some target ->
forall root(start s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->
exists u last,caller_path mark target u p s/\reached root start target u/\
evaluate(target,u)=(None,last) /\ memory t=memory last/\
FLOOKUP(locals t)key=FLOOKUP(locals last)key.
Proof.
induction p;intros Q root start st t Reach E;cbn[normal_tail]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as<-;exists st,t;split;[apply at_mark;exact Mark|auto]];try discriminate Q.
- destruct(bool_decide _)eqn:Different;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate E].
match type of E with context[bool_decide ?test]=>destruct(bool_decide test)eqn:Shape end;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
destruct(IHp Q _ _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail)
as(u&last&Path&R&Run&Mem&Loc).
exists u,last;split;[eapply after_dec;eassumption|]. split;[exact R|split;[exact Run|split;[exact Mem|]]].
change(FLOOKUP(res_var(locals z) (m,FLOOKUP(locals st)m))key=FLOOKUP(locals last)key);rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Same|];[subst;assert(B:bool_decide(m=m)=true)by(apply bool_decide_spec;reflexivity);congruence|exact Loc].
- destruct(Qa0.Ya4 _ _ _ _ E)as(z&A&Tail).
destruct(IHp2 Q _ _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))Tail)
as(u&last&Path&R&Run&Mem&Loc);exists u,last;split;[eapply after_seq;eassumption|auto].
- destruct(bool_decide _)eqn:Different;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
destruct(IHp Q _ _ _ _(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))Tail)
as(u&last&Path&R&Run&Mem&Loc).
exists u,last;split;[eapply after_bind;eassumption|]. split;[exact R|split;[exact Run|split;[exact Mem|]]].
change(FLOOKUP(res_var(locals endst) (m,FLOOKUP(locals st)m))key=FLOOKUP(locals last)key);rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Same|];[subst;assert(B:bool_decide(m=m)=true)by(apply bool_decide_spec;reflexivity);congruence|exact Loc].
Qed.
Definition YazN(p:prog 64):=match Yaiq p with Some _=>true|None=>false end.
Example inverse_normal_tail:normal_tail YazN(strlit "r1")YD6=Some YKa.
Proof. reflexivity. Qed.
Lemma YazO {F} root(start s t:state 64 F):
reached root start YD6 s ->evaluate(YD6,s)=(None,t) ->
exists u last,caller_path YazN YKa u YD6 s/\
reached root start YKa u/\ evaluate(YKa,u)=(None,last) /\
YVW t=YVW last.
Proof.
intros R E;destruct(YazM _ _ _ _ inverse_normal_tail _ _ _ _ R E)as(u&last&Path&Here&Run&Mem&Loc).
exists u,last;repeat split;try assumption;unfold YVW;rewrite Loc.
destruct(FLOOKUP(locals last)(strlit "r1"))as[[[b]|fields|name fields]|];try reflexivity;exact(YaiO _ _ b Mem).
Qed.
End Qa6B.

Module Qa6C.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8.
Definition YazP(p:prog 64):=match p with If _ panLang.Break panLang.Skip=>true|_=>false end.
Lemma YazQ {F} p(s t:state 64 F):YazP p=true ->evaluate(p,s)=(None,t) ->t=s.
Proof.
destruct p;try discriminate;destruct p1;try discriminate;destruct p2;try discriminate;intros _ E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;try discriminate E;congruence.
Qed.
Fixpoint incoming_slot(mark:prog 64->bool)key(p:prog 64):bool:=
if mark p then true else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&incoming_slot mark key b
|Seq a b=>(YazP a||framed key a) &&incoming_slot mark key b
|_=>false end.
Lemma YazR {F} mark key target(u:state 64 F)p s:
caller_path mark target u p s ->incoming_slot mark key p=true ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intros Check;[reflexivity|..];cbn[incoming_slot]in Check;rewrite H in Check;
apply Bool.andb_true_iff in Check as[Left Tail];rewrite(IHcaller_path Tail).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;exfalso;apply Bool.negb_true_iff in Left;assert(B:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);congruence|reflexivity].
- apply Bool.orb_true_iff in Left as[G|Fr];[rewrite(YazQ _ _ _ G H0);reflexivity|exact(Ybk _ _ Fr _ _ _ H0 Logic.I)].
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;exfalso;apply Bool.negb_true_iff in Left;assert(B:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);congruence|reflexivity].
Qed.
Definition YazS:=match YD6 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example pass_initial_degree:YD6=DecCall(strlit "d1")One(strlit "fq_poly_deg")
[Var Local(strlit "r1");Const(n2w 13)]YazS.
Proof. reflexivity. Qed.
Example keeps_initial_degree:incoming_slot YazN(strlit "d1")YazS=true.
Proof. reflexivity. Qed.
Local Opaque YazS YKa Yi evaluate.
Lemma YazT {F} (s u:state 64 F)base n:
code s=Yi ->Ya s(strlit "r1")base ->Yyz s base ->
n<13 ->Ya u(strlit "d1")(n2w n) ->
caller_path YazN YKa u YD6 s ->n<YVW s.
Proof.
intros C B Access Cap D Path;rewrite pass_initial_degree in Path;inversion Path;subst.
pose proof(YazR _(strlit "d1")_ _ _ _ H10 keeps_initial_degree)as Same.
unfold Ya in D;rewrite Same in D;cbn[set_var set_locals locals]in D;rewrite FLOOKUP_UPDATE in D;injection D as ->.
destruct H5 as(vs&Args&Look&_);cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of H7 with evaluate(_,?entry)=_=>set(ent:=entry)in H7 end.
destruct(YaVL ent mid base _ C eq_refl eq_refl Access H7)as[[Z _]|(d&Small&V&NZ&_)].
- injection Z as Eq;change(n mod dimword 64=18446744073709551615)in Eq;rewrite N.mod_small in Eq by(change(n<18446744073709551616);lia);lia.
- injection V as Eq;change(n mod 18446744073709551616=d mod 18446744073709551616)in Eq;rewrite !N.mod_small in Eq by lia;subst d.
unfold YVW;rewrite B;exact(YaiM s base n Cap NZ).
Qed.
End Qa6C.

Module QHb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 QnN QA7.
Local Opaque evaluate.
Definition YazU:=match Ya7Y with If g _ _=>g|_=>Const(n2w 0)end.
Lemma YazV {F} (s t:state 64 F)n exit:
Ya s(strlit "n")n ->evaluate(Ya7X,s)=(Some exit,t) ->exit=panSem.Return(ValWord n) \/exit=Error.
Proof.
intros Nw E;change Ya7X with(Seq(If YazU(panLang.Return(Var Local(strlit "n")))Skip) (YwU(strlit "n")))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s YazU)as[[[bit]| | ]|];try solve[injection E as<- <-;auto].
destruct(negb _).
- rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Nw in E;destruct(_<=?_)in E;injection E as<- <-;auto.
- rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[YwU evaluate_body]in E;destruct(eval s _);[destruct(is_valid_value _ _ _ _)| ];try discriminate;injection E as<- <-;auto.
Qed.

Lemma YazW {F} (s t:state 64 F)n ret:
Ya s(strlit "n")n ->
evaluate(While(positive_guard(strlit "n"))Ya7X,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w/\ w2n w<=w2n n.
Proof.
remember(clock s)as fuel;revert s n Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s n ->Slot E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s _)as[[[bit]| | ]|]eqn:G;try discriminate;destruct(negb _)eqn:Z;[|discriminate].
apply Bool.negb_true_iff in Z;assert(Nz:bit<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(Ya7Z _ _ _ G Nz)as(w&W&Pos);unfold Ya in W;rewrite Slot in W;injection W as<-.
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
destruct(evaluate(Ya7X,dec_clock s))as[r u]eqn:B.
pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock s-1)in Time.
pose proof(Ya7a(dec_clock s)n Slot)as Delta;rewrite B in Delta.
destruct r as[res|].
- destruct(YazV(dec_clock s)u n res Slot B)as[Good|Bad];subst res;[injection E as<- <-;exists n;split;[reflexivity|lia]|discriminate].
- destruct(IH(clock u)ltac:(lia)u _ eq_refl Delta E)as(v& -> &Bound);exists v;split;[reflexivity|].
all:rewrite word_sub_w2n in Bound;[change(w2n(n2w 1:word 64))with 1 in Bound;lia|apply WORD_LS;change(1<=w2n n);lia].
Qed.

Theorem YazX {F} (s t:state 64 F)n ret:
Ya s(strlit "n")n ->evaluate(Yh guestFn_digits_len,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w/\ w2n w<=w2n n.
Proof.
intros Slot E;change(Yh guestFn_digits_len)with(Seq(While(positive_guard(strlit "n"))Ya7X) (panLang.Return(Const(n2w 0))))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While _ _,s))as[[res|]u]eqn:L;[destruct res;try discriminate;injection E as -> ->;eapply YazW;eassumption|].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[injection E as<- <-;exists(n2w 0);split;[reflexivity|apply N.le_0_l]|discriminate].
Qed.

Import Qat QaE Qy7 Qnn.
Example digits_work_coefficients:
loop_prices YI(Yh guestFn_digits_len)=Some(7,22).
Proof. reflexivity. Qed.

Theorem YazY {F} (s t:state 64 F)n r k:
Ya s(strlit "n")n ->
evaluate(Yh guestFn_digits_len,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(Yh guestFn_digits_len)s=Some k ->
k<=7+22*w2n n.
Proof.
intros Slot Run NT Work;pose proof(YaEC _ _ _ _ s k digits_work_coefficients Work)as Bound.
rewrite Run in Bound;cbn[snd]in Bound.
assert(Ticks:clock s<=w2n n+clock t).
{ change(Yh guestFn_digits_len)with(Seq(While(positive_guard(strlit "n"))Ya7X) (panLang.Return(Const(n2w 0))))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While _ _,s))as[o u]eqn:L.
assert(Good:o<>Some TimeOut)by(intro Eq;subst o;injection Run as<- <-;contradiction).
pose proof(Ya7b _ _ _ L Good)as B;rewrite(Yv9 w2n _ _ _ Slot)in B.
destruct o;[injection Run as<- <-;exact B|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;exact B. }
lia.
Qed.

Import QJ.
Local Opaque Yi Yh.
Lemma length_lookup(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape)))body ptr(n:word 64)prog ls rt:
FLOOKUP tab(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(body,One)) ->
lookup_code tab(strlit "digits_len") [ptr;ValWord n]=Some(prog,(ls,rt)) ->
prog=body/\ FLOOKUP ls(strlit "n")=Some(ValWord n).
Proof.
intros Decl Look;unfold lookup_code in Look;rewrite Decl in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
split;[reflexivity|]. change(FLOOKUP((FEMPTY|+ (strlit "p",ptr)) |+ (strlit "n",ValWord n)) (strlit "n")=Some(ValWord n)).
rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YazZ {F} (s:state 64 F)ptr len n prog ls rt:
code s=Yi ->eval s len=Some(ValWord n) ->
entry_call s(strlit "digits_len") [ptr;len]prog ls rt ->
prog=Yh guestFn_digits_len/\ Ya(set_locals ls(dec_clock s)) (strlit "n")n.
Proof.
intros Code Len(args&Read&Look&_);cbn[extra.OPT_MMAP]in Read;rewrite Len in Read.
destruct(eval s ptr);[injection Read as<-|discriminate].
assert(Decl:FLOOKUP Yi(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_digits_len,One)))by(vm_compute;reflexivity).
rewrite Code in Look;exact(length_lookup _ _ _ _ _ _ _ Decl Look).
Qed.
End QHb.

Module QB0.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QHb QaN QcS Qhu QU QJ QT QN Qa7 Qat QaE Qc7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition scan_body:=Yh guestFn_digits_divmod.
Definition scan_suffix:=match find_binding(strlit "mm")scan_body with
|Some(DecCall _ _ _ _ p)=>p|_=>Skip end.
Definition local_arg k:exp 64:=Var Local(strlit k).
Definition Yaza k ptr len p:prog 64:=
DecCall(strlit k)One(strlit "digits_len") [local_arg ptr;len]p.
Definition Yazb:=Yaza "n" "v" (Const(n2w 8))
(Yaza "mm" "u" (local_arg "m")scan_suffix).
Definition Yazc(p:prog 64) :=match p with DecCall key _ _ _ _=>bool_decide(key=strlit "n")|_=>false end.
Example Yazd:prefix_target Yazc[strlit "m"]scan_body=Some Yazb.
Proof. reflexivity. Qed.







Definition scan_keys:=map strlit["mm";"n"].
Definition Yaze(p:prog 64) :=match p with Seq(If _ _ _)_=>true|_=>false end.
Definition below:=Cmp Lower(local_arg "mm") (local_arg "n").
Definition shorter:=If below(Call None(strlit "digits_to_u256") [local_arg "u"])Skip.
Definition division_tail:=match scan_suffix with Dec _ _ _(Seq _(Seq _ p))=>p|_=>Skip end.
Example Yazf:prefix_target Yaze scan_keys scan_suffix=Some(Seq shorter division_tail).
Proof. reflexivity. Qed.
Definition division_args:=map local_arg["q";"r";"u";"mm";"v";"n"].


Definition YXd:=Call(Some(None,None)) (strlit "divmnu")division_args.
Definition Yazg:=Call None(strlit "digits_to_u256") [local_arg "r"].


Definition Yazh:=map(fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n"].
Lemma division_lookup(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape)))body q r u(mm:word 64)v(n:word 64)pc ls rt:
FLOOKUP tab(strlit "divmnu")=Some(Yazh,(body,One)) ->
lookup_code tab(strlit "divmnu") [q;r;u;ValWord mm;v;ValWord n]=Some(pc,(ls,rt)) ->
pc=body/\ FLOOKUP ls(strlit "m")=Some(ValWord mm) /\ FLOOKUP ls(strlit "n")=Some(ValWord n).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
set(slots:=((((((FEMPTY|+ (strlit "q",q)) |+ (strlit "r",r)) |+ (strlit "u",u)) |+ (strlit "m",ValWord mm)) |+ (strlit "v",v)) |+ (strlit "n",ValWord n))).
split;[reflexivity|];change(FLOOKUP slots(strlit "m")=Some(ValWord mm) /\ FLOOKUP slots(strlit "n")=Some(ValWord n));unfold slots;rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.

Lemma Yazi {F} (s:state 64 F)n m args:
Ya s(strlit "n")n ->Ya s(strlit "mm")m ->
extra.OPT_MMAP(eval s)division_args=Some args ->
exists q r u v,args=[q;r;u;ValWord m;v;ValWord n].
Proof.
intros N M A;change(eval s(local_arg "n")=Some(ValWord n))in N;change(eval s(local_arg "mm")=Some(ValWord m))in M.
cbn[division_args map extra.OPT_MMAP]in A;rewrite M,N in A.
destruct(eval s(local_arg "q")), (eval s(local_arg "r")), (eval s(local_arg "u")), (eval s(local_arg "v"));try discriminate.
injection A as<-;eauto 8.
Qed.



Definition Yazj:=[(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])].
Lemma Yazk(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape)))body u(m:word 64)d pc ls rt:
FLOOKUP tab(strlit "digits_divmod")=Some(Yazj,(body,Comb[One;One;One;One])) ->
lookup_code tab(strlit "digits_divmod") [u;ValWord m;d]=Some(pc,(ls,rt)) ->
pc=body/\ FLOOKUP ls(strlit "m")=Some(ValWord m).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
split;[reflexivity|];change(FLOOKUP(((FEMPTY|+ (strlit "u",u)) |+ (strlit "m",ValWord m)) |+ (strlit "d",d)) (strlit "m")=Some(ValWord m)).
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Definition Yazl:=[local_arg "u";Const(n2w 8);local_arg "b"].


Lemma Yazm {F} (s:state 64 F)args:
extra.OPT_MMAP(eval s)Yazl=Some args ->
exists u d,args=[u;ValWord(n2w 8);d].
Proof.
intro A;cbn[Yazl extra.OPT_MMAP]in A.
change(eval s(Const(n2w 8)))with(Some(ValWord(n2w 8:word 64)))in A.
destruct(eval s(local_arg "u")), (eval s(local_arg "b"));try discriminate.
injection A as<-;eauto.
Qed.
End QB0.
