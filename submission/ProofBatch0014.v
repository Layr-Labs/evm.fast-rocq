From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0003 ProofBatch0007 ProofBatch0012 ProofBatch0013 ProofBatch0011 ProofBatch0009 ProofBatch0006 ProofBatch0004 ProofBatch0001 ProofBatch0008 ProofBatch0010.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.

Module Qc9.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Lemma grow_call_arrays {F} (s t:state 64 F)tab heap cap stride:
code s=Yi -> Ya s(strlit "t")tab -> YZu s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> YjO cap stride -> YjW cap stride ->
evaluate(Yt0,s)=(None,t) -> Ybxu t tab heap cap stride /\ Yj t tab 24=Yj s tab 24.
Proof.
intros C T(Hp & D & Cap & Ds & S)Low Lim Fit Large E;unfold Yt0 in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as <-.
exact(Yewz entry u tab heap cap stride _ C ltac:(reflexivity)Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Definition YaHB {F} (s:state 64 F)tab size pos:=
Yaj s tab 0(n2w size) /\ Yaj s tab 24 pos /\
forall f,f=32 \/ f=40 \/ f=48 -> memaddrs s(tab+n2w f)%w.
Lemma YiW1 {F} (s t:state 64 F)tab heap idx size stride pos cap:
code s=Yi -> Ya s(strlit "t")tab -> YZu s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> YjO cap stride -> YjW cap stride ->
YaHB s tab size pos -> w2n idx<=2*cap -> w2n pos<=2*cap -> size<=stride -> size+32<dimword 64 ->
evaluate(Yt0,s)=(None,t) ->
exists nodes order,Yzb t tab idx size stride heap nodes order pos(2*cap).
Proof.
intros Code T Head Low Lim Fit Large((Dlen & Len) & (Dpos & Pos) & Dom)Ix P Fits Small E.
destruct(grow_call_arrays _ _ _ _ _ _ Code T Head Low Lim Fit Large E)as((nodes & order & Ranges & Below & Room & K & N & O) & Count).
pose proof(Yewv _ _ _ _ _ _ Code T Head Low Lim Fit Large E)as L.
pose proof(YbZ0 _ _ _ _ _ _ 8 ltac:(auto)Code T Head Low Lim Fit Large E)as Str.
pose proof(proj1(evaluate_invariants _ _ _ _ E))as Dt.
destruct Head as(_ & _ & _ & Ds & S);change(Yj t tab 8=Yj s tab 8)in Str.
exists nodes,order;unfold Yzb,Yaj;repeat first[assumption|solve[nia]|solve[rewrite Dt;apply Dom;auto]|solve[rewrite Dt;assumption]|solve[congruence]|split].
Qed.
Theorem Yf4o {F} (s t:state 64 F)tab heap idx size stride pos cap ret:
code s=Yi -> Ya s(strlit "t")tab -> Ydj s tab(n2w 0)idx cap stride ->
Yo s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> cap<dimword 64 ->
YjO cap stride -> YjW cap stride -> YaHB s tab size pos ->
cap<w2n idx<=2*cap -> w2n pos<=2*cap -> size<=stride -> size+32<dimword 64 ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes order,Yzb t tab idx size stride heap nodes order pos(2*cap).
Proof.
intros Code T Head Hp Low Lim Small Fit Large Slots(Grow & Ix)P Width Size Run.
destruct(Head _ _(or_introl eq_refl))as(Df & F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn & Nv).
rewrite YagK in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Df F0)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(G:eval one YG8=Some(ValWord(n2w 0)))by(unfold one;cbn[YG8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YabB _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & finish & Read & Tail & ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydn _ _ _ _ T1 Dn Nv)in Read;injection Read as <-.
set(two:=set_var(strlit "next") (ValWord idx)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(u & Guard & End).

destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds & S).
assert(H:YZu two tab heap cap stride)by(unfold YZu;auto).
assert(Test:eval two Yza=Some(ValWord(n2w 1))).
{ unfold Yza;cbn[eval];rewrite(Ydn two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yt0,two)=(None,u))in Guard.
destruct(YiW1 two u tab heap idx size stride pos cap Code T2 H Low Lim Fit Large Slots Ix P Width Size Guard)as(nodes & order & Layout).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Guard));exact T2).
exists nodes,order;eapply(YbtQ u finish);[exact(proj1(evaluate_invariants _ _ _ _ End))| |exact Layout].
intros f Bound;exact(YeLv u finish tab ret f Bound Tu End).
Qed.






Definition YdP {F} (s:state 64 F)tab keys nodes order pos size stride cap:=
YlR tab nodes order cap /\ w2n tab+88<=w2n keys /\ w2n keys+(cap+1)*stride<=w2n nodes /\
w2n pos<=cap /\ size<=stride /\ Yaj s tab 0(n2w size) /\
Yaj s tab 8(n2w stride) /\ Yaj s tab 32 keys /\
Yaj s tab 40 nodes /\ Yaj s tab 24 pos /\ Yaj s tab 48 order.
End Qc9.

Module QX4.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP Qbd.
Import QvE QsR QayG Qc9 QsO Qfi Qds Qad QaI Qat QaF QaP Qac.
Fixpoint walk_preserves key(p:prog 64):bool:=
match p with
| panLang.Skip|panLang.Break|panLang.Continue=>true
| Assign Local k _=>negb(bool_decide(k=key))
| Dec k _ _ q=>negb(bool_decide(k=key)) && walk_preserves key q
| Seq l r|If _ l r=>walk_preserves key l && walk_preserves key r
| While _ q=>walk_preserves key q
| _=>false end.
Definition YbAU {F} key(s:state 64 F):=(Yl s,FLOOKUP(locals s)key).
Definition YlIZ(r:option(result 64)):=match r with Some(panSem.Return _)=>False|_=>True end.
Definition YfhC {F} key p:=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->
(resumes r -> YbAU key t=YbAU key s) /\ YlIZ r.
Lemma YlJb {F} key g b:@YfhC F key b -> @YfhC F key(While g b).
Proof.
intros Body s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
destruct(negb _);[|injection E as <- <-;split;[intro;reflexivity|exact I]];destruct(clock s=?0)eqn:Z;[injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[[o|]u]eqn:R;pose proof(evaluate_clock _ _ _ _ R)as Cl;cbn[clock dec_clock set_clock]in Cl;
destruct(Body _ _ _ R)as(Obs & Good);unfold dec_clock in Obs.
1:destruct o;try solve[injection E as <- <-;split;[intro;apply Obs;exact I || contradiction|exact I]];try contradiction.
all:destruct(IH(clock u)ltac:(lia)u eq_refl t r E)as(K & Ok);split;[intro Res;rewrite(K Res);apply Obs;exact I|exact Ok].
Qed.
Lemma Y6X {F} key p:walk_preserves key p=true -> @YfhC F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply YlJb,IHp,C].
all:intros st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
- apply Bool.andb_true_iff in C as[Diff Safe];assert(Ne:m<>key)by(intro Eq;subst m;change(negb(bool_decide(key=key))=true)in Diff;assert(Q:bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);rewrite Q in Diff;discriminate).
destruct(eval st e);[destruct(bool_decide _)in E|];try solve[injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
lazymatch type of E with context[evaluate(p,?entry)]=>destruct(evaluate(p,entry))as[o u]eqn:R in E end;injection E as <- <-;destruct(IHp Safe _ _ _ R)as(H & Ok);split;[intro Res;specialize(H Res)|exact Ok].
change((Yl u,FLOOKUP(res_var(locals u)(m,FLOOKUP(locals st)m))key)=(Yl st,FLOOKUP(locals st)key)).
change((Yl u,FLOOKUP(locals u)key)=(Yl st,FLOOKUP(locals st |+ (m,v))key))in H.
rewrite FLOOKUP_pan_res_var_thm;rewrite FLOOKUP_UPDATE in H;repeat destruct(decide _);congruence.
- destruct v;try discriminate C;cbn[walk_preserves]in C.
destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];try solve[injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
injection E as <- <-;split;[intro Res|exact I];unfold YbAU;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst m;assert(Q:bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);rewrite Q in C;discriminate|reflexivity].
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:R.
+ injection E as <- <-;exact(IHp1 A _ _ _ R).
+ destruct(IHp1 A _ _ _ R)as[H _];rewrite <-(H I);exact(IHp2 B _ _ _ E).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
Qed.

Lemma YbIv {F} (s t:state 64 F)v:evaluate(YrD,s)<>(Some(panSem.Return v),t).
Proof. intro E;exact(proj2(Y6X(strlit "t")YrD eq_refl s t _ E)). Qed.
End QX4.

Module QaJy.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP Qbd.
Import QvE QsR QayG Qc9 QsO Qfi Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QkN QnO Qae Qak Qgn QmG QY.
Definition YaaP:=YcQC(YG9 Yka).
End QaJy.

Module QKv.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP Qbd.
Import QvE QsR QayG Qc9 QsO Qfi Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QkN QnO Qae Qak Qgn QmG QY.
Import QaJy QaWz QmM QuL QaoU Qb6 QmE QhQ QdG.
Definition Ysg:=site[nested;nested;nested;nested;right_seq] (Yh guestFn_htab_set).
Definition YPV:=match Ysg with DecCall _ _ _ _(Seq(If _ p _)_)=>p|_=>panLang.Skip end.
Definition YcAc:exp 64:=Cmp NotEqual(Var Local(strlit "eq")) (Const(n2w 0)).
Definition YbB2:=Seq(If YcAc YPV panLang.Skip)YaaP.
Lemma Yc87:Ysg=DecCall(strlit "eq")One(strlit "memeq")
[YpW;Var Local(strlit "key");Var Local(strlit "klen")]YbB2.
Proof. reflexivity. Qed.
Lemma YddS {F} (s t:state 64 F):evaluate(YPV,s)<>(None,t).
Proof.
intro E;let literal:=eval cbv[YPV Ysg site Yh guestFn_htab_set panLang.body]in YPV in change YPV with literal in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[r|]u]in E end;[discriminate E|].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
Qed.
Lemma Yhl2:YdL YvA YPV=Some 14.
Proof. vm_compute;reflexivity. Qed.



Definition YbPL size rest:=option_map(fun p=>8+p+N.max 19(6+rest)) (YXh size).
End QKv.

Module QbmF.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QmG QY.
Import QaJy QaWz QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QuL QsO QkN Qfi Qme.


Definition set_leaf_branch:=Seq(If Ym6 YrW panLang.Skip)Ysg.
End QbmF.

Module Qnr.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QmG QY.
Import QaJy QaWz QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QuL QsO QkN Qfi Qme.
Import QbmF Qdl Qea QnG QfZ.
Import QaY QcE Qap.
Lemma YBG {F} (s t:state 64 F)f args k:
let p:=Call(Some(None,None))f args in
evaluate(p,s)=(None,t) -> source_work YI p s=Some k ->
exists vs body ls sh rv z j,extra.OPT_MMAP(eval s)args=Some vs /\ lookup_code(code s)f vs=Some(body,(ls,sh)) /\
let entry:=set_locals ls(dec_clock s)in evaluate(body,entry)=(Some(panSem.Return rv),z) /\
source_work YI body entry=Some j /\ t=set_locals(locals s)z /\ k=YI p+j.
Proof.
intros p E W;unfold p in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;try discriminate E.
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L;try discriminate E;destruct(clock s=?0);try discriminate E.
rewrite fix_clock_evaluate in E;set(entry:=set_locals ls(dec_clock s))in *.
destruct(evaluate(body,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);try discriminate E;injection E as <-.
destruct(YaQ YI body entry)as(j & J);rewrite J in W;injection W as <-.
exists vs,body,ls,sh,v,z,j;repeat split;try reflexivity;try exact B;try exact J;try exact L;unfold p;rewrite N.add_0_r;reflexivity.
Qed.
Definition YId:exp 64:=Cmp Equal(Var Local(strlit "c")) (Const(n2w 3000)).
Definition YXa:prog 64:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "addr")].
End Qnr.

Module Qai7.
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
Import Qa0 QU QT QaeY Qb6 Qfi Qu6 Qdx Qay QQ QN Qdt.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qi1 QbMy Qrp Qdn QmE.
Import panProps.
Import QbRm QaX Qat Qav QA7 QAi QaBP.
Local Opaque evaluate Yi.
Definition Y58 input(s:state 64 HostMemory):=
ffi_state_oracle(panSem.ffi s)=sourceOracle /\ ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input /\
sh_memaddrs s=sharedDomain /\ 1073741808<Yyj input.
Definition YeWL tail:=Dec(strlit "len")One(panLang.Const(n2w 0)) (Seq Yaqd tail).
Lemma YgME input(s:state 64 HostMemory):
Y58 input s ->
let start:=set_var(strlit "len") (ValWord(n2w 0))s in
exists mid,evaluate(Yaqd,start)=(None,mid) /\
Y58 input mid /\ Ya mid(strlit "len")(n2w(LENGTH input)) /\ code mid=code s /\ memaddrs mid=memaddrs s.
Proof.
intros(Oracle & Host & Domain & Big)start.
assert(D:sh_memaddrs start(n2w(inputStart+8)))by(change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact YcV4).
destruct(YcTH input Local(strlit "len")start Oracle Host D)as(read & Read & ->).
eexists;split.
- unfold Yaqd;rewrite evaluate_eqn;cbn[evaluate_body eval lookup_kvar].
assert(Z:Ya start(strlit "len")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z;exact Read.
- repeat split;try assumption;try reflexivity.
Qed.
Definition Ygxu:exp 64:=Cmp Lower(panLang.Const(n2w 1073741808)) (Var Local(strlit "len")).
Definition pre_guard:=If Ygxu(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Definition Ybwb:=match Yh guestFn_precheck_host_ssz_header with
Dec _ _ _(Seq _(Seq _ tail))=>tail|_=>panLang.Skip end.
Lemma pre_shape:Yh guestFn_precheck_host_ssz_header=YeWL(Seq pre_guard Ybwb).
Proof. reflexivity. Qed.
Lemma YgEQ {F} (s:state 64 F)w:
Ya s(strlit "len")w ->1073741808<w2n w ->
evaluate(pre_guard,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros L Big;unfold pre_guard,Ygxu;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite L;cbn[ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 1073741808:word 64))with 1073741808;apply N.ltb_lt in Big;rewrite Big;change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s));rewrite evaluate_eqn;reflexivity.
Qed.
Lemma header_return input(s t:state 64 HostMemory)tail v:
Y58 input s ->evaluate(YeWL tail,s)=(Some(panSem.Return v),t) ->
exists mid last,Y58 input mid /\ Ya mid(strlit "len")(n2w(LENGTH input)) /\ code mid=code s /\
evaluate(tail,mid)=(Some(panSem.Return v),last) /\ t=set_locals(res_var(locals last)(strlit "len",FLOOKUP(locals s)(strlit "len")))last.
Proof.
intros H E;destruct(YgME input s H)as(mid & Read & Hm & L & C & Mem).
destruct(returned_decl _ _ _ _ _ _ _ E)as(z & last & [= <-] & A & ->).
rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate,Read in A.
exists mid,last;auto.
Qed.
Lemma YgxB input(s t:state 64 HostMemory)v:
Y58 input s -> evaluate(Yh guestFn_precheck_host_ssz_header,s)=(Some(panSem.Return v),t) ->
Y58 input t.
Proof.
rewrite pre_shape;intros H E;destruct(header_return _ _ _ _ _ H E)as(mid & last & Hm & L & C & R & ->).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(YgEQ _ _ L(proj2(proj2(proj2 Hm))))in R;injection R as _ <-;exact Hm.
Qed.
Lemma Ygxz input(s t:state 64 HostMemory)v:
mapped s -> Y58 input s -> evaluate(blob,s)<>(Some(panSem.Return v),t).
Proof.
intros M H E;change blob with(YeWL(Seq length_guard YbUG))in E.
destruct(header_return _ _ _ _ _ H E)as(mid & last & Hm & L & C & R & _).
apply Y0H in R;[|exact(eq_trans C(proj1 M))].
destruct R as[G _];cbn[eval]in G;rewrite L in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G.
pose proof(proj2(proj2(proj2 H)))as Big;apply N.ltb_lt in Big.
change(w2n(n2w 1073741808:word 64))with 1073741808 in G;unfold Yyj in Big;rewrite Big in G;discriminate.
Qed.
Definition YgEP:=match YdL YvA pre_guard with Some n=>n|None=>0 end.
Definition YgxA:=2+(1+(YI Yaqd+(1+(YgEP+0)))).
Lemma YjZg input(s:state 64 HostMemory):
mapped s ->Y58 input s ->YbV s(Yh guestFn_precheck_host_ssz_header)YgxA.
Proof.
intros M H r t k E Nt W;rewrite pre_shape in E,W.
refine(Yqr _ _ _ _ _ _ _ _ _ _ E Nt W);intros v[= <-]u o h R G J.
lazymatch type of R with evaluate(_,?st)=_=>set(start:=st)in * end.
refine(Ys3 start Yaqd _(YI Yaqd) (1+(YgEP+0))_ _ o u h R G J).
- intros res last j;apply(Ye7 YvA Yy7);[reflexivity|exact M].
- intros mid A;destruct(YgME input s H)as(z & Read & Hm & L & C & Mem).
change(evaluate(Yaqd,start)=(None,z))in Read;rewrite A in Read;injection Read as <-.
apply Ys3.
+ intros res last j;apply(Ye7 YvA Yy7);[reflexivity|split;[rewrite C;exact(proj1 M)|rewrite Mem;exact(proj2 M)]].
+ intros last Run;rewrite(YgEQ _ _ L(proj2(proj2(proj2 Hm))))in Run;discriminate.
Qed.
Import Qnr QaH.
Definition Y6e:=discard "precheck_host_ssz_header" [].
Definition YaV5:=match Yh guestFn_decode_host_input with Seq _ q=>q|_=>panLang.Skip end.
Definition Ygxx:=1+((YI Y6e+YgxA)+(YI YaV5+(Ygxw+0))).
Theorem YjY9 input(s:state 64 HostMemory):
mapped s ->Y58 input s ->Qdx.YbV s(Yh guestFn_decode_host_input)Ygxx.
Proof.
intros M H;change(Yh guestFn_decode_host_input)with(Seq Y6e YaV5).
apply Ys3.
- apply YaGI;intros vs p ls sh[= <-]L;unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
exact(YjZg input(set_locals ls(dec_clock s))M H).
- intros mid A;pose proof(YP _ _ _ _ A M)as Mm;destruct(YaQ YI Y6e s)as(j & J).
destruct(YBG s mid _ _ j A J)as(vs & b & ls & sh & v & z & h & [= <-] & L & R & _ & -> & _).
unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
assert(Hm:Y58 input z)by(exact(YgxB input(set_locals ls(dec_clock s))_ _ H R)).
unfold YaV5;apply YaNr with(post:=fun _=>False);[exact Mm| |intros u locals Mu[]].
intros ps p ret locals D;rewrite input_blob_decl in D;injection D as <- <- <-;split.
+ destruct Hm as(O & Host & Domain & Cap);exact(YjZd input(set_locals locals(dec_clock(set_locals(panSem.locals s)z)))Mm O Host Domain Cap).
+ intros rv u E;exact(Ygxz input(set_locals locals(dec_clock(set_locals(panSem.locals s)z)))_ _ Mm Hm E).
Qed.


Lemma Yiu8 {F} (a b:state 64 F)v:evaluate(Y6e,a)<>(Some(panSem.Return v),b).
Proof.
unfold Y6e,discard;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP].
destruct(lookup_code _ _ _)as[[p[ls sh]]|];[|discriminate];destruct(clock a=?0);[discriminate|].
rewrite fix_clock_evaluate;destruct(evaluate(p,_))as[[res|]u];[destruct res|];try discriminate.
destruct(bool_decide _);discriminate.
Qed.
Lemma YjZa input(s t:state 64 HostMemory)v:
mapped s ->Y58 input s -> evaluate(Yh guestFn_decode_host_input,s)<>(Some(panSem.Return v),t).
Proof.
intros M H E;change(Yh guestFn_decode_host_input)with(Seq Y6e YaV5)in E.
destruct(Ydl Y6e YaV5 s t v Yiu8 E)as(mid & A & Bind).
pose proof(YP _ _ _ _ A M)as Mm.
destruct(YaQ YI Y6e s)as(j & J).
destruct(YBG s mid _ _ j A J)as(vs & b & ls & sh & rv & z & h & [= <-] & L & R & _ & -> & _).
unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
pose proof(YgxB input(set_locals ls(dec_clock s))z rv H R)as Hz.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(args & p & ls' & sh' & rv' & u & last & [= <-] & L' & R' & _).
unfold lookup_code in L';rewrite(proj1 Mm),input_blob_decl in L';destruct(_ && _)%bool in L';[injection L' as <- _ _|discriminate].
exact(Ygxz input(set_locals ls'(dec_clock(set_locals(panSem.locals s)z)))u rv' Mm Hz R').
Qed.
End Qai7.

Module Qkr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow QcZ.
Import QPo Qo9 Qd3 QtJ Qb3 QcE Qdx Qrp.
Definition Yb20 :=
match YSV with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While g b)tail))))=>(g,b,tail)
| _=>(Const(n2w 0),panLang.Skip,panLang.Skip)end.
Definition YbgX:=fst(fst Yb20).
Definition YUN:=snd(fst Yb20).
Definition Ywg:=snd Yb20.
Definition YgkO:=let lookup:=YaZ YXI in
(YdL lookup YUN,YdL lookup Ywg).
Import Qhw Qdz Qa0L QAi.
Definition Yrt:=While YbgX YUN.
Definition YHN(n:word 64):=YfG n-YfG(n2w 0).
Lemma YcBx {F} (s:state 64 F)index_key bound body count price :
nested_stride index_key body=Some 1 -> framed bound body=true -> falls_through body=true ->
@Ycm F YI body price -> mapped s -> Ya s bound count ->
Ya s index_key(n2w 0) ->
let loop:=While(Cmp Less(Var Local index_key) (Var Local bound))body in
Qdx.YbV s loop(YI loop+(YI loop+price)*YHN count).
Proof.
intros Stride Keeps Falls Paid M Count Start loop r t k E Nt W.
set(P:=fun(st:state 64 F)fuel=>mapped st /\ Ya st bound count /\
exists i,Ya st index_key i /\ fuel=YfG count-YfG i).
eapply(YnI YI(Cmp Less(Var Local index_key) (Var Local bound))body P price);
[|split;[exact M|split;[exact Count|exists(n2w 0);auto]]|exact E|exact Nt|exact W].
intros st fuel flag res u(Ms & Nval & i & Ival & ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as <-;contradiction].
assert(Lt:YfG i<YfG count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
split;[intros h Work;exact(Paid(dec_clock st)res u h Ms B Good Work)|].
destruct res as[res|];[destruct res;try lia;exfalso;exact(Yih body Falls _ _ _ B)|].
pose proof(YhS index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YTR i 1(YfG count)Lt ltac:(rewrite N.add_0_r;unfold YfG;apply N.mod_lt;discriminate))as Step.
exists(YfG count-YfG(i+n2w 1)%w);split;[lia|split;[exact(YP _ _ _ _ B Ms)|]].
split;[unfold Ya;rewrite(Ybl bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
Qed.


Example checked_log_copy_prices:YgkO=(Some 3825909825808,Some 367210451520120824752790437879189262495054911062657788037370).
Proof. vm_compute;reflexivity. Qed.



Lemma YsV {F} (s:state 64 F)key p i w v :
Ya s key p -> Yj s p i=panSem.Word w ->
eval s(panLang.Load One(QU.increment key(n2w i)))=Some v -> v=ValWord w.
Proof.
intros Ptr M E;cbn[eval]in E;rewrite(QU.Ybc s _ _ _ Ptr)in E.
cbn[ValWord mem_load mem_load_f is_wf_shape]in E;destruct(classical_dec _)in E;try discriminate E.
unfold Yj in M;rewrite M in E;injection E as <-;reflexivity.
Qed.
End Qkr.

Module Qsx.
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
Import QT QN QU QQ QcBm Qdx Qb6 Qay.
Open Scope N_scope.
Definition YdVa d:=let callee:=fun _:mlstring=>@None N in
let p:=Yh d in let rate:=YaPa callee p in
if rate_checks rate callee p then option_map(fun base=>(base,rate)) (Yayw callee p)else None.
Definition scan_steps base rate size:=base+rate*(size/8+size mod 8).
Theorem YdVo {F} d base rate(s:state 64 F)size :
Ya2X d -> YdVa d=Some(base,rate) -> mapped s ->
size+32<dimword 64 -> Ya s(strlit "n") (n2w size) ->
Qdx.YbV s(Yh d) (scan_steps base rate size).
Proof.
intros Shape Cal M Fit N r t k E Nt W;unfold YdVa in Cal.
destruct(rate_checks _ _ _)eqn:C in Cal;try discriminate Cal;destruct(Yayw _ _)as[b|]eqn:B in Cal;try discriminate Cal;injection Cal as <- <-.
assert(Env:@Ydk F(fun _=>None))by(intros f args p sh n _ Bad;discriminate Bad).
pose proof(Ye7v _ _ Env _ _ C B s r t k M E Nt W)as Work.
pose proof(YcSf d s size Shape Fit N)as Count;rewrite E,YdVc in Count;cbn[snd]in Count.
unfold scan_steps;eapply N.le_trans;[exact Work|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
Example checked_scan_calibrations :
(YdVa guestFn_memzero,YdVa guestFn_memcpy)=(Some(36,65),Some(38,96)).
Proof. vm_compute;reflexivity. Qed.
Import QA7.
Lemma Ycig {F} (s:state 64 F)dst len size :
mapped s -> eval s len=Some(ValWord(n2w size)) -> size+32<dimword 64 ->
let p:=panLang.Call(Some(None,None)) (strlit "memzero") [dst;len]in
Qdx.YbV s p(YI p+scan_steps 36 65 size).
Proof.
intros M Len Fit p;apply YaGI;intros vs b ls sh Args L.
cbn[extra.OPT_MMAP]in Args;rewrite Len in Args;destruct(eval s dst)in Args;try discriminate Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(proj1 scan_code_lookup)in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(YdVo guestFn_memzero 36 65);[exact(proj2 actual_scans)|exact(f_equal fst checked_scan_calibrations)|exact M|exact Fit|reflexivity].
Qed.
Lemma Yh9v {F} (s:state 64 F)dst src len size :
mapped s -> eval s len=Some(ValWord(n2w size)) -> size+32<dimword 64 ->
let p:=panLang.Call(Some(None,None)) (strlit "memcpy") [dst;src;len]in
Qdx.YbV s p(YI p+scan_steps 38 96 size).
Proof.
intros M Len Fit p;apply YaGI;intros vs b ls sh Args L.
cbn[extra.OPT_MMAP]in Args;rewrite Len in Args;destruct(eval s dst),(eval s src)in Args;try discriminate Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(proj2 scan_code_lookup)in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(YdVo guestFn_memcpy 38 96);[exact(proj1 actual_scans)|exact(f_equal snd checked_scan_calibrations)|exact M|exact Fit|reflexivity].
Qed.
End Qsx.

Module QVA.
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
Import QT QN Qsx QQ Qb3 Qay Qdt QdG Qb6 QAi Qrp Qdx QaH.
Open Scope N_scope.
Section Quote.
Variable site:prog 64->option N.
Fixpoint call_site_quote(callee:mlstring->option N) (p:prog 64) : option N:=
match p with
|Seq a b=>Ylp 1(Yto(call_site_quote callee a) (call_site_quote callee b))
|If g a b=>Ylp(YI p) (YCC N.max(call_site_quote callee a) (call_site_quote callee b))
|Dec _ _ e q=>Ylp(1+operand_steps e) (call_site_quote callee q)
|DecCall _ _ f _ q=>Ylp(YI p) (Yto(callee f) (call_site_quote callee q))
|_=>match site p with Some n=>Some n|None=>YdL callee p end end.
Theorem Yfzk {F} (site_sound:forall p n,site p=Some n -> @Ycm F YI p n)callee : @Ydk F callee -> forall p n,call_site_quote callee p=Some n ->
@Ycm F YI p n.
Proof.
intros Env;fix IH 1;intros p n Q;destruct p;cbn[call_site_quote]in Q.
all:try solve[first[eapply(Ye7 _ Env);exact Q|
lazymatch type of Q with context[match site ?p with _=>_ end] =>
destruct(site p)eqn:Lit;[injection Q as <-;apply site_sound,Lit|eapply(Ye7 _ Env);exact Q]end]].
- destruct(call_site_quote callee p)as[b|]eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M E Nt W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v _ u o h;exact(IH _ _ B(set_var m v st)o u h M).
- destruct(call_site_quote callee p1)as[a|]eqn:A,(call_site_quote callee p2)as[b|]eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M;apply(YGN _ _ a b st M(fun r u k=>IH _ _ A st r u k M) (IH _ _ B)).
- destruct(call_site_quote callee p1)as[a|]eqn:A,(call_site_quote callee p2)as[b|]eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[w]| | ]|];try solve[injection W as <-;lia].
destruct(negb _);rewrite <-Ybn in W;
lazymatch type of E with evaluate(?q,st)=_=>destruct(YaQ YI q st)as[h H];rewrite H in W end;
first[pose proof(IH _ _ A st r t h M E Nt H)|pose proof(IH _ _ B st r t h M E Nt H)];injection W as <-;lia.
- destruct(callee m0)as[a|]eqn:A,(call_site_quote callee p)as[b|]eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M;apply(YaNr _ _ _ _ _ a b st(fun _=>True)M).
+ intros ps body ret ls L;split;[intros o u h;exact(Env _ _ _ _ _ L A(set_locals ls(dec_clock st))o u h M)|auto].
+ intros u ls Mu _ o z h;exact(IH _ _ B(set_locals ls u)o z h Mu).
Qed.

End Quote.
End QVA.

Module QcSF.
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
Import Qa0 QU QT QaeY Qb6 Qfi Qu6 Qdx Qay QQ QN Qdt.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qi1 QbMy Qrp Qdn QmE.
Import panProps.
Import QbRm QaX Qat Qav QA7 QAi QaBP.
Local Opaque evaluate Yi.
Import Qb1m Qa5 Qb3 QbRk QaH Qdz Qay QdG.
Import Qkr.
Definition YcCb:=YaS5(YaS5(YaS5 FEMPTY(strlit "ssz_fail")) (strlit "host_input_byte")) (strlit "host_input_le32").
Lemma YdYG {F}:@Ydk F(YaZ YcCb).
Proof. unfold YcCb;repeat apply YbTq;exact YaPI. Qed.
Definition YjQk:=(YdL(YaZ YcCb)YaXo,
YdL(YaZ YcCb)Y3U,YdL(YaZ YcCb)Ybu9).
Example offset_quotes_checked:YjQk=(Some 6,Some 52,Some 15).
Proof. vm_compute;reflexivity. Qed.
Definition YdYF w:=1+(6+(2+(1+((4+56*YHN w)+15)))).
Theorem Ylid {F} (s:state 64 F)w:
mapped s ->Ya s(strlit "n")w ->Qdx.YbV s offsets(YdYF w).
Proof.
intros M Len;unfold YdYF;change offsets with(Seq YaXo(Dec(strlit "i")One(panLang.Const(n2w 0))
(Seq(While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")))Y3U)Ybu9))).
apply Ys3.
- intros r t k;exact(Ye7 _ YdYG _ _(f_equal(fun x=>fst(fst x))offset_quotes_checked)s r t k M).
- intros u R;pose proof(Yor(strlit "n")YaXo 0 eq_refl s w Len)as Lu;rewrite R,(proj1 WORD_ADD_0)in Lu.
pose proof(YP _ _ _ _ R M)as Mu;intros r t k E Nt W.
refine(Yqr _ _ _ _ _ _ _ _ _ _ E Nt W);intros i[= <-]last o j Next Good J.
lazymatch type of Next with evaluate(_,?st)=_=>set(start:=st)in * end.
refine(YGN _ Ybu9(4+56*YHN w)15 start Mu _ _ o last j Next Good J).
+ apply(YcBx start(strlit "i") (strlit "n")Y3U w 52 eq_refl eq_refl eq_refl
(@Ye7 F _ YdYG _ _(f_equal(fun x=>snd(fst x))offset_quotes_checked))Mu).
* unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu.
* unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ exact(@Ye7 F _ YdYG _ _(f_equal snd offset_quotes_checked)).
Qed.
Lemma Yju6 {F} (s:state 64 F)off fixed len w:
mapped s -> let site:=discard "ssz_check_offsets" [off;panLang.Const w;fixed;len]in
Qdx.YbV s site(YI site+YdYF w).
Proof.
intro M;apply YaGI;intros vs p ls sh A L.
cbn[extra.OPT_MMAP eval]in A;destruct(eval s off)as[a|];[|discriminate A];
destruct(eval s fixed)as[b|];[|discriminate A];destruct(eval s len)as[c|];[|discriminate A];injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),offsets_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
apply Ylid;[exact M|reflexivity].
Qed.

Import QVA.
Definition YdEj(p:prog 64):option N:=
match p with
| panLang.Call(Some(None,None))f[off;panLang.Const w;fixed;len]=>
if bool_decide(f=strlit "ssz_check_offsets")then Some(YI p+YdYF w)else None
| _=>None end.
Lemma Yju5 {F} p n:YdEj p=Some n -> @Ycm F YI p n.
Proof.
destruct p;try discriminate;destruct o as[[[dst|] [h|]]|];try discriminate.
destruct l as[|a[|b[|c[|d[|e tl]]]]];try(destruct b);try discriminate.
all:cbn[YdEj];destruct(bool_decide _)eqn:B;try discriminate;apply bool_decide_spec in B;subst.
intros[= <-]s r t k M;exact(Yju6 s _ _ _ _ M r t k).
Qed.
Definition Yi2v:=call_site_quote YdEj(YaZ YcCb) (Yh guestFn_precheck_host_ssz_header).
Example header_quote_value:Yi2v=Some 1823.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg9L {F}:@Ycm F YI(Yh guestFn_precheck_host_ssz_header)1823.
Proof. exact(Yfzk YdEj(@Yju5 F)_ YdYG _ _ header_quote_value). Qed.
End QcSF.

Module QcSG.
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
Import Qa0 QU QT QaeY Qb6 Qfi Qu6 Qdx Qay QQ QN Qdt.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qi1 QbMy Qrp Qdn QmE.
Import panProps.
Import QbRm QaX Qat Qav QA7 QAi QaBP.
Local Opaque evaluate Yi.
Import Qb1m Qa5 Qb3 QbRk QaH Qdz Qay QdG.
Definition YdFy:=1+YaUb/8.
Definition YeIg:=4+19*YdFy.
Definition Yiak {F} (s:state 64 F)n:=exists units,
Ya s(strlit "i")(n2w(8*units)) /\ units<=YaUb/8 /\
n=YdFy-units /\ mapped s /\ sh_memaddrs s=sharedDomain.
Lemma YjBC {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->Ya s(strlit "i")(n2w 0) ->
Qdx.YbV s(While copy_guard copy_step)YeIg.
Proof.
intros M Dom I r t k E Good W.
refine(YnI YI copy_guard copy_step Yiak 15 _ YdFy s r t _ E Good k W).
- intros st n v res u(units & Index & Bound & -> & Map & Sh)G Nz Clock Run Nt;split.
+ intros h;exact(Ye7 YvA Yy7 copy_step 15 eq_refl(dec_clock st)res u h Map Run Nt).
+ unfold YdFy.
destruct res as[res|];[destruct res|];try lia.
* exfalso;pose proof(Yor(strlit "i")copy_step 8 eq_refl(dec_clock st)_ Index)as Next;rewrite Run in Next;exact Next.
* assert(NotEdge:units<>YaUb/8).
{ intros ->;exact(YfG2(dec_clock st)u Sh Index Run). }
exists(1+YaUb/8-(units+1));split;[lia|exists(units+1);repeat split].
-- pose proof(Yor(strlit "i")copy_step 8 eq_refl(dec_clock st)_ Index)as Next.
rewrite Run,word_add_n2w in Next;replace(8*(units+1))with(8*units+8)by lia;exact Next.
-- lia.
-- exact(proj1(YP _ _ _ _ Run Map)).
-- exact(proj2(YP _ _ _ _ Run Map)).
-- destruct(evaluate_invariants _ _ _ _ Run)as(_ & Keep & _);exact(eq_trans Keep Sh).
- exists 0;split;[exact I|split;[apply N.le_0_l|split;[lia|auto]]].
Qed.

Definition YgmO:=2+(2+(1+(YeIg+YI copy_ret))).
Lemma YjBD {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->Qdx.YbV s copy_tail YgmO.
Proof.
intros M D r t k E Nt W.
refine(Yqr _ _ _ _ _ _ _ _ _ _ E Nt W);intros i[= <-]u o h Ei Ni Wi.
refine(Yqr _ _ _ _ _ _ _ _ _ _ Ei Ni Wi);intros w[= <-]z res j Ew Nw Ww.
lazymatch type of Ew with evaluate(_,?st)=_=>set(start:=st)in * end.
apply(YGN(While copy_guard copy_step)copy_ret YeIg(YI copy_ret)start M)with(r:=res)(t:=z);try assumption.
- apply YjBC;[exact M|exact D|unfold start,Ya;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity].
- exact(@Ye7 F YvA Yy7 copy_ret _ eq_refl).
Qed.
Definition YdFx:=YI YbUG+(84+YgmO).
Lemma YjBy {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->Qdx.YbV s YbUG YdFx.
Proof.
intros M D;unfold YdFx.
apply YaNr with(post:=fun u=>sh_memaddrs u=sharedDomain);[exact M| |].
- intros ps p sh ls Fn;rewrite Yet in Fn;injection Fn as <- <- <-;split.
+ intros r t k;exact(Ye7 _ Yddh(Yh guestFn_alloc)84 eq_refl(set_locals ls(dec_clock s))r t k M).
+ intros v u R;destruct(evaluate_invariants _ _ _ _ R)as(_ & Sh & _);exact(eq_trans Sh D).
- intros u ls Mu Du;exact(YjBD(set_locals ls u)Mu Du).
Qed.
Definition YeIe:=2+(1+(YI Yaqd+(1+(Yb5r+YdFx)))).
Theorem YgmQ {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->Qdx.YbV s blob YeIe.
Proof.
intros M Dom r t k E Nt W.
refine(Yqr _ _ _ _ _ _ _ _ _ _ E Nt W);intros w[= <-]u o h R Good J.
lazymatch type of R with evaluate(_,?st)=_=>set(start:=st)in * end.
refine(Ys3 start Yaqd _(YI Yaqd) (1+(Yb5r+YdFx))_ _ o u h R Good J).
- intros res last j;exact(Ye7 YvA Yy7 Yaqd _ eq_refl start res last j M).
- intros mid Read;destruct(evaluate_invariants _ _ _ _ Read)as(_ & Sh & _).
pose proof(YP _ _ _ _ Read M)as Mm;apply Ys3.
+ intros res last j;exact(Ye7 _ Yddh _ _ oversized_guard_checked mid res last j Mm).
+ intros z G;destruct(evaluate_invariants _ _ _ _ G)as(_ & Shared & _).
exact(YjBy z(YP _ _ _ _ G Mm) (eq_trans Shared(eq_trans Sh Dom))).
Qed.
End QcSG.

Module QWV.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Definition Ybag name : exp 64 := RField 0(Var Local name).
Definition Yv name key : exp 64 := Op Add[Ybag name;Panop Mul[Var Local key;Const(n2w 16)]].
Lemma Yd1i {F} (s:state 64 F)name key p i :
eval s(Ybag name)=Some(ValWord p) -> Ya s key i ->
eval s(Yv name key)=Some(ValWord(Ygh p i 16)).
Proof.
intros P I;unfold Yv;cbn[eval extra.OPT_MMAP] ;rewrite P,I.
change(Some(ValWord(p+((i*n2w 16)+n2w 0))%w)=Some(ValWord(Ygh p i 16))).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Yhge {F} name body(s t:state 64 F)r :
framed name body=true -> evaluate(body,s)=(r,t) -> resumes r ->
eval t(Ybag name)=eval s(Ybag name).
Proof. intros C E active;cbn[Ybag eval];rewrite(Ybl _ _ C s t r E active);reflexivity. Qed.
Lemma Yhga {F} (s:state 64 F)name key i w :
Ya s key i -> eval s(Yv name key)=Some(ValWord w) ->
exists p,eval s(Ybag name)=Some(ValWord p) /\ w=Ygh p i 16.
Proof.
intro I;unfold Yv;cbn[eval extra.OPT_MMAP];rewrite I.
destruct(eval s(Ybag name))as[[[p]|xs|nm xs]|]eqn:P;try discriminate.
intro H;change(Some(ValWord(p+((i*n2w 16)+n2w 0))%w)=Some(ValWord w))in H.
rewrite(proj1 WORD_ADD_0)in H;injection H as <-;exists p;auto.
Qed.
Definition YbIz {F} name key body := forall(s t:state 64 F),
mapped s -> evaluate(body,s)=(None,t) -> exists w,eval s(Yv name key)=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
End QWV.

Module Q6m.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QRB QqF Qb1k QN QT QhQ.
Import Ast.

Import QWV QaC QaP.
Definition YNG := match Yh guestFn_decode_access_list with
| DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _ b)_)))=>b | _=>panLang.Skip end.
Fixpoint first_while(p:prog 64) : option(exp 64*prog 64) :=
match p with While g b=>Some(g,b) | Seq a b | If _ a b=>match first_while a with Some v=>Some v|None=>first_while b end
| Dec _ _ _ q | DecCall _ _ _ _ q=>first_while q | _=>None end.
Definition YaE7 := match first_while YNG with Some(_,b)=>b|None=>panLang.Skip end.
Lemma YhtN {F} : @YbIz F(strlit "lst") (strlit "i")YNG.
Proof. intros s t M E. destruct(Ya4K YNG(Yv(strlit "lst") (strlit "i"))false s t None eq_refl E(or_introl eq_refl))as[v V].
exact(Y5V _ _ _ _(proj2 M)V). Qed.

Lemma YiMt {F} dst sh f e es p(s t:state 64 F)ret :
evaluate(DecCall dst sh f(e::es)p,s)=(Some(panSem.Return ret),t) ->
exists v,eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP];destruct(eval s e);[eauto|discriminate]. Qed.
Lemma YbrM : FLOOKUP Yi(strlit "tx_fixed_bytes")=Some
([(strlit "arr",One);(strlit "i",One);(strlit "width",One)],(Yh guestFn_tx_fixed_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma YfZh {F} arr idx width p ls sh(s t:state 64 F)ret :
mapped s -> lookup_code Yi(strlit "tx_fixed_bytes") [arr;idx;width]=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls s)=(Some(panSem.Return ret),t) ->
exists a i,arr=ValWord a /\ idx=ValWord i /\ sourceBase<=w2n(Ygh a i 16)<heapEnd.
Proof.
intros M L E;unfold lookup_code in L;rewrite YbrM in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
unfold Yh in E;cbn[guestFn_tx_fixed_bytes body]in E.
apply YiMt in E as[v V].
match type of V with eval ?entry _=_=>set(st:=entry)in V end.
destruct(Y5V false(indexed_address(strlit "arr") (strlit "i")16)st v(proj2 M)V)as(w & A & bound).
destruct(YajT _ _ _ _ _ A)as(a & i & P & I & Eq);injection Eq as ->.
assert(A':Some arr=Some(ValWord a)).
{ unfold Ya,st in P;cbn[set_locals locals]in P.
change(FLOOKUP(((FEMPTY |+ (strlit "arr",arr)) |+ (strlit "i",idx)) |+ (strlit "width",width)) (strlit "arr")=Some(ValWord a))in P.
rewrite !FLOOKUP_UPDATE in P;exact P. }
assert(I':Some idx=Some(ValWord i)).
{ unfold Ya,st in I;cbn[set_locals locals]in I.
change(FLOOKUP(((FEMPTY |+ (strlit "arr",arr)) |+ (strlit "i",idx)) |+ (strlit "width",width)) (strlit "i")=Some(ValWord i))in I.
rewrite !FLOOKUP_UPDATE in I;exact I. }
injection A' as ->;injection I' as ->;exists a,i;auto.
Qed.
Definition Yje0 := match YaE7 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Yflv {F} : @YbIz F(strlit "slots") (strlit "j")YaE7.
Proof.
intros s t M E;change YaE7 with(DecCall(strlit "k")One(strlit "tx_fixed_bytes")
[Ybag(strlit "slots");Var Local(strlit "j");Const(n2w 32)]Yje0)in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & p & ls & sh & ret & z & u & Args & Look & B & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Ybag(strlit "slots")))as[arr|]eqn:A;[|discriminate Args].
destruct(eval s(Var Local(strlit "j")))as[idx|]eqn:I;[|discriminate Args].
injection Args as <-;rewrite(proj1 M)in Look.
destruct(YfZh arr idx(ValWord(n2w 32))_ _ _(dec_clock s)_ _ M Look B)as(a & i & -> & -> & bound).
exists(Ygh a i 16);split;[apply Yd1i;assumption|exact bound].
Qed.
End Q6m.

Module QcSH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QRB QqF Qb1k QN QT QhQ.
Import Ast.

Import QWV QaC QaP.
Import Q6m.
Fixpoint table_quote m(p:prog 64) : option N := match p with
| Dec _ _ _ q=>table_quote m q
| Seq a b=>YCC N.add(table_quote m a) (table_quote m b)
| If _ a b=>YCC N.max(table_quote m a) (table_quote m b)
| DecCall _ _ f _ q=>YCC(fun b n=>1+b+n) (FLOOKUP m f) (table_quote m q)
| While(Cmp Lower(Var Local key) (RField _(Var Local name)))b=>
option_map(fun n=>(1+n)*Yj2 16) (table_quote m b)
| _=>nested_quote m p end.
Fixpoint table_checks {F} (p:prog 64) : Prop := match p with
| Dec _ _ _ b | DecCall _ _ _ _ b=>@table_checks F b
| Seq a b | If _ a b=>@table_checks F a /\ @table_checks F b
| While(Cmp Lower(Var Local key) (RField _(Var Local name)))b=>
framed name b=true /\ nested_stride key b=Some 1 /\ @YbIz F name key b /\ @table_checks F b
| _=>True end.
Local Opaque nested_quote.










Local Opaque Yfga.
End QcSH.

Module QboB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QRB QqF Qb1k QN QT QhQ.
Import Ast.

Import QWV QaC QaP.
Import Q6m QcSH.
Definition Yb2M fn := match Yh fn with
| DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _ b)_)))=>b
| _=>panLang.Skip end.
Lemma YhFo {F} : @YbIz F(strlit "lst") (strlit "i") (Yb2M guestFn_decode_authorizations).
Proof. intros s t M E.
destruct(Ya4K(Yb2M guestFn_decode_authorizations) (Yv(strlit "lst") (strlit "i"))false s t None eq_refl E(or_introl eq_refl))as[v V].
exact(Y5V _ _ _ _(proj2 M)V). Qed.
Lemma YhK4 {F} : @YbIz F(strlit "lst") (strlit "i") (Yb2M guestFn_decode_blob_hashes).
Proof.
intros s t M E;unfold Yb2M,Yh in E;cbn[guestFn_decode_blob_hashes body]in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & p & ls & sh & ret & z & u & Args & Look & B & _).
change(extra.OPT_MMAP(eval s) [Ybag(strlit "lst");Var Local(strlit "i");Const(n2w 32)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Ybag(strlit "lst")))as[arr|]eqn:A;[|discriminate Args].
destruct(eval s(Var Local(strlit "i")))as[idx|]eqn:I;[|discriminate Args].
injection Args as <-;rewrite(proj1 M)in Look.
destruct(YfZh arr idx(ValWord(n2w 32))_ _ _(dec_clock s)_ _ M Look B)as(a & i & -> & -> & bound).
exists(Ygh a i 16);split;[apply Yd1i;assumption|exact bound].
Qed.









Local Opaque Yfga.
End QboB.

Module QdhP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QWV Qb3 Qay QaH.
Theorem Ylvs {F} name key rhs body b :
framed name body=true -> nested_stride key body=Some 1 -> @YbIz F name key body ->
@Ycm F YI body b ->
let p:=While(Cmp Lower(Var Local key)rhs)body in
@Ycm F YI p(YI p+(YI p+b)*Yj2 16).
Proof.
intros frame step inside price p s r t k M E nt W.
set(rank:=fun st:state 64 F=>1+match eval st(Yv name key)with Some(Val(Word w))=>Ywx w 16|_=>0 end).
unfold p in *;clear p.
set(g:=Cmp Lower(Var Local key)rhs:exp 64)in *.
assert(cost:k<=YI(While g body)+(YI(While g body)+b)*rank s).
{ eapply(YnI YI g body(fun st j=>mapped st /\ j=rank st)b);[|split;[exact M|reflexivity]|exact E|exact nt|exact W].
intros st j v res u[Map ->]G nz clk B good.
destruct(lower_true _ _ _ _ G nz)as(i & up & I & U & L).
pose proof(YhS _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta.
split;[intros h H;exact(price(dec_clock st)_ _ h Map B good H)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia|contradiction].
destruct(inside(dec_clock st)u Map B)as(w & A & valid).
destruct(Yhga(dec_clock st)_ _ _ _ I A)as(p & P & ->).
pose proof(Yhge _ _ _ _ _ frame B Logic.I)as same.
exists(rank u);split;[|split;[exact(YP _ _ _ _ B Map)|reflexivity]].
unfold rank;rewrite(Yd1i u name key p _ ltac:(now rewrite same)delta),Yans.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Y9M;[split;reflexivity || discriminate|exact valid].
}
unfold rank in cost;eapply N.le_trans;[exact cost|].
apply N.add_le_mono_l,N.mul_le_mono_l;unfold Yj2.
destruct(eval s _)as[[[w]| | ]|];try lia.
unfold Ywx;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.

Import string.
Import mlstring.
Import Ast.
Import Qb6 Q6m QboB.
Fixpoint descriptor_extra depth(callee:mlstring->option N) (g:exp 64) (b:prog 64):option N:=
match depth with O=>None | S d=>
option_map(fun price=>(YI(While g b)+price)*Yj2 16)
(normal_quote_using(descriptor_extra d callee)callee b)end.
Definition Yeoc callee := normal_quote_using(descriptor_extra 2 callee)callee.

Lemma YfOJ {F} depth c name key rhs b :
@Ydk F c -> framed name b=true -> nested_stride key b=Some 1 -> @YbIz F name key b ->
@loop_obligations(descriptor_extra depth c)F b ->
@loop_obligations(descriptor_extra(S depth)c)F(While(Cmp Lower(Var Local key)rhs)b).
Proof.
intros Env Fr Nxt Inside Checks n Q;cbn[descriptor_extra]in Q.
destruct(normal_quote_using _ _ _)as[price|]eqn:Quote;[|discriminate Q].
injection Q as <-;apply(Ylvs name key rhs b price Fr Nxt Inside).
exact(YAk _ _ Env _ _ Checks Quote).
Qed.

Lemma Yhtu {F} c : @Ydk F c ->
forall p n, (p=QT.Yh guestFn_decode_access_list \/
p=QT.Yh guestFn_decode_authorizations \/ p=QT.Yh guestFn_decode_blob_hashes) ->
Yeoc c p=Some n -> @Ycm F YI p n.
Proof.
intros Env p n[-> | [-> | ->]]Q;refine(YAk _ _ Env _ _ _ Q).
all:unfold QT.Yh;cbn[guestFn_decode_access_list guestFn_decode_authorizations
guestFn_decode_blob_hashes body loop_obligations].
all:repeat first[exact Logic.I|split|eapply(YfOJ _ _(strlit "lst") (strlit "i"));[exact Env|reflexivity|reflexivity|first[exact YhtN|exact YhFo|exact YhK4]|]
|eapply(YfOJ _ _(strlit "slots") (strlit "j"));[exact Env|reflexivity|reflexivity|exact Yflv|]].
Qed.
End QdhP.

Module QJ.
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

Import Qb6.
Section Reached.
Context {F:Type}.
Definition entry_call(s:state 64 F)name args body ls rt :=
exists vs,extra.OPT_MMAP(eval s)args=Some vs /\ lookup_code(code s)name vs=Some(body,(ls,rt)) /\ clock s<>0.
Inductive child_run:prog 64 -> state 64 F -> prog 64 -> state 64 F -> Prop:=
| dec_run x sh e p s val:eval s e=Some val -> sh=shape_of val ->
child_run(Dec x sh e p)s p(set_var x val s)
| seq_left_run p q s:child_run(Seq p q)s p s
| seq_right_run p q s u:evaluate(p,s)=(None,u) -> child_run(Seq p q)s q u
| branch_run g p q s w:eval s g=Some(ValWord w) ->
child_run(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s
| called_run kind f args s body ls rt:entry_call s f args body ls rt ->
child_run(Call kind f args)s body(set_locals ls(dec_clock s))
| bound_run key sh f args q s body ls rt:entry_call s f args body ls rt ->
child_run(DecCall key sh f args q)s body(set_locals ls(dec_clock s))
| while_body_run g p s w:eval s g=Some(ValWord w) -> w<>n2w 0 -> clock s<>0 ->
child_run(While g p)s p(dec_clock s)
| while_next_run g p s w r u:eval s g=Some(ValWord w) -> w<>n2w 0 -> clock s<>0 ->
evaluate(p,dec_clock s)=(r,u) -> (r=None \/ r=Some Continue) -> child_run(While g p)s(While g p)u
| handler_run dst tag key h f args s body ls rt exn u sh:
entry_call s f args body ls rt -> evaluate(body,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->
FLOOKUP(eshapes s)tag=Some sh -> shape_of exn=sh -> is_valid_value s Local key exn=true ->
child_run(Call(Some(dst,Some(tag,(key,h))))f args)s h(set_var key exn(set_locals(locals s)u))
| continuation_run key sh f args q s body ls rt val u:
entry_call s f args body ls rt -> evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
shape_of val=sh -> shape_of val=rt ->
child_run(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).
Inductive reached(root:prog 64) (start:state 64 F):prog 64->state 64 F->Prop:=
| reached_root:reached root start root start
| reached_child p s q u:reached root start p s -> child_run p s q u -> reached root start q u.
Definition Ycj root start p n:=forall(s:state 64 F)r t k,reached root start p s -> mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work YI p s=Some k -> k<=n.
Definition Ykr root start prices:=forall f ps p sh n,FLOOKUP Yi f=Some(ps,(p,sh)) -> prices f=Some n ->
Ycj root start p n.
Lemma Yfu root start p n:@Ycm F YI p n -> Ycj root start p n.
Proof. intros B s r t k _;apply B. Qed.
Local Opaque evaluate Yi source_work.
Fixpoint reached_loops root start(loop:exp 64 -> prog 64 -> option N) (p:prog 64) : Prop :=
match p with
| Seq a b|If _ a b=>reached_loops root start loop a /\ reached_loops root start loop b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>reached_loops root start loop b
| While g b=>forall extra,loop g b=Some extra -> Ycj root start p(YI p+extra)
| _=>True end.
Section ContextPrice.
Variable valid : prog 64 -> state 64 F -> Prop.
Variable safe : prog 64 -> bool.
Variable descend : forall p s q u,safe p=true -> mapped s -> valid p s -> child_run p s q u -> valid q u.
Definition YCE p n:=forall(s:state 64 F)r t k,valid p s -> mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work YI p s=Some k -> k<=n.
Definition YbcT prices:=forall f ps p sh n,FLOOKUP Yi f=Some(ps,(p,sh)) -> prices f=Some n ->
YCE p n.
Fixpoint context_checks(loop:exp 64 -> prog 64 -> option N) (p:prog 64) : Prop :=
safe p=true /\ match p with
| Seq a b|If _ a b=>context_checks loop a /\ context_checks loop b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>context_checks loop b
| While g b=>forall extra,loop g b=Some extra -> YCE p(YI p+extra)
| _=>True end.
Definition YgKm(loop:exp 64 -> prog 64 -> option N) (callee:mlstring -> option N)
(subprice:prog 64 -> option N) (p:prog 64) :=
Ylp(YI p) (match p with
| Dec _ _ _ b=>subprice b
| Seq a b=>Yto(subprice a) (subprice b)
| If _ a b=>YCC N.max(subprice a) (subprice b)
| DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>
Yto(callee f) (subprice b)
| panLang.Call _ f _=>callee f
| While g b=>loop g b
| _=>Some 0 end).
Fixpoint region_checks(marks:prog 64 -> option N) (p:prog 64) : Prop :=
match marks p with Some n=>YCE p n|None=>match p with
| Seq a b|If _ a b=>region_checks marks a /\ region_checks marks b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>region_checks marks b
| _=>True end end.
Lemma YfGH marks loop callee quote :
(forall p,quote p=match marks p with Some n=>Some n|None=>YgKm loop callee quote p end) ->
YbcT callee -> forall p n,region_checks marks p ->
context_checks loop p -> quote p=Some n -> YCE p n.
Proof.
intros Unfold prices;fix IH 1;intros p n Regions checked Q s r t k Reach M E good W.
rewrite Unfold in Q;destruct(marks p)as[v|]eqn:IsMark.
{ injection Q as <-;assert(Known:YCE p v)by(destruct p;cbn[region_checks]in Regions;rewrite IsMark in Regions;exact Regions);exact(Known s r t k Reach M E good W). }
assert(Safe:safe p=true)by(destruct p;exact(proj1 checked)).
assert(step:forall q u,child_run p s q u -> valid q u)by(intros;eapply descend;eassumption).
pose proof W as full. rewrite Ybn in W. destruct p;cbn[region_checks]in Regions;rewrite IsMark in Regions;unfold YgKm in Q;cbn beta iota in Q;cbn[context_checks]in checked;destruct checked as[_ checked];cbn[work_layer]in W;
try solve[rewrite Q in W;injection W as <-;lia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(quote p)as[a|]eqn:A;[|discriminate Q]. injection Q as <-.
destruct(eval s e)as[v|]eqn:Val;[destruct(bool_decide _)eqn:Sh|];try solve[injection W as <-;lia].
rewrite <-Ybn in W. match type of W with context[source_work _ _ ?entry] =>
destruct(YaQ YI p entry)as[j J];rewrite J in W;
destruct(evaluate(p,entry))as[z u]eqn:B;injection E as <- _;
pose proof(IH _ _ Regions checked A entry _ _ j(step _ _(dec_run _ _ _ _ _ _ Val(proj1(bool_decide_spec _)Sh)))M B good J)end. injection W as <-;lia.
- destruct Regions as[RegL RegR];destruct checked as[left right]. destruct(quote p1)as[a|]eqn:A,(quote p2)as[b|]eqn:B;try discriminate Q.
injection Q as <-. destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p1 s)as[j J];rewrite J in W.
+ injection E as <- <-;pose proof(IH _ _ RegL left A s _ _ _(step _ _(seq_left_run _ _ _))M L good J);injection W as <-;change(1+j<=1+(a+b));lia.
+ destruct(YaQ YI p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ RegL left A s _ _ _(step _ _(seq_left_run _ _ _))M L ltac:(discriminate)J).
pose proof(IH _ _ RegR right B u _ _ _(step _ _(seq_right_run _ _ _ _ L)) (YP _ _ _ _ L M)E good H).
injection W as <-;change(1+(j+h)<=1+(a+b));lia.
- destruct Regions as[RegL RegR];destruct checked as[left right]. destruct(quote p1)as[a|]eqn:A,(quote p2)as[b|]eqn:B;try discriminate Q.
injection Q as <-. destruct(eval s e)as[[[v]|fs|nm fs]|]eqn:V;try solve[injection W as <-;lia].
pose proof(step _ _(branch_run _ p1 p2 s v V))as Branch;
destruct(negb _);rewrite <-Ybn in W;
match type of E with evaluate(?q,_)=_ =>
destruct(YaQ YI q s)as[j J];rewrite J in W;
first[pose proof(IH _ _ RegL left A s _ _ _ Branch M E good J)|pose proof(IH _ _ RegR right B s _ _ _ Branch M E good J)]end;
injection W as <-;lia.
- destruct(loop e p)as[a|]eqn:P;[|discriminate Q].
injection Q as <-;exact(checked _ eq_refl s _ _ k Reach M original good full).
- unfold Yi4 in W. destruct(callee m)as[a|]eqn:A;
destruct o as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(quote h)as[b|]eqn:B;[|discriminate Q]);injection Q as <-.
all:destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;lia];
unfold lookup_code in W,E;rewrite(proj1 M)in W,E;
destruct(FLOOKUP Yi m)as[[ps[body ret]]|]eqn:L;[|injection W as <-;lia];
destruct(andb _ _)eqn:OK;[|injection W as <-;lia];destruct(clock s=?0)eqn:Clock;[injection W as <-;lia|];
rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _ =>
lazymatch type of L with FLOOKUP _ ?name=_ =>
assert(Enter:entry_call s name args callee_body(FEMPTY |++ list.ZIP(map fst ps,vs))ret)
by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]])end end;
assert(BodyReached:valid callee_body entry)by(eapply step;first[eapply called_run;exact Enter|eapply bound_run;exact Enter]);
pose proof(prices _ _ _ _ _ L A entry _ _ _ BodyReached M R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid end.
all:destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;lia].
destruct(bool_decide(m0=tag))eqn:Tag;[destruct(FLOOKUP(eshapes s)m0)as[sh|]eqn:Shape;[destruct(bool_decide(shape_of v=sh) && is_valid_value s Local var v)eqn:Valid|]|];try solve[injection W as <-;lia].
apply bool_decide_spec in Tag;subst m0;apply Bool.andb_true_iff in Valid as(Sh & Valid);apply bool_decide_spec in Sh.
match type of W with context[source_work _ h ?entry] =>
destruct(YaQ YI h entry)as[z H];rewrite H in W;
assert(RH:valid h entry)by(eapply step;eapply handler_run;eassumption);
pose proof(IH _ _ Regions checked B entry _ _ _ RH mid E good H)end. injection W as <-;lia.
- destruct(callee m0)as[a|]eqn:A,(quote p)as[b|]eqn:B;try discriminate Q.
injection Q as <-. unfold Yi4 in W.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;lia];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi m0)as[[ps[body ret]]|]eqn:L;[|injection W as <-;lia].
destruct(andb _ _)eqn:OK;[|injection W as <-;lia];destruct(clock s=?0)eqn:Clock;[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _ =>
lazymatch type of L with FLOOKUP _ ?name=_ =>
assert(Enter:entry_call s name args callee_body(FEMPTY |++ list.ZIP(map fst ps,vs))ret)
by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]])end end;
assert(BodyReached:valid callee_body entry)by(eapply step;first[eapply called_run;exact Enter|eapply bound_run;exact Enter]);
pose proof(prices _ _ _ _ _ L A entry _ _ _ BodyReached M R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;lia].
lazymatch type of W with context[if ?test then _ else _]=>destruct test eqn:Shapes in E,W end;[|injection W as <-;lia].
apply Bool.andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2.
match type of W with context[source_work _ p ?entry] =>
destruct(YaQ YI p entry)as[z H];rewrite H in W;
destruct(evaluate(p,entry))as[end_r end_s]eqn:T;injection E as <- _;
assert(RC:valid p entry)by(eapply step;eapply continuation_run;eassumption);
pose proof(IH _ _ Regions checked B entry _ _ _ RC mid T good H)end. injection W as <-;lia.
Qed.
Lemma YbcU loop callee:YbcT callee -> forall p n,
context_checks loop p -> normal_quote_using loop callee p=Some n -> YCE p n.
Proof.
intros env p n C Q;apply(YfGH(fun _=>None)loop callee(normal_quote_using loop callee));[intros[];reflexivity|exact env| |exact C|exact Q].
clear Q C;revert p;fix IH 1;intro p;destruct p;cbn[region_checks];try exact I;try solve[apply IH|split;apply IH].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
Qed.

End ContextPrice.
Lemma Y6m root start loop callee:Ykr root start callee -> forall p n,
reached_loops root start loop p -> normal_quote_using loop callee p=Some n -> Ycj root start p n.
Proof.
intros env p n H;apply(YbcU(reached root start) (fun _=>true));[intros;eapply reached_child;eassumption|exact env|].
revert p H;fix IH 1;intros p;destruct p;cbn[reached_loops context_checks];intro H;split;try reflexivity;
try solve[exact H|apply IH,H|destruct H as[L R];split;apply IH;assumption].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH,H.
Qed.
Lemma YSo root start loop callee:Ykr root start callee -> forall p n,
@loop_obligations loop F p -> normal_quote_using loop callee p=Some n -> Ycj root start p n.
Proof.
intros env p n checked;apply Y6m;[exact env|].
revert p checked;fix IH 1;intros p;destruct p;cbn[reached_loops loop_obligations];
try solve[trivial|apply IH|intros[A B];split;apply IH;assumption].
- intros checked j Q;apply Yfu,checked,Q.
- destruct o as[[dst[[tag[key h]]|]]|];try trivial;apply IH.
Qed.
End Reached.
End QJ.

Module QaM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhj QaP.
Open Scope N_scope.

 
Fixpoint prefix_target(mark:prog 64->bool) (keys:list mlstring) (p:prog 64) : option(prog 64) :=
if mark p then Some p else match p with
| Dec k _ _ b | DecCall k _ _ _ b =>
if existsb(fun x=>bool_decide(x=k))keys then None else prefix_target mark keys b
| Seq a b=>if all_returns(fun _=>false)a && forallb(fun x=>framed x a)keys
then prefix_target mark keys b else None
| _=>None end.
Definition YAr {F} keys(s t:state 64 F) := forall k,List.In k keys ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.

Lemma unshadowed {F} keys k(s t:state 64 F)v :
existsb(fun x=>bool_decide(x=k))keys=false ->
YAr keys s(set_var k v(set_locals(locals s)t)).
Proof.
intros K name H;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst name;assert(In:existsb(fun x=>bool_decide(x=k))keys=true)by(apply existsb_exists;exists k;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.

 
Inductive caller_path {F} (mark:prog 64->bool) (target:prog 64) (u:state 64 F) :
prog 64 -> state 64 F -> Prop :=
| at_mark : mark target=true -> caller_path mark target u target u
| after_dec k sh e b s v : mark(Dec k sh e b)=false -> eval s e=Some v -> sh=shape_of v ->
caller_path mark target u b(set_var k v s) -> caller_path mark target u(Dec k sh e b)s
| after_seq a b s mid : mark(Seq a b)=false -> evaluate(a,s)=(None,mid) ->
caller_path mark target u b mid -> caller_path mark target u(Seq a b)s
| after_bind k sh f args q s pc ls rt v mid :
mark(DecCall k sh f args q)=false -> entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->
shape_of v=sh -> shape_of v=rt ->
caller_path mark target u q(set_var k v(set_locals(locals s)mid)) ->
caller_path mark target u(DecCall k sh f args q)s.

Lemma YgP {F} mark keys p target : prefix_target mark keys p=Some target ->
forall(root:prog 64) (start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path mark target u p s /\ reached root start target u /\ YAr keys s u /\
evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Q root start st t ret Reach E;cbn[prefix_target]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption || reflexivity]];try discriminate Q.
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> _.
pose proof(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ _ R Tail)as(u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H);exact(unshadowed keys m st st val Keys k H).
- destruct(_ && _)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+ injection E as -> ->;exfalso;exact(YK8(fun _=>false) (fun _=>False)ltac:(intros e H;discriminate H)_ No _ _ _ A).
+ pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ _ R E)as(u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_seq;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H).
apply forallb_forall with(x:=k)in Fr;[exact(Ybl _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> _.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ _ R Tail)as(u & last & Path & Target & Slots & Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite(Slots k H);eapply unshadowed;eassumption.
Qed.

Lemma checked_prefix {F} mark keys p target : prefix_target mark keys p=Some target ->
forall(root:prog 64) (start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start target u /\ YAr keys s u /\
evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
intros Q root start s t ret R E;destruct(YgP _ _ _ _ Q _ _ _ _ _ R E)
as(u & last & _ & T & K & Run);exists u,last;auto.
Qed.

Lemma YAU {F} k sh f args q root(start s t:state 64 F)ret :
reached root start(DecCall k sh f args q)s ->
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,
extra.OPT_MMAP(eval s)args=Some vs /\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> _.
assert(Entry:entry_call s f args b ls rt)by(exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|exact Tail].
Qed.
Lemma YES {F} k sh e q root(start s t:state 64 F)ret :
reached root start(Dec k sh e q)s -> evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v last,eval s e=Some v /\ shape_of v=sh /\ reached root start q(set_var k v s) /\
evaluate(q,set_var k v s)=(Some(panSem.Return ret),last).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as -> _.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|exact Body].
Qed.
End QaM.

Module Q4S.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q8D Q51 QaBQ QZ QaF QaJ Qfx QbN.
Import QaUW Qa7.
Import option.
Import Quu Qag Qcv.
Import QaaY Q0L QSS QbmD Qbs9.
Import Qf2 QaOr QnN Qa2E.
Import SourceSemantics Parameters.
Import Qbby QaJ QaF QaX Qaw QhP.
Import Qfb Qat.
Import GasLimit.
Import Qak QaaY.
Definition YVb smaller(a b:word 64) :=
if(if smaller:bool then w2n a <? w2n b else w2n b <? w2n a)then a else b.
Lemma YcSg {F} (smaller:bool) (s:state 64 F)a b :
Ya s(strlit "a")a -> Ya s(strlit "b")b ->
checks s(Yh(if smaller then guestFn_min else guestFn_max)) (fun _=>False) (fun v=>v=ValWord(YVb smaller a b)).
Proof.
intros A B;destruct smaller;unfold Yh,YVb;cbn[guestFn_min guestFn_max body];apply Yaqu,YaMW.
all: try(intros w G nz;apply YaMX;intros v V;change(FLOOKUP(locals s) (strlit "a")=Some v)in V;rewrite A in V;injection V as <-).
all: try(intro G;apply YaMY,YaMX;intros v V;change(FLOOKUP(locals s) (strlit "b")=Some v)in V;rewrite B in V;injection V as <-).
all: cbn[eval]in G;rewrite A,B in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;
match type of G with context[if ?c then _ else _]=>destruct c end;try reflexivity;try discriminate G;injection G as <-;contradiction.
Qed.
Definition YbPw smaller := strlit(if smaller:bool then "min" else "max").
Lemma Ycas smaller : FLOOKUP Yi(YbPw smaller)=
Some([(strlit "a",One);(strlit "b",One)],(Yh(if smaller then guestFn_min else guestFn_max),One)).
Proof. destruct smaller;vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma YbZ9 {F} smaller a b pc ls sh(s t:state 64 F)value :
lookup_code Yi(YbPw smaller) [ValWord a;ValWord b]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) -> value=ValWord(YVb smaller a b).
Proof.
intros L E;unfold lookup_code in L;rewrite Ycas in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in * end.
refine(YcSg smaller entry _ _ _ _ _ _ E).
- change(FLOOKUP(FEMPTY |+ (strlit "a",ValWord a) |+ (strlit "b",ValWord b)) (strlit "a")=Some(ValWord a));rewrite !FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(FEMPTY |+ (strlit "a",ValWord a) |+ (strlit "b",ValWord b)) (strlit "b")=Some(ValWord b));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ya9i smaller a b : w2n(YVb smaller a b)=
(if smaller then N.min else N.max) (w2n a) (w2n b).
Proof. destruct smaller;unfold YVb;[destruct(N.ltb_spec(w2n a) (w2n b))|destruct(N.ltb_spec(w2n b) (w2n a))];lia. Qed.

Definition Yd28 : exp 64 := panLang.Load One(increment(strlit "tx") (n2w 144)).
Lemma YlUQ {F} (s t:state 64 F)limit regular state_gas requested value :
code s=Yi ->
eval s(Ya7(strlit "be")8)=Some(ValWord limit) ->
eval s(Ya7(strlit "bo")0)=Some(ValWord regular) ->
eval s(Ya7(strlit "bo")8)=Some(ValWord state_gas) ->
eval s Yd28=Some(ValWord requested) ->
w2n regular<=w2n limit -> w2n state_gas<=w2n limit ->
evaluate(Yh guestFn_check_transaction,s)=(Some(panSem.Return value),t) ->
N.min 16777216(w2n requested)+w2n regular<=w2n limit /\ w2n requested+w2n state_gas<=w2n limit.
Proof.
intros C Limit Reg State Req ROk SOk E;unfold Yh in E;cbn[guestFn_check_transaction body]in E.
Ltac peel E v V := let u:=fresh "u" in let Body:=fresh "Body" in
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & u & V & Body & _);clear E;rename Body into E.
peel E x X;change(eval s(Ya7(strlit "be")8)=Some x)in X;rewrite Limit in X;injection X as <-.
peel E r R;peel E sg Sgas;peel E blob Bl;peel E gas G.
Ltac gas_difference V key limit H :=
match type of V with eval ?st(Op Sub[Var Local ?var;?ld])=Some ?v=>
assert(Loaded:eval st ld=Some(ValWord key))by exact H;
assert(Block:eval st(Var Local var)=Some(ValWord limit))by(cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
let expr:=fresh in let ex:=fresh in remember ld as expr in Loaded,V;remember(Var Local var:exp 64)as ex in Block,V;cbn[eval extra.OPT_MMAP]in V;rewrite Loaded,Block in V;
change(Some(ValWord(limit-key)%w)=Some v)in V;injection V as <-;clear Loaded Block end.
gas_difference R regular limit Reg;gas_difference Sgas state_gas limit State.
assert(Arg:eval s Yd28=Some gas).
{ unfold Yd28,increment in G|-*;cbn[eval extra.OPT_MMAP set_var set_locals locals]in G|-*;rewrite !FLOOKUP_UPDATE in G;exact G. }
rewrite Req in Arg;injection Arg as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & capped & z & final & Args & Look & Call & Body & _).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
cbn[set_var set_locals code]in Look;rewrite C in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(YbZ9 true(n2w 16777216)requested _ _ _ st z capped Look Call)as -> end.
destruct(YK6 _ _ _ _ _ _ _ Body)as(Regular & Continue).
destruct(YK6 _ _ _ _ _ _ _ Continue)as(Storage & _).
Ltac budget_comparison H := let Bound:=fresh "Bound" in
destruct(YMW _ _ _ H)as(? & ? & Left & Right & Bound);
cbn[eval set_var set_locals locals]in Left,Right;repeat rewrite FLOOKUP_UPDATE in Left,Right;cbn in Left,Right;injection Left as <-;injection Right as <-.
budget_comparison Regular;budget_comparison Storage.
rewrite Ya9i in *.
rewrite word_sub_w2n in * by(apply WORD_LS;assumption).
change(w2n(n2w 16777216:word 64))with 16777216 in *;lia.
Qed.
End Q4S.

Module QbFl.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import Q4S QU QN QT.
Open Scope N_scope.

Fixpoint bindings_named(key:mlstring) (p:prog 64) : list(mlstring * list(exp 64)) :=
match p with
| Seq a b|If _ a b=>bindings_named key a ++ bindings_named key b
| Dec _ _ _ b|While _ b=>bindings_named key b
| panLang.Call(Some(_,Some(_,(_,b))))_ _=>bindings_named key b
| DecCall k _ f es b=>if decide(k=key)then(f,es)::bindings_named key b else bindings_named key b
| _=>[]end.

Definition YgRy : list(exp 64) :=
[Op Sub[Var Local(strlit "used_before_refund");Var Local(strlit "tx_state_gas_nat")];
RField 2(Var Local(strlit "intrinsic"))].






 
Inductive gas_rows {F} : N -> N -> N -> N -> Prop :=
| no_charges : gas_rows 0 0 0 0
| add_charge(s t:state 64 F)before state_gas floor args p ls sh charged gross work regular storage :
Ya s(strlit "used_before_refund")before ->
Ya s(strlit "tx_state_gas_nat")state_gas ->
eval s(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->
extra.OPT_MMAP(eval s)YgRy=Some args ->
lookup_code Yi(strlit "max")args=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord charged)),t) ->
gas_rows gross work regular storage ->
gas_rows(w2n before+gross) ((w2n before-w2n state_gas)+work)
(w2n charged+regular) (w2n state_gas+storage).
End QbFl.

Module QcN.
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
Import QT QN QU Qat Qak QaF Qa7 Qfb QaX Q4S QbFl QaJ QY Qag Qcv.
Open Scope N_scope.

Definition accumulate offset key :=
Store(Yfl(strlit "bo")offset) (Op Add[Ya7(strlit "bo")offset;Var Local key]).
Definition Ydmu tail :=
DecCall(strlit "tx_regular_gas")One(strlit "max")YgRy
(Seq(accumulate 0(strlit "tx_regular_gas"))
(Seq(accumulate 8(strlit "tx_state_gas_nat"))tail)).

Fixpoint find_binding(key:mlstring) (p:prog 64) : option(prog 64) :=
match p with
| DecCall k _ _ _ b=>if decide(k=key)then Some p else find_binding key b
| Dec _ _ _ b | Seq _ b=>find_binding key b
| _=>None end.
Definition YiKy := find_binding(strlit "tx_regular_gas").
Definition charge_tail : prog 64 :=
match YiKy(Yh guestFn_process_transaction)with
| Some(DecCall _ _ _ _(Seq _(Seq _ tail)))=>tail | _=>Skip end.









 
End QcN.

Module Qc2.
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
Import QU Q4S QT QN QJ QcN.
Open Scope N_scope.

Definition loc k : exp 64 := Var Local(strlit k).
Definition sub x y : exp 64 := Op Sub[x;y].
Definition Ycbp tail :=
Dec(strlit "execution_gas")One(sub(loc "gas") (loc "intrinsic_gas"))
(Dec(strlit "regular_budget")One(sub(Const(n2w 16777216)) (RField 0(loc "intrinsic")))
(DecCall(strlit "mgas")One(strlit "min") [loc "regular_budget";loc "execution_gas"]
(Dec(strlit "reservoir")One(sub(loc "execution_gas") (loc "mgas"))tail))).
Definition launch_tail := match find_binding(strlit "mgas") (Yh guestFn_process_transaction)with
| Some(DecCall _ _ _ _(Dec _ _ _ tail))=>tail | _=>Skip end.
Fixpoint declaration_named(key:mlstring) (p:prog 64) : option(prog 64) :=
match p with Dec k _ _ b=>if decide(k=key)then Some p else declaration_named key b
| DecCall _ _ _ _ b|Seq _ b=>declaration_named key b | _=>None end.



Lemma YdGW {F} (s:state 64 F)a b :
Ya s(strlit "a")a -> Ya s(strlit "b")b ->
evaluate(Yh guestFn_min,s)=(Some(panSem.Return(ValWord(YVb true a b))),empty_locals s).
Proof.
intros A B;unfold Yh;cbn[guestFn_min body].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite A,B.
cbn[ValWord word_cmp];rewrite word_lo_w2n;unfold YVb.
destruct(w2n a <? w2n b);cbn;rewrite ?A,?B;reflexivity.
Qed.

Definition YbNW(gas intrinsic regular:word 64) :=
YVb true(n2w 16777216-regular)%w(gas-intrinsic)%w.
Definition Ycf9(gas intrinsic regular:word 64) :=
((gas-intrinsic)-YbNW gas intrinsic regular)%w.



 
Theorem reached_split {F} (s:state 64 F)tail gas intrinsic regular :
code s=Yi -> clock s<>0 -> Ya s(strlit "gas")gas ->
Ya s(strlit "intrinsic_gas")intrinsic ->
eval s(RField 0(loc "intrinsic"))=Some(ValWord regular) ->
exists u,reached(Ycbp tail)s tail u /\
Ya u(strlit "mgas") (YbNW gas intrinsic regular) /\
Ya u(strlit "reservoir") (Ycf9 gas intrinsic regular).
Proof.
intros C Clock G I Reg.
set(exec:=(gas-intrinsic)%w).
set(budget:=(n2w 16777216-regular)%w).
set(s1:=set_var(strlit "execution_gas") (ValWord exec)s).
set(s2:=set_var(strlit "regular_budget") (ValWord budget)s1).
set(ls:=FEMPTY |+ (strlit "a",ValWord budget) |+ (strlit "b",ValWord exec)).
set(entry:=set_locals ls(dec_clock s2)).
set(s3:=set_var(strlit "mgas") (ValWord(YbNW gas intrinsic regular)) (set_locals(locals s2) (empty_locals entry))).
set(s4:=set_var(strlit "reservoir") (ValWord(Ycf9 gas intrinsic regular))s3).
assert(Exec:eval s(sub(loc "gas") (loc "intrinsic_gas"))=Some(ValWord exec))
by(cbn[sub loc eval extra.OPT_MMAP];rewrite G,I;reflexivity).
assert(R:eval s1(RField 0(loc "intrinsic"))=Some(ValWord regular)).
{ unfold loc,s1;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Reg. }
assert(Budget:eval s1(sub(Const(n2w 16777216)) (RField 0(loc "intrinsic")))=Some(ValWord budget)).
{ remember(RField 0(loc "intrinsic"))as e in R|-*;cbn[sub eval extra.OPT_MMAP];rewrite R;reflexivity. }
assert(Args:extra.OPT_MMAP(eval s2) [loc "regular_budget";loc "execution_gas"]=Some[ValWord budget;ValWord exec])
by(unfold s2,s1,loc;cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Call:entry_call s2(strlit "min") [loc "regular_budget";loc "execution_gas"] (Yh guestFn_min)ls One).
{ exists[ValWord budget;ValWord exec];split;[exact Args|];split;[|exact Clock].
unfold lookup_code;change(code s2)with(code s);change(strlit "min")with(YbPw true);rewrite C,(Ycas true);match goal with |-context[bool_decide ?P]=>assert(Yes:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite Yes end;reflexivity. }
assert(Run:evaluate(Yh guestFn_min,entry)=
(Some(panSem.Return(ValWord(YbNW gas intrinsic regular))),empty_locals entry)).
{ apply YdGW;unfold Ya,entry,ls;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Bank:eval s3(sub(loc "execution_gas") (loc "mgas"))=Some(ValWord(Ycf9 gas intrinsic regular)))
by(unfold s3,s2,s1;cbn[sub loc eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
exists s4;split.
- unfold Ycbp;eapply reached_child;[|exact(dec_run _ _ _ tail s3 _ Bank eq_refl)].
eapply reached_child;[|exact(continuation_run _ _ _ _ _ s2 _ ls _ _ _ Call Run eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ _ _ _ s1 _ Budget eq_refl)].
eapply reached_child;[apply reached_root|exact(dec_run _ _ _ _ s _ Exec eq_refl)].
- unfold Ya,s4,s3;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qc2.

Module QbD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QdQ Qav.
Local Opaque evaluate.
Import Qag QmJ QaMD QJw Qdr QgZ.
Import QboA Q75.
Inductive local_info := Typed(sh:shape) | ExactWord(w:word 64) | EitherWord(a b:word 64).
Definition YeAd(i:local_info) (value:v 64) := match i with
| Typed sh=>shape_of value=sh | ExactWord w=>value=ValWord w
| EitherWord a b=>value=ValWord a \/ value=ValWord b end.
Definition YeIL {F} (s:state 64 F) (env:fmap mlstring local_info) :=
forall key i,FLOOKUP env key=Some i -> exists value,FLOOKUP(locals s)key=Some value /\ YeAd i value.
Lemma Yec0 {F} (s t:state 64 F)env key v i : YeIL s env -> YeAd i v ->
YeIL(set_var key v(set_locals(locals s)t)) (env |+ (key,i)).
Proof.
intros Old I k j;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[->|diff];[intros[= <-];eauto|apply Old].
Qed.
Lemma YlEw {F} key sh f args p(s t:state 64 F)out :
evaluate(DecCall key sh f args p,s)=(Some(panSem.Return out),t) ->
exists v(mid last:state 64 F),shape_of v=sh /\ code mid=code s /\
evaluate(p,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return out),last) /\ Yx last=Yx t.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]mid]eqn:B;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[Shape _];apply bool_decide_spec in Shape.
destruct(evaluate(p,_))as[r last]eqn:R;intros[= -> <-];do 3 eexists;split;[exact Shape|split;[exact(evaluate_code_invariant _ _ _ _ B)|split;[exact R|reflexivity]]].
Qed.
Definition YesT {F} (rest:prog 64) (s t:state 64 F)out :=
exists(entry last:state 64 F)access vz mem delta,
code entry=code s /\ (access=n2w 100 \/ access=n2w 3000) /\ Ya entry(strlit "access_cost")access /\
Ya entry(strlit "vz")vz /\ FLOOKUP(locals entry) (strlit "x")=Some(panSem.RStruct[ValWord mem;ValWord delta]) /\
evaluate(YavB rest,entry)=(Some(panSem.Return out),last) /\ Yx last=Yx t.
Definition YaDo {F} (env:fmap mlstring local_info)p rest :=
forall(s t:state 64 F)out,YeIL s env -> evaluate(p,s)=(Some(panSem.Return out),t) -> YesT rest s t out.
Lemma YgK9 {F} (s t u z:state 64 F)rest out :
code u=code s -> Yx t=Yx z -> YesT rest u t out -> YesT rest s z out.
Proof.
intros C Eq(entry & last & a & vz & m & d & Ce & Facts).
exists entry,last,a,vz,m,d;rewrite <-C,<-Eq;auto.
Qed.
Lemma Ykq6 {F} env key sh f args q rest : @YaDo F(env |+ (key,Typed sh))q rest ->
@YaDo F env(DecCall key sh f args q)rest.
Proof.
intros IH s t out M Run;destruct(YlEw _ _ _ _ _ _ _ _ Run)as(v & mid & last & shape & C & Next & Data).
eapply(YgK9 s last _ t rest out);[exact C|exact Data|].
exact(IH _ _ _(Yec0 s mid env key v(Typed sh)M shape)Next).
Qed.
Lemma YgK6 {F} env key sh e q rest i :
(forall(s:state 64 F)v,eval s e=Some v -> shape_of v=sh -> YeAd i v) ->
@YaDo F(env |+ (key,i))q rest -> @YaDo F env(Dec key sh e q)rest.
Proof.
intros info IH s t out M Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]eqn:V;[|discriminate Run].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate Run].
destruct(evaluate(q,_))as[r u]eqn:Next;injection Run as -> <-.
eapply(YgK9 s u _ _ rest out);[reflexivity|reflexivity|].
exact(IH _ _ _(Yec0 s s env key v i M(info s v V(eq_sym Shape)))Next).
Qed.

Lemma Ykri {F} env g tag arg q rest : @YaDo F env q rest ->
@YaDo F env(Seq(If g(Raise tag arg)panLang.Skip)q)rest.
Proof.
intros IH s t out M Run;destruct(YK6 _ _ _ _ _ _ _ Run)as[_ Tail];exact(IH s t out M Tail).
Qed.
Lemma Ykru {F} env key g a b q rest :
FLOOKUP env key=Some(ExactWord a) -> @YaDo F(env |+ (key,EitherWord a b))q rest ->
@YaDo F env(Seq(If g(Assign Local key(panLang.Const b))panLang.Skip)q)rest.
Proof.
intros Known IH s t out M Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[v]| | ]|];try discriminate Run.
destruct(bool_decide _)eqn:Z;cbn[negb]in Run.
- rewrite(evaluate_eqn panLang.Skip)in Run;apply(IH s t out);[|exact Run].
intros k j;rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|diff];[|apply M].
intros[= <-];destruct(M _ _ Known)as(x & K & ->);exists(ValWord a);split;auto;left;reflexivity.
- rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _);try discriminate Run.
exact(IH _ t out(Yec0 s s env key(ValWord b) (EitherWord a b)M(or_intror eq_refl))Run).
Qed.
Lemma Ye4(x:v 64) : shape_of x=One -> exists w,x=ValWord w.
Proof. destruct x as[[w]| | ];cbn[shape_of];try discriminate;intros _;exists w;reflexivity. Qed.
Lemma YKh(x:v 64) : shape_of x=Comb[One;One] -> exists a b,x=panSem.RStruct[ValWord a;ValWord b].
Proof.
destruct x as[w|xs|nm fs];try discriminate;destruct xs as[|a[|b[|c rest]]];try discriminate.
cbn[shape_of list.MAP];intros[= A B];destruct(Ye4 _ A)as[u ->],(Ye4 _ B)as[v ->];eauto.
Qed.
Lemma Ykrh {F} env rest :
FLOOKUP env(strlit "access_cost")=Some(EitherWord(n2w 100) (n2w 3000)) ->
FLOOKUP env(strlit "vz")=Some(Typed One) ->
FLOOKUP env(strlit "x")=Some(Typed(Comb[One;One])) ->
@YaDo F env(YavB rest)rest.
Proof.
intros A V X s t out M Run;destruct(M _ _ A)as(access & L & RA),(M _ _ V)as(vz & K & SV),(M _ _ X)as(pair & P & SP).
destruct(Ye4 _ SV)as[w ->],(YKh _ SP)as(m & d & ->).
destruct RA as[->| ->];[exists s,t,(n2w 100),w,m,d|exists s,t,(n2w 3000),w,m,d];repeat split;auto.
Qed.
Ltac check_fee_path :=
lazymatch goal with
| |- @YaDo _ _(Dec(strlit "transfer_cost")_ _ _)_ =>apply Ykrh;vm_compute;reflexivity
| |- @YaDo _ _(Dec _ _(panLang.Const ?w)_)_=>eapply YgK6 with(i:=ExactWord w);[intros ? ? [= <-]_;reflexivity|check_fee_path]
| |- @YaDo _ _(Dec _ ?sh _ _)_=>eapply YgK6 with(i:=Typed sh);[intros ? ? _ H;exact H|check_fee_path]
| |- @YaDo _ _(DecCall _ _ _ _ _)_=>apply Ykq6;check_fee_path
| |- @YaDo _ _(Seq(If _(Raise _ _)_)_)_=>apply Ykri;check_fee_path
| |- @YaDo _ _(Seq(If _(Assign _ _ _)_)_)_=>apply Ykru with(a:=n2w 100);[vm_compute;reflexivity|check_fee_path]
end.
End QbD.

Module Qrm.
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
Definition log_base_expr : exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].




Lemma Yhxp {F} (s t:state 64 F)a b pc ls sh v :
code s=Yi ->lookup_code(code s) (strlit "add_sat") [ValWord a;b]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\ w2n a<=w2n w.
Proof.
intros C L Run.
assert(Fn:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
eapply Ybkq;[|exact Run];unfold Ya;change(FLOOKUP((FEMPTY |+ (strlit "a",ValWord a)) |+ (strlit "b",b)) (strlit "a")=Some(ValWord a));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YbYb : prog 64 :=
If(Cmp NotEqual(RField 1(Var Local(strlit "dc"))) (Const(n2w 0)))
(Assign Local(strlit "cost") (Const(n2w 18446744073709551615)))
(Call(Some(Some(Local,strlit "cost"),None)) (strlit "add_sat") [Var Local(strlit "cost");RField 0(Var Local(strlit "dc"))]).



Definition YgkT rest :=
DecCall(strlit "cost")One(strlit "add_sat") [log_base_expr;RField 0(Var Local(strlit "x"))]
(Seq YbYb(Seq(Call(Some(None,None)) (strlit "charge_gas") [Var Local(strlit "cost")])rest)).
Definition YeGW:=match Yh guestFn_op_log with
| DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _(Seq _ rest))))))))=>rest
| _=>panLang.Skip end.


Lemma YfBx {F} (s t:state 64 F)ret :
evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
exists ev before,FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) /\
eval s(Ya7(strlit "ev")64)=Some(ValWord before) /\ Yj s ev 64=panSem.Word before.
Proof.
intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & u & Read & _).
change(eval s(Ya7(strlit "ev")64)=Some v)in Read.
destruct(FLOOKUP(globals s) (strlit "ev"))as[[[ev]| | ]|]eqn:G;try solve[cbn[Ya7 Yfl eval extra.OPT_MMAP]in Read;rewrite G in Read;discriminate Read].
exists ev;pose proof(Ydy s _ ev 64 G)as A.
unfold Ya7 in Read;cbn[eval]in Read;rewrite A in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate Read.
destruct(memory s(ev+n2w 64)%w)as[before]eqn:B;exists before;split;[reflexivity|split;[|exact B]].
unfold Ya7;cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite B;reflexivity|contradiction].
Qed.
End Qrm.

Module Qks.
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
Definition YenZ key:=panLang.Load One(QU.increment key(n2w 128)):exp 64.
Lemma Yh0Z {F} (s:state 64 F)key msg :
Ya s key msg ->
eval s(Cmp Lower(Const(n2w 1024)) (YenZ key))=Some(ValWord(n2w 0)) ->
exists depth,Yj s msg 128=panSem.Word depth /\ w2n depth<=1024.
Proof.
intros K G;destruct(YMW _ _ _ G)as(c & depth & [= <-] & Read & Bound).
exists depth;split;[exact(Ym5 _ _ _ _(QU.Ybc s _ _ _ K)Read)|exact Bound].
Qed.


Definition YfX:=match Yh guestFn_start_child with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition YavO :
FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)).
Proof. vm_compute;reflexivity. Qed.
End Qks.

Module Qi3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QbN Qa7S QaPI QaFN QaBQ Q8D QmR Qaix QaY Qf2.
Import QaHN QaK1 Q48 QaGp QaBv QbvH Qaw Qfx.
Import QcE.
Lemma Ya1T {F} dst f args eid key cleanup cleanup_args tail(s t:state 64 F)out :
evaluate(Seq(panLang.Call(Some(Some(Local,dst),Some(eid,(key,YaxY eid key cleanup cleanup_args))))f args)tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z,lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate E.
- destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
match type of E with context[evaluate(YaxY _ _ _ _,?entry)]=>set(handler:=entry)in * end.
destruct(evaluate(YaxY _ _ _ _,handler))as[[r|]u]eqn:H;[injection E as -> ->|].
all:exfalso;eapply YcyC;[exact H|exact I].
Qed.
Lemma YLD {F} key(s t:state 64 F)v :
evaluate(panLang.Return(Var Local key),s)=(Some(panSem.Return v),t) -> t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _);[destruct(_<=?_)|];intros H;try discriminate H;injection H as _ <-;reflexivity. Qed.

Lemma YjKb {F} (s:state 64 F)hp fp sp :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
YcRa s(Yh guestFn__decode_witness_node_mpt)fp.
Proof.
intros M P O v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd & z & _ & T & ->).
destruct(Ya1T _ _ _ _ _ _ _ _ _ _ _ T)as(vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply YLD in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact(YlPh entry hp fp sp M P O _ _ Run)end.
Qed.

Lemma Ydfd {F} (s t:state 64 F)hp fp sp v :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
exists hp',YaL t hp' fp sp /\ YbK hp' fp sp.
Proof.
intros M Ptr Ord E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e & y & _ & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in * end.
destruct(Ya1T _ _ _ _ _ _ _ _ _ _ _ T)as(vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct(YjKb entry hp fp sp M Ptr Ord _ _ Run)
as(hp' & sp' & Pp & Op)end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros a b w H;destruct(YbI _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct(Ydl _ _ _ _ _ NoR Tail)as(released & Rel & Finish).
destruct(YbI _ _ _ _ _ Rel I)as(args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as <-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YP _ _ _ _ Run M))in Look.
destruct(Yas6 _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YLD in Finish;subst endst.
exists hp';split.
- change(YaL done0 hp' fp sp);destruct Pp as(H & P & _);unfold YaL;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- destruct Op as(Base & Limit & _ & _ & _ & Ah & _);destruct Ord as(_ & _ & Low & Order & Hi & _ & Af & As).
destruct Pp as(_ & _);unfold YbK in *;repeat split;assumption || tauto.
Qed.
End Qi3.

Module QAz.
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
Definition YawQ:=match Yh guestFn_child_message with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Fixpoint after_stores(n:nat) (p:prog 64) :=match n,p with S k,Seq(Store _ _)q=>after_stores k q|_,_=>p end.
Definition YbXJ:=after_stores 13 YawQ.
Definition message_slot off:=QU.increment(strlit "m") (n2w off).
Definition Yfat:=match YbXJ with Seq _(Seq _(Dec _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition Ycwu(m addr:word 64) (offsets:list N):=
forall k,List.In k offsets -> addr<>(m+n2w k)%w.

Lemma local_store_frame {F} (s t:state 64 F)m key val off :
Ya s(strlit "m")m -> Ya s key val ->
evaluate(Store(message_slot off) (Var Local key),s)=(None,t) ->
locals t=locals s /\ Yj t m off=panSem.Word val /\
forall a,a<>(m+n2w off)%w -> memory t a=memory s a.
Proof.
intros M V E;destruct(Ybi _ _ _ _ E)as(Loc & _).
split;[exact Loc|];exact(proj2(YbE s t(message_slot off) (Var Local key)_ val(Ybc s _ _ _ M)V E)).
Qed.
Lemma Ylks {F} (s t:state 64 F)m stat disable ret :
Ya s(strlit "m")m -> Ya s(strlit "stat")stat -> Ya s(strlit "disable_pre")disable ->
evaluate(Yfat,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\ forall a,Ycwu m a[144;152;160;168] -> memory t a=memory s a.
Proof.
intros M S D E.
destruct(YcM _ _ _ _ _ _ E)as(u & Put & Tail).
destruct(local_store_frame _ _ _ _ _ 144 M S Put)as(Lu & _ & U).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Put1 & Tail1).
assert(Mu:Ya u(strlit "m")m)by(unfold Ya;rewrite Lu;exact M).
pose proof(YbpH _ _ _ _ _(Ybc u _ _(n2w 152)Mu)Put1)as V.
destruct(Ybi _ _ _ _ Put1)as(Lv & _).
destruct(YcM _ _ _ _ _ _ Tail1)as(w & Put2 & Tail2).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact Mu).
pose proof(YbpH _ _ _ _ _(Ybc v _ _(n2w 160)Mv)Put2)as W.
destruct(Ybi _ _ _ _ Put2)as(Lw & _).
destruct(YcM _ _ _ _ _ _ Tail2)as(z & Put3 & End).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Dw:Ya w(strlit "disable_pre")disable)by(unfold Ya;rewrite Lw,Lv,Lu;exact D).
destruct(local_store_frame _ _ _ _ _ 168 Mw Dw Put3)as(Lz & _ & Z).
pose proof(Yuw _ _ _ _ End)as R;change(FLOOKUP(locals z) (strlit "m")=Some ret)in R;rewrite Lz,Mw in R;injection R as <-.
apply YLD in End;subst t;split;[reflexivity|];intros a P.
change(memory z a=memory s a);rewrite Z,W,V,U by(apply P;cbn;auto);reflexivity.
Qed.
Lemma YdrC {F} (s t:state 64 F)m parent transfer static disable ret :
Ya s(strlit "m")m -> Ya s(strlit "pm")parent ->
Ya s(strlit "transfer")transfer -> Ya s(strlit "is_static")static ->
Ya s(strlit "disable_pre")disable ->
evaluate(YbXJ,s)=(Some(panSem.Return ret),t) ->
exists d,Yj s parent 128=panSem.Word d /\ ret=ValWord m /\
Yj t m 128=panSem.Word(d+n2w 1)%w /\Yj t m 136=panSem.Word transfer /\
forall a,Ycwu m a[128;136;144;152;160;168] -> memory t a=memory s a.
Proof.
intros M P T S D E.
destruct(YcM _ _ _ _ _ _ E)as(u & Write & Tail).
destruct(Yuk _ _ _ _ Write)as(val & V).
destruct(YDM _ _ _ _ V)as(d & one & Read & [= <-] & ->).
pose proof(Ym5 _ _ _ _(Ybc s _ _(n2w 128)P)Read)as Old.
destruct(YbE _ _ _ _ _ _(Ybc s _ _(n2w 128)M)V Write)as(_ & New & Other).
destruct(Ybi _ _ _ _ Write)as(Lu & _).
assert(Mu:Ya u(strlit "m")m)by(unfold Ya;rewrite Lu;exact M).
assert(Tu:Ya u(strlit "transfer")transfer)by(unfold Ya;rewrite Lu;exact T).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Put & Tail1).
destruct(local_store_frame _ _ _ _ _ 136 Mu Tu Put)as(Lv & Sent & Vfr).
destruct(returned_decl _ _ _ _ _ _ _ Tail1)as(st & last & Init & Body & ->).
change(FLOOKUP(locals v) (strlit "is_static")=Some st)in Init;rewrite Lv,Lu,S in Init;injection Init as <-.
set(entry:=set_var(strlit "stat") (ValWord static)v)in *.
assert(Me:Ya entry(strlit "m")m /\ Ya entry(strlit "stat")static /\ Ya entry(strlit "disable_pre")disable)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lv,Lu;repeat split;assumption || reflexivity).
destruct Me as(Me & Se & De).
assert(Result:exists k(z:state 64 F),Ya z(strlit "m")m /\ Ya z(strlit "stat")k /\ Ya z(strlit "disable_pre")disable /\ memory z=memory v /\ evaluate(Yfat,z)=(Some(panSem.Return ret),last)).
{ rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
destruct(eval entry _)as[[[flag]| | ]|]in Body;try discriminate Body;destruct(negb _)in Body.
- rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body eval]in Body;destruct(is_valid_value _ _ _ _)in Body;[|discriminate Body].
exists(n2w 1),(set_var(strlit "stat") (ValWord(n2w 1))entry);repeat split;try exact Body;try reflexivity;
unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Body;exists static,entry;repeat split;assumption || reflexivity. }
destruct Result as(k & z & Mz & Kz & Dz & Mem & B).
destruct(Ylks _ _ _ _ _ _ Mz Kz Dz B)as(Ret & Frame).
exists d;split;[exact Old|split;[exact Ret|]];
split.
- change(memory last(m+n2w 128)%w=panSem.Word(d+n2w 1)%w);rewrite Frame,Mem,Vfr;[exact New|frame_offsets|intros i[<-|[<-|[<-|[<-|[]]]]];frame_offsets].
- split;[|intros a Free].
+ change(memory last(m+n2w 136)%w=panSem.Word transfer);rewrite Frame,Mem;[exact Sent|intros i In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets].
+ change(memory last a=memory s a);rewrite Frame,Mem,Vfr,Other;try reflexivity;try(apply Free;cbn;auto 8).
intros i InTail;apply Free;right;right;exact InTail.
Qed.
Lemma Yen1 {F} (s t:state 64 F)m parent transfer static disable ret :
Ya s(strlit "m")m -> Ya s(strlit "pm")parent ->
Ya s(strlit "transfer")transfer -> Ya s(strlit "is_static")static ->
Ya s(strlit "disable_pre")disable ->
evaluate(YbXJ,s)=(Some(panSem.Return ret),t) ->
exists d,Yj s parent 128=panSem.Word d /\ ret=ValWord m /\
Yj t m 128=panSem.Word(d+n2w 1)%w /\
forall a,Ycwu m a[128;136;144;152;160;168] -> memory t a=memory s a.
Proof.
intros M P T S D E;destruct(YdrC s t m parent transfer static disable ret M P T S D E)
as(d & Old & Ret & Depth & _ & Rest);exists d;auto.
Qed.
End QAz.

Module Qa8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qc2 QAz QY Qa7 QU Qak QJ QaJ.
Open Scope N_scope.
Definition Yf2x:=map strlit["mgas";"reservoir"].
Definition Yfaf(p:prog 64) :=
match p with Seq(Store(Op Add[Var Local base;Const off]) (Var Local k))_ =>
bool_decide(base=strlit "m") && (w2n off=?40) && bool_decide(k=strlit "mgas")
| _=>false end.
Definition YgYG tail := Seq(Store(message_slot 40) (loc "mgas"))
(Seq(Store(message_slot 48) (loc "reservoir"))tail).
Definition Yatp := match prefix_target Yfaf Yf2x launch_tail with
|Some(Seq _(Seq _ tail))=>tail | _=>Skip end.



Lemma Yjwe {F} (s:state 64 F)key off rhs t :
evaluate(Store(increment key off)rhs,s)=(None,t) ->
exists m,Ya s key m.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body increment eval extra.OPT_MMAP].
destruct(FLOOKUP(locals s)key)as[[[m]|vs|tag vs]|]eqn:V;try discriminate.
intros;exists m;exact V.
Qed.

Example launch_to_stores_with_gas:prefix_target Yfaf(Yf2x++[strlit "gas"])launch_tail=Some(YgYG Yatp).
Proof. reflexivity. Qed.
Theorem YkUe {F} root(start s t:state 64 F)reg bank ret :
reached root start launch_tail s -> Ya s(strlit "mgas")reg ->
Ya s(strlit "reservoir")bank ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)m,reached root start Yatp u /\
FLOOKUP(locals u)(strlit "gas")=FLOOKUP(locals s)(strlit "gas") /\
Ya u(strlit "m")m /\ Yj u m 40=panSem.Word reg /\
Yj u m 48=panSem.Word bank /\ evaluate(Yatp,u)=(Some(panSem.Return ret),last).
Proof.
intros R Reg Bank E;destruct(checked_prefix _ _ _ _ launch_to_stores_with_gas _ _ _ _ _ R E)
as(v & last & Reach & Slots & Run).
destruct(YcM _ _ _ _ _ _ Run)as(x & First & More).
destruct(YcM _ _ _ _ _ _ More)as(u & Second & End).
destruct(Yjwe _ _ _ _ _ First)as(m & M).
assert(G:Ya v(strlit "mgas")reg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Reg).
assert(B:Ya v(strlit "reservoir")bank)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Bank).
destruct(local_store_frame _ _ _ _ _ _ M G First)as(L & Gas & _).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite L;exact M).
assert(Bx:Ya x(strlit "reservoir")bank)by(unfold Ya;rewrite L;exact B).
destruct(local_store_frame _ _ _ _ _ _ Mx Bx Second)as(L' & Reservoir & Other).
assert(D:(m+n2w 40)%w<>(m+n2w 48)%w)by(intro Eq;apply(proj1(Ydg m 40 48 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate).
exists u,last,m;split.
- eapply reached_child;[eapply reached_child;[exact Reach|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)].
- split;[rewrite L',L;exact(Slots _(or_intror(or_intror(or_introl eq_refl))))|].
split;[unfold Ya;rewrite L';exact Mx|];split;[unfold Yj;rewrite Other by exact D;exact Gas|auto].
Qed.
Theorem YkUf {F} root(start s t:state 64 F)reg bank ret :
reached root start launch_tail s -> Ya s(strlit "mgas")reg ->
Ya s(strlit "reservoir")bank ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)m,reached root start Yatp u /\
Ya u(strlit "m")m /\ Yj u m 40=panSem.Word reg /\
Yj u m 48=panSem.Word bank /\ evaluate(Yatp,u)=(Some(panSem.Return ret),last).
Proof.
intros R G B E;destruct(YkUe _ _ _ _ _ _ _ R G B E)
as(u & last & m & Site & _ & Ptr & Reg & Bank & End_).
exists u,last,m;auto.
Qed.

Import Qat QcN QN QT.
Definition Yov(p:prog 64) :=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "process_message_call") | _=>false end.
Definition Yex := match find_binding(strlit "out")Yatp with
|Some(DecCall _ _ _ _ tail)=>tail | _=>Skip end.
Definition Ydd := DecCall(strlit "out")One(strlit "process_message_call")
[loc "m"]Yex.
Example constructed_message_call :
prefix_target Yov[strlit "m"]Yatp=Some Ydd.
Proof. reflexivity. Qed.
Lemma YlG {F} root(s:state 64 F)p t : reached root s p t -> code t=code s.
Proof.
intros R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
first[eapply evaluate_code_invariant;eassumption|
match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact(evaluate_code_invariant _ _ _ _ E)end].
Qed.
Theorem YlU9 {F} (s t:state 64 F)reg bank ret :
code s=Yi -> Ya s(strlit "mgas")reg -> Ya s(strlit "reservoir")bank ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists(funded caller entry done_:state 64 F)m out,
reached launch_tail s Yatp funded /\
Yj funded m 40=panSem.Word reg /\ Yj funded m 48=panSem.Word bank /\
reached Yatp funded Ydd caller /\
Ya caller(strlit "m")m /\ Ya entry(strlit "msg")m /\
memory entry=memory caller /\
evaluate(Yh guestFn_process_message_call,entry)=(Some(panSem.Return out),done_).
Proof.
Local Opaque launch_tail Yatp Ydd Yi.
intros C G B Run.
destruct(YkUf _ _ _ _ _ _ _(reached_root _ s)G B Run)
as(funded & last & m & R & M & Gas & Bank & More).
destruct(checked_prefix _ _ _ _ constructed_message_call _ _ _ _ _(reached_root _ funded)More)
as(caller & last' & Reach & Slots & Bind).
assert(Mc:Ya caller(strlit "m")m)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact M).
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs & pc & ls & sh & out & z & rest & Args & L & Call & _).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Mc in Args;injection Args as <-.
rewrite(YlG _ _ _ _ Reach),(YlG _ _ _ _ R),C in L.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Yh guestFn_process_message_call,One)))
by(vm_compute;reflexivity).
Local Opaque guestFn_process_message_call Yh evaluate.
unfold lookup_code in L. rewrite Fn in L. destruct(_ && _)%bool in L;[|discriminate L]. injection L as <- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>exists funded,caller,st,z,m,out end.
split;[exact R|];split;[exact Gas|];split;[exact Bank|];split;[exact Reach|];split;[exact Mc|].
split;[reflexivity|split;[reflexivity|exact Call]].
Qed.
End Qa8.

Module Q7h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhj Qc2 QU Q4S QN Qag Qcv QoF QbP.
Open Scope N_scope.

Lemma YcEW {F} : @Y8A F(strlit "validate_transaction").
Proof.
set(env:=fold_left YaJG(map strlit["u256_fits_word";"validate_transaction"])Yb1J).
assert(Base:@read_env F Yb1J)by
(exact(YoB YaJG(@read_env F) (@Ya7O F)_ _(@YgZ F))).
assert(Env:@read_env F env)by
(exact(YoB YaJG(@read_env F) (@Ya7O F)_ _ Base)).
apply Env;vm_compute;reflexivity.
Qed.






Import QY.
End Q7h.

Module Qaf.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Section Effects.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Definition YbMp p := forall s t r,reached root start p s ->
evaluate(p,s)=(r,t) -> memory t addr=memory s addr.
Definition cell_calls allow := forall f(vs:list(panSem.v 64))p ls rt,allow f=true ->
lookup_code Yi f vs=Some(p,(ls,rt)) -> YbMp p.
Hypothesis Code:code start=Yi.
Lemma YN p s:reached root start p s -> code s=Yi.
Proof.
intros R;induction R;[exact Code|];rewrite <-IHR;destruct H;try reflexivity;
first[eapply evaluate_code_invariant;eassumption|
match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact(evaluate_code_invariant _ _ _ _ E)end].
Qed.
Lemma cell_loop g b:YbMp b -> YbMp(While g b).
Proof.
intros Body s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B.
pose proof(Body _ _ _(reached_child _ _ _ _ _ _ R(while_body_run _ _ _ _ G Nz C))B)as D.
pose proof(evaluate_clock _ _ _ _ B)as L;change(clock u<=clock s-1)in L.
destruct o as[[]|];try solve[injection E as <- <-;exact D].
all:refine(eq_trans(IH(clock u)ltac:(lia)u eq_refl t r _ E)D);eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Fixpoint effect_body(special:prog 64->bool) (writes:exp 64->exp 64->bool) (allow:mlstring->bool) (p:prog 64) :=
if special p then true else match p with
| Skip|Assign _ _ _|Primitive _ _ _|Raise _ _|panLang.Return _=>true
| Store a e=>writes a e
| Seq a b|If _ a b=>effect_body special writes allow a && effect_body special writes allow b
| While _ b|Dec _ _ _ b=>effect_body special writes allow b
| Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f
| DecCall _ _ f _ b=>allow f && effect_body special writes allow b
| _=>false end.
Lemma YhZA special writes allow:cell_calls allow ->
(forall p,special p=true -> YbMp p) ->
(forall a e,writes a e=true -> YbMp(Store a e)) ->
forall p,effect_body special writes allow p=true -> YbMp p.
Proof.
intros Env Special Stores p;induction p;cbn[effect_body];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;
try solve[apply cell_loop,IHp,Q|exact(Stores _ _ Q)].
all:intros st t r R E;pose proof(YN _ _ R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct(eval st e)as[v|]eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V S))B).
- destruct v;destruct(eval st e);try destruct(is_valid_value _ _ _ _);injection E as <- <-;reflexivity.
- destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o u]eqn:L.
pose proof(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))L)as D.
destruct o;[injection E as <- <-;exact D|];rewrite(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))E);exact D.
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ p1 p2 _ _ G))as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E)|exact(IHp2 B _ _ _ BR E)].
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
all:destruct(clock st=?0)eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:B.
all:pose proof(Env _ _ _ _ _ Q L _ _ _(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Entry))B)as D.
all:destruct o as[[]|];try solve[injection E as <- <-;exact D].
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as <- <-;exact D.
- apply Bool.andb_true_iff in Q as[A B].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0)eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:Run.
pose proof(Env _ _ _ _ _ A L _ _ _(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Entry))Run)as D.
destruct o as[[]|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as <- <-.
exact(eq_trans(IHp B _ _ _(reached_child _ _ _ _ _ _ R(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T))Body)D).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as <- <-;reflexivity];destruct(_ && _)%bool;injection E as <- <-;reflexivity.
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;reflexivity.
Qed.
Definition cell_body:=effect_body(fun _=>false).




End Effects.

Import QaM.
Fixpoint checked_to_mark(mark:prog 64->bool)allow(p:prog 64) :=
if mark p then true else match p with
| Seq a b=>arithmetic_body allow a && checked_to_mark mark allow b
| Dec _ _ _ b=>checked_to_mark mark allow b
| DecCall _ _ f _ b=>allow f && checked_to_mark mark allow b
| _=>false end.
End Qaf.

Module QpY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QT Qkp.
Open Scope N_scope.

Definition Yb17 {F} (p:prog 64) := forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) -> memory t=memory s.
Lemma Yk7U {F} a b : @Yb17 F a -> @Yb17 F b -> @Yb17 F(Seq a b).
Proof.
intros A B s t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[o u]eqn:First;destruct o;[injection E as <- <-;exact(A _ _ _ First)|].
rewrite(B _ _ _ E);exact(A _ _ _ First).
Qed.
Lemma YcBk {F} k a e : @Yb17 F(ShMemStore k a e).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[x]| | ]|],(eval s e)as[[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try solve[injection E as <- <-;reflexivity]end;
destruct(ffi.call_FFI _ _ _ _);injection E as <- <-;reflexivity.
Qed.
Lemma YcGc {F} f a b c : @Yb17 F(ExtCall f a b c(panLang.Const(n2w 0))).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[x]| | ]|],(eval s b)as[[[y]| | ]|],(eval s c)as[[[z]| | ]|];try solve[injection E as <- <-;reflexivity].
change(w2n(n2w 0:word 64))with 0 in E.
cbn[eval ValWord]in E.
match type of E with context[match ?read with Some _=>_ | None=>_ end]=>destruct read as[data|]end;try solve[injection E as <- <-;reflexivity].
change(w2n(n2w 0:word 64))with 0 in E.
change(misc.read_bytearray z 0(mem_load_byte(memory s) (memaddrs s) (be s)))with(Some([]:list word8))in E.
cbn iota in E;destruct(ffi.call_FFI(ffi s) (ffi.ExtCall f)data[])as[next bytes|out]eqn:Call.
all:try solve[injection E as <- <-;reflexivity].
pose proof(stack_removeProof.call_FFI_LENGTH _ _ _ _ _ _ Call)as Size.
destruct bytes;[injection E as <- <-;reflexivity|cbn[list.LENGTH]in Size;lia].
Qed.
Theorem YcEd {F}:@Yb17 F(Yh guestFn_trap_with).
Proof.
unfold Yh;cbn[guestFn_trap_with body];repeat apply Yk7U;
try apply YcBk;try apply YcGc.
intros s t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(finite_map.FLOOKUP _ _);try solve[injection E as <- <-;reflexivity];destruct(eval s(Var Local(strlit "code")));try solve[injection E as <- <-;reflexivity];destruct(_ && _)%bool;injection E as <- <-;reflexivity.
Qed.
End QpY.
