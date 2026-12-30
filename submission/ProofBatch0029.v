From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0013 ProofBatch0006 ProofBatch0018 ProofBatch0007 ProofBatch0002 ProofBatch0012 ProofBatch0001 ProofBatch0021 ProofBatch0028 ProofBatch0025 ProofBatch0004 ProofBatch0014 ProofBatch0009 ProofBatch0005 ProofBatch0022 ProofBatch0010 ProofBatch0008 ProofBatch0011 ProofBatch0026 ProofBatch0023 ProofBatch0024.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module Qa7g.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS.
Definition access_layout {F} (t:state 64 F) (initial fp sp p count:word 64) :=exists next,YaK t next fp sp/\Ybz next fp sp/\w2n initial<=w2n p<=w2n next/\
forall j,w2n j<w2n count ->w2n p<=w2n(Yle p j) /\w2n(Yle p j)+8<=w2n next.
Lemma YbBq {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp,mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->exists next,YaK t next fp sp/\Ybz next fp sp/\w2n hp<=w2n next.
Proof.
induction 1;intros hp fp sp M Ptr O;[exists hp;split;[exact Ptr|split;[exact O|lia]]|].
destruct(YbBa(dec_clock s)u hp fp sp M Ptr O H)as(q&Q&Ok&Grow).
destruct(IHdecoded_rows q fp sp(YQ _(dec_clock s)_ _ H M)Q Ok)as(last&End&Good&G).
exists last;split;[assumption|split;[assumption|lia]].
Qed.
Import QaP.
Theorem YbBr {F} (s t:state 64 F)ret hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(YbB3,s)=(Some(panSem.Return ret),t) ->
(forall frame,owned_below frame hp ->holds frame(memory s) ->holds frame(memory t)) /\
exists p count ws,ret=panSem.RStruct[ValWord p;ValWord count] /\
list.LENGTH ws=w2n count/\ slots ws<=92274688/\ stored_widths(memory t)p 0 ws/\access_layout t hp fp sp p count.
Proof.
intros M P0 O0 E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&slices&mid&last&A&L&Call&Body& ->).
assert(Fn:FLOOKUP Yh YbAz=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbBF(set_locals ls(dec_clock s))mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord& (_&_&SlicesLow) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(C:code bound=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(args&pc' &ls' &sh&array&allocated&last' &Args&Look&Alloc&Tail& ->).
change(OPT_MMAP(eval bound)[Panop Mul[YE3;Const(n2w 24)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;destruct(eval bound YE3)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as<-.
assert(Eq:eval bound YE3=Some(ValWord n))by(unfold bound,YE3;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as<-.
rewrite C in Look;set(p:=Yab hp(n2w(w2n count*16)))in*.
destruct(YzZ _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> &Room&Ptr&Ok&AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_& [= <-] &B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq access_loop Y5j,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@YaMh F(fun _=>False)access_loop)by(intros st fin val Q;exact(Yun access_loop eq_refl _ _ _ Q)).
destruct(Ydv access_loop Y5j entry end_ ret No B)as(finish&Loop&Done).
assert(P:Ya entry(strlit "recs")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(Yab p(count*n2w 24)%w))by(split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound)by exact(YQ _(set_locals ls(dec_clock s))_ _ Call M).
assert(Map:mapped entry)by exact(YQ _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YE3=Some(ValWord count))by(unfold YE3 in*;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(YbB2 entry finish _ _ _ Map P I Hp count Ne(N.le_0_l _)Loop)as(ws&q&Rows& (_&Cap) &Paid&Length).
assert(Pf:Ya finish(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybi(strlit "recs")access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish YE3=Some(ValWord count)).
{ unfold YE3 in*;cbn[eval]in Cnt|- *;rewrite(QaO.Ybi(strlit "lst")access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
pose proof(Yt3 _ _ _ _ Done)as V;cbn[Y5j eval OPT_MMAP]in V;fold(eval finish YE3)in V;rewrite Pf,Nf in V;injection V as<-.
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room.
assert(Exact:forall j,w2n j<w2n count ->w2n(Yle p j)=w2n p+w2n j*24+16).
{ intros j J;pose proof(w2n_lt(Yab p(count*n2w 24)%w))as Max.
assert(Idx:w2n(j*n2w 24)%w=w2n j*24)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n j*24<dimword 64);lia).
pose proof(Yq(j*n2w 24)%w 16 ltac:(rewrite Idx;lia))as Offset.
unfold Yle,word_add at 1;rewrite w2n_n2w;fold((j*n2w 24+n2w 16)%w:word 64).
rewrite N.mod_small by(rewrite Offset,Idx;lia);rewrite Offset,Idx;lia. }
assert(Region:forall j,w2n j<w2n count ->w2n(Yle p j)+8<=w2n(Yab p(count*n2w 24)%w))by(intros j J;rewrite Exact by assumption;lia).
pose proof(proj1(YbBb _ _ _ _ _ Rows _ _ _ _ Map P I Ptr Ok ltac:(rewrite Length;apply N.le_refl)Bnd Region))as Stored.
destruct(YbBq _ _ _ _ _ Rows _ _ _ Map Ptr Ok)as(last&Final&Ordered&Grow).
assert(Mem:Yy end_=Yy finish).
{ rewrite evaluate_eqn in Done;cbn[Y5j evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_<=? _)in Done;[injection Done as _<-;reflexivity|discriminate Done]. }
split.
{ intros frame Below;apply(YbBp frame hp);[|exact Below].
intros a Low;change(memory end_ a=memory s a);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite(YbBd _ _ _ _ _ Rows _ _ _(w2n count)Map P I Ptr Ok ltac:(rewrite Length;lia)Room a ltac:(lia)).
change(memory allocated a=memory s a);rewrite AllocMem;apply SlicesLow;lia. }
exists p,count,ws;split;[reflexivity|split;[exact Length|split;[change(w2n q<=2952790016)in Cap;lia|split;[change(stored_widths(memory end_)p 0 ws);rewrite(f_equal fst Mem:memory end_=memory finish);exact Stored|]]]].
exists last;split;[change(YaK end_ last fp sp);unfold YaK;rewrite(f_equal snd Mem:globals end_=globals finish);exact Final|].
split;[exact Ordered|split;[lia|intros j J;specialize(Region j J);rewrite(Exact _ J)in*;lia]].
Qed.
Theorem YbBs {F} (s t:state 64 F)ret hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(YbB3,s)=(Some(panSem.Return ret),t) ->exists p count ws,ret=panSem.RStruct[ValWord p;ValWord count] /\
list.LENGTH ws=w2n count/\ slots ws<=92274688/\ stored_widths(memory t)p 0 ws/\access_layout t hp fp sp p count.
Proof. intros M P O E;exact(proj2(YbBr _ _ _ _ _ _ M P O E)). Qed.
Lemma YbBt m m' p limit idx observed:counted_rows m' p limit idx observed ->forall ws,stored_widths m p idx ws ->idx+list.LENGTH ws=limit ->
(forall j,idx<=j<limit ->m'(Yle p(n2w j))=m(Yle p(n2w j))) ->ws=observed.
Proof.
induction 1;intros widths Stored Len Same;destruct widths as[|x xs];cbn[list.LENGTH]in Len.
- reflexivity.
- lia.
- lia.
- destruct Stored as((v&Cell& <-) &Tail).
rewrite(Same j ltac:(lia)),Cell in H1;injection H1 as<-.
f_equal;apply IHcounted_rows;[exact Tail|lia|intros;apply Same;lia].
Qed.
Import Qa7b.
End Qa7g.
Module Qa7h.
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
Import Qa7W QcX Qdf Q9q QcV QaG QY QhK QaB QcJ Qaw Qg5 Qh0 Qbf QQ Qir QaC QbJ Qa0 Qbp Qcf Qay Qah QcD Qa7d.
Local Lemma YbBu {F}: @read_env F(grant(strlit "bswap64")no_reads).
Proof.
apply Ya8j;[apply Yhb|].
eapply(Ya8i no_reads _[(strlit "x",One)] (Yi guestFn_bswap64)One);
[vm_compute;reflexivity|apply Yhb|reflexivity].
Qed.
Lemma YbBv {F}: @Y11 F(strlit "u256_from_be").
Proof.
eapply(Ya8i(grant(strlit "bswap64")no_reads)_[(strlit "p",One);(strlit "n",One)]
(Yi guestFn_u256_from_be) (Comb[One;One;One;One]));
[vm_compute;reflexivity|apply YbBu|vm_compute;reflexivity].
Qed.
Lemma YbBw {F} (s t:state 64 F)fn es ret:
@Y11 F fn ->code s=Yh ->evaluate(panLang.Call None fn es,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
intros Pure C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Call;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as _<-.
rewrite C in L;exact(Pure _ _ _ _ L(set_locals ls(dec_clock s))u _ C Call).
Qed.
Theorem YbBx {F} (s t:state 64 F)out:code s=Yh ->evaluate(Yi guestFn_tx_scalar_u256,s)=(Some(panSem.Return out),t) ->Yy t=Yy s.
Proof.
intros C E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&L&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "tx_scalar_item")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(Yi guestFn_tx_scalar_item,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(YMm _ _ _ _ _ _ _ Body)as(_&Tail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in*end.
pose proof(YbBw start u _ _ _ YbBv(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as Finish.
exact(eq_trans Finish(YbB9(set_locals ls(dec_clock s))z _ C Call)).
Qed.
End Qa7h.
Module Qa7i.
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
Import Qa7W QcX Qdf Q9q QcV QaG QY QhK QaB QcJ Qaw Qg5 Qh0 Qbf QQ Qir QaC QbJ Qa0 Qbp Qcf Qay Qah QcD Qa7d Qa7h Qa7f QbX Qa5.
Definition YbBy es:prog 64:=Call(Some(Some(Local,strlit "v"),None))(strlit "tx_scalar_u256")es.
Definition YbBz off:prog 64:=Store(YbBe off)(Var Local(strlit "v")).
Lemma YbC0 {F} es(s t:state 64 F)tx:code s=Yh ->Ya s(strlit "tx")tx ->evaluate(YbBy es,s)=(None,t) ->Ya t(strlit "tx")tx/\ Yy t=Yy s/\
exists v,eval t(Var Local(strlit "v"))=Some v/\ list.LENGTH(flatten v)=4.
Proof.
intros C Tx E;unfold YbBy in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(bool_decide(shape_of v=sh))eqn:Sh;cbn in E;[|discriminate E].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|discriminate E];injection E as<-.
assert(D:FLOOKUP Yh(strlit "tx_scalar_u256")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(Yi guestFn_tx_scalar_u256,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
apply bool_decide_spec in Sh.
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx|].
split;[exact(YbBx(set_locals ls(dec_clock s))u v C Run)|].
exists v;split;[cbn[eval set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite length_flatten_eq_size_of_shape,Sh;[reflexivity|rewrite Sh;reflexivity].
Qed.
Lemma YbC1 tx off ws cell:
(forall d,off<=d<off+8*list.LENGTH ws ->cell<>(tx+n2w d)%w) ->misses_words cell(tx+n2w off)%w ws.
Proof.
revert off;induction ws as[|w ws IH];intros off Outside;cbn[misses_words];[exact Logic.I|].
cbn[list.LENGTH]in Outside;split.
- first[apply Outside;lia|intro Eq;apply(Outside off ltac:(lia));symmetry;exact Eq].
- change(misses_words cell((tx+n2w off)+n2w 8)%w ws).
rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply IH;intros;apply Outside;lia.
Qed.
Lemma YbC2 {F} es off tail(s t:state 64 F)tx ret cell:
(forall d,off<=d<off+32 ->cell<>(tx+n2w d)%w) ->code s=Yh ->Ya s(strlit "tx")tx ->evaluate(Seq(YbBy es)(Seq(YbBz off)tail),s)=(Some(panSem.Return ret),t) ->exists u,code u=Yh/\Ya u(strlit "tx")tx/\memory u cell=memory s cell/\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Outside C Tx E;destruct(YaD(YbBy es)_ _ _ _ eq_refl E)as(a&Call&Rest).
destruct(YaD(YbBz off)_ _ _ _ eq_refl Rest)as(u&Put&Tail).
destruct(YbC0 _ _ _ _ C Tx Call)as(Ta&MG&val&V&Len).
exists u;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Call);exact C|].
split;[unfold Ya;rewrite(QaO.Ybi(strlit "tx") (YbBz off)eq_refl _ _ _ Put Logic.I);exact Ta|].
split;[|exact Tail].
unfold YbBz,YbBe in Put;rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put;rewrite(Ybe _ _ _ _ Ta),V in Put.
cbn[ValWord]in Put;destruct(mem_stores(tx+n2w off)%w(flatten val) (memaddrs a) (memory a))as[m|]eqn:Write;[injection Put as<-|discriminate Put].
unfold Yj;cbn[set_memory memory];rewrite(YCn _ _ _ _ _ _(YbC1 tx off(flatten val)cell ltac:(rewrite Len;exact Outside))Write).
exact(f_equal(fun mg=>fst mg cell)MG).
Qed.
Definition YbC3 i:exp 64:=match i with|0=>Var Local(strlit "k")|_=>increment(strlit "k")(n2w i)end.
Definition YbC4 i off tail:=Seq(YbBy[Var Local(strlit "arr");YbC3 i;Const(n2w 32)])
(Seq(YbBz off)tail).
Theorem YbC5 {F} (s t:state 64 F)tx ret cell:
(forall d,288<=d<384 ->cell<>(tx+n2w d)%w) ->code s=Yh ->Ya s(strlit "tx")tx ->evaluate(YbBl,s)=(Some(panSem.Return ret),t) ->ret=ValWord tx/\ memory t cell=memory s cell.
Proof.
intros Outside C Tx E.
change(evaluate(YbC4 0 288(YbC4 1 320(YbC4 2 352(panLang.Return(Var Local(strlit "tx"))))),s)=(Some(panSem.Return ret),t))in E.
unfold YbC4 in E.
repeat lazymatch goal with|H:evaluate(Seq(YbBy ?args)(Seq(YbBz ?off)?p),?u)=_|- _=>let z:=fresh "next" in let Cz:=fresh "Code" in let Tz:=fresh "Tx" in let G:=fresh "Cell" in let R:=fresh "Tail" in
destruct(YbC2 args off p u t tx ret cell ltac:(intros;apply Outside;lia)ltac:(assumption)ltac:(assumption)H)as(z&Cz&Tz&G&R);clear H
end.
lazymatch goal with H:evaluate(panLang.Return _,?u)=_,Tx':Ya ?u _ tx|- _=>rewrite evaluate_eqn in H;cbn[evaluate_body eval]in H;rewrite Tx' in H;injection H as<- <- end.
split;[reflexivity|cbn[empty_locals set_locals memory];congruence].
Qed.
Theorem YbC6 {F} (s t:state 64 F)tx ret:code s=Yh ->Ya s(strlit "tx")tx ->evaluate(YbBl,s)=(Some(panSem.Return ret),t) ->ret=ValWord tx/\ Yj t tx 280=Yj s tx 280.
Proof.
intros C Tx E;apply(YbC5 _ _ _ _(tx+n2w 280)%w);try assumption.
intros d Range Eq;apply(proj1(Yds tx 280 d ltac:(vm_compute;reflexivity)ltac:(change(d<18446744073709551616);lia)))in Eq;lia.
Qed.
Import Qe8.
End Qa7i.
Module Q7X.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i.
Definition YbC7 off idx:prog 64:=Store(YbBe off)(RField idx(Var Local(strlit "acc"))).
Definition YbC8:=Seq(YbC7 208 0)(Seq(YbC7 216 1)advance_arg).
Definition YbC9:=DecCall(strlit "acc")(Comb[One;One])(strlit "decode_access_list")
[RField 0(Var Local(strlit "al"));RField 1(Var Local(strlit "al"))]YbC8.
Definition YbCA:=DecCall(strlit "al")(Comb[One;One])(strlit "tx_list_item")
[Var Local(strlit "arr");Var Local(strlit "k")]YbC9.
Definition YDz:=If(Cmp asm.NotEqual(Var Local(strlit "t"))(Const(n2w 0)))YbCA Skip.
Definition YbCB(pr:prog 64):=match pr with Seq(If _(DecCall k _ _ _ _)_)_=>bool_decide(k=strlit "al")|_=>false end.
Definition after_access:=match prefix_target YbCB[]YyW with Some(Seq _ q)=>q|_=>Skip end.
Lemma YbCC m m' p idx ws:stored_widths m p idx ws ->
(forall j,idx<=j<idx+list.LENGTH ws ->m'(Yle p(n2w j))=m(Yle p(n2w j))) ->stored_widths m' p idx ws.
Proof.
revert idx;induction ws as[|x xs IH];intros idx S Cells;[exact Logic.I|].
destruct S as((w&W&Q) &Tail);cbn[list.LENGTH]in Cells;split.
- exists w;rewrite Cells by lia;auto.
- apply IH;[exact Tail|intros;apply Cells;lia].
Qed.
Lemma YbCD {F} (s t:state 64 F)tx p count:Ya s(strlit "tx")tx ->FLOOKUP(locals s)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]) ->evaluate(YbC8,s)=(None,t) ->Yj t tx 208=panSem.Word p/\Yj t tx 216=panSem.Word count/\
globals t=globals s/\forall a,a<>(tx+n2w 208)%w ->a<>(tx+n2w 216)%w ->memory t a=memory s a.
Proof.
intros Tx Pair E;destruct(Ya3 _ _ _ _ E)as(u&A&Tail);destruct(Ya3 _ _ _ _ Tail)as(v&B&End).
destruct(YcY _ _ _ _ End)as(x&_& ->).
destruct(Ybl _ _ _ _ A)as(Lu&Gu);destruct(Ybl _ _ _ _ B)as(_&Gv).
assert(V:eval s(RField 0(Var Local(strlit "acc")))=Some(ValWord p))by(cbn[eval];rewrite Pair;reflexivity).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;exact Tx).
assert(W:eval u(RField 1(Var Local(strlit "acc")))=Some(ValWord count))by(cbn[eval];rewrite Lu,Pair;reflexivity).
destruct(YbK _ _ _ _ _ _(Ybe _ _ _ _ Tx)V A)as(_&Ap&Af).
destruct(YbK _ _ _ _ _ _(Ybe _ _ _ _ Tu)W B)as(_&Bn&Bf).
assert(Ne:(tx+n2w 208)%w<>(tx+n2w 216)%w)by(intro Eq;apply(proj1(Yds tx 208 216 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate).
split;[exact(eq_trans(Bf _ Ne)Ap)|split;[exact Bn|split;[exact(eq_trans Gv Gu)|intros a X Y;exact(eq_trans(Bf a Y)(Af a X))]]].
Qed.
Theorem YbCE {F} (s t:state 64 F)hp fp sp tx:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(YbC9,s)=(None,t) ->exists p count ws,Yj t tx 208=panSem.Word p/\Yj t tx 216=panSem.Word count/\
list.LENGTH ws=w2n count/\slots ws<=92274688/\stored_widths(memory t)p 0 ws/\access_layout t hp fp sp p count.
Proof.
intros M P O Tx Before E;destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbB3,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbBs(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(p&n&ws& -> &Len&Size&Stored&next&Ptr&Ord&Start&Region).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCD _ _ _ _ _ Tb Pair Body)as(Base&Count&G&Clean).
exists p,n,ws;split;[exact Base|split;[exact Count|split;[exact Len|split;[exact Size|split]]]].
- change(stored_widths(memory last)p 0 ws);apply(YbCC(memory mid));[exact Stored|].
intros j J;assert(Jn:j<w2n n)by lia;assert(Id:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j)ltac:(rewrite Id;exact Jn))as[Low _].
apply Clean;intro Eq;rewrite Eq in Low;rewrite Yq in Low by(pose proof(w2n_lt hp);lia);lia.
- exists next;split;[change(YaK last next fp sp);unfold YaK;rewrite G;exact Ptr|auto].
Qed.
Definition YbCF {F} (s:state 64 F) (tx hp fp sp:word 64):=exists p count ws,Yj s tx 208=panSem.Word p/\Yj s tx 216=panSem.Word count/\
list.LENGTH ws=w2n count/\slots ws<=92274688/\stored_widths(memory s)p 0 ws/\access_layout s hp fp sp p count.
Theorem YbCG {F} (s t:state 64 F)tx hp fp sp ret:code s=Yh ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->YbCF s tx hp fp sp ->evaluate(YbBl,s)=(Some(panSem.Return ret),t) ->ret=ValWord tx/\Yj t tx 280=Yj s tx 280/\
exists p n ws,Yj t tx 208=panSem.Word p/\Yj t tx 216=panSem.Word n/\
list.LENGTH ws=w2n n/\slots ws<=92274688/\stored_widths(memory t)p 0 ws.
Proof.
intros C Tx Before(p&n&ws&Base&Count&Len&Size&Stored&next&Ptr&Ord&Start&Region)End.
destruct(YbC6 _ _ _ _ C Tx End)as(-> &Auth);split;[reflexivity|split;[exact Auth|]].
assert(Field:forall k,k<288 ->Yj t tx k=Yj s tx k).
{ intros k K;eapply(proj2(YbC5 _ _ _ _(tx+n2w k)%w _ C Tx End)).
Unshelve. intros d D Eq;apply(proj1(Yds tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in Eq;lia. }
exists p,n,ws;split;[rewrite Field by lia;exact Base|split;[rewrite Field by lia;exact Count|split;[exact Len|split;[exact Size|]]]].
apply(YbCC(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j)ltac:(rewrite Id;lia))as(Low&High).
eapply(proj2(YbC5 _ _ _ _ _ _ C Tx End)).
Unshelve. intros d D Eq;rewrite Eq in Low;rewrite Yq in Low by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Q7X.
Module Qa7j.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Qa7h Qdd Qa3B Qfv.
Definition YbCH:=match prefix_target(YaeN "a") [] (Yacz guestFn_decode_authorizations)with|Some(Dec _ _ _ q)=>q|_=>Skip end.
Definition YbCI:=strlit "a".
Definition YbCJ(f:mlstring):=bool_decide(f=strlit "tx_scalar_u256" \/f=strlit "tx_scalar_word" \/f=strlit "tx_fixed_bytes").
Definition YbCK(e:exp 64):option N:=match e with|Op asm.Add[Var Local key;Const off]=>if decide(key=YbCI)then Some(w2n off)else None|_=>None end.
Fixpoint writes_record(p:prog 64):bool:=match p with|Seq l r=>QaO.framed YbCI l&&writes_record l&&writes_record r|DecCall k _ f _ q=>bool_decide(k<>YbCI) &&YbCJ f&&writes_record q|Call(Some(Some(Local,_),None))f _=>YbCJ f|Store dst _=>match YbCK dst with Some k=>k<? 120|None=>false end|Assign Local _ _=>true|_=>false end.
Example checked_auth_fields:writes_record YbCH=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbCL {F} (s t:state 64 F)ret:code s=Yh ->evaluate(Yi guestFn_tx_scalar_word,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
intros C E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u&_&L&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "tx_scalar_item")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(Yi guestFn_tx_scalar_item,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of Body with evaluate(?q,?st)=_=>pose proof(Yf7 _(@Yhb F)q eq_refl st u _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Body)as Tail end.
exact(eq_trans Tail(YbB9(set_locals ls(dec_clock s))z _ C Call)).
Qed.
Lemma YbCM {F} f(vs:list(panSem.v 64))pc ls sh(s t:state 64 F)ret:YbCJ f=true ->lookup_code Yh f vs=Some(pc,(ls,sh)) ->code s=Yh ->evaluate(pc,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
intros Read L C E;unfold YbCJ in Read;apply bool_decide_spec in Read;destruct Read as[->|[->| ->]].
all:rewrite<-C in L.
- assert(Fn:FLOOKUP Yh(strlit "tx_scalar_u256")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(Yi guestFn_tx_scalar_u256,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->;exact(YbBx s t ret C E).
- assert(Fn:FLOOKUP Yh(strlit "tx_scalar_word")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)],(Yi guestFn_tx_scalar_word,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->;exact(YbCL s t ret C E).
- pose proof(Yaj _ _ _ _ _ _ _ _ _ C Yacv L)as ->;exact(YbBI s t ret C E).
Qed.
Lemma YbCN {F} (s:state 64 F)e off base:YbCK e=Some off ->Ya s YbCI base ->eval s e=Some(ValWord(base+n2w off)%w).
Proof.
intro E;unfold YbCK in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate E end.
injection E as<-;subst;rewrite n2w_w2n;apply Ybe.
Qed.
Definition YbCO {F} (s t:state 64 F) (base:word 64):=globals t=globals s/\
forall a,w2n a<w2n base ->memory t a=memory s a.
Lemma YbCP {F} (s t:state 64 F) (base:word 64):Yy t=Yy s ->YbCO s t base.
Proof. intros H;unfold Yy in H;injection H as G M;split;[congruence|intros;congruence]. Qed.
Lemma below_trans {F} (s u t:state 64 F) (base:word 64):YbCO s u base ->YbCO u t base ->YbCO s t base.
Proof. intros(Gu&Mu) (Gt&Mt);split;[congruence|intros a A;rewrite Mt,Mu by assumption;reflexivity]. Qed.
Theorem YbCQ {F} pr:writes_record pr=true ->forall(s t:state 64 F)base,mapped s ->Ya s YbCI base ->w2n base+120<=dimword 64 ->evaluate(pr,s)=(None,t) ->YbCO s t base.
Proof.
induction pr;cbn[writes_record];intros Check s0 t base M A Room Run;try discriminate Check.
- destruct v;try discriminate Check;destruct(YcY _ _ _ _ Run)as(x&_& ->);apply YbCP;reflexivity.
- destruct(YbCK e)as[off|]eqn:Of;[|discriminate Check];apply N.ltb_lt in Check.
split;[exact(proj2(Ybl _ _ _ _ Run))|eapply Yr6;[exact M|eapply YbCN;eassumption|rewrite Yq by lia;lia|exact Run]].
- apply Bool.andb_true_iff in Check as(Both&R);apply Bool.andb_true_iff in Both as(Frame&L).
destruct(Ya3 _ _ _ _ Run)as(u&E&End);apply(below_trans _ u _ _).
+exact(IHpr1 L _ _ _ M A Room E).
+apply(IHpr2 R _ _ _(YQ _ _ _ _ E M));[unfold Ya;rewrite(QaO.Ybi _ _ Frame _ _ _ E Logic.I);exact A|exact Room|exact End].
- destruct o as[[[[kind dst]|] [handler|]]|];try discriminate Check;destruct kind;try discriminate Check.
destruct(Yrh _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&_&L&Call& ->).
rewrite(proj1 M)in L;apply YbCP;exact(YbCM _ _ _ _ _(set_locals ls(dec_clock s0))_ _ Check L(proj1 M)Call).
- apply Bool.andb_true_iff in Check as(Both&Rest);apply Bool.andb_true_iff in Both as(Ne&Read);apply bool_decide_spec in Ne.
destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&last&_&L&Call&Body& ->);rewrite(proj1 M)in L.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Mb:mapped bound)by exact(YQ _(set_locals ls(dec_clock s0))_ _ Call M).
assert(Ab:Ya bound YbCI base)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact A).
apply(below_trans s0 bound last base);[apply YbCP;exact(YbCM _ _ _ _ _(set_locals ls(dec_clock s0))_ _ Read L(proj1 M)Call)|exact(IHpr Rest _ _ _ Mb Ab Room Body)].
Qed.
Definition auth_row:=Yacz guestFn_decode_authorizations.
Definition YbCR:=Dec YbCI One(indexed_address(strlit "recs")(strlit "i")120)YbCH.
Example auth_row_path:prefix_target(YaeN "a")[strlit "recs";strlit "i"]auth_row=Some YbCR.
Proof. reflexivity. Qed.
Example auth_row_prefix:prefix_protects(YaeN "a")auth_row=true.
Proof. reflexivity. Qed.
Import Qa7Z.
Theorem YbCS {F} (s t:state 64 F)p i n cell:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->w2n i<n ->w2n p+120*n<=dimword 64 ->w2n cell+8<=w2n p ->evaluate(auth_row,s)=(None,t) ->YbBM s t cell.
Proof.
intros M P I Lt Fit Low Run hp fp sp Ptr O Below.
destruct(YbAT _ _ _ _ auth_row_path _ _ _ _(reached_root _ s)Run)as(k&last&Path&R&Slots&Body).
destruct(YbBS _ _ _ _ _ _ Path auth_row_prefix M _ _ _ Ptr O Below)as(q&Q&Ok&Grow&Mem).
assert(Mk:mapped k)by(split;[rewrite(Ylt _ _ _ _ R);apply M|rewrite(YbD _ _ _ _ R);apply M]).
assert(Pk:Ya k(strlit "recs")p)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact P).
assert(Ik:Ya k(strlit "i")i)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact I).
pose proof(YuA k _ _ p i 120 Pk Ik)as Value.
destruct(YdV _ _ _ _ _ _ Body)as(v&u&V&Fields&End);rewrite Value in V;injection V as<-.
set(base:=Ygr p i 120).
assert(Addr:w2n base=w2n p+w2n i*120).
{ assert(Mul:w2n(i*n2w 120)%w=w2n i*120)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n i*120<dimword 64);lia).
unfold base,Ygr,word_add;rewrite w2n_n2w,Mul,N.mod_small by lia;reflexivity. }
assert(A:Ya(set_var YbCI(ValWord base)k)YbCI base)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCQ _ checked_auth_fields(set_var YbCI(ValWord base)k)u base Mk A ltac:(rewrite Addr;lia)Fields)as(G&Kept).
destruct(YrC _ _ _ _ _ Path _ _ Body)as(z&E&Exit);rewrite Run in E;injection E as<-;subst last.
assert(Gt:globals t=globals u)by exact(f_equal snd Exit).
exists q;split;[unfold YaK;rewrite Gt,G;exact Q|split;[exact Ok|split;[exact Grow|]]].
exact(eq_trans(f_equal(fun mg=>fst mg cell)Exit)(eq_trans(Kept cell ltac:(rewrite Addr;lia))Mem)).
Qed.
Lemma YbCT {F} (s t:state 64 F)p i n cell:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->eval s YE3=Some(ValWord n) ->w2n p+120*w2n n<=dimword 64 ->w2n cell+8<=w2n p ->evaluate(While Yb99 auth_row,s)=(None,t) ->YbBM s t cell.
Proof.
remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->M P I Count Fit Low Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(G:eval s Yb99=Some(ValWord(if w2n i<? w2n n then n2w 1 else n2w 0)))by(unfold Yb99;cbn[eval];rewrite I;fold(eval s YE3);rewrite Count;cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;reflexivity).
rewrite G in Run;destruct(N.ltb_spec(w2n i)(w2n n))as[Lt|Ge].
2:{ injection Run as<-;intros hp fp sp Ptr O B;exists hp;split;[exact Ptr|split;[exact O|split;reflexivity]]. }
cbn[ValWord]in Run;destruct(clock s=?0)eqn:Zero;[discriminate Run|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in Run.
destruct(evaluate(auth_row,dec_clock s))as[[res|]u]eqn:Row.
{ pose proof(Yun auth_row eq_refl _ _ _ Row)as Flow;destruct res;contradiction||discriminate Run. }
pose proof(evaluate_clock _ _ _ _ Row)as Used;cbn[dec_clock set_clock clock]in Used.
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybi(strlit "recs")auth_row eq_refl _ _ _ Row Logic.I);exact P).
pose proof(YhO(strlit "i")auth_row 1 eq_refl(dec_clock s)i I)as Inc;rewrite Row in Inc.
assert(Cu:eval u YE3=Some(ValWord n))by(unfold YE3 in*;cbn[eval]in Count|- *;rewrite(QaO.Ybi(strlit "lst")auth_row eq_refl _ _ _ Row Logic.I);exact Count).
eapply(YbBN s u t);[exact(YbCS(dec_clock s)_ _ _ _ _ M P I Lt Fit Low Row)|].
exact(IH(clock u)ltac:(lia)u t _ eq_refl(YQ _(dec_clock s)_ _ Row M)Pu Inc Cu Fit Low Run).
Qed.
Theorem YbCU {F} (s t:state 64 F)ret cell:mapped s ->evaluate(Yi guestFn_decode_authorizations,s)=(Some(panSem.Return ret),t) ->YbBM s t cell.
Proof.
intros M E hp fp sp P0 O0 Low;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&slices&mid&last&A&L&Call&Body& ->).
assert(Fn:FLOOKUP Yh YbAz=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbBF(set_locals ls(dec_clock s))mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord& (_&_&Prefix) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(C:code bound=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(args&pc' &ls' &sh&array&allocated&last' &Args&Look&Alloc&Tail& ->).
change(OPT_MMAP(eval bound)[Panop Mul[YE3;Const(n2w 120)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;destruct(eval bound YE3)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as<-.
assert(Eq:eval bound YE3=Some(ValWord n))by(unfold bound,YE3;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as<-.
rewrite C in Look;set(p:=Yab hp(n2w(w2n count*16)))in*.
destruct(YzZ _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> &Room&Ptr&Ok&AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_& [= <-] &B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq(While Yb99 auth_row)Y5j,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@YaMh F(fun _=>False) (While Yb99 auth_row))by(intros st fin val Q;exact(Yun(While Yb99 auth_row)eq_refl _ _ _ Q)).
destruct(Ydv(While Yb99 auth_row)Y5j entry end_ ret No B)as(finish&Loop&Done).
assert(P:Ya entry(strlit "recs")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapB:mapped bound)by exact(YQ _(set_locals ls(dec_clock s))_ _ Call M).
assert(Map:mapped entry)by exact(YQ _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YE3=Some(ValWord count))by(unfold YE3 in*;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
assert(Size:w2n(count*n2w 120)%w=w2n count*120).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*120<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room;pose proof(w2n_lt(Yab p(count*n2w 120)%w))as Max.
destruct(YbCT entry finish p(n2w 0)count cell Map P I Ne ltac:(lia)ltac:(lia)Loop _ _ _ Ptr Ok ltac:(lia))as(next&Final&Ordered&Grow&Safe).
assert(Mem:Yy end_=Yy finish).
{ rewrite evaluate_eqn in Done;cbn[Y5j evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_<=? _)in Done;[injection Done as _<-;reflexivity|discriminate Done]. }
exists next;split;[change(YaK end_ next fp sp);unfold YaK;rewrite(f_equal snd Mem:globals end_=globals finish);exact Final|split;[exact Ordered|split;[lia|]]].
change(memory end_ cell=memory s cell);rewrite(f_equal fst Mem:memory end_=memory finish),Safe;change(memory allocated cell=memory s cell).
rewrite AllocMem;apply Prefix;lia.
Qed.
End Qa7j.
Module Q6m.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j.
Lemma YbCV {F} (s t:state 64 F)tx p count:Ya s(strlit "tx")tx ->FLOOKUP(locals s)(au_key)=Some(panSem.RStruct[ValWord p;ValWord count]) ->evaluate(YbBg,s)=(None,t) ->Yj t tx 272=panSem.Word p/\Yj t tx 280=panSem.Word count/\
globals t=globals s/\forall a,a<>(tx+n2w 272)%w ->a<>(tx+n2w 280)%w ->memory t a=memory s a.
Proof.
intros Tx Pair E;destruct(Ya3 _ _ _ _ E)as(u&A&Tail);destruct(Ya3 _ _ _ _ Tail)as(v&B&End).
destruct(YcY _ _ _ _ End)as(x&_& ->).
destruct(Ybl _ _ _ _ A)as(Lu&Gu);destruct(Ybl _ _ _ _ B)as(_&Gv).
assert(V:eval s(RField 0(Var Local(au_key)))=Some(ValWord p))by(cbn[eval];rewrite Pair;reflexivity).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;exact Tx).
assert(W:eval u(RField 1(Var Local(au_key)))=Some(ValWord count))by(cbn[eval];rewrite Lu,Pair;reflexivity).
destruct(YbK _ _ _ _ _ _(Ybe _ _ _ _ Tx)V A)as(_&Ap&Af).
destruct(YbK _ _ _ _ _ _(Ybe _ _ _ _ Tu)W B)as(_&Bn&Bf).
assert(Ne:(tx+n2w 272)%w<>(tx+n2w 280)%w)by(intro Eq;apply(proj1(Yds tx 272 280 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate).
split;[exact(eq_trans(Bf _ Ne)Ap)|split;[exact Bn|split;[exact(eq_trans Gv Gu)|intros a X Y;exact(eq_trans(Bf a Y)(Af a X))]]].
Qed.
Theorem YbCW {F} (s t:state 64 F)cell tx:mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "t")(n2w 4) ->cell<>(tx+n2w 272)%w ->cell<>(tx+n2w 280)%w ->evaluate(YVX,s)=(None,t) ->YbBM s t cell.
Proof.
intros M Tx Tag N1 N2 E;unfold YVX in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s YbBj=Some(ValWord(n2w 1)))by(unfold YbBj;cbn[eval];rewrite Tag;reflexivity).
rewrite G in E;change(evaluate(YbBi,s)=(None,t))in E.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&last&_&L&Call&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(au:=st)in*end.
assert(Ma:mapped au)by exact(YQ _(set_locals ls(dec_clock s))_ _ Call M).
rewrite(proj1 M)in L;pose proof(YbBR(strlit "tx_list_item")_ _ _ _(set_locals ls(dec_clock s))mid _ cell ltac:(unfold prefix_callee;apply bool_decide_spec;auto)L M Call)as Prefix.
destruct(Yhf _ _ _ _ _ _ _ Body)as(args&b&ls' &rt&pair&z&u&Args&Look&Decode&Writes& ->).
assert(Fn:FLOOKUP Yh(strlit "decode_authorizations")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_decode_authorizations,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)as ->.
lazymatch type of Decode with evaluate(_,?child)=_=>pose proof(YbCU child z pair cell Ma Decode)as Protect;idtac end.
assert(Shape:shape_of pair=Comb[One;One]).
{ pose proof Body as Check;unfold YbBh in Check;rewrite evaluate_eqn in Check;cbn[evaluate_body]in Check;rewrite Args,Look in Check;destruct(clock au=?0);[discriminate|];rewrite fix_clock_evaluate,Decode in Check.
destruct(_&&_)%bool eqn:Sh in Check;[|discriminate];apply Bool.andb_true_iff in Sh as(Sh&_);apply bool_decide_spec in Sh;exact Sh. }
destruct(YHR _ Shape)as(p&n& ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,au,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)au_key=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCV _ _ _ _ _ Tb Pair Writes)as(_&_&Gt&Keep).
intros hp fp sp Ptr O Low;destruct(Prefix _ _ _ Ptr O Low)as(q&Q&Ok&Grow&Clean).
destruct(Protect _ _ _ Q Ok ltac:(lia))as(r&Rp&Ord&Grow' &Clean').
exists r;split;[change(YaK u r fp sp);unfold YaK;rewrite Gt;exact Rp|split;[exact Ord|split;[lia|]]].
exact(eq_trans(Keep _ N1 N2)(eq_trans Clean' Clean)).
Qed.
Theorem YbCX {F} (s t:state 64 F)tx hp fp sp:mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "t")(n2w 4) ->w2n tx+400<=w2n hp ->YbCF s tx hp fp sp ->evaluate(YVX,s)=(None,t) ->YbCF t tx hp fp sp.
Proof.
intros M Tx Tag Before(p&n&ws&B&Nn&Len&Size&Stored&next&Ptr&Ord&Start&Region)E.
assert(Preserve:forall cell,w2n cell+8<=w2n next ->cell<>(tx+n2w 272)%w ->cell<>(tx+n2w 280)%w ->exists q,YaK t q fp sp/\Ybz q fp sp/\w2n next<=w2n q/\memory t cell=memory s cell).
{ intros;apply(YbCW s t cell tx M Tx Tag);assumption. }
assert(Field:forall k,k<272 ->exists q,YaK t q fp sp/\Ybz q fp sp/\w2n next<=w2n q/\Yj t tx k=Yj s tx k).
{ intros k K;apply Preserve.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intro Eq;apply(proj1(Yds tx k 272 ltac:(change(k<18446744073709551616);lia)ltac:(vm_compute;reflexivity)))in Eq;lia.
- intro Eq;apply(proj1(Yds tx k 280 ltac:(change(k<18446744073709551616);lia)ltac:(vm_compute;reflexivity)))in Eq;lia. }
destruct(Field 208 ltac:(lia))as(q&Q&Ok&Grow&F1);destruct(Field 216 ltac:(lia))as(_&_&_&_&F2).
exists p,n,ws;split;[congruence|split;[congruence|split;[exact Len|split;[exact Size|split]]]].
- apply(YbCC(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j)ltac:(rewrite Id;lia))as(Lo&Hi).
assert(Ne:forall k,k<=280 ->Yle p(n2w j)<>(tx+n2w k)%w)by(intros k K Eq;rewrite Eq in Lo;rewrite Yq in Lo by(pose proof(w2n_lt hp);lia);lia).
destruct(Preserve _ Hi(Ne 272 ltac:(lia))(Ne 280 ltac:(lia)))as(_&_&_&_&Clean);exact Clean.
- exists q;split;[exact Q|split;[exact Ok|split;[lia|intros j J;specialize(Region j J);lia]]].
Qed.
Definition YOu:=match after_access with Seq a _=>a|_=>Skip end.
Example following_access:after_access=Seq YOu(Seq YVX YbBl).
Proof. reflexivity. Qed.
Lemma YbCY {F} (s:state 64 F):Ya s(strlit "t")(n2w 4) ->evaluate(YOu,s)=(None,s).
Proof. intro T;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "t"))(Const(n2w 3))) (match YOu with If _ a _=>a|_=>Skip end)Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite T;change(evaluate(Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. Qed.
Lemma YbCZ {F} (s t:state 64 F)tx ret:code s=Yh ->Ya s(strlit "tx")tx ->evaluate(YbBl,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros C Tx E;change(evaluate(YbC4 0 288(YbC4 1 320(YbC4 2 352(panLang.Return(Var Local(strlit "tx"))))),s)=(Some(panSem.Return ret),t))in E.
unfold YbC4 in E.
repeat lazymatch type of E with evaluate(Seq(YbBy ?es)(Seq(YbBz ?off)?tail),?st)=_=>let a:=fresh in let b:=fresh in let A:=fresh in let B:=fresh in let K:=fresh in let X:=fresh in
let M:=fresh in let N:=fresh in let Tb:=fresh in let Cb:=fresh in
destruct(YaD(YbBy es)_ _ _ _ eq_refl E)as(a&A&K);clear E;destruct(YaD(YbBz off)_ _ _ _ eq_refl K)as(b&B&E);destruct(YbC0 es st a tx ltac:(assumption)ltac:(assumption)A)as(X&M&_);pose proof(eq_trans(proj2(Ybl _ _ _ _ B))(f_equal snd M):globals b=globals st)as N;assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")(YbBz off)eq_refl _ _ _ B Logic.I);exact X);assert(Cb:code b=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);assumption)end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;[|discriminate E];destruct(_<=? _)in E;[injection E as _<-|discriminate E].
cbn[empty_locals set_locals globals];congruence.
Qed.
Definition YbCa {F} (s:state 64 F) (tx p n:word 64):=exists hp fp sp,YaK s hp fp sp/\Ybz hp fp sp/\w2n tx+400<=w2n hp/\
forall j,w2n j<w2n n ->w2n(Yle p j)+8<=w2n hp.
Import Qa7b.
Lemma YbCb {F} (s:state 64 F)tx off w:Ya s(strlit "tx")tx ->eval s(Yv6 off)=Some(ValWord w) ->Yj s tx off=panSem.Word w.
Proof. intros Tx E;exact(Yme _ _ _ _(Ybe _ _ _ _ Tx)E). Qed.
End Q6m.
Module Qzp.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA.
Import Ast.
Import Qv8 QbH Qoe QcB QAb Qa0Y QoP.
Local Opaque Yh.
Import Qa3I QzH Qa3L QBJ QaN Qbp QJ.
Lemma YbCc {F} allow mark target(u:state 64 F)p s:
@YOp F allow ->caller_path mark target u p s ->arena_check allow(before_mark mark p)=true ->mapped s ->Y8 s ->Y8 u.
Proof.
intros Env Path;induction Path as[On|k sh e b s v Off V Sh P IH|a b s mid Off Run P IH|k sh f args q s pc ls rt v mid Off Enter Run Sh Rt P IH];intros Check M A;[exact A| | |].
all:cbn[before_mark]in Check;rewrite Off in Check;cbn[arena_check]in Check.
- exact(IH Check M A).
- apply Bool.andb_true_iff in Check as[Left Right].
exact(IH Right(YQ _ _ _ _ Run M) (Yv9 _ Env _ Left s mid None M A Run I)).
- apply Bool.andb_true_iff in Check as[Call Tail];destruct Enter as(vs&Args&Lookup&Clock).
rewrite(proj1 M)in Lookup.
apply(IH Tail);[exact(YQ _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s))))|].
exact(Env _ Call _ _ _ _ Lookup(dec_clock s)mid v M A Run).
Qed.
End Qzp.
Module Qtl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qir QoM.
Definition YbCd(key:mlstring) (e:exp 64):option(word 64):=match e with|Op Add[Var Local name;Const w]=>if bool_decide(name=key)then Some w else None|_=>None end.
Definition YbCe(e:exp 64):=match e with Const _|Op _ _|panLang.Shift _ _ _|panLang.Load One _=>true|_=>false end.
Definition YbCf(keys:list mlstring)(e:exp 64):=match e with Var Local k=>existsb(fun n=>bool_decide(n=k))keys|_=>YbCe e end.
Definition word_locals {F} keys(s:state 64 F):=forall k,List.In k keys ->exists w,Ya s k w.
Fixpoint local_slot_check key offsets(keys:list mlstring) (p:prog 64):bool:=match p with|panLang.Skip|panLang.Return _=>true|Dec k _ e q=>bool_decide(k<>key)&&YbCf keys e&&local_slot_check key offsets(k::keys)q|Assign Local k e=>bool_decide(k<>key)&&YbCf keys e|Store a v=>match YbCd key a with Some w=>existsb(fun i=>bool_decide(w=n2w i))offsets&&YbCf keys v|None=>false end|While _ b=>ordinary_or_raise b&&local_slot_check key offsets keys b|If _ a b|Seq a b=>local_slot_check key offsets keys a&&local_slot_check key offsets keys b|_=>false end.
Definition YbCg key offsets:=local_slot_check key offsets[].
Lemma YbCh {F} (s:state 64 F)e v:YbCe e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;cbn[YbCe];try discriminate.
- intros _[= <-];eauto.
- destruct s0;try discriminate;intros _ V;exact(Yg4 s _ _ V).
- intros _ V;eapply Yxh;exact V.
- intros _ V;exact(Yae7(panLang.Shift s0 e1 e2)s v eq_refl V).
Qed.
Lemma YbCi {F} keys(s:state 64 F)e v:word_locals keys s ->YbCf keys e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;destruct e;try(apply YbCh);destruct v0;[|apply YbCh].
cbn[YbCf];intros H V;apply existsb_exists in H as(k&I&Eq);apply bool_decide_spec in Eq;subst.
destruct(Env _ I)as(w&P);change(FLOOKUP(locals s)m=Some v)in V;unfold Ya in P;exists w;congruence.
Qed.
Lemma YbCj {F} keys(s:state 64 F)k w:word_locals keys s ->word_locals(k::keys)(set_var k(ValWord w)s).
Proof.
intros Env x[<-|I];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);try congruence;eauto.
Qed.
Lemma YbCk {F} keys(s t:state 64 F)k:word_locals keys s ->word_locals(k::keys)t ->word_locals keys(YcQ s t k).
Proof.
intros Before After x I;destruct(decide(k=x))as[->|D].
- destruct(Before x I)as(w&W);exists w;unfold Ya,YcQ;cbn[set_locals locals];unfold res_var;rewrite W,FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(After x(or_intror I))as(w&W);exists w;eapply YcI;eassumption.
Qed.
Lemma YbCl {F} (s:state 64 F)key ptr a w:YbCd key a=Some w ->Ya s key ptr ->eval s a=Some(ValWord(ptr+w)%w).
Proof.
intros A P;unfold YbCd in A.
repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end].
injection A as ->;exact(Ybe s key ptr w P).
Qed.
Definition finishes {a} (r:option(result a)):=r=None \/exists v,r=Some(panSem.Return v).
Lemma YbCm {F} key offsets p:forall keys,local_slot_check key offsets keys p=true ->forall(s t:state 64 F)r ptr addr,Ya s key ptr ->word_locals keys s ->(forall i,List.In i offsets ->addr<>(ptr+n2w i)%w) ->finishes r ->evaluate(p,s)=(r,t) ->(r=None ->Ya t key ptr/\word_locals keys t) /\ memory t addr=memory s addr.
Proof.
induction p;cbn[local_slot_check];intros keys Check;try discriminate Check;intros s0 t r ptr addr P Env Sep OK Run.
- rewrite evaluate_eqn in Run;injection Run as<- <-;auto.
- apply Bool.andb_true_iff in Check as(Both&Q);apply Bool.andb_true_iff in Both as(Key&Sc);apply bool_decide_spec in Key.
destruct OK as[->|(value& ->)].
+destruct(YdV _ _ _ _ _ _ Run)as(val&u&V&E& ->).
destruct(YbCi _ _ _ _ Env Sc V)as(w& ->).
assert(K:Ya(set_var m(ValWord w)s0)key ptr)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P).
destruct(IHp _ Q _ _ _ _ _ K(YbCj _ _ _ _ Env)Sep(or_introl eq_refl)E)as(B&Mem);destruct(B eq_refl)as(Ptr&En).
split;[intro;split;[apply YcI;assumption|apply YbCk;assumption]|exact Mem].
+destruct(returned_decl _ _ _ _ _ _ _ Run)as(val&u&V&E& ->).
destruct(YbCi _ _ _ _ Env Sc V)as(w& ->).
assert(K:Ya(set_var m(ValWord w)s0)key ptr)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P).
destruct(IHp _ Q _ _ _ _ _ K(YbCj _ _ _ _ Env)Sep(or_intror(ex_intro _ _ eq_refl))E)as(_&Mem);split;[discriminate|exact Mem].
- destruct v;try discriminate Check;apply Bool.andb_true_iff in Check as(Key&Sc);apply bool_decide_spec in Key.
destruct OK as[->|(value& ->)];[|pose proof(YaBc(Assign Local m e)eq_refl _ _ _ Run);contradiction].
destruct(YcY _ _ _ _ Run)as(val&V& ->);destruct(YbCi _ _ _ _ Env Sc V)as(w& ->).
split;[intro;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P|intros x I;apply(YbCj _ _ m w Env x(or_intror I))]|reflexivity].
- destruct(YbCd key e)as[w|]eqn:D;try discriminate Check;apply Bool.andb_true_iff in Check as(I&Scalar).
apply existsb_exists in I as(i&In&Q);apply bool_decide_spec in Q;subst w.
destruct OK as[->|(value& ->)];[|pose proof(YaBc(Store e e0)eq_refl _ _ _ Run);contradiction].
destruct(YtR _ _ _ _ Run)as(val&V);destruct(YbCi _ _ _ _ Env Scalar V)as(value& ->).
destruct(YbK _ _ _ _ _ _(YbCl _ _ _ _ _ D P)V Run)as(_&_&Keep).
split;[intro;unfold word_locals,Ya in*;rewrite(proj1(Ybl _ _ _ _ Run));auto|apply Keep,Sep,In].
- apply Bool.andb_true_iff in Check as(A&B);rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s0))as[[value|]u]eqn:L.
+injection Run as<- <-;exact(IHp1 _ A _ _ _ _ _ P Env Sep OK L).
+destruct(IHp1 _ A _ _ _ _ _ P Env Sep(or_introl eq_refl)L)as(U&Mem);destruct(U eq_refl)as(Up&Ue).
destruct(IHp2 _ B _ _ _ _ _ Up Ue Sep OK Run)as(Ptr&Cell);split;[exact Ptr|congruence].
- apply Bool.andb_true_iff in Check as(A&B);rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s0 e)as[[[w]| |]|];try solve[injection Run as<- <-;auto].
destruct(negb _);[exact(IHp1 _ A _ _ _ _ _ P Env Sep OK Run)|exact(IHp2 _ B _ _ _ _ _ P Env Sep OK Run)].
- apply Bool.andb_true_iff in Check as(Flow&Ch).
remember(clock s0)as ticks eqn:Rank;revert s0 t P Env Run Rank.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s0 t P Env Run ->;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s0 e)as[[[w]| |]|];try solve[injection Run as<- <-;split;[discriminate|reflexivity]].
destruct(negb _)in Run;[|injection Run as<- <-;auto].
destruct(clock s0=?0)eqn:Cl;[injection Run as<- <-;split;[discriminate|reflexivity]|apply N.eqb_neq in Cl].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s0))as[[res|]u]eqn:Body.
+pose proof(Yun p Flow _ _ _ Body)as Exit.
destruct res;try contradiction;injection Run as<- <-;destruct OK as[Bad|[rv Bad]];discriminate Bad.
+destruct(IHp keys Ch(dec_clock s0)u None ptr addr P Env Sep(or_introl eq_refl)Body)as(B&Mem).
destruct(B eq_refl)as(Pu&En);pose proof(evaluate_clock _ _ _ _ Body)as Used;cbn[clock set_clock dec_clock]in Used.
destruct(IH(clock u)ltac:(lia)u t Pu En Run eq_refl)as(K&M);split;[exact K|exact(eq_trans M Mem)].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s0 e);[destruct(_<=?_)|];injection Run as<- <-;split;auto;discriminate.
Qed.
Lemma YbCn {F} key offsets p:YbCg key offsets p=true ->forall(s t:state 64 F)r ptr addr,Ya s key ptr ->(forall i,List.In i offsets ->addr<>(ptr+n2w i)%w) ->finishes r ->evaluate(p,s)=(r,t) ->(r=None ->Ya t key ptr) /\ memory t addr=memory s addr.
Proof.
intros Q s t r ptr addr P Sep OK Run.
destruct(YbCm key offsets p[]Q s t r ptr addr P ltac:(intros x[])Sep OK Run)as(B&Mem).
split;[intro E;exact(proj1(B E))|exact Mem].
Qed.
End Qtl.
Module QmJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qtl Qah Qaw Qay Qa4 Qc5.
Definition YkN:=match Yi guestFn_process_message_call with|Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition YbCo:list(N*N):=[(0,64);(32,160);(40,120);(48,128);(56,72);(64,184)].
Fixpoint skip_copies n(p:prog 64):=match n,p with S k,Seq _ q=>skip_copies k q|_,_=>p end.
Definition YbCp:=skip_copies 6 YkN.
Definition YbCq:=match YbCp with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YbCr i:=panLang.Load One(increment(strlit "frame")(n2w i)).
Fixpoint copy_fields(rows:list(N*N))(q:prog 64):=match rows with|[]=>q|(dst,src)::tl=>Seq(Store(increment(strlit "out")(n2w dst))(YbCr src))(copy_fields tl q)end.
Example result_shape:YkN=copy_fields YbCo YbCp/\
YbCp=DecCall(strlit "fsg")One(strlit "frame_state_gas_used")[Var Local(strlit "frame")]YbCq/\
YbCg(strlit "out")[72;16;24;8;80;88]YbCq=true.
Proof. vm_compute;auto. Qed.
Lemma YbCs {F} (s:state 64 F)frame i v w:Ya s(strlit "frame")frame ->Yj s frame i=panSem.Word w ->eval s(YbCr i)=Some v ->v=ValWord w.
Proof.
intros P Cell;unfold YbCr;cbn[eval];rewrite(Ybe s _ _ _ P);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[unfold Yj in Cell;rewrite Cell;intros[= <-];reflexivity|discriminate].
Qed.
Import Qam QaN QJ Qac.
End QmJ.
Module Qbr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qtl Qah Qaw Qay Qa4 Qc5.
Import extra.
Import option.
Import QeY QmJ QaK QaN Qe8 Qa4 QJ Qam Qat QaE QcS Qbp QCW Qfv Qaa QQ.
Definition Ybf:=Yi guestFn_process_message_call.
Definition route_mark(p:prog 64):=match p with Seq(If _ _ _)_=>true|_=>false end.
Definition YdG:=match prefix_target route_mark[]Ybf with Some q=>q|_=>panLang.Skip end.
Definition YLm:=match YdG with Seq(If g _ _)_=>g|_=>Const(n2w 0)end.
Definition create_branch:=match YdG with Seq(If _ p _)_=>p|_=>panLang.Skip end.
Definition YJM:prog 64:=Call(Some(Some(Local,strlit "frame"),None))(strlit "process_message")[Var Local(strlit "msg")].
Example Yq1:prefix_target route_mark[]Ybf=Some YdG/\
YdG=Seq(If YLm create_branch YJM)YkN.
Proof. split;reflexivity. Qed.
Lemma YbCt {F} (s t:state 64 F)rv:evaluate(YkN,s)=(Some(panSem.Return rv),t) ->exists out frame,Ya s(strlit "out")out/\Ya s(strlit "frame")frame.
Proof.
intros Run;destruct(YcO _ _ _ _ _ _ Run)as(u&W&_).
rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
lazymatch type of W with context[eval s ?a]=>change a with(increment(strlit "out")(n2w 0))in W end.
destruct(eval s(increment(strlit "out")(n2w 0)))as[[[a]| |]|]eqn:A;try discriminate W.
change(eval s(Op Add[Var Local(strlit "out");Const(n2w 0)])=Some(ValWord a))in A.
destruct(QeY.YA8 _ _ _ _ A)as(out&_&O&_).
lazymatch type of W with context[eval s ?e]=>change e with(YbCr 64)in W end.
destruct(eval s(YbCr 64))eqn:V;[|discriminate W].
unfold YbCr in V;cbn[eval]in V;destruct(eval s(increment(strlit "frame")(n2w 64)))as[[[f]| |]|]eqn:Fr;try discriminate V.
destruct(QeY.YA8 _ _ _ _ Fr)as(frame&_&Fm&_).
exists out,frame;auto.
Qed.
Import ProtectedGlobal Qa2.
Lemma YbCu {F} key allow(Env:@global_env key F allow)mark target(u:state 64 F)p s:caller_path mark target u p s ->code s=Yh ->globals_check key allow(before_mark mark p)=true ->FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intro Path;induction Path as[Hit|k sh e q s v Off V Shape Path IH|a b s mid Off Run Path IH|k sh f args q s pc ls rt v mid Off Call Run Sh Rt Path IH];intros C Check.
- reflexivity.
- cbn[before_mark]in Check;rewrite Off in Check;exact(IH C Check).
- cbn[before_mark]in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as(A&B).
rewrite(IH(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)B);exact(globals_check_sound key _ Env _ A s mid None C Run).
- cbn[before_mark]in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as(A&B).
destruct Call as(vs&_&Look&_);rewrite C in Look.
assert(Cm:code mid=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
rewrite(IH Cm B);exact(Env f A vs pc ls rt Look(set_locals ls(dec_clock s))mid _ C Run).
Qed.
Local Opaque YkN.
Import Qbf QAk QbM QcB.
Definition YbCv:=before_mark route_mark Ybf.
Definition YbCw:=YaEE YI 3(Yi guestFn_alloc).
Definition wrapper_callees name:=if bool_decide(name=strlit "alloc")then YbCw else None.
Definition prefix_cap:=match scan_site_quote wrapper_callees YbCv with Some k=>k|None=>0 end.
Example prefix_price:scan_site_quote wrapper_callees YbCv=Some prefix_cap.
Proof. vm_compute;reflexivity. Qed.
End Qbr.
Module Qmw.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr.
Definition decoder_arenas:=fold_left Yqn(map strlit["tx_scalar_item";"tx_scalar_word";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item"])Yaff.
Lemma YbCx {F}:@YOp F decoder_arenas.
Proof. exact(@YaD9 F _ _(@Yafg F)). Qed.
Definition YbCy:=fold_left(check_name heap_key)(map strlit["rlp_decode_fully";"memzero";"bswap64";"u256_from_be";"tx_scalar_item";"tx_scalar_word";"tx_scalar_u256";"tx_to_item";"tx_bytes_item"])YbAZ.
Lemma decoder_heap_sound {F}:@global_env heap_key F(enabled YbCy).
Proof. apply(YoE(check_name heap_key)(fun tab=>@global_env heap_key F(enabled tab)));[apply YbAA|apply YbAa]. Qed.
Definition YbCz(pr:prog 64):=match pr with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YbD0:=match prefix_target(Yfd "tx")[]YyW with Some q=>q|_=>Skip end.
Definition YPl:=YbCz YbD0.
Definition YbD1:=match prefix_target(Yfd "lst")[strlit "tx"]YPl with Some q=>q|_=>Skip end.
Definition YJo:=YbCz YbD1.
Example tx_alloc_path:prefix_target(Yfd "tx")[]YyW=Some(DecCall(strlit "tx")One(strlit "alloc")[Const(n2w 400)]YPl).
Proof. reflexivity. Qed.
Example slices_decoder_path:prefix_target(Yfd "lst")[strlit "tx"]YPl=Some(DecCall(strlit "lst")(Comb[One;One])YbAz[RField 1(Var Local(strlit "top"));RField 2(Var Local(strlit "top"))]YJo).
Proof. reflexivity. Qed.
Example after_slices_path:prefix_target YbCB[strlit "tx"]YJo=Some(Seq YDz after_access).
Proof. reflexivity. Qed.
Example decoder_prefix_checks:arena_check decoder_arenas(before_mark(Yfd "tx")YyW)=true/\
arena_check decoder_arenas(before_mark(Yfd "lst")YPl)=true/\
arena_check decoder_arenas(before_mark YbCB YJo)=true/\
call_global_check heap_key(enabled YbCy)(before_mark(Yfd "lst")YPl)=true/\
call_global_check heap_key(enabled YbCy)(before_mark YbCB YJo)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YbD2 {F} mark q(u:state 64 F)p s:caller_path mark q u p s ->code s=Yh ->call_global_check heap_key(enabled YbCy)(before_mark mark p)=true ->FLOOKUP(globals u)heap_key=FLOOKUP(globals s)heap_key.
Proof.
intro Path;induction Path as[Hit|k sh e b s v Off V Sh Path IH|a b s mid Off Step Path IH|k sh f args b s pc ls rt v mid Off Enter Call Sh Rt Path IH];intros C Check.
- reflexivity.
- cbn[before_mark]in Check;rewrite Off in Check;exact(IH C Check).
- cbn[before_mark]in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as(L&R).
rewrite(IH(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)R);exact(YbI heap_key _(@decoder_heap_sound F)_ L _ _ _ C Step).
- cbn[before_mark]in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as(L&R).
destruct Enter as(vs&_&Look&_);rewrite C in Look;rewrite(IH(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)R).
exact(decoder_heap_sound f L _ _ _ _ Look(set_locals ls(dec_clock s))_ _ C Call).
Qed.
Definition Ynh:=Yi guestFn_decode_transaction.
Theorem YbD3 {F} (s t:state 64 F)rv:mapped s ->evaluate(Ynh,s)=(Some(panSem.Return rv),t) ->exists(entry finish:state 64 F),evaluate(YyW,entry)=(Some(panSem.Return rv),finish) /\
mapped entry/\Yy entry=Yy s/\Yy t=Yy finish.
Proof.
intros M Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc&z&_&T& ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in*end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yh)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yh(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YyW,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(evaluate(YyW,set_locals ls(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
exists(set_locals ls(dec_clock caller)),child;split;[exact Call|split;[exact M|split;reflexivity]].
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
End Qmw.
Module Qfs.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Qa7h Qdd Qa3B Qfv.
 
Lemma YbD4 {F} vs pc ls sh(s t:state 64 F)ret cell:lookup_code Yh(strlit "alloc")vs=Some(pc,(ls,sh)) ->mapped s ->evaluate(pc,set_locals ls s)=(Some(panSem.Return ret),t) ->YbBM s t cell.
Proof.
intros L M E hp fp sp P O Low;pose proof L as K;unfold lookup_code in K;rewrite Yew in K.
destruct(_&&_)%bool eqn:B in K;[|discriminate K];apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? a ? rest A R1];subst;clear R;inversion R1;subst;clear R1.
destruct a as[[size]| |];try discriminate A.
destruct(YzZ _ _ _ _ s t hp fp sp ret(proj1 M)P O L E)as(_&Fit&Ptr&Ord&Mem).
eexists;split;[exact Ptr|split;[exact Ord|split;[lia|rewrite Mem;reflexivity]]].
Qed.
Definition header_frame {F} (p:prog 64):=forall(s t:state 64 F)tab cell ret,mapped s ->Ya s(strlit "t")tab ->w2n cell+8<=w2n tab ->w2n tab+88<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YbBM s t cell.
Lemma header_return {F} e:@header_frame F(panLang.Return e).
Proof.
intros s t tab cell ret M T Low Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(_<=? _)in E;[injection E as _<-|discriminate E].
intros hp fp sp P O L;exists hp;split;[exact P|split;[exact O|split;reflexivity]].
Qed.
Lemma YbD5 {F} k sh e q:k<>strlit "t" ->@header_frame F q ->@header_frame F(Dec k sh e q).
Proof.
intros Ne IH s t tab cell ret M T Low Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&z&_&Body& ->).
assert(Tb:Ya(set_var k v s)(strlit "t")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
exact(IH(set_var k v s)z tab cell ret M Tb Low Fit Body).
Qed.
Lemma YbD6 {F} k sh f args q:f=strlit "alloc" ->k<>strlit "t" ->
@header_frame F q ->@header_frame F(DecCall k sh f args q).
Proof.
intros ->Ne IH s t tab cell ret M T Low Fit E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L;lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "t")tab)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
assert(Mb:mapped bound)by exact(YQ _(set_locals ls(dec_clock s))_ _ Call M).
exact(YbBN s bound last cell(YbD4 _ _ _ _(dec_clock s)_ _ _ L M Call)(IH bound last tab cell ret Mb Tb Low Fit Body)).
Qed.
Import Qg1.
Lemma header_store {F} e off q:off<88 ->@header_frame F q ->
@header_frame F(Seq(Store(increment(strlit "t")(n2w off))e)q).
Proof.
intros Off IH s t tab cell ret M T Low Fit E;destruct(YcO _ _ _ _ _ _ E)as(u&Write&End).
destruct(Ybl _ _ _ _ Write)as(Lu&Gu).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Clean:memory u cell=memory s cell)by(eapply(Yr6 s u(increment(strlit "t")(n2w off))e(tab+n2w off)%w(w2n tab));[exact M|apply Ybe;exact T|rewrite Yq by lia;lia|exact Write|lia]).
intros hp fp sp P O B;assert(Pu:YaK u hp fp sp)by(unfold YaK;rewrite Gu;exact P).
destruct(IH _ _ _ _ _(YQ _ _ _ _ Write M)Tu Low Fit End _ _ _ Pu O B)as(q' &Q&Ord&Grow&Mem).
exists q';split;[exact Q|split;[exact Ord|split;[exact Grow|congruence]]].
Qed.
Lemma YbD7 {F} a q:falls_through a=true ->YlJ no_reads a=true ->QaO.framed(strlit "t")a=true ->
@header_frame F q ->@header_frame F(Seq a q).
Proof.
intros Flow Read Frame IH s t tab cell ret M T Low Fit E;destruct(YaD _ _ _ _ _ Flow E)as(u&A&B).
pose proof(Yf7 _(@Yhb F)_ Read _ _ _(proj1 M)A)as MG.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(QaO.Ybi _ _ Frame _ _ _ A Logic.I);exact T).
intros hp fp sp P O H;assert(Pu:YaK u hp fp sp)by(unfold YaK;rewrite(f_equal snd MG:globals u=globals s);exact P).
destruct(IH _ _ _ _ _(YQ _ _ _ _ A M)Tu Low Fit B _ _ _ Pu O H)as(r&Q&Ord&Grow&Mem).
exists r;split;[exact Q|split;[exact Ord|split;[exact Grow|rewrite Mem,(f_equal fst MG:memory u=memory s);reflexivity]]].
Qed.
Definition constructor_tail:=match Yi guestFn_htab_new with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma YbD8 {F}:@header_frame F constructor_tail.
Proof.
unfold constructor_tail,Yi;cbn[guestFn_htab_new body].
repeat first[apply header_return|apply YbD5;[discriminate|]|eapply YbD6;[reflexivity|discriminate|]|lazymatch goal with|- header_frame(Seq(Store(Op asm.Add[_;Const(n2w ?off)])?e)?q)=>apply(header_store e off q);[vm_compute;reflexivity|]end|apply YbD7;[reflexivity|reflexivity|reflexivity|]].
Qed.
Theorem YbD9 {F} (s t:state 64 F)ret cell:mapped s ->evaluate(Yi guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->YbBM s t cell.
Proof.
intros M E hp fp sp P O Low;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Body& ->).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 M)in L.
destruct(YzZ _ _ _ _(dec_clock s)mid hp fp sp v(proj1 M)P O L Call)as(-> &Room&Ptr&Ord&Mem).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(T:Ya bound(strlit "t")hp)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(w2n(n2w 88:word 64))with 88 in Room.
destruct(YbD8 bound last hp cell ret(YQ _(set_locals ls(dec_clock s))_ _ Call M)T Low ltac:(pose proof(w2n_lt(Yab hp(n2w 88)));lia)Body _ _ _ Ptr Ord ltac:(lia))as(r&Q&Ok&Grow&Kept).
exists r;split;[exact Q|split;[exact Ok|split;[lia|exact(eq_trans Kept(f_equal(fun m=>m cell)Mem))]]].
Qed.
End Qfs.
Module QkR.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Qa7h Qdd Qa3B.
Import Qfs Qg1 Qfv.
Definition ts_key:=strlit "ts".
Definition YbDA {F} (p:prog 64):=forall(s t:state 64 F)base cell ret,mapped s ->FLOOKUP(globals s)ts_key=Some(ValWord base) ->w2n cell+8<=w2n base ->w2n base+72<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YbBM s t cell.
Definition YbDB off:exp 64:=Op asm.Add[Var Global ts_key;Const(n2w off)].
Lemma YbDC {F} (s:state 64 F)base off:FLOOKUP(globals s)ts_key=Some(ValWord base) ->eval s(YbDB off)=Some(ValWord(base+n2w off)%w).
Proof.
intro V;cbn[YbDB eval OPT_MMAP];rewrite V;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YbDD {F} off e q:off<72 ->@YbDA F q ->
@YbDA F(Seq(Store(YbDB off)e)q).
Proof.
intros Off IH s t base cell ret M T Low Fit E;destruct(YcO _ _ _ _ _ _ E)as(u&Write&End).
pose proof(proj2(Ybl _ _ _ _ Write))as G.
assert(Clean:memory u cell=memory s cell)by(eapply(Yr6 s u(YbDB off)e(base+n2w off)%w(w2n base));[exact M|apply YbDC;exact T|rewrite Yq by lia;lia|exact Write|lia]).
intros hp fp sp P O L;assert(Pu:YaK u hp fp sp)by(unfold YaK;rewrite G;exact P).
destruct(IH u t base cell ret(YQ _ _ _ _ Write M)ltac:(rewrite G;exact T)Low Fit End _ _ _ Pu O L)as(q' &Q&Ok&Grow&Kept).
exists q';split;[exact Q|split;[exact Ok|split;[exact Grow|congruence]]].
Qed.
Definition YbDE:=strlit "htab_new".
Lemma YbDF {F} (s z:state 64 F)vs pc ls rt v cell:lookup_code(code s)YbDE vs=Some(pc,(ls,rt)) ->mapped s ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->YbBM s z cell/\ FLOOKUP(globals z)ts_key=FLOOKUP(globals s)ts_key.
Proof.
intros L M E;assert(Fn:FLOOKUP Yh YbDE=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
split;[exact(YbD9(set_locals ls(dec_clock s))z v cell M E)|].
rewrite(proj1 M)in L;apply(YmU ts_key YbDE ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)E).
Qed.
Lemma YbDG {F} key es q:@YbDA F q ->@YbDA F(DecCall key One YbDE es q).
Proof.
intros IH s t base cell ret M Ts Low Fit E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&_&L&Call&Body& ->).
destruct(YbDF _ _ _ _ _ _ _ cell L M Call)as(Pre&G).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:FLOOKUP(globals bound)ts_key=Some(ValWord base))by exact(eq_trans G Ts).
exact(YbBN s bound last cell Pre(IH bound last base cell ret(YQ _(set_locals ls(dec_clock s))_ _ Call M)Tb Low Fit Body)).
Qed.
Lemma YbDH {F} key es q:@YbDA F q ->
@YbDA F(Seq(Call(Some(Some(Local,key),None))YbDE es)q).
Proof.
intros IH s t base cell ret M Ts Low Fit E;destruct(YaD(Call(Some(Some(Local,key),None))YbDE es)q s t ret eq_refl E)as(u&Done&Tail).
destruct(Yrh _ _ _ _ _ Done)as(vs&pc&ls&rt&v&z&_&L&Call& ->).
destruct(YbDF _ _ _ _ _ _ _ cell L M Call)as(Pre&G).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:FLOOKUP(globals bound)ts_key=Some(ValWord base))by exact(eq_trans G Ts).
exact(YbBN s bound t cell Pre(IH bound t base cell ret(YQ _(set_locals ls(dec_clock s))_ _ Call M)Tb Low Fit Tail)).
Qed.
Lemma YbDI {F} (s:state 64 F)key v hp fp sp:key<>strlit "heap_ptr" ->key<>strlit "frame_mem_ptr" ->key<>strlit "scratch_ptr" ->YaK s hp fp sp ->YaK(set_global key v s)hp fp sp.
Proof.
intros H1 H2 H3(P&Fp&S);unfold YaK;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat split;repeat destruct(decide _);congruence.
Qed.
Lemma fresh_return {F}:@YbDA F(Seq(Assign Global(strlit "journal_n")(Const(n2w 0)))(panLang.Return(Const(n2w 0)))).
Proof.
intros s t base cell ret M Ts Low Fit E;destruct(YaD(Assign Global(strlit "journal_n")(Const(n2w 0)))_ s t ret eq_refl E)as(u&A&B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _<-.
intros hp fp sp P O L;exists hp;split;[apply YbDI;discriminate||exact P|split;[exact O|split;reflexivity]].
Qed.
Definition YbDJ:=match Yi guestFn_state_fresh_tx with Seq _ q=>q|_=>Skip end.
Lemma YbDK {F}:@YbDA F YbDJ.
Proof.
unfold YbDJ,Yi;cbn[guestFn_state_fresh_tx body].
repeat first[apply fresh_return|apply YbDG|apply YbDH|lazymatch goal with|- YbDA(Seq(Store(Op asm.Add[_;Const(n2w ?off)])?e)?q)=>apply(YbDD off e q);[vm_compute;reflexivity|]end].
Qed.
Theorem YbDL {F} (s t:state 64 F)ret cell:mapped s ->evaluate(Yi guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->YbBM s t cell.
Proof.
intros M E hp fp sp Ptr O Below;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first YbDJ,s)=(Some(panSem.Return ret),t))in E.
destruct(YaD first YbDJ s t ret eq_refl E)as(u&Allocate&Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)])as[[pc[ls sh]]|]eqn:L;[|discriminate Allocate];destruct(clock s=?0)in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _)in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _)in Allocate;[injection Allocate as<-|discriminate Allocate].
rewrite(proj1 M)in L;destruct(YzZ _ _ _ _(dec_clock s)z hp fp sp v(proj1 M)Ptr O L Call)as(-> &Room&Q&Ok&Mem).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Mb:mapped bound)by exact(YQ _(set_locals ls(dec_clock s))_ _ Call M).
assert(Ts:FLOOKUP(globals bound)ts_key=Some(ValWord hp))by(unfold bound;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pb:YaK bound(Yab hp(n2w 72))fp sp)by(apply(YbDI(set_locals(locals s)z)ts_key(ValWord hp));[discriminate|discriminate|discriminate|exact Q]).
change(w2n(n2w 72:word 64))with 72 in Room.
destruct(YbDK bound t hp cell ret Mb Ts Below ltac:(pose proof(w2n_lt(Yab hp(n2w 72)));lia)Finish _ _ _ Pb Ok ltac:(lia))as(next&Pt&Ot&Grow&Clean).
exists next;split;[exact Pt|split;[exact Ot|split;[lia|exact(eq_trans Clean(f_equal(fun m=>m cell)Mem))]]].
Qed.
End QkR.
Module Qa7k.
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
Import QN QT QU Qyo QBw QbJ QeY Qa0 QaG Qbb Qy2 QcJ QdU QZ QaY Qay Qa0W Qad.
Open Scope N_scope.
Local Opaque evaluate.
Definition YbDM:=strlit "i".
Definition be_address:exp 64:=Op asm.Add[Var Local(strlit "dst");Var Local YbDM].
Definition YbDN:=match Yi guestFn_rlp_put_be with Dec _ _ _(Seq(While _ b)_)=>b|_=>Skip end.
Lemma YbDO {F} (s t:state 64 F)dst i size:Ya s(strlit "dst")dst ->Ya s YbDM i ->0<w2n i<=size ->w2n dst+size<=dimword 64 ->evaluate(YbDN,s)=(None,t) ->Ya t(strlit "dst")dst/\Ya t YbDM(i-n2w 1)%w/\
globals t=globals s/\YdH s t(w2n dst)size.
Proof.
intros D I Range Fit E.
destruct(Ya3 _ _ _ _ E)as(u&Down&Rest).
destruct(YcY _ _ _ _ Down)as(v&V& ->).
cbn[eval OPT_MMAP]in V;rewrite I in V;injection V as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Iu:Ya u YbDM(i-n2w 1)%w)by(unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya3 _ _ _ _ Rest)as(z&Store&SetV).
assert(A:eval u be_address=Some(ValWord(dst+(i-n2w 1))%w))by(cbn[be_address eval OPT_MMAP];rewrite Du,Iu;change(Some(ValWord(dst+((i-n2w 1)+n2w 0))%w)=Some(ValWord(dst+(i-n2w 1))%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n i);lia]).
assert(Bound:w2n dst<=w2n(dst+(i-n2w 1))%w<w2n dst+size).
{ replace(i-n2w 1)%w with(n2w(w2n(i-n2w 1)%w):word 64)by apply n2w_w2n.
rewrite Yq by lia;lia. }
destruct(YEV _ _ u z _ _ _ A Bound Store)as(L&G&Mem).
destruct(YcY _ _ _ _ SetV)as(w&W& ->).
split;[|split;[|split;[exact G|exact Mem]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;assumption.
Qed.
Lemma YbDP {F} size dst:w2n dst+size<=dimword 64 ->forall i(s t:state 64 F),Ya s(strlit "dst")dst ->Ya s YbDM i ->w2n i<=size ->evaluate(While(positive_guard YbDM)YbDN,s)=(None,t) ->globals t=globals s/\YdH s t(w2n dst)size.
Proof.
intros Fit i;remember(w2n i)as k eqn:Rank;revert i Rank.
induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros i ->s t D I Range E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(positive_guard YbDM))as[[[w]| |]|]eqn:Test;try discriminate E.
destruct(negb _)eqn:Taken;[|injection E as<-;split;[reflexivity|intros a _;reflexivity]].
apply Bool.negb_true_iff in Taken.
assert(Nonzero:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(Ya7Y _ _ _ Test Nonzero)as(j&J&Pos).
unfold Ya in J;rewrite I in J;injection J as<-.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YbDN,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(Y01 YbDN eq_refl _ _ _ Run);destruct r;contradiction||discriminate E. }
destruct(YbDO(dec_clock s)u dst i size D I(conj Pos Range)Fit Run)as(Du&Iu&Gu&Mu).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n i);lia]).
destruct(IH(w2n(i-n2w 1)%w)ltac:(rewrite Pred;lia)_ eq_refl u t Du Iu ltac:(lia)E)as(Gt&Mt).
split;[exact(eq_trans Gt Gu)|intros a A;exact(eq_trans(Mt a A)(Mu a A))].
Qed.
Theorem YbDQ {F} (s t:state 64 F)dst len ret:Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+w2n len<=dimword 64 ->evaluate(Yi guestFn_rlp_put_be,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YdH s t(w2n dst) (w2n len).
Proof.
intros D Narg Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&Value&Run& ->).
change(FLOOKUP(locals s)(strlit "n")=Some v)in Value;rewrite Narg in Value;injection Value as<-.
destruct(Ydv _ _ _ _ _(fun a b w=>YaGD _ YbDN a b w eq_refl)Run)as(u&Loop&Ret).
pose proof(Ypj _ _ _ Ret)as ->.
eapply(YbDP(w2n len)dst Fit len(set_var YbDM(ValWord len)s)u);[| |lia|exact Loop];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D||reflexivity.
Qed.
Import QLJ Qa0C.
Lemma YbDR {F} fuel:forall(s t:state 64 F)w n,Ya s(strlit "v")w ->Ya s(strlit "n")(n2w n) ->w2n w<256^fuel ->evaluate(Ya6l,s)=(None,t) ->exists len,Ya t(strlit "n")(n2w len) /\len<=n+fuel.
Proof.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t w n W Count Bound E;unfold Ya6l in E;rewrite evaluate_eqn in E;cbn[evaluate_body Ya6i eval]in E;rewrite W in E;cbn[ValWord asm.word_cmp]in E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;injection E as<-;exists n;split;[exact Count|lia].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
assert(Nz:0<w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q|];[assert(w=n2w 0)as Eq by(apply word_eq_w2n;exact Q);apply(proj2(bool_decide_spec _))in Eq;congruence|lia]).
assert(Pos:fuel<>0)by(intros ->;cbn in Bound;lia).
assert(Small:w2n(word_lsr w 8)<256^(fuel-1)).
{ rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;change(w2n w<256*256^(fuel-1)).
rewrite<-N.pow_succ_r';replace(N.succ(fuel-1))with fuel by lia;exact Bound. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(b:=Seq(Ya6e(strlit "v"))(Ya6k guestFn_rlp_be_len))in*.
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Y01 b eq_refl _ _ _ Body);destruct r;contradiction||discriminate E. }
pose proof(Ya6f(strlit "v") (Ya6k guestFn_rlp_be_len) (dec_clock s)w W eq_refl)as V;fold b in V;rewrite Body in V.
pose proof(Yo2(strlit "n")b 1 eq_refl(dec_clock s) (n2w n)Count)as Inc;rewrite Body in Inc;cbn[YuN]in Inc;rewrite word_add_n2w in Inc.
destruct(IH(fuel-1)ltac:(lia)u t _(n+1)V Inc Small E)as(len&L&B).
exists len;split;[exact L|lia].
Qed.
Theorem YbDS {F} (s t:state 64 F)w ret:Ya s(strlit "v")w ->evaluate(Yi guestFn_rlp_be_len,s)=(Some(panSem.Return ret),t) ->exists len,ret=ValWord(n2w len) /\len<=8.
Proof.
intros W E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last& [= <-] &Run& ->).
destruct(Ydv _ _ _ _ _(fun a b w=>YaGD _(Seq(Ya6e(strlit "v"))(Ya6k guestFn_rlp_be_len))a b w eq_refl)Run)as(u&Loop&Ret).
set(start:=set_var(strlit "n")(ValWord(n2w 0))s)in*.
assert(V:Ya start(strlit "v")w)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Nn:Ya start(strlit "n")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbDR 8 start u w 0 V Nn(w2n_lt w)Loop)as(len&L&Bound).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite L in Ret;destruct(_<=? _)in Ret;[injection Ret as<- _|discriminate Ret];exists len;auto.
Qed.
End Qa7k.
Module Qa7l.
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
Import QN QT QU Qyo QBw QbJ QeY Qa0 QaG Qbb Qy2 QcJ QdU QZ QaY Qay Qa0W Qad.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa7k QLJ Qa0C QbR Qat QaE QbM QcB Qa1Z QoP QcT QmB QGJ Qv8 Qdf QdP Qsw Qa0t QQ Qoe Ql2.
Definition YbDT:prog 64:=panLang.Return(Const(n2w 0)).
Lemma YbDU {F} key rest b:counter_effect key rest=Some 0 ->let body:=Seq(Yw3 key)rest in @Yci F YI body b ->let loop:=While(QGJ.positive_guard key)body in forall(s:state 64 F)r t k,mapped s ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YI loop s=Some k ->k<=YI loop+(YI loop+b)*YuD w2n s key.
Proof.
intros Keep body Paid loop s r t k M E Ok W.
eapply(Ynt YI _ _(fun st j=>mapped st/\ j=YuD w2n st key)b);
[|exact(conj M eq_refl)|exact E|exact Ok|exact W].
intros st j v res u[Map ->]G Nz _ Run Good;split;[intros h H;exact(Paid(dec_clock st)_ _ _ Map Run Good H)|].
destruct(YaKK _ _ _ G Nz)as(w&Local&Pos);rewrite(Ywj _ _ _ _ Local).
pose proof(Ya2M key rest(dec_clock st)w Local Keep)as Step;fold body in Step;rewrite Run in Step.
assert(Pred:w2n(w-n2w 1)%w=w2n w-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n w);lia]).
destruct res as[[]|];try exact Pos;try contradiction.
exists(w2n w-1);split;[lia|split;[exact(YQ _ _ _ _ Run Map)|rewrite(Ywj _ _ _ _ Step);lia]].
Qed.
Definition YbDV n:=2+(1+((4+(4+15)*n)+2)).
Lemma YbDW {F} (s:state 64 F)len:mapped s ->Ya s(strlit "n")len ->YbM s(Yi guestFn_rlp_put_be) (YbDV(w2n len)).
Proof.
intros M Len r t k E ok W;unfold YbDV.
change(Yi guestFn_rlp_put_be)with(Dec YbDM One(Var Local(strlit "n")) (Seq Ya6m YbDT))in E,W.
refine(Yq4 _ _ _ _ _ _ _ _ _ _ E ok W);intros v Init u o h;change(FLOOKUP(locals s)(strlit "n")=Some v)in Init;rewrite Len in Init;injection Init as<-.
set(entry:=set_var YbDM(ValWord len)s).
apply(YHh Ya6m YbDT _ 2 entry M).
- intros res last j Run nt J.
pose proof(YbDU YbDM(Ya6k guestFn_rlp_put_be)15 eq_refl(@Ye8 F YvH Yza YbDN 15 eq_refl)entry res last j M Run nt J)as Cost.
assert(I:Ya entry YbDM len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(Ywj _ _ _ _ I)in Cost;exact Cost.
- exact(@Ye8 F YvH Yza YbDT 2 eq_refl).
Qed.
End Qa7l.
Module QF1.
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
Import QN QT QU Qyo QBw QbJ QeY Qa0 QaG Qbb Qy2 QcJ QdU QZ QaY Qay Qa0W Qad.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa7k QLJ Qa0C QbR Qat QaE QbM QcB Qa1Z QoP QcT QmB QGJ Qv8 Qdf QdP Qsw Qa0t QQ Qoe Ql2 Qa7l Qsz QhI QcS.
Definition Y2C:=Yi guestFn_rlp_encode_word.
Definition YbDX:=match Y2C with Seq a(Seq b _)=>(a,b)|_=>(Skip,Skip)end.
Definition YbDY:=match Y2C with Seq _(Seq _ b)=>b|_=>Skip end.
Definition YbDZ:=match YbDY with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition YbDa:=match YbDZ with Seq a _=>a|_=>Skip end.
Definition YbDb:=match YbDZ with Seq _(Seq a _)=>a|_=>Skip end.
Definition YbDc:=match YbDZ with Seq _(Seq _ b)=>b|_=>Skip end.
Local Opaque Yh affine_prices.
Lemma YbDd {F} (s:state 64 F)f es price:
(forall vs p ls sh,OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(p,(ls,sh)) ->YbM(set_locals ls(dec_clock s))p price) ->YbM s(Call(Some(None,None))f es) (YI(Call(Some(None,None))f es)+price).
Proof.
intros Paid r t k E Ok W;rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0);[injection W as<-;lia|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(p,entry))as[res u]eqn:R.
assert(Good:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI p entry)as(j&J);rewrite J in W.
pose proof(Paid _ _ _ _ eq_refl L res u j R Good J);destruct res as[[]|];injection W as<-;lia.
Qed.
Lemma length_price {F}:@Yci F YI(Yi guestFn_rlp_be_len)113.
Proof.
eapply(@YJn F(affine_prices 1) (strlit "rlp_be_len") (@Y9j F 1) (strlit "rlp_be_len") [(strlit "v",One)]_ One);vm_compute;reflexivity.
Qed.
Lemma YbDe {F} (s:state 64 F)n:mapped s ->Ya s(strlit "ll")(n2w n) ->n<=8 ->YbM s YbDb(6+161).
Proof.
intros M Len Bound;unfold YbDb,YbDZ,YbDY,Y2C;cbn[Yi guestFn_rlp_encode_word body].
apply YbDd;intros vs pc ls sh Args Look.
cbn[OPT_MMAP]in Args;destruct(eval s(Op asm.Add _))as[dst|]in Args;[|discriminate Args].
destruct(eval s(Var Local(strlit "w")))as[w|]in Args;[|discriminate Args].
change(eval s(Var Local(strlit "ll"))=Some(ValWord(n2w n)))in Len;rewrite Len in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(Yi guestFn_rlp_put_be,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros r t k E Ok W;eapply N.le_trans;[refine(YbDW _(n2w n)_ _ _ _ _ E Ok W);[exact M|]|].
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold YbDV;rewrite w2n_n2w,N.mod_small by(change(n<18446744073709551616);lia);lia.
Qed.
End QF1.
Module Qfu.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS.
Definition YbDf {F} (s t:state 64 F) (dst:word 64) (ret:panSem.v 64):=exists n,1<=n<=9/\ret=ValWord(n2w n) /\globals t=globals s/\YdH s t(w2n dst)n.
Lemma Yl7 {F} (s t:state 64 F)e w ret:eval s e=Some(ValWord w) ->evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->ret=ValWord w/\t=empty_locals s.
Proof. intros V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E;destruct(_<=? _)in E;[injection E as<- <-;auto|discriminate E]. Qed.
Lemma YbDg {F} (s t:state 64 F)g value tail ret dst:Ya s(strlit "dst")dst ->evaluate(Seq(If g(Seq(StoreByte(loc "dst")value)(panLang.Return(Const(n2w 1))))Skip)tail,s)=(Some(panSem.Return ret),t) ->YbDf s t dst ret \/evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intros D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;right;exact E. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(StoreByte(loc "dst")value,s))as[[err|]u]eqn:Store.
{ rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;change(eval s(loc "dst")=Some(ValWord dst))in D;rewrite D in Store.
destruct(eval s value)as[[[v]| |]|]in Store;try discriminate E;try(injection Store as<- _;discriminate E).
cbn[ValWord]in Store;destruct(mem_store_byte _ _ _ _ _)in Store;[discriminate Store|injection Store as<- _;discriminate E]. }
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;injection E as<- <-.
destruct(YEV(loc "dst")value s u dst(w2n dst)1 D ltac:(lia)Store)as(_&G&Mem).
left;exists 1;split;[lia|split;[reflexivity|split;[exact G|exact Mem]]].
Qed.
Definition YbDh key:=Call(Some(None,None))(strlit "rlp_put_be")
[increment(strlit "dst")(n2w 1);Var Local key;loc "ll"].
Definition YbDi prefix key:=Seq(StoreByte(loc "dst")prefix)(Seq(YbDh key)YbDc).
Definition YbDj prefix key:=DecCall(strlit "ll")One(strlit "rlp_be_len")[Var Local key](YbDi prefix key).
Lemma YbDk {F} key(s t:state 64 F)dst n:code s=Yh ->Ya s(strlit "dst")dst ->Ya s(strlit "ll")(n2w n) ->n<=8 ->w2n dst+9<=dimword 64 ->evaluate(YbDh key,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdH s t(w2n dst+1)n.
Proof.
intros C D Len Small Fit E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&v&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[increment(strlit "dst")(n2w 1);Var Local key;loc "ll"]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite(Ybe _ _ _ _ D)in Args.
destruct(eval s(Var Local key))as[w|]in Args;[|discriminate Args].
change(eval s(loc "ll")=Some(ValWord(n2w n)))in Len;rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(Yi guestFn_rlp_put_be,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:Ya entry(strlit "dst")(dst+n2w 1)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Start:w2n(dst+n2w 1)%w=w2n dst+1)by(rewrite Yq by lia;reflexivity).
assert(Length:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(n<18446744073709551616);lia]).
destruct(YbDQ entry z _ _ _ B Nn ltac:(rewrite Start,Length;lia)Run)as(G&Outside).
rewrite Start,Length in Outside;split;[reflexivity|split;[exact G|exact Outside]].
Qed.
Lemma YbDl {F} prefix key(s t:state 64 F)dst n ret:code s=Yh ->Ya s(strlit "dst")dst ->Ya s(strlit "ll")(n2w n) ->n<=8 ->w2n dst+9<=dimword 64 ->evaluate(YbDi prefix key,s)=(Some(panSem.Return ret),t) ->YbDf s t dst ret.
Proof.
intros C D Len Small Fit E;destruct(Yb90 _ _ _ _ _ _ E)as(u&Store&Rest).
destruct(YaD(YbDh key)YbDc u t ret eq_refl Rest)as(z&Write&Ret).
destruct(YEV(loc "dst")_ s u dst(w2n dst)1 D ltac:(lia)Store)as(Lu&Gu&First).
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite Lu;exact D).
assert(Nu:Ya u(strlit "ll")(n2w n))by(unfold Ya;rewrite Lu;exact Len).
destruct(YbDk key u z dst n(eq_trans(evaluate_code_invariant _ _ _ _ Store)C)Du Nu Small Fit Write)as(Lz&Gz&RestBytes).
assert(Nz:Ya z(strlit "ll")(n2w n))by(unfold Ya;rewrite Lz;exact Nu).
assert(Rv:eval z(Op asm.Add[Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ cbn[eval loc OPT_MMAP];rewrite Nz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(Yl7 _ _ _ _ _ Rv Ret)as(-> & ->);exists(1+n);split;[lia|split;[reflexivity|split;[exact(eq_trans Gz Gu)|]]].
intros a Outside;change(memory z a=memory s a);rewrite RestBytes by(destruct Outside;[left|right];lia);apply First;destruct Outside;[left|right];lia.
Qed.
Lemma YbDm {F} prefix key(s t:state 64 F)dst w ret:code s=Yh ->Ya s(strlit "dst")dst ->Ya s key w ->w2n dst+9<=dimword 64 ->evaluate(YbDj prefix key,s)=(Some(panSem.Return ret),t) ->YbDf s t dst ret.
Proof.
intros C D W Fit Long.
destruct(Ybb _ _ _ _ _ _ _ _ Long)as(vs&pc&ls&sh&len&mid&last&Args&Look&Measure&Write& ->).
change(OPT_MMAP(eval s)[Var Local key]=Some vs)in Args;cbn[OPT_MMAP loc eval]in Args;rewrite W in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yi guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(V:Ya entry(strlit "v")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDS entry mid w len V Measure)as(n& -> &Small).
pose proof(Yf7 no_reads(@Yhb F) (Yi guestFn_rlp_be_len)eq_refl entry mid _ C Measure)as Data.
lazymatch type of Write with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:Ya bound(strlit "ll")(n2w n))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbDl prefix key bound last dst n ret(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C)Db Nb Small Fit Write)as(k&K&R&G&Outside).
exists k;split;[exact K|split;[exact R|split;[exact(eq_trans G(f_equal snd Data))|]]].
intros a A;change(memory last a=memory s a);rewrite Outside by exact A;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity.
Qed.
Theorem YbDn {F} (s t:state 64 F)dst w ret:code s=Yh ->Ya s(strlit "dst")dst ->Ya s(strlit "w")w ->w2n dst+9<=dimword 64 ->evaluate(Y2C,s)=(Some(panSem.Return ret),t) ->YbDf s t dst ret.
Proof.
intros C D W Fit E;destruct(YbDg _ _ _ _ _ _ _ D E)as[Done|Rest];[exact Done|].
destruct(YbDg _ _ _ _ _ _ _ D Rest)as[Done|Long];[exact Done|].
exact(YbDm(Op asm.Add[Const(n2w 128);loc "ll"]) (strlit "w")s t dst w ret C D W Fit Long).
Qed.
Theorem YbDo {F} (s t:state 64 F)dst len ret:code s=Yh ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+9<=dimword 64 ->evaluate(Yi guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->YbDf s t dst ret.
Proof.
intros C D Len Fit E;destruct(YbDg _ _ _ _ _ _ _ D E)as[Done|Long];[exact Done|].
exact(YbDm(Op asm.Add[loc "base";Const(n2w 55);loc "ll"]) (strlit "n")s t dst len ret C D Len Fit Long).
Qed.
End Qfu.
Module Qml.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR.
Definition YbDp:prog 64:=Call(Some(None,None)) (strlit "state_fresh_tx") [].
Definition YbDq:prog 64:=Assign Global(strlit "bal_index") (Op asm.Add[loc "index";Const(n2w 1)]).
Definition YbDr:=match Yai with Seq _(Seq _ q)=>q|_=>Skip end.
Lemma Yaun:Yai=Seq YbDp(Seq YbDq YbDr).
Proof. reflexivity. Qed.
Import ProtectedGlobal Qa2.
Lemma YbDs {F} (s t:state 64 F)ret:code s=Yh ->evaluate(Yi guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "bo")=FLOOKUP(globals s)(strlit "bo").
Proof.
intros C E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first YbDJ,s)=(Some(panSem.Return ret),t))in E.
destruct(YaD first YbDJ s t ret eq_refl E)as(u&A&Tail).
pose proof(YbI(strlit "bo")_(@Ybx F(strlit "bo")8)YbDJ ltac:(vm_compute;reflexivity)u t _(eq_trans(evaluate_code_invariant _ _ _ _ A)C)Tail)as End;rewrite End.
unfold first in A;rewrite evaluate_eqn in A;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in A.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate A];destruct(clock s=?0);[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;rewrite C in L.
exact(Ybx(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))z _ C B).
Qed.
Theorem YbDt {F} (s t:state 64 F)ret:mapped s ->evaluate(Yai,s)=(Some(panSem.Return ret),t) ->exists enc,reached Yai s YbDr enc/\
evaluate(YbDr,enc)=(Some(panSem.Return ret),t) /\ locals enc=locals s/\
FLOOKUP(globals enc)(strlit "bo")=FLOOKUP(globals s)(strlit "bo") /\
(forall cell,YbBM s enc cell).
Proof.
intros M E;rewrite Yaun in E.
destruct(YaD YbDp _ s t ret eq_refl E)as(u&Fresh&Tail).
destruct(YaD YbDq _ u t ret eq_refl Tail)as(enc&Wrote&Run).
assert(R:reached Yai s YbDr enc).
{ rewrite Yaun;eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|apply seq_right_run;exact Wrote]. }
destruct(YbE _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&sh&v&z&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "state_fresh_tx")=Some([],(Yi guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
unfold YbDq in Wrote;rewrite evaluate_eqn in Wrote;cbn[evaluate_body]in Wrote.
destruct(eval _ _)as[idx|]in Wrote;[|discriminate Wrote];destruct(is_valid_value _ _ _ _)in Wrote;[injection Wrote as<-|discriminate Wrote].
eexists;split;[exact R|split;[exact Run|split;[reflexivity|split]]].
- cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact(YbDs(set_locals ls(dec_clock s))z v(proj1 M)Body).
-
intro a;intros hp fp sp Ptr Ok Low.
destruct(YbDL(set_locals ls(dec_clock s))z v a M Body hp fp sp Ptr Ok Low)as(next&P&O&Grow&Cell).
exists next;split;[|split;[exact O|split;assumption]].
exact(YbDI(set_locals(locals s)z) (strlit "bal_index")idx _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P).
Qed.
End Qml.
Module Qmb.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR.
Fixpoint length_reader allow(p:prog 64):bool:=match p with|Seq a b=>length_reader allow a&&length_reader allow b|Call None f _=>allow f|_=>YlJ allow p end.
Lemma YbDu {F} allow(Env:@read_env F allow)p:length_reader allow p=true ->@Y3U F p.
Proof.
induction p;try solve[apply(Yf7 _ Env)].
- cbn[length_reader];intros Q s t r C E;apply andb_true_iff in Q as(A&B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o u]eqn:U;pose proof(IHp1 A _ _ _ C U)as Data.
destruct o;[injection E as<- <-;exact Data|].
exact(eq_trans(IHp2 B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ U)C)E)Data).
- destruct o;[apply(Yf7 _ Env)|].
intros Q s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock s=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:U;pose proof(Env _ Q _ _ _ _ L(set_locals ls(dec_clock s))_ _ C U)as Data.
destruct o as[[]|];try solve[injection E as<- <-;exact Data].
destruct(negb _);injection E as<- <-;exact Data.
Qed.
Fixpoint reader_env(names:list mlstring):mlstring->bool:=match names with[]=>no_reads|f::tail=>grant f(reader_env tail)end.
Fixpoint check_readers(names:list mlstring):bool:=match names with[]=>true|f::tail=>check_readers tail&&match FLOOKUP Yh f with Some(_,(body,_))=>length_reader(reader_env tail)body|None=>false end end.
Lemma YbDv {F} names:check_readers names=true ->@read_env F(reader_env names).
Proof.
induction names as[|f names IH];[intros _;apply Yhb|].
cbn[check_readers reader_env];intros H;apply andb_true_iff in H as(Tail&Head).
apply Ya8j;[auto|];intros vs pc ls sh Look.
unfold lookup_code in Look;destruct(FLOOKUP Yh f)as[[ps[b shape]]|]eqn:D;[|discriminate Head].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
apply(YbDu _(IH Tail)_ Head).
Qed.
Definition YbDw:=map strlit["auth_list_payload_len";"auth_payload_len";"rlp_word_encoded_len";
"tx_u256_encoded_len";"u256_byte_length";"u256_bit_length";"bit_length64";"access_list_payload_len";
"rlp_list_header_len";"rlp_header_len";"rlp_be_len"].
Lemma YbDx:check_readers YbDw=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbDy {F}:@Y3U F(Yi guestFn_tx_encode_bound).
Proof.
apply(YbDu _(YbDv YbDw YbDx));vm_compute;reflexivity.
Qed.
Definition YbDz:=Yi guestFn_tx_encode_generic.
Definition YbE0:=match YbDz with DecCall _ _ _ _(DecCall _ _ _ _ body)=>body|_=>Skip end.
Definition YbE1:=DecCall(strlit "buf")One(strlit "alloc")[loc "bound"]YbE0.
Lemma YbE2:YbDz=DecCall(strlit "bound")One(strlit "tx_encode_bound")[loc "tx"]YbE1.
Proof. reflexivity. Qed.
Import Qml Qa2Z.
End Qmb.
Module Qua.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qfu Qml Qa2t Qa28.
Lemma YbE3 {F} (s t:state 64 F)ret:code s=Yh ->evaluate(Yi guestFn_u256_byte_length,s)=(Some(panSem.Return ret),t) ->exists n,ret=ValWord n/\w2n n<=32.
Proof.
intros C E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&bits&mid&last&Args&Look&Call&Run& ->).
assert(Fn:FLOOKUP Yh(strlit "u256_bit_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yi guestFn_u256_bit_length,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YaWu(set_locals ls(dec_clock s))mid bits C Call)as(w& -> &Small).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Nn:Ya entry(strlit "n")w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(n:=word_lsr(w+n2w 7)%w 3).
assert(Result:eval entry(panLang.Shift ast.Lsr(increment(strlit "n")(n2w 7)) (Const(n2w 3)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybe _ _ _ _ Nn);reflexivity. }
destruct(Yl7 _ _ _ _ _ Result Run)as(-> &_);exists n;split;[reflexivity|].
unfold n;rewrite w2n_lsr,Yq by(change(dimword 64)with 18446744073709551616;lia);change((w2n w+7)/8<=32);lia.
Qed.
Import Qy2 Qdf QdP.
Definition YbE4:=Yi guestFn_u256_to_be_min.
Definition YbE5:=match YbE4 with DecCall _ _ _ _(Dec _ _ _(Seq(While _ b)_))=>b|_=>Skip end.
Definition YbE6:=While(Cmp asm.Lower(loc "i")(loc "len"))YbE5.
Lemma YbE7 {F} (s t:state 64 F)r:evaluate(YbE5,s)=(r,t) ->YaBb r.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[YbE5 YbE4 Yi guestFn_u256_to_be_min body evaluate_body]in E.
destruct(eval s _)as[v|];[destruct(bool_decide _)|];try solve[injection E as<- _;exact Logic.I].
lazymatch type of E with context[evaluate(?b,?st)]=>destruct(evaluate(b,st))as[o u]eqn:Bind end;injection E as<- <-.
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(OPT_MMAP _ _)in Bind;[destruct(lookup_code _ _ _)as[[p[ls sh]]|]in Bind|];try solve[injection Bind as<- _;exact Logic.I].
destruct(clock _=?0)in Bind;[injection Bind as<- _;exact Logic.I|];rewrite fix_clock_evaluate in Bind.
destruct(evaluate(p,_))as[[res|]z]eqn:Run in Bind;try destruct res;try solve[injection Bind as<- _;exact Logic.I].
destruct(_&&_)%bool in Bind;[|injection Bind as<- _;exact Logic.I].
lazymatch type of Bind with context[evaluate(?b,?st)]=>destruct(evaluate(b,st))as[a w]eqn:Tail;injection Bind as<- _;exact(Y01 b eq_refl _ _ _ Tail)end.
Qed.
Lemma YbE8 {F} (s t:state 64 F)dst i len:code s=Yh ->Ya s(strlit "out")dst ->Ya s(strlit "i")i ->w2n i<len ->w2n dst+len<=dimword 64 ->evaluate(YbE5,s)=(None,t) ->globals t=globals s/\YdH s t(w2n dst)len.
Proof.
intros C D I Inside Fit E;destruct(YdV _ _ _ _ _ _ E)as(pos&last&_&Bind& ->).
destruct(Yhf _ _ _ _ _ _ _ Bind)as(vs&pc&ls&sh&limb&mid&z&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "u256_limb")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "i",One)],(Yi guestFn_u256_limb,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(C:code(set_var(strlit "pos")pos s)=Yh)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(Yf7 no_reads(@Yhb F) (Yi guestFn_u256_limb)eq_refl entry mid _ C Call)as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(staged:=st)in*end.
assert(Dst:Ya staged(strlit "out")dst)by(unfold staged,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Idx:Ya staged(strlit "i")i)by(unfold staged,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
destruct(Ya3 _ _ _ _ Body)as(u&Store&End).
assert(A:eval staged(Op asm.Add[loc "out";loc "i"])=Some(ValWord(dst+i)%w))by(cbn[eval loc OPT_MMAP];rewrite Dst,Idx;change(Some(ValWord(dst+(i+n2w 0))%w)=Some(ValWord(dst+i)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(R:w2n dst<=w2n(dst+i)%w<w2n dst+len)by(assert(H:w2n(dst+i)%w=w2n dst+w2n i)by(rewrite<-(n2w_w2n i)at 1;apply Yq;lia);lia).
destruct(YEV _ _ staged u _ _ _ A R Store)as(_&G&Mem).
destruct(YcY _ _ _ _ End)as(x&_& ->).
split;[exact(eq_trans G(f_equal snd Data))|intros a Out;change(memory u a=memory s a);rewrite Mem by exact Out;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity].
Qed.
Lemma YbE9 {F} (s t:state 64 F)dst len:code s=Yh ->Ya s(strlit "out")dst ->Ya s(strlit "len")len ->w2n dst+w2n len<=dimword 64 ->evaluate(YbE6,s)=(None,t) ->Ya t(strlit "len")len/\globals t=globals s/\YdH s t(w2n dst)(w2n len).
Proof.
remember(clock s)as fuel;revert s t Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t ->C D Len Fit E;unfold YbE6 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:Test.
2:{ injection E as<-;split;[exact Len|split;[reflexivity|intros a _;reflexivity]]. }
apply Bool.negb_true_iff in Test;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(lower_true _ _ _ _ G Nz)as(i&upper&I&U&Inside);change(FLOOKUP(locals s)(strlit "len")=Some(ValWord upper))in U;rewrite Len in U;injection U as<-.
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(YbE5,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YbE7 _ _ _ Step);destruct r;contradiction||discriminate E. }
destruct(YbE8(dec_clock s)u dst i(w2n len)C D I Inside Fit Step)as(G1&Mem1).
pose proof(YhO(strlit "len")YbE5 0 eq_refl(dec_clock s)len Len)as Lu.
pose proof(YhO(strlit "out")YbE5 0 eq_refl(dec_clock s)dst D)as Du.
rewrite Step,(proj1 WORD_ADD_0)in Lu,Du.
pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock u<=clock s-1)in T.
destruct(IH(clock u)ltac:(lia)u t eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Du Lu Fit E)as(L&G2&Mem2).
split;[exact L|split;[exact(eq_trans G2 G1)|intros a A;exact(eq_trans(Mem2 a A)(Mem1 a A))]].
Qed.
Theorem YbEA {F} (s t:state 64 F)dst ret:code s=Yh ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(YbE4,s)=(Some(panSem.Return ret),t) ->exists len,ret=ValWord len/\ w2n len<=32/\globals t=globals s/\YdH s t(w2n dst)(w2n len).
Proof.
intros C D Fit E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&mid&done_&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yi guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(YbE3 entry mid v C Call)as(len& -> &Small).
pose proof(YbDu _(@YbDv F YbDw YbDx) (Yi guestFn_u256_byte_length)eq_refl entry mid _ C Call)as Data.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last& [= <-] &Both& ->).
destruct(Ydv YbE6 _ _ _ _(fun a b w H=>Yb98 _ _(@YbE7 F)a b _ H)Both)as(u&Loop&Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(L:Ya start(strlit "len")len)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P:Ya start(strlit "out")dst)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
destruct(YbE9 start u dst len(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)P L ltac:(lia)Loop)as(Lu&Gu&Mem).
destruct(Yl7 u last(loc "len")len ret Lu Ret)as(-> & ->).
exists len;split;[reflexivity|split;[exact Small|split;[exact(eq_trans Gu(f_equal snd Data))|]]].
intros a A;change(memory u a=memory s a);rewrite Mem by exact A;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity.
Qed.
End Qua.
Module QPU.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qfu Qml Qa2t Qa28 Qpm QdI.
Definition YbEB {F} (s t:state 64 F)dst ret:=ret=ValWord(n2w 1:word 64) /\globals t=globals s/\YdH s t(w2n(dst:word 64))1.
Lemma YbEC {F} value(s t:state 64 F)ret dst:Ya s(strlit "dst")dst ->evaluate(Seq(StoreByte(loc "dst")value)(panLang.Return(Const(n2w 1))),s)=(Some(panSem.Return ret),t) ->YbEB s t dst ret.
Proof.
intros D E;destruct(Yb90 _ _ _ _ _ _ E)as(u&B&Ret).
destruct(Yl7 u t(Const(n2w 1)) (n2w 1)ret eq_refl Ret)as(-> & ->).
destruct(YEV(loc "dst")value s u dst(w2n dst)1 D ltac:(lia)B)as(_&G&Mem);split;[reflexivity|split;assumption].
Qed.
Lemma YbED {F} (s t:state 64 F)dst len ret:Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n len<=55 ->evaluate(Yi guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->YbEB s t dst ret.
Proof.
intros D Len Small E;rewrite evaluate_eqn in E;cbn[Yi guestFn_rlp_write_header body evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Len in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 55:word 64))with 55 in E.
assert(No:(55<? w2n len)=false)by(apply N.ltb_ge;lia);rewrite No in E;cbn[negb]in E.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
lazymatch type of E with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[r|]u]eqn:B end.
{ injection E as -> ->;eapply YbEC;[exact D|exact B]. }
destruct(Ya3 _ _ _ _ B)as(z&_&Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
Qed.
Definition YMC:=Yi guestFn_rlp_encode_bytes.
Definition YbEE:=match YMC with Seq _ q=>q|_=>Skip end.
Definition YbEF:=match YbEE with DecCall _ _ _ _(Seq c _)=>c|_=>Skip end.
Lemma YbEG {F} (s t:state 64 F)dst len:code s=Yh ->Ya s(strlit "dst")dst ->Ya s(strlit "h")(n2w 1) ->Ya s(strlit "n")len ->w2n len<=55 ->w2n dst+56<=dimword 64 ->evaluate(YbEF,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdH s t(w2n dst+1)(w2n len).
Proof.
intros C D H Len Small Fit E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
assert(A:eval s(Op asm.Add[loc "dst";loc "h"])=Some(ValWord(dst+n2w 1)%w))by(cbn[eval loc OPT_MMAP];rewrite D,H;reflexivity).
change(OPT_MMAP(eval s)[Op asm.Add[loc "dst";loc "h"];loc "src";loc "n"]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A in Args;destruct(eval s(loc "src"))as[src|]in Args;[|discriminate Args].
change(eval s(loc "n")=Some(ValWord len))in Len;rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")(dst+n2w 1)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w(w2n len)))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity).
assert(Start:w2n(dst+n2w 1)%w=w2n dst+1)by(apply Yq;lia).
split;[reflexivity|split;[exact(YNT entry z _ C Call)|]].
rewrite<-Start;exact(YXF entry z _(w2n len)val Base Nn ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Start;lia)Call).
Qed.
Lemma YbEH {F} (s t:state 64 F)dst len ret:code s=Yh ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n len<=55 ->w2n dst+56<=dimword 64 ->evaluate(YbEE,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+w2n len)) /\globals t=globals s/\YdH s t(w2n dst)(1+w2n len).
Proof.
intros C D Len Small Fit E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&h&mid&last&Args&Look&Header&Tail& ->).
cbn[OPT_MMAP eval]in Args;rewrite D,Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yi guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbED _ _ _ _ _ Base Nn Small Header)as(-> &G&Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaD YbEF _ bound last ret eq_refl Tail)as(u&Copy&Ret).
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:Ya bound(strlit "h")(n2w 1))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbEG bound u dst len(eq_trans(evaluate_code_invariant _ _ _ _ Header)C)Db Hb Nb Small Fit Copy)as(L&G' &Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(1+w2n len)))).
{ cbn[eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w 1+(len+n2w 0))%w)=Some(ValWord(n2w(1+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(Yl7 u last _ _ _ V Ret)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G' G)|]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by(destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.
Lemma YbEI {F} (s t:state 64 F)dst len ret(post:Prop):Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
(YbEB s t dst ret ->post) ->
(forall u:state 64 F,code u=code s ->memaddrs u=memaddrs s ->Ya u(strlit "dst")dst ->Ya u(strlit "n")len ->globals u=globals s ->memory u=memory s ->evaluate(YbEE,u)=(Some(panSem.Return ret),t) ->post) ->evaluate(YMC,s)=(Some(panSem.Return ret),t) ->post.
Proof.
intros D Len Early Fallback E.
rewrite evaluate_eqn in E;cbn[YMC Yi guestFn_rlp_encode_bytes body evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| |]|]eqn:Cond;try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;exact(Fallback s eq_refl eq_refl D Len eq_refl eq_refl E). }
rewrite(evaluate_eqn(Dec _ _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s(LoadByte(Var Local(strlit "src"))))as[v|]eqn:Byte in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
set(bound:=set_locals(locals s|+ (strlit "b",v))s)in*.
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval bound _)as[[[test]| |]|]eqn:Cmp;try discriminate E;destruct(negb _).
- lazymatch type of E with context[evaluate(?p,bound)]=>destruct(evaluate(p,bound))as[[r|]u]eqn:Arm end.
+injection E as -> <-;destruct(YbEC _ _ _ _ _ Db Arm)as(V&G&Mem);apply Early;exact(conj V(conj G Mem)).
+destruct(Ya3 _ _ _ _ Arm)as(z&_&Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
- rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;lazymatch type of E with evaluate(_,?st)=_=>set(resumed:=st)in*end.
apply(Fallback resumed eq_refl eq_refl);[| |reflexivity|reflexivity|exact E].
all:unfold resumed,bound,Ya;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "b"));rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM,?FLOOKUP_UPDATE;exact D||exact Len.
Qed.
Theorem YbEJ {F} (s t:state 64 F)dst len ret:code s=Yh ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n len<=55 ->w2n dst+56<=dimword 64 ->evaluate(YMC,s)=(Some(panSem.Return ret),t) ->exists k,1<=k<=1+w2n len/\ret=ValWord(n2w k) /\globals t=globals s/\YdH s t(w2n dst)k.
Proof.
intros C D Len Small Fit E;eapply(YbEI s t dst len ret);[exact D|exact Len| | |exact E].
- intros(R&G&Mem);exists 1;split;[lia|auto].
- intros u Cu _ Du Nu G M Run;destruct(YbEH _ _ _ _ _(eq_trans Cu C)Du Nu Small Fit Run)as(Ret&Gu&Mem).
exists(1+w2n len);split;[lia|split;[exact Ret|split;[congruence|intros a A;rewrite<-M;exact(Mem a A)]]].
Qed.
End QPU.
Module QXq.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qfu Qml.
Definition cursor_advance:prog 64:=Assign Local(strlit "p")(Op asm.Add[loc "p";loc "w"]).
Definition YZk e:=Seq(Call(Some(Some(Local,strlit "w"),None))(strlit "rlp_encode_word")[loc "p";e])cursor_advance.
Lemma YbEK {F} (s t:state 64 F)p e:code s=Yh ->Ya s(strlit "p")p ->w2n p+9<=dimword 64 ->evaluate(YZk e,s)=(None,t) ->exists n,1<=n<=9/\Ya t(strlit "p")(p+n2w n)%w/\globals t=globals s/\YdH s t(w2n p)n.
Proof.
intros C P Fit E;destruct(Ya3 _ _ _ _ E)as(u&Call&Advance).
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;cbn[OPT_MMAP loc eval]in Call;rewrite P in Call.
destruct(eval s e)as[v|]eqn:V in Call;[|discriminate Call].
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2C,One)))by(vm_compute;reflexivity).
cbn[OPTION_BIND]in Call;unfold lookup_code in Call;rewrite C,Fn in Call;destruct(_&&_)%bool eqn:Accept in Call;[|discriminate Call].
apply Bool.andb_true_iff in Accept as[_ Types];apply bool_decide_spec in Types;inversion Types as[|? ? ? ? _ Tail];inversion Tail as[|? ? ? ? Shape _];subst;destruct v as[[w]| |];try discriminate Shape.
destruct(clock s=?0)in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(Y2C,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Y2C,entry))as[[r|]z]eqn:Run in Call;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as<-|discriminate Call].
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDn entry z p w _ C D W Fit Run)as(n&Bound& -> &Glob&Mem).
destruct(YcY _ _ _ _ Advance)as(v&Add& ->).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as<-.
exists n;split;[exact Bound|split;[|split;[exact Glob|exact Mem]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition YbEL:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0))) (YZk(Yv6 8))Skip.
Definition YbEM:=match YbE0 with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ rest))))=>rest|_=>Skip end.
End QXq.
Module QFM.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qfu Qml Qa2t Qa28 Qpm QdI Qua QPU QdA.
Lemma YbEN {F} (s t:state 64 F)hp ret:Ya s(strlit "m")hp ->evaluate(Yi guestFn_heap_release,s)=(Some(panSem.Return ret),t) ->globals t=globals s|+ (strlit "heap_ptr",ValWord hp) /\memory t=memory s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[evaluate_body Yi guestFn_heap_release body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval lookup_kvar]in E;rewrite H in E;destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as _<-;split;reflexivity.
Qed.
Definition YbEO:=Yi guestFn_tx_put_u256.
Theorem YbEP {F} (s t:state 64 F)dst hp ret:code s=Yh ->Ya s(strlit "dst")dst ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->w2n dst+56<=dimword 64 ->evaluate(YbEO,s)=(Some(panSem.Return ret),t) ->exists k,1<=k<=33/\ret=ValWord(n2w k) /\globals t=globals s/\
forall a,(w2n a+8<=w2n dst \/w2n dst+k<=w2n a) ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C D Hp Hi Fit E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YOL L0)as ->.
destruct(Yl7(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?st)=_=>set(m:=st)in*end.
destruct(Ybb _ _ _ _ _ _ _ _ E0)as(vs&p1&ls1&sh1&tmp&z1&t1& [= <-] &L1&Allocate&E1& ->).
unfold lookup_code in L1;rewrite(C:code m=Yh),Yew in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?st)=_=>set(alloc:=st)in*end.
assert(Bytes:Ya alloc(strlit "n")(n2w 32))by(unfold alloc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU alloc z1 _ tmp C Bytes Allocate)as(base&At&Room&Lim& -> &Mem1&Gl1).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as<-.
lazymatch type of E1 with evaluate(_,?st)=_=>set(a1:=st)in*end.
destruct(Ybb _ _ _ _ _ _ _ _ E1)as(vs&p2&ls2&sh2&size&z2&t2&Args2&L2&Convert&E2& ->).
assert(C1:code a1=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
assert(D2:FLOOKUP Yh(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(YbE4,One)))by(vm_compute;reflexivity).
assert(Tmp:Ya a1(strlit "tmp")hp)by(unfold a1,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval]in Args2;destruct(FLOOKUP(locals a1)(strlit "v"))as[arg|]in Args2;[|discriminate Args2];rewrite Tmp in Args2;injection Args2 as<-.
unfold lookup_code in L2;rewrite C1,D2 in L2;destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of Convert with evaluate(_,?st)=_=>set(conv:=st)in*end.
assert(Out:Ya conv(strlit "out")hp)by(unfold conv,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room32:w2n hp+32<=dimword 64)by(specialize(Room Hi);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room;pose proof(w2n_lt(Yab hp(n2w 32)));lia).
destruct(YbEA conv z2 hp size C1 Out Room32 Convert)as(len& -> &Small&Gl2&Mem2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(a2:=st)in*end.
destruct(Ybb _ _ _ _ _ _ _ _ E2)as(vs&p3&ls3&sh3&width&z3&t3&Args3&L3&Encode&E3& ->).
assert(C2:code a2=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Convert)C1).
assert(D3:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
assert(Addr:Ya a2(strlit "dst")dst)by(unfold a2,a1,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Source:Ya a2(strlit "tmp")hp)by(unfold a2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tmp).
assert(Count:Ya a2(strlit "n")len)by(unfold a2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval]in Args3;rewrite Addr,Source,Count in Args3;injection Args3 as<-.
unfold lookup_code in L3;rewrite C2,D3 in L3;destruct(_&&_)%bool in L3;[injection L3 as<- <- <-|discriminate L3].
lazymatch type of Encode with evaluate(_,?st)=_=>set(enc:=st)in*end.
assert(De:Ya enc(strlit "dst")dst)by(unfold enc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ne:Ya enc(strlit "n")len)by(unfold enc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEJ enc z3 dst len width C2 De Ne ltac:(lia)Fit Encode)as(k&Bound& -> &Gl3&Mem3).
lazymatch type of E3 with evaluate(_,?st)=_=>set(a3:=st)in*end.
destruct(YaD(Call(Some(None,None))(strlit "heap_release")[loc "mark"])_ a3 t3 ret eq_refl E3)as(u&Release&Ret).
destruct(YbE _ _ _ _ _ Release Logic.I)as(vs&p4&ls4&sh4&rv&z4&Args4&L4&Exit&_& ->).
assert(C3:code a3=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)C2).
assert(Saved:Ya a3(strlit "mark")hp)by(unfold a3,a2,a1,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP loc eval]in Args4;rewrite Saved in Args4;injection Args4 as<-.
unfold lookup_code in L4;rewrite C3,YafJ in L4;destruct(_&&_)%bool in L4;[injection L4 as<- <- <-|discriminate L4].
lazymatch type of Exit with evaluate(_,?st)=_=>set(rel:=st)in*end.
assert(MarkArg:Ya rel(strlit "m")hp)by(unfold rel,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEN rel z4 hp rv MarkArg Exit)as(Gl4&Mem4).
assert(Width:Ya(set_locals(locals a3)z4)(strlit "w")(n2w k))by(unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yl7 _ _(loc "w") (n2w k)_ Width Ret)as(-> & ->).
exists k;split;[lia|split;[reflexivity|split]].
- change(globals z4=globals s);change(globals z4=globals z3|+ (strlit "heap_ptr",ValWord hp))in Gl4.
change(globals z3=globals z2)in Gl3;change(globals z2=globals z1)in Gl2;rewrite Gl4,Gl3,Gl2,Gl1,FUPDATE_EQ.
apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;symmetry;exact Hp|reflexivity].
- intros cell A B;change(memory z4 cell=memory s cell);rewrite Mem4;change(memory z3 cell=memory s cell);rewrite Mem3 by exact A.
change(memory z2 cell=memory s cell);rewrite Mem2 by(destruct B;[left|right];lia);change(memory z1 cell=memory s cell);rewrite Mem1;reflexivity.
Qed.
End QFM.
Module Qa7m.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qfu Qml Qa2t Qa28 Qpm QdI Qua QPU QdA QXq QFM.
Definition YbEQ(e:exp 64):prog 64:=Call(Some(Some(Local,strlit "w"),None))(strlit "tx_put_u256")[loc "p";e].
Lemma YbER {F} (s u t:state 64 F) (base p top:word 64)e:code s=Yh ->Ya s(strlit "p")p ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yz ->w2n base<=w2n p ->w2n p+56<=dimword 64 ->evaluate(YbEQ e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->exists n,1<=n<=33/\Ya t(strlit "p")(p+n2w n)%w/\globals t=globals s/\
forall cell,w2n cell+8<=w2n base ->memory t cell=memory s cell.
Proof.
intros C P Hp Range Low Fit Call Advance.
rewrite evaluate_eqn in Call;cbn[YbEQ evaluate_body OPT_MMAP loc eval]in Call;rewrite P in Call.
destruct(eval s e)as[scalar|]eqn:Arg in Call;[|discriminate Call].
assert(Fn:FLOOKUP Yh(strlit "tx_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(YbEO,One)))by(vm_compute;reflexivity).
cbn[OPTION_BIND]in Call;unfold lookup_code in Call;rewrite C,Fn in Call;destruct(_&&_)%bool in Call;[|discriminate Call].
destruct(clock s=?0)in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(YbEO,?st)]=>set(entry:=st)in*end.
destruct(evaluate(YbEO,entry))as[[r|]z]eqn:Run in Call;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as<-|discriminate Call].
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEP entry z p top _ C D Hp(proj2 Range)Fit Run)as(n&Bound& -> &G&Mem).
destruct(YcY _ _ _ _ Advance)as(v&Add& ->).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as<-.
exists n;split;[exact Bound|split;[|split;[exact G|intros cell Below;apply Mem;left;lia]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition scalar_field off:=panLang.Load(Comb[One;One;One;One])(increment(strlit "tx")(n2w off)).
Definition YbES:=match YbEM with Seq _(Seq _ q)=>q|_=>Skip end.
Lemma Y50:YbEM=Seq(YbEQ(scalar_field 16))(Seq cursor_advance YbES).
Proof. reflexivity. Qed.
End Qa7m.
Module Qa7n.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qfu Qml Qa2t Qa28 Qpm QdI Qua QPU QdA QXq QFM Qa7m.
Definition field_frame {F} (s t:state 64 F) (base:word 64)begin_ low high:=exists stop,begin_+low<=stop<=begin_+high/\Ya t(strlit "p")(base+n2w stop)%w/\
globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Definition YbET {F} (s:state 64 F) (base top:word 64)offset:=code s=Yh/\Ya s(strlit "p")(base+n2w offset)%w/\
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) /\w2n base<=w2n top<=w2n Yz.
Definition YbEU {F} p low high:=forall(s t:state 64 F)base top offset,YbET s base top offset ->w2n base+offset+high+56<=dimword 64 ->evaluate(p,s)=(None,t) ->field_frame s t base offset low high.
Lemma YbEV {F} e(s u t:state 64 F)base top offset:YbET s base top offset ->w2n base+offset+33+56<=dimword 64 ->evaluate(YbEQ e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->field_frame s t base offset 1 33.
Proof.
intros(C&P&Hp&Range)Fit Call Step.
assert(Pos:w2n(base+n2w offset)%w=w2n base+offset)by(apply Yq;lia).
destruct(YbER s u t base _ top e C P Hp Range ltac:(lia)ltac:(lia)Call Step)as(n&Nn&T&G&Clean).
exists(offset+n);split;[lia|rewrite<-word_add_n2w,WORD_ADD_ASSOC;auto].
Qed.
Lemma YbEW {F} e:@YbEU F(Seq(YbEQ e)cursor_advance)1 33.
Proof. intros s t base top off Inputs Fit E;destruct(Ya3 _ _ _ _ E)as(u&A&B);exact(YbEV _ _ _ _ _ _ _ Inputs Fit A B). Qed.
Lemma YbEX {F} e q lo hi:@YbEU F q lo hi ->
@YbEU F(Seq(YbEQ e)(Seq cursor_advance q)) (1+lo) (33+hi).
Proof.
intros Tail s t base top off Inputs Fit E;destruct(Ya3 _ _ _ _ E)as(u&A&Rest).
destruct(Ya3 _ _ _ _ Rest)as(v&B&Q).
destruct(YbEV e s u v base top off Inputs ltac:(lia)A B)as(j&J&P&G&Clean).
destruct Inputs as(C&_&Hp&Range).
assert(Cv:code v=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
destruct(Tail v t base top j ltac:(split;[exact Cv|split;[exact P|rewrite G;auto]])ltac:(lia)Q)as(k&K&T&G' &Clean').
exists k;split;[lia|split;[exact T|split;[congruence|intros a Low;exact(eq_trans(Clean' a Low)(Clean a Low))]]].
Qed.
Lemma field_choice {F} g a b al ah bl bh:@YbEU F a al ah ->@YbEU F b bl bh ->
@YbEU F(If g a b) (N.min al bl)(N.max ah bh).
Proof.
intros A B s t base top off Inputs Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[v]| |]|];try discriminate E;destruct(negb _)in E.
- destruct(A _ _ _ _ _ Inputs ltac:(lia)E)as(k&Range&Rest);exists k;split;[lia|exact Rest].
- destruct(B _ _ _ _ _ Inputs ltac:(lia)E)as(k&Range&Rest);exists k;split;[lia|exact Rest].
Qed.
Definition fee_fields:=match YbES with Seq fees _=>fees|_=>Skip end.
Theorem YbEY {F}:@YbEU F fee_fields 1 66.
Proof.
unfold fee_fields,YbES,YbEM,YbE0,YbDz,Yi;cbn[guestFn_tx_encode_generic body].
exact(field_choice _ _ _ 1 33(1+1)(33+33) (YbEW _) (YbEX _ _ _ _(YbEW _))).
Qed.
Definition YbEZ:=match YbES with Seq _(Seq _(Seq _ rest))=>rest|_=>Skip end.
Definition YbEa:=Call(Some(Some(Local,strlit "w"),None))(strlit "rlp_encode_word")[loc "p";Yv6 144].
End Qa7n.
Module QXr.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qfu Qml Qa2t Qa28 Qpm QdI Qua QPU QdA QXq QFM Qa7m Qa7n.
Definition YbEb:=Yi guestFn_tx_put_to.
Lemma YbEc {F} (s t:state 64 F)dst ret:code s=Yh ->Ya s(strlit "dst")dst ->w2n dst+56<=dimword 64 ->evaluate(YbEb,s)=(Some(panSem.Return ret),t) ->exists k,1<=k<=21/\ret=ValWord(n2w k) /\globals t=globals s/\YdH s t(w2n dst)k.
Proof.
intros C D Fit E;destruct(YbDg _ _ _ _ _ _ _ D E)as[(k&B&R)|Tail].
{ exists k;split;[lia|exact R]. }
rewrite evaluate_eqn in Tail;cbn[evaluate_body OPT_MMAP eval]in Tail;rewrite D in Tail.
destruct(FLOOKUP(locals s)(strlit "to"))as[to_|]in Tail;[|discriminate Tail];cbn[OPTION_BIND]in Tail.
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_&&_)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0)in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(YMC,?st)]=>set(entry:=st)in*end.
destruct(evaluate(YMC,entry))as[[r|]z]eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _)in Tail;[discriminate Tail|injection Tail as -> <-].
assert(Base:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Len:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(YbEJ entry z dst(n2w 20)ret C Base Len ltac:(change(20<=55);lia)Fit Run).
Qed.
Definition YNk f(es:list(exp 64)):=Call(Some(Some(Local,strlit "w"),None))f es.
Lemma YbEd {F} f es(s u:state 64 F):evaluate(YNk f es,s)=(None,u) ->exists vs pc ls sh val z,OPT_MMAP(eval s)es=Some vs/\lookup_code(code s)f vs=Some(pc,(ls,sh)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
u=set_var(strlit "w")val(set_locals(locals s)z).
Proof.
intro Call;rewrite evaluate_eqn in Call;cbn[YNk evaluate_body]in Call.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Call];destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate Call].
destruct(clock s=?0);[discriminate Call|];rewrite fix_clock_evaluate in Call.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as<-|discriminate Call].
eexists _,_,_,_,_,_;repeat split;eassumption.
Qed.
Lemma YbEe {F} (s z t:state 64 F)p k:Ya s(strlit "p")p ->evaluate(cursor_advance,set_var(strlit "w")(ValWord(n2w k))(set_locals(locals s)z))=(None,t) ->Ya t(strlit "p")(p+n2w k)%w/\globals t=globals z/\memory t=memory z.
Proof.
intros P A;destruct(YcY _ _ _ _ A)as(val&Add& ->).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as<-.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity|auto].
Qed.
Definition YbEf:=YNk(strlit "tx_put_to")[loc "p";Yv6 152].
Lemma YbEg {F} (s u t:state 64 F)base top off:YbET s base top off ->w2n base+off+21+56<=dimword 64 ->evaluate(YbEf,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->field_frame s t base off 1 21.
Proof.
intros(C&P&_&_)Fit E A.
destruct(YbEd _ _ _ _ E)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord(base+n2w off)%w))in P;rewrite P in Args;destruct(eval s(Yv6 152))as[recipient|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "tx_put_to")=Some([(strlit "dst",One);(strlit "to",One)],(YbEb,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")(base+n2w off)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pos:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;lia).
destruct(YbEc entry z _ val C D ltac:(lia)Run)as(k&Bound& -> &G&Clean).
destruct(YbEe _ _ _ _ k P A)as(T&G' &M).
exists(off+k);split;[lia|split;[rewrite<-word_add_n2w,WORD_ADD_ASSOC;exact T|split;[exact(eq_trans G' G)|intros a Low;rewrite M;apply Clean;left;lia]]].
Qed.
Definition YbEh:=match YbEZ with Seq _(Seq _ q)=>q|_=>Skip end.
Definition YbEi:=match YbEh with Seq _(Seq _ q)=>q|_=>Skip end.
End QXr.
Module Qm7.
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
Import QN QT QU Qc5 QQ Qfu QXr QXq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa7k Qaw.
Lemma YbEj {F} (s t:state 64 F)len ret:code s=Yh ->Ya s(strlit "n")len ->evaluate(Yi guestFn_rlp_header_len,s)=(Some(panSem.Return ret),t) ->exists w,1<=w<=9/\ret=ValWord(n2w w).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn[Yi guestFn_rlp_header_len body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[v]| |]|];try discriminate E;destruct(negb _).
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;injection E as<- _;exists 1;split;[lia|reflexivity].
- rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&L&Measure&End&_).
cbn[OPT_MMAP eval]in Args;rewrite Nn in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yi guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(V:Ya entry(strlit "v")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDS entry z len val V Measure)as(n& -> &B).
lazymatch type of End with evaluate(_,?st)=_=>set(resumed:=st)in*end.
assert(R:eval resumed(Op asm.Add[Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ unfold resumed;cbn[eval OPT_MMAP loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(@ValWord 64(n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exists(1+n);split;[lia|exact(proj1(Yl7 _ _ _ _ _ R End))].
Qed.
Theorem YbEk {F} (s t:state 64 F)len ret:code s=Yh ->Ya s(strlit "payload_len")len ->evaluate(Yi guestFn_rlp_list_header_len,s)=(Some(panSem.Return ret),t) ->exists w,1<=w<=9/\ret=ValWord(n2w w).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn[Yi guestFn_rlp_list_header_len body evaluate_body OPT_MMAP eval]in E;rewrite Nn in E;cbn[OPTION_BIND]in E.
assert(Fn:FLOOKUP Yh(strlit "rlp_header_len")=Some([(strlit "n",One)],(Yi guestFn_rlp_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi _,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yi guestFn_rlp_header_len,entry))as[[r|]u]eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
apply(YbEj entry u len ret C);[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Run].
Qed.
End Qm7.
Module QoE.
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
Definition YbEl(v:panSem.v 64):=exists n,v=ValWord(n2w n) /\ n<=33.
Lemma early_size {F} g n p:n<=33 ->@YaMh F YbEl p ->
@YaMh F YbEl(Seq(If g(panLang.Return(Const(n2w n)))Skip)p).
Proof.
intros Bound Rest s t val E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _);[rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;injection E as<- _;exists n;auto|].
rewrite(evaluate_eqn Skip)in E;exact(Rest s t val E).
Qed.
End QoE.
Module QnN.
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
Definition Yxu:=strlit "payload".
Definition YbEm:=match Yi guestFn__node_rlp_finish with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq(If _(Dec _ _ _(Seq p _))_)_)))))=>p|_=>panLang.Skip end.
Definition YbEn:=match YbEm with While _ p=>p|_=>panLang.Skip end.
Lemma YbEo {F} (s t:state 64 F)key n m:Ya s Yxu(n2w n) ->Ya s key(n2w m) ->evaluate(Assign Local Yxu(Op Add[Var Local Yxu;Var Local key]),s)=(None,t) ->Ya t Yxu(n2w(n+m)).
Proof.
intros Nn Mm E;destruct(YcY _ _ _ _ E)as(v&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Nn,Mm in A.
change(Some(@ValWord 64(n2w n+(n2w m+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0),word_add_n2w in A;injection A as<-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QnN.
Module QpO.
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
Import QnN Qak QaG Qap Qbb.
Definition YbEp:=match Yi guestFn__node_rlp_begin with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ p))))=>p|_=>panLang.Skip end.
Definition YbEq {F} (s t:state 64 F)fr:=memory t(fr+n2w 40)%w=panSem.Word(n2w 0) /\forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Lemma YbEr {F} (s t:state 64 F)fr ret:Ya s(strlit "fr")fr ->Ya s(strlit "cbuf")(n2w 0) ->Ya s(strlit "clen")(n2w 0) ->Ya s Yxu(n2w 0) ->evaluate(YbEp,s)=(Some(panSem.Return ret),t) ->YbEq s t fr.
Proof.
intros Fr Buf Len Pay E.
destruct(YcO _ _ _ _ _ _ E)as(u&A&E1).
destruct(YcO _ _ _ _ _ _ E1)as(v&B&E2).
destruct(YcO _ _ _ _ _ _ E2)as(z&C&Ret).
pose proof(Ypj _ _ _ Ret)as ->.
assert(Lu:locals u=locals s)by(lazymatch type of A with evaluate(?p,_)=_=>apply fmap_eq_flookup;intro k;exact(Ybi k p eq_refl s u None A I)end).
assert(Lv:locals v=locals s)by(lazymatch type of B with evaluate(?p,_)=_=>rewrite<-Lu;apply fmap_eq_flookup;intro k;exact(Ybi k p eq_refl u v None B I)end).
assert(Fu:Ya u(strlit "fr")fr)by(unfold Ya;rewrite Lu;exact Fr).
assert(Fv:Ya v(strlit "fr")fr)by(unfold Ya;rewrite Lv;exact Fr).
assert(L:Ya u(strlit "clen")(n2w 0))by(unfold Ya;rewrite Lu;exact Len).
assert(P:Ya v Yxu(n2w 0))by(unfold Ya;rewrite Lv;exact Pay).
destruct(YbK s u _(Var Local(strlit "cbuf"))_(n2w 0) (Ybe s _ fr(n2w 24)Fr)Buf A)as(_&_&OtherA).
destruct(YbK u v _(Var Local(strlit "clen"))_(n2w 0) (Ybe u _ fr(n2w 32)Fu)L B)as(_&_&OtherB).
destruct(YbK v z _(Var Local(strlit "payload"))_(n2w 0) (Ybe v _ fr(n2w 40)Fv)P C)as(_&Cell&OtherC).
split;[exact Cell|intros a D1 D2 D3;change(memory z a=memory s a);rewrite OtherC,OtherB,OtherA by assumption;reflexivity].
Qed.
Definition YbEs:=panLang.Load One(increment(strlit "node")(n2w 0)):exp 64.
Theorem YbEt {F} (s t:state 64 F)fr ret:Ya s(strlit "fr")fr ->eval s YbEs=Some(ValWord(n2w 3)) ->evaluate(Yi guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YbEq s t fr.
Proof.
intros Fr Tag E;destruct(returned_decl _ _ _ _ _ _ _ E)as(tag&u&Read&A& ->).
change(eval s YbEs=Some tag)in Read;rewrite Tag in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(x&v& [= <-] &B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(y&z& [= <-] &C& ->).
destruct(returned_decl _ _ _ _ _ _ _ C)as(zz&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry(strlit "k")(n2w 3))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body eval]in Run;rewrite K in Run;change(evaluate(YbEp,entry)=(Some(panSem.Return ret),last))in Run||
(change(evaluate(panLang.Skip,entry))with(None,entry)in Run;change(evaluate(YbEp,entry)=(Some(panSem.Return ret),last))in Run).
change(YbEq entry last fr);eapply YbEr;[| | | |exact Run];unfold entry,Yxu,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr||reflexivity.
Qed.
End QpO.
Module Qqg.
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
Import QnN Qmb Qah.
Definition YbEu:exp 64:=panLang.Load One(increment(strlit "node")(n2w 168)).
Definition YbEv:exp 64:=panLang.Load One(increment(strlit "node")(n2w 160)).
Definition YbEw:=DecCall(strlit "vl2")One(strlit "rlp_value_encoded_len")[YbEv;YbEu]
(Assign Local Yxu(Op Add[Var Local Yxu;Var Local(strlit "vl2")])).
Definition YUO:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YbEm YbEw).
Definition scan_readers:=map strlit["node_ref_len";"mpt_fail"].
Lemma YbEx {F}:@Y3U F YbEm.
Proof. apply(YbDu(reader_env scan_readers) (YbDv scan_readers ltac:(vm_compute;reflexivity)));vm_compute;reflexivity. Qed.
End Qqg.
Module Qa7o.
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
Definition YbEy:exp 64:=Op asm.Add[Var Local(strlit "hl");Var Local(strlit "payload")].
Definition buffer_tail:=match Yi guestFn__node_rlp_finish with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ p)))))))=>p|_=>Skip end.
Definition YbEz:=DecCall(strlit "buf")One(strlit "alloc")[YbEy]buffer_tail.
End Qa7o.
