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
Module Q7E.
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
Import Qep QhO Qa1 QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import Qaa QQ Qaj.
Import Parameters SourceSemantics.
Import Qi2 Qad Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QhP QfC Qas Qaz Q52 QtE QbJ QnP.
Definition access_layout {F} (t:state 64 F) (initial fp sp p count:word 64) :=exists next,YaH t next fp sp/\YbA next fp sp/\w2n initial<=w2n p<=w2n next/\ forall j,w2n j<w2n count ->w2n p<=w2n(YlR p j) /\w2n(YlR p j)+8<=w2n next.
Lemma YbBo {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp,mapped s ->YaH s hp fp sp ->YbA hp fp sp ->exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next.
Proof.
induction 1;intros hp fp sp M Ptr O;[exists hp;split;[exact Ptr|split;[exact O|lia]]|].
destruct(YbBY(dec_clock s)u hp fp sp M Ptr O H)as(q&Q&Ok&Grow).
destruct(IHdecoded_rows q fp sp(YI _(dec_clock s)_ _ H M)Q Ok)as(last&End&Good&G).
exists last;split;[assumption|split;[assumption|lia]].
Qed.
Import QaP.
Theorem YbBp {F} (s t:state 64 F)ret hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(YbB1,s)=(Some(panSem.Return ret),t) -> (forall frame,owned_below frame hp ->holds frame(memory s) ->holds frame(memory t)) /\ exists p count ws,ret=panSem.RStruct[ValWord p;ValWord count] /\ list.LENGTH ws=w2n count/\ slots ws<=92274688/\ stored_widths(memory t)p 0 ws/\access_layout t hp fp sp p count.
Proof.
intros M P0 O0 E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&slices&mid&last&A&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi YbAx=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbBD(set_locals ls(dec_clock s))mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord& (_&_&SlicesLow) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc' &ls' &sh&array&allocated&last' &Args&Look&Alloc&Tail& ->).
change(OPT_MMAP(eval bound)[Panop Mul[YDT;Const(n2w 24)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;destruct(eval bound YDT)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as<-.
assert(Eq:eval bound YDT=Some(ValWord n))by(unfold bound,YDT;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as<-.
rewrite C in Look;set(p:=Yac hp(n2w(w2n count*16)))in*.
destruct(YAp _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> &Room&Ptr&Ok&AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_& [= <-] &B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq access_loop YTM,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@YaMh F(fun _=>False)access_loop)by(intros st fin val Q;exact(YuF access_loop eq_refl _ _ _ Q)).
destruct(YdE access_loop YTM entry end_ ret No B)as(finish&Loop&Done).
assert(P:Ya entry(strlit "recs")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(Yac p(count*n2w 24)%w))by(split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound)by exact(YI _(set_locals ls(dec_clock s))_ _ Call M).
assert(Map:mapped entry)by exact(YI _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YDT=Some(ValWord count))by(unfold YDT in*;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(YbB0 entry finish _ _ _ Map P I Hp count Ne(N.le_0_l _)Loop)as(ws&q&Rows& (_&Cap) &Paid&Length).
assert(Pf:Ya finish(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "recs")access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish YDT=Some(ValWord count)).
{ unfold YDT in*;cbn[eval]in Cnt|- *;rewrite(QaO.Ybf(strlit "lst")access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
pose proof(Yuw _ _ _ _ Done)as V;cbn[YTM eval OPT_MMAP]in V;fold(eval finish YDT)in V;rewrite Pf,Nf in V;injection V as<-.
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room.
assert(Exact:forall j,w2n j<w2n count ->w2n(YlR p j)=w2n p+w2n j*24+16).
{ intros j J;pose proof(w2n_lt(Yac p(count*n2w 24)%w))as Max.
assert(Idx:w2n(j*n2w 24)%w=w2n j*24)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n j*24<dimword 64);lia).
pose proof(Yo(j*n2w 24)%w 16 ltac:(rewrite Idx;lia))as Offset.
unfold YlR,word_add at 1;rewrite w2n_n2w;fold((j*n2w 24+n2w 16)%w:word 64).
rewrite N.mod_small by(rewrite Offset,Idx;lia);rewrite Offset,Idx;lia. }
assert(Region:forall j,w2n j<w2n count ->w2n(YlR p j)+8<=w2n(Yac p(count*n2w 24)%w))by(intros j J;rewrite Exact by assumption;lia).
pose proof(proj1(YbBZ _ _ _ _ _ Rows _ _ _ _ Map P I Ptr Ok ltac:(rewrite Length;apply N.le_refl)Bnd Region))as Stored.
destruct(YbBo _ _ _ _ _ Rows _ _ _ Map Ptr Ok)as(last&Final&Ordered&Grow).
assert(Mem:Yx end_=Yx finish).
{ rewrite evaluate_eqn in Done;cbn[YTM evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_<=? _)in Done;[injection Done as _<-;reflexivity|discriminate Done]. }
split.
{ intros frame Below;apply(YbBn frame hp);[|exact Below].
intros a Low;change(memory end_ a=memory s a);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite(YbBb _ _ _ _ _ Rows _ _ _(w2n count)Map P I Ptr Ok ltac:(rewrite Length;lia)Room a ltac:(lia)).
change(memory allocated a=memory s a);rewrite AllocMem;apply SlicesLow;lia. }
exists p,count,ws;split;[reflexivity|split;[exact Length|split;[change(w2n q<=2952790016)in Cap;lia|split;[change(stored_widths(memory end_)p 0 ws);rewrite(f_equal fst Mem:memory end_=memory finish);exact Stored|]]]].
exists last;split;[change(YaH end_ last fp sp);unfold YaH;rewrite(f_equal snd Mem:globals end_=globals finish);exact Final|].
split;[exact Ordered|split;[lia|intros j J;specialize(Region j J);rewrite(Exact _ J)in*;lia]].
Qed.
Theorem YbBq {F} (s t:state 64 F)ret hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(YbB1,s)=(Some(panSem.Return ret),t) ->exists p count ws,ret=panSem.RStruct[ValWord p;ValWord count] /\ list.LENGTH ws=w2n count/\ slots ws<=92274688/\ stored_widths(memory t)p 0 ws/\access_layout t hp fp sp p count.
Proof. intros M P O E;exact(proj2(YbBp _ _ _ _ _ _ M P O E)). Qed.
Lemma YbBr m m' p limit idx observed:counted_rows m' p limit idx observed ->forall ws,stored_widths m p idx ws ->idx+list.LENGTH ws=limit -> (forall j,idx<=j<limit ->m'(YlR p(n2w j))=m(YlR p(n2w j))) ->ws=observed.
Proof.
induction 1;intros widths Stored Len Same;destruct widths as[|x xs];cbn[list.LENGTH]in Len.
- reflexivity.
- lia.
- lia.
- destruct Stored as((v&Cell& <-) &Tail).
rewrite(Same j ltac:(lia)),Cell in H1;injection H1 as<-.
f_equal;apply IHcounted_rows;[exact Tail|lia|intros;apply Same;lia].
Qed.
End Q7E.
Module Qa7Y.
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
Import Qam QN QT.
Open Scope N_scope.
Import QaN Qak QJ.
Local Opaque evaluate Yi.
Import Qax Qaj QcY Q6Q.
Local Lemma YbBs {F}: @read_env F(grant(strlit "bswap64")no_reads).
Proof.
apply Ya8l;[apply YhD|].
eapply(Ya8k no_reads _[(strlit "x",One)] (Yh guestFn_bswap64)One); [vm_compute;reflexivity|apply YhD|reflexivity].
Qed.
Lemma YbBt {F}: @Y3Y F(strlit "u256_from_be").
Proof.
eapply(Ya8k(grant(strlit "bswap64")no_reads)_[(strlit "p",One);(strlit "n",One)] (Yh guestFn_u256_from_be) (Comb[One;One;One;One])); [vm_compute;reflexivity|apply YbBs|vm_compute;reflexivity].
Qed.
Lemma YbBu {F} (s t:state 64 F)fn es ret: @Y3Y F fn ->code s=Yi ->evaluate(panLang.Call None fn es,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros Pure C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Call;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as _<-.
rewrite C in L;exact(Pure _ _ _ _ L(set_locals ls(dec_clock s))u _ C Call).
Qed.
Theorem YbBv {F} (s t:state 64 F)out:code s=Yi ->evaluate(Yh guestFn_tx_scalar_u256,s)=(Some(panSem.Return out),t) ->Yx t=Yx s.
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "tx_scalar_item")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(Yh guestFn_tx_scalar_item,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(YNV _ _ _ _ _ _ _ Body)as(_&Tail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in*end.
pose proof(YbBu start u _ _ _ YbBt(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as Finish.
exact(eq_trans Finish(YbB7(set_locals ls(dec_clock s))z _ C Call)).
Qed.
End Qa7Y.
Module Q9z.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QZ QaD QaZ Qaj Qa7Y Q9j Qco Qa6.
Definition YbBw es:prog 64:=Call(Some(Some(Local,strlit "v"),None))(strlit "tx_scalar_u256")es.
Definition YbBx off:prog 64:=Store(YbBc off)(Var Local(strlit "v")).
Lemma YbBy {F} es(s t:state 64 F)tx:code s=Yi ->Ya s(strlit "tx")tx ->evaluate(YbBw es,s)=(None,t) ->Ya t(strlit "tx")tx/\ Yx t=Yx s/\ exists v,eval t(Var Local(strlit "v"))=Some v/\ list.LENGTH(flatten v)=4.
Proof.
intros C Tx E;unfold YbBw in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(bool_decide(shape_of v=sh))eqn:Sh;cbn in E;[|discriminate E].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|discriminate E];injection E as<-.
assert(D:FLOOKUP Yi(strlit "tx_scalar_u256")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(Yh guestFn_tx_scalar_u256,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
apply bool_decide_spec in Sh.
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx|].
split;[exact(YbBv(set_locals ls(dec_clock s))u v C Run)|].
exists v;split;[cbn[eval set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite length_flatten_eq_size_of_shape,Sh;[reflexivity|rewrite Sh;reflexivity].
Qed.
Lemma YbBz tx off ws cell: (forall d,off<=d<off+8*list.LENGTH ws ->cell<>(tx+n2w d)%w) ->misses_words cell(tx+n2w off)%w ws.
Proof.
revert off;induction ws as[|w ws IH];intros off Outside;cbn[misses_words];[exact Logic.I|].
cbn[list.LENGTH]in Outside;split.
- first[apply Outside;lia|intro Eq;apply(Outside off ltac:(lia));symmetry;exact Eq].
- change(misses_words cell((tx+n2w off)+n2w 8)%w ws).
rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply IH;intros;apply Outside;lia.
Qed.
Lemma YbC0 {F} es off tail(s t:state 64 F)tx ret cell: (forall d,off<=d<off+32 ->cell<>(tx+n2w d)%w) ->code s=Yi ->Ya s(strlit "tx")tx ->evaluate(Seq(YbBw es)(Seq(YbBx off)tail),s)=(Some(panSem.Return ret),t) ->exists u,code u=Yi/\Ya u(strlit "tx")tx/\memory u cell=memory s cell/\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Outside C Tx E;destruct(YaE(YbBw es)_ _ _ _ eq_refl E)as(a&Call&Rest).
destruct(YaE(YbBx off)_ _ _ _ eq_refl Rest)as(u&Put&Tail).
destruct(YbBy _ _ _ _ C Tx Call)as(Ta&MG&val&V&Len).
exists u;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Call);exact C|].
split;[unfold Ya;rewrite(QaO.Ybf(strlit "tx") (YbBx off)eq_refl _ _ _ Put Logic.I);exact Ta|].
split;[|exact Tail].
unfold YbBx,YbBc in Put;rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put;rewrite(Ybh _ _ _ _ Ta),V in Put.
cbn[ValWord]in Put;destruct(mem_stores(tx+n2w off)%w(flatten val) (memaddrs a) (memory a))as[m|]eqn:Write;[injection Put as<-|discriminate Put].
unfold Yj;cbn[set_memory memory];rewrite(YDs _ _ _ _ _ _(YbBz tx off(flatten val)cell ltac:(rewrite Len;exact Outside))Write).
exact(f_equal(fun mg=>fst mg cell)MG).
Qed.
Definition YbC1 i:exp 64:=match i with|0=>Var Local(strlit "k")|_=>increment(strlit "k")(n2w i)end.
Definition YbC2 i off tail:=Seq(YbBw[Var Local(strlit "arr");YbC1 i;Const(n2w 32)]) (Seq(YbBx off)tail).
Theorem YbC3 {F} (s t:state 64 F)tx ret cell: (forall d,288<=d<384 ->cell<>(tx+n2w d)%w) ->code s=Yi ->Ya s(strlit "tx")tx ->evaluate(YbBj,s)=(Some(panSem.Return ret),t) ->ret=ValWord tx/\ memory t cell=memory s cell.
Proof.
intros Outside C Tx E.
change(evaluate(YbC2 0 288(YbC2 1 320(YbC2 2 352(panLang.Return(Var Local(strlit "tx"))))),s)=(Some(panSem.Return ret),t))in E.
unfold YbC2 in E.
repeat lazymatch goal with|H:evaluate(Seq(YbBw ?args)(Seq(YbBx ?off)?p),?u)=_|- _=>let z:=fresh "next" in let Cz:=fresh "Code" in let Tz:=fresh "Tx" in let G:=fresh "Cell" in let R:=fresh "Tail" in destruct(YbC0 args off p u t tx ret cell ltac:(intros;apply Outside;lia)ltac:(assumption)ltac:(assumption)H)as(z&Cz&Tz&G&R);clear H end.
lazymatch goal with H:evaluate(panLang.Return _,?u)=_,Tx':Ya ?u _ tx|- _=>rewrite evaluate_eqn in H;cbn[evaluate_body eval]in H;rewrite Tx' in H;injection H as<- <- end.
split;[reflexivity|cbn[empty_locals set_locals memory];congruence].
Qed.
Theorem YbC4 {F} (s t:state 64 F)tx ret:code s=Yi ->Ya s(strlit "tx")tx ->evaluate(YbBj,s)=(Some(panSem.Return ret),t) ->ret=ValWord tx/\ Yj t tx 280=Yj s tx 280.
Proof.
intros C Tx E;apply(YbC3 _ _ _ _(tx+n2w 280)%w);try assumption.
intros d Range Eq;apply(proj1(Ydy tx 280 d ltac:(vm_compute;reflexivity)ltac:(change(d<18446744073709551616);lia)))in Eq;lia.
Qed.
End Q9z.
Module Q1s.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qaa QQ QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 QaM QaH Qgv QfC Qas QtE QbJ QnP Q9j Q7E Q9z.
Definition YbC5 off idx:prog 64:=Store(YbBc off)(RField idx(Var Local(strlit "acc"))).
Definition YbC6:=Seq(YbC5 208 0)(Seq(YbC5 216 1)advance_arg).
Definition YbC7:=DecCall(strlit "acc")(Comb[One;One])(strlit "decode_access_list") [RField 0(Var Local(strlit "al"));RField 1(Var Local(strlit "al"))]YbC6.
Definition YbC8:=DecCall(strlit "al")(Comb[One;One])(strlit "tx_list_item") [Var Local(strlit "arr");Var Local(strlit "k")]YbC7.
Definition YEo:=If(Cmp asm.NotEqual(Var Local(strlit "t"))(Const(n2w 0)))YbC8 Skip.
Definition YbC9(pr:prog 64):=match pr with Seq(If _(DecCall k _ _ _ _)_)_=>bool_decide(k=strlit "al")|_=>false end.
Definition after_access:=match prefix_target YbC9[]YzL with Some(Seq _ q)=>q|_=>Skip end.
Lemma YbCA m m' p idx ws:stored_widths m p idx ws -> (forall j,idx<=j<idx+list.LENGTH ws ->m'(YlR p(n2w j))=m(YlR p(n2w j))) ->stored_widths m' p idx ws.
Proof.
revert idx;induction ws as[|x xs IH];intros idx S Cells;[exact Logic.I|].
destruct S as((w&W&Q) &Tail);cbn[list.LENGTH]in Cells;split.
- exists w;rewrite Cells by lia;auto.
- apply IH;[exact Tail|intros;apply Cells;lia].
Qed.
Lemma YbCB {F} (s t:state 64 F)tx p count:Ya s(strlit "tx")tx ->FLOOKUP(locals s)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]) ->evaluate(YbC6,s)=(None,t) ->Yj t tx 208=panSem.Word p/\Yj t tx 216=panSem.Word count/\ globals t=globals s/\forall a,a<>(tx+n2w 208)%w ->a<>(tx+n2w 216)%w ->memory t a=memory s a.
Proof.
intros Tx Pair E;destruct(Ya1 _ _ _ _ E)as(u&A&Tail);destruct(Ya1 _ _ _ _ Tail)as(v&B&End).
destruct(YcZ _ _ _ _ End)as(x&_& ->).
destruct(Ybl _ _ _ _ A)as(Lu&Gu);destruct(Ybl _ _ _ _ B)as(_&Gv).
assert(V:eval s(RField 0(Var Local(strlit "acc")))=Some(ValWord p))by(cbn[eval];rewrite Pair;reflexivity).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;exact Tx).
assert(W:eval u(RField 1(Var Local(strlit "acc")))=Some(ValWord count))by(cbn[eval];rewrite Lu,Pair;reflexivity).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _ _ Tx)V A)as(_&Ap&Af).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _ _ Tu)W B)as(_&Bn&Bf).
assert(Ne:(tx+n2w 208)%w<>(tx+n2w 216)%w)by(intro Eq;apply(proj1(Ydy tx 208 216 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate).
split;[exact(eq_trans(Bf _ Ne)Ap)|split;[exact Bn|split;[exact(eq_trans Gv Gu)|intros a X Y;exact(eq_trans(Bf a Y)(Af a X))]]].
Qed.
Theorem YbCC {F} (s t:state 64 F)hp fp sp tx:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(YbC7,s)=(None,t) ->exists p count ws,Yj t tx 208=panSem.Word p/\Yj t tx 216=panSem.Word count/\ list.LENGTH ws=w2n count/\slots ws<=92274688/\stored_widths(memory t)p 0 ws/\access_layout t hp fp sp p count.
Proof.
intros M P O Tx Before E;destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbB1,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbBq(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(p&n&ws& -> &Len&Size&Stored&next&Ptr&Ord&Start&Region).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCB _ _ _ _ _ Tb Pair Body)as(Base&Count&G&Clean).
exists p,n,ws;split;[exact Base|split;[exact Count|split;[exact Len|split;[exact Size|split]]]].
- change(stored_widths(memory last)p 0 ws);apply(YbCA(memory mid));[exact Stored|].
intros j J;assert(Jn:j<w2n n)by lia;assert(Id:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j)ltac:(rewrite Id;exact Jn))as[Low _].
apply Clean;intro Eq;rewrite Eq in Low;rewrite Yo in Low by(pose proof(w2n_lt hp);lia);lia.
- exists next;split;[change(YaH last next fp sp);unfold YaH;rewrite G;exact Ptr|auto].
Qed.
Definition YbCD {F} (s:state 64 F) (tx hp fp sp:word 64):=exists p count ws,Yj s tx 208=panSem.Word p/\Yj s tx 216=panSem.Word count/\ list.LENGTH ws=w2n count/\slots ws<=92274688/\stored_widths(memory s)p 0 ws/\access_layout s hp fp sp p count.
Theorem YbCE {F} (s t:state 64 F)tx hp fp sp ret:code s=Yi ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->YbCD s tx hp fp sp ->evaluate(YbBj,s)=(Some(panSem.Return ret),t) ->ret=ValWord tx/\Yj t tx 280=Yj s tx 280/\ exists p n ws,Yj t tx 208=panSem.Word p/\Yj t tx 216=panSem.Word n/\ list.LENGTH ws=w2n n/\slots ws<=92274688/\stored_widths(memory t)p 0 ws.
Proof.
intros C Tx Before(p&n&ws&Base&Count&Len&Size&Stored&next&Ptr&Ord&Start&Region)End.
destruct(YbC4 _ _ _ _ C Tx End)as(-> &Auth);split;[reflexivity|split;[exact Auth|]].
assert(Field:forall k,k<288 ->Yj t tx k=Yj s tx k).
{ intros k K;eapply(proj2(YbC3 _ _ _ _(tx+n2w k)%w _ C Tx End)).
Unshelve. intros d D Eq;apply(proj1(Ydy tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in Eq;lia. }
exists p,n,ws;split;[rewrite Field by lia;exact Base|split;[rewrite Field by lia;exact Count|split;[exact Len|split;[exact Size|]]]].
apply(YbCA(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j)ltac:(rewrite Id;lia))as(Low&High).
eapply(proj2(YbC3 _ _ _ _ _ _ C Tx End)).
Unshelve. intros d D Eq;rewrite Eq in Low;rewrite Yo in Low by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Q1s.
Module Qa7Z.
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
Import QhO Qa1 QU QaN Qak Qa4 QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qaa QQ Qfv Qaj QcY Qba QhI.
Import Parameters SourceSemantics.
Import Qi2 QYB QdB Qad Qax ProtectedGlobal.
Import Q7U QWH Qa6 QaM Q6Q Qgv QhP QfC Qas Qaz Q52 Q1g QtE QbJ QnP Qa7Y Qdx Qa3B Qf1.
Definition YbCF:=match prefix_target(YaeT "a") [] (Yad4 guestFn_decode_authorizations)with|Some(Dec _ _ _ q)=>q|_=>Skip end.
Definition YbCG:=strlit "a".
Definition YbCH(f:mlstring):=bool_decide(f=strlit "tx_scalar_u256" \/f=strlit "tx_scalar_word" \/f=strlit "tx_fixed_bytes").
Definition YbCI(e:exp 64):option N:=match e with|Op asm.Add[Var Local key;Const off]=>if decide(key=YbCG)then Some(w2n off)else None|_=>None end.
Fixpoint writes_record(p:prog 64):bool:=match p with|Seq l r=>QaO.framed YbCG l&&writes_record l&&writes_record r|DecCall k _ f _ q=>bool_decide(k<>YbCG) &&YbCH f&&writes_record q|Call(Some(Some(Local,_),None))f _=>YbCH f|Store dst _=>match YbCI dst with Some k=>k<? 120|None=>false end|Assign Local _ _=>true|_=>false end.
Example checked_auth_fields:writes_record YbCF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbCJ {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_tx_scalar_word,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u&_&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "tx_scalar_item")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(Yh guestFn_tx_scalar_item,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of Body with evaluate(?q,?st)=_=>pose proof(Ygj _(@YhD F)q eq_refl st u _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Body)as Tail end.
exact(eq_trans Tail(YbB7(set_locals ls(dec_clock s))z _ C Call)).
Qed.
Lemma YbCK {F} f(vs:list(panSem.v 64))pc ls sh(s t:state 64 F)ret:YbCH f=true ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->code s=Yi ->evaluate(pc,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros Read L C E;unfold YbCH in Read;apply bool_decide_spec in Read;destruct Read as[->|[->| ->]].
all:rewrite<-C in L.
- assert(Fn:FLOOKUP Yi(strlit "tx_scalar_u256")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(Yh guestFn_tx_scalar_u256,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->;exact(YbBv s t ret C E).
- assert(Fn:FLOOKUP Yi(strlit "tx_scalar_word")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)],(Yh guestFn_tx_scalar_word,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->;exact(YbCJ s t ret C E).
- pose proof(Yak _ _ _ _ _ _ _ _ _ C Yad0 L)as ->;exact(YbBG s t ret C E).
Qed.
Lemma YbCL {F} (s:state 64 F)e off base:YbCI e=Some off ->Ya s YbCG base ->eval s e=Some(ValWord(base+n2w off)%w).
Proof.
intro E;unfold YbCI in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate E end.
injection E as<-;subst;rewrite n2w_w2n;apply Ybh.
Qed.
Definition YbCM {F} (s t:state 64 F) (base:word 64):=globals t=globals s/\ forall a,w2n a<w2n base ->memory t a=memory s a.
Lemma YbCN {F} (s t:state 64 F) (base:word 64):Yx t=Yx s ->YbCM s t base.
Proof. intros H;unfold Yx in H;injection H as G M;split;[congruence|intros;congruence]. Qed.
Lemma below_trans {F} (s u t:state 64 F) (base:word 64):YbCM s u base ->YbCM u t base ->YbCM s t base.
Proof. intros(Gu&Mu) (Gt&Mt);split;[congruence|intros a A;rewrite Mt,Mu by assumption;reflexivity]. Qed.
Theorem YbCO {F} pr:writes_record pr=true ->forall(s t:state 64 F)base,mapped s ->Ya s YbCG base ->w2n base+120<=dimword 64 ->evaluate(pr,s)=(None,t) ->YbCM s t base.
Proof.
induction pr;cbn[writes_record];intros Check s0 t base M A Room Run;try discriminate Check.
- destruct v;try discriminate Check;destruct(YcZ _ _ _ _ Run)as(x&_& ->);apply YbCN;reflexivity.
- destruct(YbCI e)as[off|]eqn:Of;[|discriminate Check];apply N.ltb_lt in Check.
split;[exact(proj2(Ybl _ _ _ _ Run))|eapply YsW;[exact M|eapply YbCL;eassumption|rewrite Yo by lia;lia|exact Run]].
- apply Bool.andb_true_iff in Check as(Both&R);apply Bool.andb_true_iff in Both as(Frame&L).
destruct(Ya1 _ _ _ _ Run)as(u&E&End);apply(below_trans _ u _ _).
+exact(IHpr1 L _ _ _ M A Room E).
+apply(IHpr2 R _ _ _(YI _ _ _ _ E M));[unfold Ya;rewrite(QaO.Ybf _ _ Frame _ _ _ E Logic.I);exact A|exact Room|exact End].
- destruct o as[[[[kind dst]|] [handler|]]|];try discriminate Check;destruct kind;try discriminate Check.
destruct(Yqi _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&_&L&Call& ->).
rewrite(proj1 M)in L;apply YbCN;exact(YbCK _ _ _ _ _(set_locals ls(dec_clock s0))_ _ Check L(proj1 M)Call).
- apply Bool.andb_true_iff in Check as(Both&Rest);apply Bool.andb_true_iff in Both as(Ne&Read);apply bool_decide_spec in Ne.
destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&last&_&L&Call&Body& ->);rewrite(proj1 M)in L.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Mb:mapped bound)by exact(YI _(set_locals ls(dec_clock s0))_ _ Call M).
assert(Ab:Ya bound YbCG base)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact A).
apply(below_trans s0 bound last base);[apply YbCN;exact(YbCK _ _ _ _ _(set_locals ls(dec_clock s0))_ _ Read L(proj1 M)Call)|exact(IHpr Rest _ _ _ Mb Ab Room Body)].
Qed.
Definition auth_row:=Yad4 guestFn_decode_authorizations.
Definition YbCP:=Dec YbCG One(indexed_address(strlit "recs")(strlit "i")120)YbCF.
Example auth_row_path:prefix_target(YaeT "a")[strlit "recs";strlit "i"]auth_row=Some YbCP.
Proof. reflexivity. Qed.
Example auth_row_prefix:prefix_protects(YaeT "a")auth_row=true.
Proof. reflexivity. Qed.
Import Qa7W.
Theorem YbCQ {F} (s t:state 64 F)p i n cell:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->w2n i<n ->w2n p+120*n<=dimword 64 ->w2n cell+8<=w2n p ->evaluate(auth_row,s)=(None,t) ->YbBK s t cell.
Proof.
intros M P I Lt Fit Low Run hp fp sp Ptr O Below.
destruct(YbAR _ _ _ _ auth_row_path _ _ _ _(reached_root _ s)Run)as(k&last&Path&R&Slots&Body).
destruct(YbBQ _ _ _ _ _ _ Path auth_row_prefix M _ _ _ Ptr O Below)as(q&Q&Ok&Grow&Mem).
assert(Mk:mapped k)by(split;[rewrite(Ymf _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
assert(Pk:Ya k(strlit "recs")p)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact P).
assert(Ik:Ya k(strlit "i")i)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact I).
pose proof(Yvc k _ _ p i 120 Pk Ik)as Value.
destruct(YdV _ _ _ _ _ _ Body)as(v&u&V&Fields&End);rewrite Value in V;injection V as<-.
set(base:=YgW p i 120).
assert(Addr:w2n base=w2n p+w2n i*120).
{ assert(Mul:w2n(i*n2w 120)%w=w2n i*120)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n i*120<dimword 64);lia).
unfold base,YgW,word_add;rewrite w2n_n2w,Mul,N.mod_small by lia;reflexivity. }
assert(A:Ya(set_var YbCG(ValWord base)k)YbCG base)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCO _ checked_auth_fields(set_var YbCG(ValWord base)k)u base Mk A ltac:(rewrite Addr;lia)Fields)as(G&Kept).
destruct(Ysm _ _ _ _ _ Path _ _ Body)as(z&E&Exit);rewrite Run in E;injection E as<-;subst last.
assert(Gt:globals t=globals u)by exact(f_equal snd Exit).
exists q;split;[unfold YaH;rewrite Gt,G;exact Q|split;[exact Ok|split;[exact Grow|]]].
exact(eq_trans(f_equal(fun mg=>fst mg cell)Exit)(eq_trans(Kept cell ltac:(rewrite Addr;lia))Mem)).
Qed.
Lemma YbCR {F} (s t:state 64 F)p i n cell:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->eval s YDT=Some(ValWord n) ->w2n p+120*w2n n<=dimword 64 ->w2n cell+8<=w2n p ->evaluate(While Yb96 auth_row,s)=(None,t) ->YbBK s t cell.
Proof.
remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->M P I Count Fit Low Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(G:eval s Yb96=Some(ValWord(if w2n i<? w2n n then n2w 1 else n2w 0)))by(unfold Yb96;cbn[eval];rewrite I;fold(eval s YDT);rewrite Count;cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;reflexivity).
rewrite G in Run;destruct(N.ltb_spec(w2n i)(w2n n))as[Lt|Ge].
2:{ injection Run as<-;intros hp fp sp Ptr O B;exists hp;split;[exact Ptr|split;[exact O|split;reflexivity]]. }
cbn[ValWord]in Run;destruct(clock s=?0)eqn:Zero;[discriminate Run|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in Run.
destruct(evaluate(auth_row,dec_clock s))as[[res|]u]eqn:Row.
{ pose proof(YuF auth_row eq_refl _ _ _ Row)as Flow;destruct res;contradiction||discriminate Run. }
pose proof(evaluate_clock _ _ _ _ Row)as Used;cbn[dec_clock set_clock clock]in Used.
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "recs")auth_row eq_refl _ _ _ Row Logic.I);exact P).
pose proof(YhZ(strlit "i")auth_row 1 eq_refl(dec_clock s)i I)as Inc;rewrite Row in Inc.
assert(Cu:eval u YDT=Some(ValWord n))by(unfold YDT in*;cbn[eval]in Count|- *;rewrite(QaO.Ybf(strlit "lst")auth_row eq_refl _ _ _ Row Logic.I);exact Count).
eapply(YbBL s u t);[exact(YbCQ(dec_clock s)_ _ _ _ _ M P I Lt Fit Low Row)|].
exact(IH(clock u)ltac:(lia)u t _ eq_refl(YI _(dec_clock s)_ _ Row M)Pu Inc Cu Fit Low Run).
Qed.
Theorem YbCS {F} (s t:state 64 F)ret cell:mapped s ->evaluate(Yh guestFn_decode_authorizations,s)=(Some(panSem.Return ret),t) ->YbBK s t cell.
Proof.
intros M E hp fp sp P0 O0 Low;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&slices&mid&last&A&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi YbAx=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbBD(set_locals ls(dec_clock s))mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord& (_&_&Prefix) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc' &ls' &sh&array&allocated&last' &Args&Look&Alloc&Tail& ->).
change(OPT_MMAP(eval bound)[Panop Mul[YDT;Const(n2w 120)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;destruct(eval bound YDT)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as<-.
assert(Eq:eval bound YDT=Some(ValWord n))by(unfold bound,YDT;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as<-.
rewrite C in Look;set(p:=Yac hp(n2w(w2n count*16)))in*.
destruct(YAp _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> &Room&Ptr&Ok&AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_& [= <-] &B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq(While Yb96 auth_row)YTM,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@YaMh F(fun _=>False) (While Yb96 auth_row))by(intros st fin val Q;exact(YuF(While Yb96 auth_row)eq_refl _ _ _ Q)).
destruct(YdE(While Yb96 auth_row)YTM entry end_ ret No B)as(finish&Loop&Done).
assert(P:Ya entry(strlit "recs")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapB:mapped bound)by exact(YI _(set_locals ls(dec_clock s))_ _ Call M).
assert(Map:mapped entry)by exact(YI _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YDT=Some(ValWord count))by(unfold YDT in*;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
assert(Size:w2n(count*n2w 120)%w=w2n count*120).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*120<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room;pose proof(w2n_lt(Yac p(count*n2w 120)%w))as Max.
destruct(YbCR entry finish p(n2w 0)count cell Map P I Ne ltac:(lia)ltac:(lia)Loop _ _ _ Ptr Ok ltac:(lia))as(next&Final&Ordered&Grow&Safe).
assert(Mem:Yx end_=Yx finish).
{ rewrite evaluate_eqn in Done;cbn[YTM evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_<=? _)in Done;[injection Done as _<-;reflexivity|discriminate Done]. }
exists next;split;[change(YaH end_ next fp sp);unfold YaH;rewrite(f_equal snd Mem:globals end_=globals finish);exact Final|split;[exact Ordered|split;[lia|]]].
change(memory end_ cell=memory s cell);rewrite(f_equal fst Mem:memory end_=memory finish),Safe;change(memory allocated cell=memory s cell).
rewrite AllocMem;apply Prefix;lia.
Qed.
End Qa7Z.
Module QZ9.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ QaD Q4B Qaa QQ QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 QaM QaH Qgv QfC Qas QtE QbJ QnP Q9j Q9z Q1s Qa7Z.
Lemma YbCT {F} (s t:state 64 F)tx p count:Ya s(strlit "tx")tx ->FLOOKUP(locals s)(au_key)=Some(panSem.RStruct[ValWord p;ValWord count]) ->evaluate(YbBe,s)=(None,t) ->Yj t tx 272=panSem.Word p/\Yj t tx 280=panSem.Word count/\ globals t=globals s/\forall a,a<>(tx+n2w 272)%w ->a<>(tx+n2w 280)%w ->memory t a=memory s a.
Proof.
intros Tx Pair E;destruct(Ya1 _ _ _ _ E)as(u&A&Tail);destruct(Ya1 _ _ _ _ Tail)as(v&B&End).
destruct(YcZ _ _ _ _ End)as(x&_& ->).
destruct(Ybl _ _ _ _ A)as(Lu&Gu);destruct(Ybl _ _ _ _ B)as(_&Gv).
assert(V:eval s(RField 0(Var Local(au_key)))=Some(ValWord p))by(cbn[eval];rewrite Pair;reflexivity).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;exact Tx).
assert(W:eval u(RField 1(Var Local(au_key)))=Some(ValWord count))by(cbn[eval];rewrite Lu,Pair;reflexivity).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _ _ Tx)V A)as(_&Ap&Af).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _ _ Tu)W B)as(_&Bn&Bf).
assert(Ne:(tx+n2w 272)%w<>(tx+n2w 280)%w)by(intro Eq;apply(proj1(Ydy tx 272 280 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate).
split;[exact(eq_trans(Bf _ Ne)Ap)|split;[exact Bn|split;[exact(eq_trans Gv Gu)|intros a X Y;exact(eq_trans(Bf a Y)(Af a X))]]].
Qed.
Theorem YbCU {F} (s t:state 64 F)cell tx:mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "t")(n2w 4) ->cell<>(tx+n2w 272)%w ->cell<>(tx+n2w 280)%w ->evaluate(YXp,s)=(None,t) ->YbBK s t cell.
Proof.
intros M Tx Tag N1 N2 E;unfold YXp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s YbBh=Some(ValWord(n2w 1)))by(unfold YbBh;cbn[eval];rewrite Tag;reflexivity).
rewrite G in E;change(evaluate(YbBg,s)=(None,t))in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&last&_&L&Call&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(au:=st)in*end.
assert(Ma:mapped au)by exact(YI _(set_locals ls(dec_clock s))_ _ Call M).
rewrite(proj1 M)in L;pose proof(YbBP(strlit "tx_list_item")_ _ _ _(set_locals ls(dec_clock s))mid _ cell ltac:(unfold prefix_callee;apply bool_decide_spec;auto)L M Call)as Prefix.
destruct(Yhl _ _ _ _ _ _ _ Body)as(args&b&ls' &rt&pair&z&u&Args&Look&Decode&Writes& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_authorizations")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_authorizations,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)as ->.
lazymatch type of Decode with evaluate(_,?child)=_=>pose proof(YbCS child z pair cell Ma Decode)as Protect;idtac end.
assert(Shape:shape_of pair=Comb[One;One]).
{ pose proof Body as Check;unfold YbBf in Check;rewrite evaluate_eqn in Check;cbn[evaluate_body]in Check;rewrite Args,Look in Check;destruct(clock au=?0);[discriminate|];rewrite fix_clock_evaluate,Decode in Check.
destruct(_&&_)%bool eqn:Sh in Check;[|discriminate];apply Bool.andb_true_iff in Sh as(Sh&_);apply bool_decide_spec in Sh;exact Sh. }
destruct(YIH _ Shape)as(p&n& ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,au,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)au_key=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCT _ _ _ _ _ Tb Pair Writes)as(_&_&Gt&Keep).
intros hp fp sp Ptr O Low;destruct(Prefix _ _ _ Ptr O Low)as(q&Q&Ok&Grow&Clean).
destruct(Protect _ _ _ Q Ok ltac:(lia))as(r&Rp&Ord&Grow' &Clean').
exists r;split;[change(YaH u r fp sp);unfold YaH;rewrite Gt;exact Rp|split;[exact Ord|split;[lia|]]].
exact(eq_trans(Keep _ N1 N2)(eq_trans Clean' Clean)).
Qed.
Theorem YbCV {F} (s t:state 64 F)tx hp fp sp:mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "t")(n2w 4) ->w2n tx+400<=w2n hp ->YbCD s tx hp fp sp ->evaluate(YXp,s)=(None,t) ->YbCD t tx hp fp sp.
Proof.
intros M Tx Tag Before(p&n&ws&B&Nn&Len&Size&Stored&next&Ptr&Ord&Start&Region)E.
assert(Preserve:forall cell,w2n cell+8<=w2n next ->cell<>(tx+n2w 272)%w ->cell<>(tx+n2w 280)%w ->exists q,YaH t q fp sp/\YbA q fp sp/\w2n next<=w2n q/\memory t cell=memory s cell).
{ intros;apply(YbCU s t cell tx M Tx Tag);assumption. }
assert(Field:forall k,k<272 ->exists q,YaH t q fp sp/\YbA q fp sp/\w2n next<=w2n q/\Yj t tx k=Yj s tx k).
{ intros k K;apply Preserve.
- rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intro Eq;apply(proj1(Ydy tx k 272 ltac:(change(k<18446744073709551616);lia)ltac:(vm_compute;reflexivity)))in Eq;lia.
- intro Eq;apply(proj1(Ydy tx k 280 ltac:(change(k<18446744073709551616);lia)ltac:(vm_compute;reflexivity)))in Eq;lia. }
destruct(Field 208 ltac:(lia))as(q&Q&Ok&Grow&F1);destruct(Field 216 ltac:(lia))as(_&_&_&_&F2).
exists p,n,ws;split;[congruence|split;[congruence|split;[exact Len|split;[exact Size|split]]]].
- apply(YbCA(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j)ltac:(rewrite Id;lia))as(Lo&Hi).
assert(Ne:forall k,k<=280 ->YlR p(n2w j)<>(tx+n2w k)%w)by(intros k K Eq;rewrite Eq in Lo;rewrite Yo in Lo by(pose proof(w2n_lt hp);lia);lia).
destruct(Preserve _ Hi(Ne 272 ltac:(lia))(Ne 280 ltac:(lia)))as(_&_&_&_&Clean);exact Clean.
- exists q;split;[exact Q|split;[exact Ok|split;[lia|intros j J;specialize(Region j J);lia]]].
Qed.
Definition YP1:=match after_access with Seq a _=>a|_=>Skip end.
Example following_access:after_access=Seq YP1(Seq YXp YbBj).
Proof. reflexivity. Qed.
Lemma YbCW {F} (s:state 64 F):Ya s(strlit "t")(n2w 4) ->evaluate(YP1,s)=(None,s).
Proof. intro T;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "t"))(Const(n2w 3))) (match YP1 with If _ a _=>a|_=>Skip end)Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite T;change(evaluate(Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. Qed.
Lemma YbCX {F} (s t:state 64 F)tx ret:code s=Yi ->Ya s(strlit "tx")tx ->evaluate(YbBj,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros C Tx E;change(evaluate(YbC2 0 288(YbC2 1 320(YbC2 2 352(panLang.Return(Var Local(strlit "tx"))))),s)=(Some(panSem.Return ret),t))in E.
unfold YbC2 in E.
repeat lazymatch type of E with evaluate(Seq(YbBw ?es)(Seq(YbBx ?off)?tail),?st)=_=>let a:=fresh in let b:=fresh in let A:=fresh in let B:=fresh in let K:=fresh in let X:=fresh in let M:=fresh in let N:=fresh in let Tb:=fresh in let Cb:=fresh in destruct(YaE(YbBw es)_ _ _ _ eq_refl E)as(a&A&K);clear E;destruct(YaE(YbBx off)_ _ _ _ eq_refl K)as(b&B&E);destruct(YbBy es st a tx ltac:(assumption)ltac:(assumption)A)as(X&M&_);pose proof(eq_trans(proj2(Ybl _ _ _ _ B))(f_equal snd M):globals b=globals st)as N;assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")(YbBx off)eq_refl _ _ _ B Logic.I);exact X);assert(Cb:code b=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);assumption)end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;[|discriminate E];destruct(_<=? _)in E;[injection E as _<-|discriminate E].
cbn[empty_locals set_locals globals];congruence.
Qed.
Definition YbCY {F} (s:state 64 F) (tx p n:word 64):=exists hp fp sp,YaH s hp fp sp/\YbA hp fp sp/\w2n tx+400<=w2n hp/\ forall j,w2n j<w2n n ->w2n(YlR p j)+8<=w2n hp.
Lemma YbCZ {F} (s:state 64 F)tx off w:Ya s(strlit "tx")tx ->eval s(YwQ off)=Some(ValWord w) ->Yj s tx off=panSem.Word w.
Proof. intros Tx E;exact(Ym0 _ _ _ _(Ybh _ _ _ _ Tx)E). Qed.
End QZ9.
Module QAo.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbY QT QN QQ.
Open Scope N_scope.
Import Qas.
Import Ast.
Import Qbq Qv2.
Local Opaque Yi.
Import QaN Qbp QJ.
Lemma YbCa {F} allow mark target(u:state 64 F)p s: @YPZ F allow ->caller_path mark target u p s ->arena_check allow(before_mark mark p)=true ->mapped s ->Y7 s ->Y7 u.
Proof.
intros Env Path;induction Path as[On|k sh e b s v Off V Sh P IH|a b s mid Off Run P IH|k sh f args q s pc ls rt v mid Off Enter Run Sh Rt P IH];intros Check M A;[exact A| | |].
all:cbn[before_mark]in Check;rewrite Off in Check;cbn[arena_check]in Check.
- exact(IH Check M A).
- apply Bool.andb_true_iff in Check as[Left Right].
exact(IH Right(YI _ _ _ _ Run M) (YvQ _ Env _ Left s mid None M A Run I)).
- apply Bool.andb_true_iff in Check as[Call Tail];destruct Enter as(vs&Args&Lookup&Clock).
rewrite(proj1 M)in Lookup.
apply(IH Tail);[exact(YI _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s))))|].
exact(Env _ Call _ _ _ _ Lookup(dec_clock s)mid v M A Run).
Qed.
End QAo.
Module QvC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qam QaH QaM QaB QbB Qa1 QfC Qc8 Qgv Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qi2 Qrd.
Definition YbCb(key:mlstring) (e:exp 64):option(word 64):=match e with|Op Add[Var Local name;Const w]=>if bool_decide(name=key)then Some w else None|_=>None end.
Definition YbCc(e:exp 64):=match e with Const _|Op _ _|panLang.Shift _ _ _|panLang.Load One _=>true|_=>false end.
Definition YbCd(keys:list mlstring)(e:exp 64):=match e with Var Local k=>existsb(fun n=>bool_decide(n=k))keys|_=>YbCc e end.
Definition word_locals {F} keys(s:state 64 F):=forall k,List.In k keys ->exists w,Ya s k w.
Fixpoint local_slot_check key offsets(keys:list mlstring) (p:prog 64):bool:=match p with|panLang.Skip|panLang.Return _=>true|Dec k _ e q=>bool_decide(k<>key)&&YbCd keys e&&local_slot_check key offsets(k::keys)q|Assign Local k e=>bool_decide(k<>key)&&YbCd keys e|Store a v=>match YbCb key a with Some w=>existsb(fun i=>bool_decide(w=n2w i))offsets&&YbCd keys v|None=>false end|While _ b=>ordinary_or_raise b&&local_slot_check key offsets keys b|If _ a b|Seq a b=>local_slot_check key offsets keys a&&local_slot_check key offsets keys b|_=>false end.
Definition YbCe key offsets:=local_slot_check key offsets[].
Lemma YbCf {F} (s:state 64 F)e v:YbCc e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;cbn[YbCc];try discriminate.
- intros _[= <-];eauto.
- destruct s0;try discriminate;intros _ V;exact(Yhi s _ _ V).
- intros _ V;eapply Yx1;exact V.
- intros _ V;exact(YaeD(panLang.Shift s0 e1 e2)s v eq_refl V).
Qed.
Lemma YbCg {F} keys(s:state 64 F)e v:word_locals keys s ->YbCd keys e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;destruct e;try(apply YbCf);destruct v0;[|apply YbCf].
cbn[YbCd];intros H V;apply existsb_exists in H as(k&I&Eq);apply bool_decide_spec in Eq;subst.
destruct(Env _ I)as(w&P);change(FLOOKUP(locals s)m=Some v)in V;unfold Ya in P;exists w;congruence.
Qed.
Lemma YbCh {F} keys(s:state 64 F)k w:word_locals keys s ->word_locals(k::keys)(set_var k(ValWord w)s).
Proof.
intros Env x[<-|I];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);try congruence;eauto.
Qed.
Lemma YbCi {F} keys(s t:state 64 F)k:word_locals keys s ->word_locals(k::keys)t ->word_locals keys(YcU s t k).
Proof.
intros Before After x I;destruct(decide(k=x))as[->|D].
- destruct(Before x I)as(w&W);exists w;unfold Ya,YcU;cbn[set_locals locals];unfold res_var;rewrite W,FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(After x(or_intror I))as(w&W);exists w;eapply Ycw;eassumption.
Qed.
Lemma YbCj {F} (s:state 64 F)key ptr a w:YbCb key a=Some w ->Ya s key ptr ->eval s a=Some(ValWord(ptr+w)%w).
Proof.
intros A P;unfold YbCb in A.
repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end].
injection A as ->;exact(Ybh s key ptr w P).
Qed.
Definition finishes {a} (r:option(result a)):=r=None \/exists v,r=Some(panSem.Return v).
Lemma YbCk {F} key offsets p:forall keys,local_slot_check key offsets keys p=true ->forall(s t:state 64 F)r ptr addr,Ya s key ptr ->word_locals keys s ->(forall i,List.In i offsets ->addr<>(ptr+n2w i)%w) ->finishes r ->evaluate(p,s)=(r,t) ->(r=None ->Ya t key ptr/\word_locals keys t) /\ memory t addr=memory s addr.
Proof.
induction p;cbn[local_slot_check];intros keys Check;try discriminate Check;intros s0 t r ptr addr P Env Sep OK Run.
- rewrite evaluate_eqn in Run;injection Run as<- <-;auto.
- apply Bool.andb_true_iff in Check as(Both&Q);apply Bool.andb_true_iff in Both as(Key&Sc);apply bool_decide_spec in Key.
destruct OK as[->|(value& ->)].
+destruct(YdV _ _ _ _ _ _ Run)as(val&u&V&E& ->).
destruct(YbCg _ _ _ _ Env Sc V)as(w& ->).
assert(K:Ya(set_var m(ValWord w)s0)key ptr)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P).
destruct(IHp _ Q _ _ _ _ _ K(YbCh _ _ _ _ Env)Sep(or_introl eq_refl)E)as(B&Mem);destruct(B eq_refl)as(Ptr&En).
split;[intro;split;[apply Ycw;assumption|apply YbCi;assumption]|exact Mem].
+destruct(returned_decl _ _ _ _ _ _ _ Run)as(val&u&V&E& ->).
destruct(YbCg _ _ _ _ Env Sc V)as(w& ->).
assert(K:Ya(set_var m(ValWord w)s0)key ptr)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P).
destruct(IHp _ Q _ _ _ _ _ K(YbCh _ _ _ _ Env)Sep(or_intror(ex_intro _ _ eq_refl))E)as(_&Mem);split;[discriminate|exact Mem].
- destruct v;try discriminate Check;apply Bool.andb_true_iff in Check as(Key&Sc);apply bool_decide_spec in Key.
destruct OK as[->|(value& ->)];[|pose proof(YaBd(Assign Local m e)eq_refl _ _ _ Run);contradiction].
destruct(YcZ _ _ _ _ Run)as(val&V& ->);destruct(YbCg _ _ _ _ Env Sc V)as(w& ->).
split;[intro;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P|intros x I;apply(YbCh _ _ m w Env x(or_intror I))]|reflexivity].
- destruct(YbCb key e)as[w|]eqn:D;try discriminate Check;apply Bool.andb_true_iff in Check as(I&Scalar).
apply existsb_exists in I as(i&In&Q);apply bool_decide_spec in Q;subst w.
destruct OK as[->|(value& ->)];[|pose proof(YaBd(Store e e0)eq_refl _ _ _ Run);contradiction].
destruct(Yug _ _ _ _ Run)as(val&V);destruct(YbCg _ _ _ _ Env Scalar V)as(value& ->).
destruct(YbS _ _ _ _ _ _(YbCj _ _ _ _ _ D P)V Run)as(_&_&Keep).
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
+pose proof(YuF p Flow _ _ _ Body)as Exit.
destruct res;try contradiction;injection Run as<- <-;destruct OK as[Bad|[rv Bad]];discriminate Bad.
+destruct(IHp keys Ch(dec_clock s0)u None ptr addr P Env Sep(or_introl eq_refl)Body)as(B&Mem).
destruct(B eq_refl)as(Pu&En);pose proof(evaluate_clock _ _ _ _ Body)as Used;cbn[clock set_clock dec_clock]in Used.
destruct(IH(clock u)ltac:(lia)u t Pu En Run eq_refl)as(K&M);split;[exact K|exact(eq_trans M Mem)].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s0 e);[destruct(_<=?_)|];injection Run as<- <-;split;auto;discriminate.
Qed.
Lemma YbCl {F} key offsets p:YbCe key offsets p=true ->forall(s t:state 64 F)r ptr addr,Ya s key ptr ->(forall i,List.In i offsets ->addr<>(ptr+n2w i)%w) ->finishes r ->evaluate(p,s)=(r,t) ->(r=None ->Ya t key ptr) /\ memory t addr=memory s addr.
Proof.
intros Q s t r ptr addr P Sep OK Run.
destruct(YbCk key offsets p[]Q s t r ptr addr P ltac:(intros x[])Sep OK Run)as(B&Mem).
split;[intro E;exact(proj1(B E))|exact Mem].
Qed.
End QvC.
Module QnG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfC Qgv Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QvC.
Definition YkY:=match Yh guestFn_process_message_call with|Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition YbCm:list(N*N):=[(0,64);(32,160);(40,120);(48,128);(56,72);(64,184)].
Fixpoint skip_copies n(p:prog 64):=match n,p with S k,Seq _ q=>skip_copies k q|_,_=>p end.
Definition YbCn:=skip_copies 6 YkY.
Definition YbCo:=match YbCn with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YbCp i:=panLang.Load One(increment(strlit "frame")(n2w i)).
Fixpoint copy_fields(rows:list(N*N))(q:prog 64):=match rows with|[]=>q|(dst,src)::tl=>Seq(Store(increment(strlit "out")(n2w dst))(YbCp src))(copy_fields tl q)end.
Example result_shape:YkY=copy_fields YbCm YbCn/\ YbCn=DecCall(strlit "fsg")One(strlit "frame_state_gas_used")[Var Local(strlit "frame")]YbCo/\ YbCe(strlit "out")[72;16;24;8;80;88]YbCo=true.
Proof. vm_compute;auto. Qed.
Lemma YbCq {F} (s:state 64 F)frame i v w:Ya s(strlit "frame")frame ->Yj s frame i=panSem.Word w ->eval s(YbCp i)=Some v ->v=ValWord w.
Proof.
intros P Cell;unfold YbCp;cbn[eval];rewrite(Ybh s _ _ _ P);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[unfold Yj in Cell;rewrite Cell;intros[= <-];reflexivity|discriminate].
Qed.
Import QaN QJ Qab.
End QnG.
Module Qbt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qam QfC Qgv Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import option.
Import QeQ QnG QaI QaN QJ Qap QbY Qbp QAz Qf1.
Definition Ybe:=Yh guestFn_process_message_call.
Definition route_mark(p:prog 64):=match p with Seq(If _ _ _)_=>true|_=>false end.
Definition YdO:=match prefix_target route_mark[]Ybe with Some q=>q|_=>panLang.Skip end.
Definition YMO:=match YdO with Seq(If g _ _)_=>g|_=>Const(n2w 0)end.
Definition create_branch:=match YdO with Seq(If _ p _)_=>p|_=>panLang.Skip end.
Definition YKX:prog 64:=Call(Some(Some(Local,strlit "frame"),None))(strlit "process_message")[Var Local(strlit "msg")].
Example YrR:prefix_target route_mark[]Ybe=Some YdO/\ YdO=Seq(If YMO create_branch YKX)YkY.
Proof. split;reflexivity. Qed.
Lemma YbCr {F} (s t:state 64 F)rv:evaluate(YkY,s)=(Some(panSem.Return rv),t) ->exists out frame,Ya s(strlit "out")out/\Ya s(strlit "frame")frame.
Proof.
intros Run;destruct(YcY _ _ _ _ _ _ Run)as(u&W&_).
rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
lazymatch type of W with context[eval s ?a]=>change a with(increment(strlit "out")(n2w 0))in W end.
destruct(eval s(increment(strlit "out")(n2w 0)))as[[[a]| |]|]eqn:A;try discriminate W.
change(eval s(Op Add[Var Local(strlit "out");Const(n2w 0)])=Some(ValWord a))in A.
destruct(QeQ.YBi _ _ _ _ A)as(out&_&O&_).
lazymatch type of W with context[eval s ?e]=>change e with(YbCp 64)in W end.
destruct(eval s(YbCp 64))eqn:V;[|discriminate W].
unfold YbCp in V;cbn[eval]in V;destruct(eval s(increment(strlit "frame")(n2w 64)))as[[[f]| |]|]eqn:Fr;try discriminate V.
destruct(QeQ.YBi _ _ _ _ Fr)as(frame&_&Fm&_).
exists out,frame;auto.
Qed.
Definition YbCs:=match YaEF YF 2 YkY with Some n=>n|None=>0 end.
Example fields_price:YaEF YF 2 YkY=Some YbCs.
Proof. vm_compute;reflexivity. Qed.
Import ProtectedGlobal.
Lemma YbCt {F} key allow(Env:@global_env key F allow)mark target(u:state 64 F)p s:caller_path mark target u p s ->code s=Yi ->globals_check key allow(before_mark mark p)=true ->FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intro Path;induction Path as[Hit|k sh e q s v Off V Shape Path IH|a b s mid Off Run Path IH|k sh f args q s pc ls rt v mid Off Call Run Sh Rt Path IH];intros C Check.
- reflexivity.
- cbn[before_mark]in Check;rewrite Off in Check;exact(IH C Check).
- cbn[before_mark]in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as(A&B).
rewrite(IH(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)B);exact(globals_check_sound key _ Env _ A s mid None C Run).
- cbn[before_mark]in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as(A&B).
destruct Call as(vs&_&Look&_);rewrite C in Look.
assert(Cm:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
rewrite(IH Cm B);exact(Env f A vs pc ls rt Look(set_locals ls(dec_clock s))mid _ C Run).
Qed.
Local Opaque YkY.
Import Qv9.
Definition YbCu:=before_mark route_mark Ybe.
Definition YbCv:=YaEF YF 3(Yh guestFn_alloc).
Definition wrapper_callees name:=if bool_decide(name=strlit "alloc")then YbCv else None.
Definition prefix_cap:=match scan_site_quote wrapper_callees YbCu with Some k=>k|None=>0 end.
Example prefix_price:scan_site_quote wrapper_callees YbCu=Some prefix_cap.
Proof. vm_compute;reflexivity. Qed.
End Qbt.
Module Qmr.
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
Import Qa1 QaN Qak QJ.
Local Opaque evaluate Yi.
Import QQ Qaj Qbq.
Import Parameters SourceSemantics.
Import QhF Qa2 ProtectedGlobal Qbq.
Import Q6F Q7U QWH Qa6 Qgv QfC QtE QbJ Q9j Q1s Q7f Qbp.
Definition decoder_arenas:=fold_left YqS(map strlit["tx_scalar_item";"tx_scalar_word";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item"])Yafk.
Lemma YbCw {F}:@YPZ F decoder_arenas.
Proof. exact(@YaDA F _ _(@Yafl F)). Qed.
Definition YbCx:=fold_left(check_name heap_key)(map strlit["rlp_decode_fully";"memzero";"bswap64";"u256_from_be";"tx_scalar_item";"tx_scalar_word";"tx_scalar_u256";"tx_to_item";"tx_bytes_item"])YbAX.
Lemma decoder_heap_sound {F}:@global_env heap_key F(enabled YbCx).
Proof. apply(Ypf(check_name heap_key)(fun tab=>@global_env heap_key F(enabled tab)));[apply YbA7|apply YbAY]. Qed.
Definition YbCy(pr:prog 64):=match pr with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YbCz:=match prefix_target(Yfu "tx")[]YzL with Some q=>q|_=>Skip end.
Definition YQ3:=YbCy YbCz.
Definition YbD0:=match prefix_target(Yfu "lst")[strlit "tx"]YQ3 with Some q=>q|_=>Skip end.
Definition YKq:=YbCy YbD0.
Example tx_alloc_path:prefix_target(Yfu "tx")[]YzL=Some(DecCall(strlit "tx")One(strlit "alloc")[Const(n2w 400)]YQ3).
Proof. reflexivity. Qed.
Example slices_decoder_path:prefix_target(Yfu "lst")[strlit "tx"]YQ3=Some(DecCall(strlit "lst")(Comb[One;One])YbAx[RField 1(Var Local(strlit "top"));RField 2(Var Local(strlit "top"))]YKq).
Proof. reflexivity. Qed.
Example after_slices_path:prefix_target YbC9[strlit "tx"]YKq=Some(Seq YEo after_access).
Proof. reflexivity. Qed.
Example decoder_prefix_checks:arena_check decoder_arenas(before_mark(Yfu "tx")YzL)=true/\ arena_check decoder_arenas(before_mark(Yfu "lst")YQ3)=true/\ arena_check decoder_arenas(before_mark YbC9 YKq)=true/\ call_global_check heap_key(enabled YbCx)(before_mark(Yfu "lst")YQ3)=true/\ call_global_check heap_key(enabled YbCx)(before_mark YbC9 YKq)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YbD1 {F} mark q(u:state 64 F)p s:caller_path mark q u p s ->code s=Yi ->call_global_check heap_key(enabled YbCx)(before_mark mark p)=true ->FLOOKUP(globals u)heap_key=FLOOKUP(globals s)heap_key.
Proof.
intro Path;induction Path as[Hit|k sh e b s v Off V Sh Path IH|a b s mid Off Step Path IH|k sh f args b s pc ls rt v mid Off Enter Call Sh Rt Path IH];intros C Check.
- reflexivity.
- cbn[before_mark]in Check;rewrite Off in Check;exact(IH C Check).
- cbn[before_mark]in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as(L&R).
rewrite(IH(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)R);exact(YbP heap_key _(@decoder_heap_sound F)_ L _ _ _ C Step).
- cbn[before_mark]in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as(L&R).
destruct Enter as(vs&_&Look&_);rewrite C in Look;rewrite(IH(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)R).
exact(decoder_heap_sound f L _ _ _ _ Look(set_locals ls(dec_clock s))_ _ C Call).
Qed.
Definition Ym3:=Yh guestFn_decode_transaction.
Theorem YbD2 {F} (s t:state 64 F)rv:mapped s ->evaluate(Ym3,s)=(Some(panSem.Return rv),t) ->exists(entry finish:state 64 F),evaluate(YzL,entry)=(Some(panSem.Return rv),finish) /\ mapped entry/\Yx entry=Yx s/\Yx t=Yx finish.
Proof.
intros M Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc&z&_&T& ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in*end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yi)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YzL,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(evaluate(YzL,set_locals ls(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
exists(set_locals ls(dec_clock caller)),child;split;[exact Call|split;[exact M|split;reflexivity]].
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
End Qmr.
Module Qga.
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
Import Qam QN QT.
Open Scope N_scope.
Import Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Import QaZ QaD Qaa QQ Qaj QcY QcE.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7U QWH Qa6 QaM Qgv QhP QfC Qas QtE QbJ QnP Qdx Qf1.
  Lemma YbD3 {F} vs pc ls sh(s t:state 64 F)ret cell:lookup_code Yi(strlit "alloc")vs=Some(pc,(ls,sh)) ->mapped s ->evaluate(pc,set_locals ls s)=(Some(panSem.Return ret),t) ->YbBK s t cell.
Proof.
intros L M E hp fp sp P O Low;pose proof L as K;unfold lookup_code in K;rewrite Yex in K.
destruct(_&&_)%bool eqn:B in K;[|discriminate K];apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? a ? rest A R1];subst;clear R;inversion R1;subst;clear R1.
destruct a as[[size]| |];try discriminate A.
destruct(YAp _ _ _ _ s t hp fp sp ret(proj1 M)P O L E)as(_&Fit&Ptr&Ord&Mem).
eexists;split;[exact Ptr|split;[exact Ord|split;[lia|rewrite Mem;reflexivity]]].
Qed.
Definition header_frame {F} (p:prog 64):=forall(s t:state 64 F)tab cell ret,mapped s ->Ya s(strlit "t")tab ->w2n cell+8<=w2n tab ->w2n tab+88<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YbBK s t cell.
Lemma header_return {F} e:@header_frame F(panLang.Return e).
Proof.
intros s t tab cell ret M T Low Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(_<=? _)in E;[injection E as _<-|discriminate E].
intros hp fp sp P O L;exists hp;split;[exact P|split;[exact O|split;reflexivity]].
Qed.
Lemma YbD4 {F} k sh e q:k<>strlit "t" ->@header_frame F q ->@header_frame F(Dec k sh e q).
Proof.
intros Ne IH s t tab cell ret M T Low Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&z&_&Body& ->).
assert(Tb:Ya(set_var k v s)(strlit "t")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
exact(IH(set_var k v s)z tab cell ret M Tb Low Fit Body).
Qed.
Lemma YbD5 {F} k sh f args q:f=strlit "alloc" ->k<>strlit "t" -> @header_frame F q ->@header_frame F(DecCall k sh f args q).
Proof.
intros ->Ne IH s t tab cell ret M T Low Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L;lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "t")tab)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
assert(Mb:mapped bound)by exact(YI _(set_locals ls(dec_clock s))_ _ Call M).
exact(YbBL s bound last cell(YbD3 _ _ _ _(dec_clock s)_ _ _ L M Call)(IH bound last tab cell ret Mb Tb Low Fit Body)).
Qed.
Import QhS.
Lemma header_store {F} e off q:off<88 ->@header_frame F q -> @header_frame F(Seq(Store(increment(strlit "t")(n2w off))e)q).
Proof.
intros Off IH s t tab cell ret M T Low Fit E;destruct(YcY _ _ _ _ _ _ E)as(u&Write&End).
destruct(Ybl _ _ _ _ Write)as(Lu&Gu).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Clean:memory u cell=memory s cell)by(eapply(YsW s u(increment(strlit "t")(n2w off))e(tab+n2w off)%w(w2n tab));[exact M|apply Ybh;exact T|rewrite Yo by lia;lia|exact Write|lia]).
intros hp fp sp P O B;assert(Pu:YaH u hp fp sp)by(unfold YaH;rewrite Gu;exact P).
destruct(IH _ _ _ _ _(YI _ _ _ _ Write M)Tu Low Fit End _ _ _ Pu O B)as(q' &Q&Ord&Grow&Mem).
exists q';split;[exact Q|split;[exact Ord|split;[exact Grow|congruence]]].
Qed.
Lemma YbD6 {F} a q:falls_through a=true ->Ymo no_reads a=true ->QaO.framed(strlit "t")a=true -> @header_frame F q ->@header_frame F(Seq a q).
Proof.
intros Flow Read Frame IH s t tab cell ret M T Low Fit E;destruct(YaE _ _ _ _ _ Flow E)as(u&A&B).
pose proof(Ygj _(@YhD F)_ Read _ _ _(proj1 M)A)as MG.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(QaO.Ybf _ _ Frame _ _ _ A Logic.I);exact T).
intros hp fp sp P O H;assert(Pu:YaH u hp fp sp)by(unfold YaH;rewrite(f_equal snd MG:globals u=globals s);exact P).
destruct(IH _ _ _ _ _(YI _ _ _ _ A M)Tu Low Fit B _ _ _ Pu O H)as(r&Q&Ord&Grow&Mem).
exists r;split;[exact Q|split;[exact Ord|split;[exact Grow|rewrite Mem,(f_equal fst MG:memory u=memory s);reflexivity]]].
Qed.
Definition constructor_tail:=match Yh guestFn_htab_new with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma YbD7 {F}:@header_frame F constructor_tail.
Proof.
unfold constructor_tail,Yh;cbn[guestFn_htab_new body].
repeat first[apply header_return|apply YbD4;[discriminate|]|eapply YbD5;[reflexivity|discriminate|]|lazymatch goal with|- header_frame(Seq(Store(Op asm.Add[_;Const(n2w ?off)])?e)?q)=>apply(header_store e off q);[vm_compute;reflexivity|]end|apply YbD6;[reflexivity|reflexivity|reflexivity|]].
Qed.
Theorem YbD8 {F} (s t:state 64 F)ret cell:mapped s ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->YbBK s t cell.
Proof.
intros M E hp fp sp P O Low;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Body& ->).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 M)in L.
destruct(YAp _ _ _ _(dec_clock s)mid hp fp sp v(proj1 M)P O L Call)as(-> &Room&Ptr&Ord&Mem).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(T:Ya bound(strlit "t")hp)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(w2n(n2w 88:word 64))with 88 in Room.
destruct(YbD7 bound last hp cell ret(YI _(set_locals ls(dec_clock s))_ _ Call M)T Low ltac:(pose proof(w2n_lt(Yac hp(n2w 88)));lia)Body _ _ _ Ptr Ord ltac:(lia))as(r&Q&Ok&Grow&Kept).
exists r;split;[exact Q|split;[exact Ok|split;[lia|exact(eq_trans Kept(f_equal(fun m=>m cell)Mem))]]].
Qed.
End Qga.
Module QlM.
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
Import Qam QN QT.
Open Scope N_scope.
Import QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaZ QaD Qaa QQ.
Import Parameters SourceSemantics.
Import Qad Qax QhF ProtectedGlobal.
Import Q7U QWH Qa6 QaM Qgv QhP QfC Qas QtE QbJ QnP Qdx.
Import Qga QhS Qf1.
Definition ts_key:=strlit "ts".
Definition YbD9 {F} (p:prog 64):=forall(s t:state 64 F)base cell ret,mapped s ->FLOOKUP(globals s)ts_key=Some(ValWord base) ->w2n cell+8<=w2n base ->w2n base+72<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YbBK s t cell.
Definition YbDA off:exp 64:=Op asm.Add[Var Global ts_key;Const(n2w off)].
Lemma YbDB {F} (s:state 64 F)base off:FLOOKUP(globals s)ts_key=Some(ValWord base) ->eval s(YbDA off)=Some(ValWord(base+n2w off)%w).
Proof.
intro V;cbn[YbDA eval OPT_MMAP];rewrite V;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YbDC {F} off e q:off<72 ->@YbD9 F q -> @YbD9 F(Seq(Store(YbDA off)e)q).
Proof.
intros Off IH s t base cell ret M T Low Fit E;destruct(YcY _ _ _ _ _ _ E)as(u&Write&End).
pose proof(proj2(Ybl _ _ _ _ Write))as G.
assert(Clean:memory u cell=memory s cell)by(eapply(YsW s u(YbDA off)e(base+n2w off)%w(w2n base));[exact M|apply YbDB;exact T|rewrite Yo by lia;lia|exact Write|lia]).
intros hp fp sp P O L;assert(Pu:YaH u hp fp sp)by(unfold YaH;rewrite G;exact P).
destruct(IH u t base cell ret(YI _ _ _ _ Write M)ltac:(rewrite G;exact T)Low Fit End _ _ _ Pu O L)as(q' &Q&Ok&Grow&Kept).
exists q';split;[exact Q|split;[exact Ok|split;[exact Grow|congruence]]].
Qed.
Definition YbDD:=strlit "htab_new".
Lemma YbDE {F} (s z:state 64 F)vs pc ls rt v cell:lookup_code(code s)YbDD vs=Some(pc,(ls,rt)) ->mapped s ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->YbBK s z cell/\ FLOOKUP(globals z)ts_key=FLOOKUP(globals s)ts_key.
Proof.
intros L M E;assert(Fn:FLOOKUP Yi YbDD=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
split;[exact(YbD8(set_locals ls(dec_clock s))z v cell M E)|].
rewrite(proj1 M)in L;apply(YnB ts_key YbDD ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)E).
Qed.
Lemma YbDF {F} key es q:@YbD9 F q ->@YbD9 F(DecCall key One YbDD es q).
Proof.
intros IH s t base cell ret M Ts Low Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&_&L&Call&Body& ->).
destruct(YbDE _ _ _ _ _ _ _ cell L M Call)as(Pre&G).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:FLOOKUP(globals bound)ts_key=Some(ValWord base))by exact(eq_trans G Ts).
exact(YbBL s bound last cell Pre(IH bound last base cell ret(YI _(set_locals ls(dec_clock s))_ _ Call M)Tb Low Fit Body)).
Qed.
Lemma YbDG {F} key es q:@YbD9 F q -> @YbD9 F(Seq(Call(Some(Some(Local,key),None))YbDD es)q).
Proof.
intros IH s t base cell ret M Ts Low Fit E;destruct(YaE(Call(Some(Some(Local,key),None))YbDD es)q s t ret eq_refl E)as(u&Done&Tail).
destruct(Yqi _ _ _ _ _ Done)as(vs&pc&ls&rt&v&z&_&L&Call& ->).
destruct(YbDE _ _ _ _ _ _ _ cell L M Call)as(Pre&G).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:FLOOKUP(globals bound)ts_key=Some(ValWord base))by exact(eq_trans G Ts).
exact(YbBL s bound t cell Pre(IH bound t base cell ret(YI _(set_locals ls(dec_clock s))_ _ Call M)Tb Low Fit Tail)).
Qed.
Lemma YbDH {F} (s:state 64 F)key v hp fp sp:key<>strlit "heap_ptr" ->key<>strlit "frame_mem_ptr" ->key<>strlit "scratch_ptr" ->YaH s hp fp sp ->YaH(set_global key v s)hp fp sp.
Proof.
intros H1 H2 H3(P&Fp&S);unfold YaH;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat split;repeat destruct(decide _);congruence.
Qed.
Lemma fresh_return {F}:@YbD9 F(Seq(Assign Global(strlit "journal_n")(Const(n2w 0)))(panLang.Return(Const(n2w 0)))).
Proof.
intros s t base cell ret M Ts Low Fit E;destruct(YaE(Assign Global(strlit "journal_n")(Const(n2w 0)))_ s t ret eq_refl E)as(u&A&B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _<-.
intros hp fp sp P O L;exists hp;split;[apply YbDH;discriminate||exact P|split;[exact O|split;reflexivity]].
Qed.
Definition YbDI:=match Yh guestFn_state_fresh_tx with Seq _ q=>q|_=>Skip end.
Lemma YbDJ {F}:@YbD9 F YbDI.
Proof.
unfold YbDI,Yh;cbn[guestFn_state_fresh_tx body].
repeat first[apply fresh_return|apply YbDF|apply YbDG|lazymatch goal with|- YbD9(Seq(Store(Op asm.Add[_;Const(n2w ?off)])?e)?q)=>apply(YbDC off e q);[vm_compute;reflexivity|]end].
Qed.
Theorem YbDK {F} (s t:state 64 F)ret cell:mapped s ->evaluate(Yh guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->YbBK s t cell.
Proof.
intros M E hp fp sp Ptr O Below;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first YbDI,s)=(Some(panSem.Return ret),t))in E.
destruct(YaE first YbDI s t ret eq_refl E)as(u&Allocate&Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)])as[[pc[ls sh]]|]eqn:L;[|discriminate Allocate];destruct(clock s=?0)in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _)in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _)in Allocate;[injection Allocate as<-|discriminate Allocate].
rewrite(proj1 M)in L;destruct(YAp _ _ _ _(dec_clock s)z hp fp sp v(proj1 M)Ptr O L Call)as(-> &Room&Q&Ok&Mem).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Mb:mapped bound)by exact(YI _(set_locals ls(dec_clock s))_ _ Call M).
assert(Ts:FLOOKUP(globals bound)ts_key=Some(ValWord hp))by(unfold bound;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pb:YaH bound(Yac hp(n2w 72))fp sp)by(apply(YbDH(set_locals(locals s)z)ts_key(ValWord hp));[discriminate|discriminate|discriminate|exact Q]).
change(w2n(n2w 72:word 64))with 72 in Room.
destruct(YbDJ bound t hp cell ret Mb Ts Below ltac:(pose proof(w2n_lt(Yac hp(n2w 72)));lia)Finish _ _ _ Pb Ok ltac:(lia))as(next&Pt&Ot&Grow&Clean).
exists next;split;[exact Pt|split;[exact Ot|split;[lia|exact(eq_trans Clean(f_equal(fun m=>m cell)Mem))]]].
Qed.
End QlM.
Module Qa7a.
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
Import QT QU QEh QbB QaZ Qbb QwB Qaa Qa1 Qaz.
Open Scope N_scope.
Local Opaque evaluate.
Definition YbDL:=strlit "i".
Definition be_address:exp 64:=Op asm.Add[Var Local(strlit "dst");Var Local YbDL].
Definition YbDM:=match Yh guestFn_rlp_put_be with Dec _ _ _(Seq(While _ b)_)=>b|_=>Skip end.
Lemma YbDN {F} (s t:state 64 F)dst i size:Ya s(strlit "dst")dst ->Ya s YbDL i ->0<w2n i<=size ->w2n dst+size<=dimword 64 ->evaluate(YbDM,s)=(None,t) ->Ya t(strlit "dst")dst/\Ya t YbDL(i-n2w 1)%w/\ globals t=globals s/\YdS s t(w2n dst)size.
Proof.
intros D I Range Fit E.
destruct(Ya1 _ _ _ _ E)as(u&Down&Rest).
destruct(YcZ _ _ _ _ Down)as(v&V& ->).
cbn[eval OPT_MMAP]in V;rewrite I in V;injection V as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Iu:Ya u YbDL(i-n2w 1)%w)by(unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya1 _ _ _ _ Rest)as(z&Store&SetV).
assert(A:eval u be_address=Some(ValWord(dst+(i-n2w 1))%w))by(cbn[be_address eval OPT_MMAP];rewrite Du,Iu;change(Some(ValWord(dst+((i-n2w 1)+n2w 0))%w)=Some(ValWord(dst+(i-n2w 1))%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n i);lia]).
assert(Bound:w2n dst<=w2n(dst+(i-n2w 1))%w<w2n dst+size).
{ replace(i-n2w 1)%w with(n2w(w2n(i-n2w 1)%w):word 64)by apply n2w_w2n.
rewrite Yo by lia;lia. }
destruct(YFR _ _ u z _ _ _ A Bound Store)as(L&G&Mem).
destruct(YcZ _ _ _ _ SetV)as(w&W& ->).
split;[|split;[|split;[exact G|exact Mem]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;assumption.
Qed.
Lemma YbDO {F} size dst:w2n dst+size<=dimword 64 ->forall i(s t:state 64 F),Ya s(strlit "dst")dst ->Ya s YbDL i ->w2n i<=size ->evaluate(While(positive_guard YbDL)YbDM,s)=(None,t) ->globals t=globals s/\YdS s t(w2n dst)size.
Proof.
intros Fit i;remember(w2n i)as k eqn:Rank;revert i Rank.
induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros i ->s t D I Range E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(positive_guard YbDL))as[[[w]| |]|]eqn:Test;try discriminate E.
destruct(negb _)eqn:Taken;[|injection E as<-;split;[reflexivity|intros a _;reflexivity]].
apply Bool.negb_true_iff in Taken.
assert(Nonzero:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(Ya7c _ _ _ Test Nonzero)as(j&J&Pos).
unfold Ya in J;rewrite I in J;injection J as<-.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YbDM,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(Y2U YbDM eq_refl _ _ _ Run);destruct r;contradiction||discriminate E. }
destruct(YbDN(dec_clock s)u dst i size D I(conj Pos Range)Fit Run)as(Du&Iu&Gu&Mu).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n i);lia]).
destruct(IH(w2n(i-n2w 1)%w)ltac:(rewrite Pred;lia)_ eq_refl u t Du Iu ltac:(lia)E)as(Gt&Mt).
split;[exact(eq_trans Gt Gu)|intros a A;exact(eq_trans(Mt a A)(Mu a A))].
Qed.
Theorem YbDP {F} (s t:state 64 F)dst len ret:Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+w2n len<=dimword 64 ->evaluate(Yh guestFn_rlp_put_be,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YdS s t(w2n dst) (w2n len).
Proof.
intros D Narg Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&Value&Run& ->).
change(FLOOKUP(locals s)(strlit "n")=Some v)in Value;rewrite Narg in Value;injection Value as<-.
destruct(YdE _ _ _ _ _(fun a b w=>YaGE _ YbDM a b w eq_refl)Run)as(u&Loop&Ret).
pose proof(YpX _ _ _ Ret)as ->.
eapply(YbDO(w2n len)dst Fit len(set_var YbDL(ValWord len)s)u);[| |lia|exact Loop];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D||reflexivity.
Qed.
Import QPu Qa0C.
Lemma YbDQ {F} fuel:forall(s t:state 64 F)w n,Ya s(strlit "v")w ->Ya s(strlit "n")(n2w n) ->w2n w<256^fuel ->evaluate(Ya6o,s)=(None,t) ->exists len,Ya t(strlit "n")(n2w len) /\len<=n+fuel.
Proof.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t w n W Count Bound E;unfold Ya6o in E;rewrite evaluate_eqn in E;cbn[evaluate_body Ya6l eval]in E;rewrite W in E;cbn[ValWord asm.word_cmp]in E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;injection E as<-;exists n;split;[exact Count|lia].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
assert(Nz:0<w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q|];[assert(w=n2w 0)as Eq by(apply word_eq_w2n;exact Q);apply(proj2(bool_decide_spec _))in Eq;congruence|lia]).
assert(Pos:fuel<>0)by(intros ->;cbn in Bound;lia).
assert(Small:w2n(word_lsr w 8)<256^(fuel-1)).
{ rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;change(w2n w<256*256^(fuel-1)).
rewrite<-N.pow_succ_r';replace(N.succ(fuel-1))with fuel by lia;exact Bound. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(b:=Seq(Ya6h(strlit "v"))(Ya6n guestFn_rlp_be_len))in*.
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Y2U b eq_refl _ _ _ Body);destruct r;contradiction||discriminate E. }
pose proof(Ya6i(strlit "v") (Ya6n guestFn_rlp_be_len) (dec_clock s)w W eq_refl)as V;fold b in V;rewrite Body in V.
pose proof(YpR(strlit "n")b 1 eq_refl(dec_clock s) (n2w n)Count)as Inc;rewrite Body in Inc;cbn[Yvs]in Inc;rewrite word_add_n2w in Inc.
destruct(IH(fuel-1)ltac:(lia)u t _(n+1)V Inc Small E)as(len&L&B).
exists len;split;[exact L|lia].
Qed.
Theorem YbDR {F} (s t:state 64 F)w ret:Ya s(strlit "v")w ->evaluate(Yh guestFn_rlp_be_len,s)=(Some(panSem.Return ret),t) ->exists len,ret=ValWord(n2w len) /\len<=8.
Proof.
intros W E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last& [= <-] &Run& ->).
destruct(YdE _ _ _ _ _(fun a b w=>YaGE _(Seq(Ya6h(strlit "v"))(Ya6n guestFn_rlp_be_len))a b w eq_refl)Run)as(u&Loop&Ret).
set(start:=set_var(strlit "n")(ValWord(n2w 0))s)in*.
assert(V:Ya start(strlit "v")w)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Nn:Ya start(strlit "n")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbDQ 8 start u w 0 V Nn(w2n_lt w)Loop)as(len&L&Bound).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite L in Ret;destruct(_<=? _)in Ret;[injection Ret as<- _|discriminate Ret];exists len;auto.
Qed.
End Qa7a.
Module Qa7b.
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
Import QT QU QBx QEh Qbb.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa7a Qa0C Qbu Qap QaA Qbe Qmz Qb5 QJH Qq5 QcZ QQ QlH.
Definition YbDS:prog 64:=panLang.Return(Const(n2w 0)).
Lemma YbDT {F} key rest b:counter_effect key rest=Some 0 ->let body:=Seq(YxM key)rest in @Yb9 F YF body b ->let loop:=While(QJH.positive_guard key)body in forall(s:state 64 F)r t k,mapped s ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YF loop s=Some k ->k<=YF loop+(YF loop+b)*Yu0 w2n s key.
Proof.
intros Keep body Paid loop s r t k M E Ok W.
eapply(YnU YF _ _(fun st j=>mapped st/\ j=Yu0 w2n st key)b); [|exact(conj M eq_refl)|exact E|exact Ok|exact W].
intros st j v res u[Map ->]G Nz _ Run Good;split;[intros h H;exact(Paid(dec_clock st)_ _ _ Map Run Good H)|].
destruct(YaKK _ _ _ G Nz)as(w&Local&Pos);rewrite(Yw3 _ _ _ _ Local).
pose proof(Ya2N key rest(dec_clock st)w Local Keep)as Step;fold body in Step;rewrite Run in Step.
assert(Pred:w2n(w-n2w 1)%w=w2n w-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n w);lia]).
destruct res as[[]|];try exact Pos;try contradiction.
exists(w2n w-1);split;[lia|split;[exact(YI _ _ _ _ Run Map)|rewrite(Yw3 _ _ _ _ Step);lia]].
Qed.
Definition YbDU n:=2+(1+((4+(4+15)*n)+2)).
Lemma YbDV {F} (s:state 64 F)len:mapped s ->Ya s(strlit "n")len ->Ybr s(Yh guestFn_rlp_put_be) (YbDU(w2n len)).
Proof.
intros M Len r t k E ok W;unfold YbDU.
change(Yh guestFn_rlp_put_be)with(Dec YbDL One(Var Local(strlit "n")) (Seq Ya6p YbDS))in E,W.
refine(YpU _ _ _ _ _ _ _ _ _ _ E ok W);intros v Init u o h;change(FLOOKUP(locals s)(strlit "n")=Some v)in Init;rewrite Len in Init;injection Init as<-.
set(entry:=set_var YbDL(ValWord len)s).
apply(YGP Ya6p YbDS _ 2 entry M).
- intros res last j Run nt J.
pose proof(YbDT YbDL(Ya6n guestFn_rlp_put_be)15 eq_refl(@YeF F Yvu Yzf YbDM 15 eq_refl)entry res last j M Run nt J)as Cost.
assert(I:Ya entry YbDL len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(Yw3 _ _ _ _ I)in Cost;exact Cost.
- exact(@YeF F Yvu Yzf YbDS 2 eq_refl).
Qed.
End Qa7b.
Module QD8.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate.
Import Qbu Qap QaA Qb5 QQ Qmb Qa7b QbY.
Definition YYY:=Yh guestFn_rlp_encode_word.
Definition YbDW:=match YYY with Seq a(Seq b _)=>(a,b)|_=>(Skip,Skip)end.
Definition YbDX:=match YYY with Seq _(Seq _ b)=>b|_=>Skip end.
Definition YbDY:=match YbDX with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition YbDZ:=match YbDY with Seq a _=>a|_=>Skip end.
Definition YbDa:=match YbDY with Seq _(Seq a _)=>a|_=>Skip end.
Definition YbDb:=match YbDY with Seq _(Seq _ b)=>b|_=>Skip end.
Local Opaque Yi affine_prices.
Lemma YbDc {F} (s:state 64 F)f es price: (forall vs p ls sh,OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(p,(ls,sh)) ->Ybr(set_locals ls(dec_clock s))p price) ->Ybr s(Call(Some(None,None))f es) (YF(Call(Some(None,None))f es)+price).
Proof.
intros Paid r t k E Ok W;rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0);[injection W as<-;lia|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(p,entry))as[res u]eqn:R.
assert(Good:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF p entry)as(j&J);rewrite J in W.
pose proof(Paid _ _ _ _ eq_refl L res u j R Good J);destruct res as[[]|];injection W as<-;lia.
Qed.
Lemma length_price {F}:@Yb9 F YF(Yh guestFn_rlp_be_len)113.
Proof.
eapply(@YKp F(affine_prices 1) (strlit "rlp_be_len") (@YWg F 1) (strlit "rlp_be_len") [(strlit "v",One)]_ One);vm_compute;reflexivity.
Qed.
Lemma YbDd {F} (s:state 64 F)n:mapped s ->Ya s(strlit "ll")(n2w n) ->n<=8 ->Ybr s YbDa(6+161).
Proof.
intros M Len Bound;unfold YbDa,YbDY,YbDX,YYY;cbn[Yh guestFn_rlp_encode_word body].
apply YbDc;intros vs pc ls sh Args Look.
cbn[OPT_MMAP]in Args;destruct(eval s(Op asm.Add _))as[dst|]in Args;[|discriminate Args].
destruct(eval s(Var Local(strlit "w")))as[w|]in Args;[|discriminate Args].
change(eval s(Var Local(strlit "ll"))=Some(ValWord(n2w n)))in Len;rewrite Len in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(Yh guestFn_rlp_put_be,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros r t k E Ok W;eapply N.le_trans;[refine(YbDV _(n2w n)_ _ _ _ _ E Ok W);[exact M|]|].
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold YbDU;rewrite w2n_n2w,N.mod_small by(change(n<18446744073709551616);lia);lia.
Qed.
End QD8.
Module QfB.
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
Import QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QaD Qaa Qaj QcY.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qaz QtE QbJ QbX QD8 Qa7a Qbb Qec.
Definition YbDe {F} (s t:state 64 F) (dst:word 64) (ret:panSem.v 64):=exists n,1<=n<=9/\ret=ValWord(n2w n) /\globals t=globals s/\YdS s t(w2n dst)n.
Lemma Ymd {F} (s t:state 64 F)e w ret:eval s e=Some(ValWord w) ->evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->ret=ValWord w/\t=empty_locals s.
Proof. intros V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E;destruct(_<=? _)in E;[injection E as<- <-;auto|discriminate E]. Qed.
Lemma YbDf {F} (s t:state 64 F)g value tail ret dst:Ya s(strlit "dst")dst ->evaluate(Seq(If g(Seq(StoreByte(loc "dst")value)(panLang.Return(Const(n2w 1))))Skip)tail,s)=(Some(panSem.Return ret),t) ->YbDe s t dst ret \/evaluate(tail,s)=(Some(panSem.Return ret),t).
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
destruct(YFR(loc "dst")value s u dst(w2n dst)1 D ltac:(lia)Store)as(_&G&Mem).
left;exists 1;split;[lia|split;[reflexivity|split;[exact G|exact Mem]]].
Qed.
Definition YbDg key:=Call(Some(None,None))(strlit "rlp_put_be") [increment(strlit "dst")(n2w 1);Var Local key;loc "ll"].
Definition YbDh prefix key:=Seq(StoreByte(loc "dst")prefix)(Seq(YbDg key)YbDb).
Definition YbDi prefix key:=DecCall(strlit "ll")One(strlit "rlp_be_len")[Var Local key](YbDh prefix key).
Lemma YbDj {F} key(s t:state 64 F)dst n:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "ll")(n2w n) ->n<=8 ->w2n dst+9<=dimword 64 ->evaluate(YbDg key,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdS s t(w2n dst+1)n.
Proof.
intros C D Len Small Fit E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&v&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[increment(strlit "dst")(n2w 1);Var Local key;loc "ll"]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite(Ybh _ _ _ _ D)in Args.
destruct(eval s(Var Local key))as[w|]in Args;[|discriminate Args].
change(eval s(loc "ll")=Some(ValWord(n2w n)))in Len;rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(Yh guestFn_rlp_put_be,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:Ya entry(strlit "dst")(dst+n2w 1)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Start:w2n(dst+n2w 1)%w=w2n dst+1)by(rewrite Yo by lia;reflexivity).
assert(Length:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(n<18446744073709551616);lia]).
destruct(YbDP entry z _ _ _ B Nn ltac:(rewrite Start,Length;lia)Run)as(G&Outside).
rewrite Start,Length in Outside;split;[reflexivity|split;[exact G|exact Outside]].
Qed.
Lemma YbDk {F} prefix key(s t:state 64 F)dst n ret:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "ll")(n2w n) ->n<=8 ->w2n dst+9<=dimword 64 ->evaluate(YbDh prefix key,s)=(Some(panSem.Return ret),t) ->YbDe s t dst ret.
Proof.
intros C D Len Small Fit E;destruct(Yb8x _ _ _ _ _ _ E)as(u&Store&Rest).
destruct(YaE(YbDg key)YbDb u t ret eq_refl Rest)as(z&Write&Ret).
destruct(YFR(loc "dst")_ s u dst(w2n dst)1 D ltac:(lia)Store)as(Lu&Gu&First).
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite Lu;exact D).
assert(Nu:Ya u(strlit "ll")(n2w n))by(unfold Ya;rewrite Lu;exact Len).
destruct(YbDj key u z dst n(eq_trans(evaluate_code_invariant _ _ _ _ Store)C)Du Nu Small Fit Write)as(Lz&Gz&RestBytes).
assert(Nz:Ya z(strlit "ll")(n2w n))by(unfold Ya;rewrite Lz;exact Nu).
assert(Rv:eval z(Op asm.Add[Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ cbn[eval loc OPT_MMAP];rewrite Nz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(Ymd _ _ _ _ _ Rv Ret)as(-> & ->);exists(1+n);split;[lia|split;[reflexivity|split;[exact(eq_trans Gz Gu)|]]].
intros a Outside;change(memory z a=memory s a);rewrite RestBytes by(destruct Outside;[left|right];lia);apply First;destruct Outside;[left|right];lia.
Qed.
Lemma YbDl {F} prefix key(s t:state 64 F)dst w ret:code s=Yi ->Ya s(strlit "dst")dst ->Ya s key w ->w2n dst+9<=dimword 64 ->evaluate(YbDi prefix key,s)=(Some(panSem.Return ret),t) ->YbDe s t dst ret.
Proof.
intros C D W Fit Long.
destruct(Ybd _ _ _ _ _ _ _ _ Long)as(vs&pc&ls&sh&len&mid&last&Args&Look&Measure&Write& ->).
change(OPT_MMAP(eval s)[Var Local key]=Some vs)in Args;cbn[OPT_MMAP loc eval]in Args;rewrite W in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(V:Ya entry(strlit "v")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDR entry mid w len V Measure)as(n& -> &Small).
pose proof(Ygj no_reads(@YhD F) (Yh guestFn_rlp_be_len)eq_refl entry mid _ C Measure)as Data.
lazymatch type of Write with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:Ya bound(strlit "ll")(n2w n))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbDk prefix key bound last dst n ret(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C)Db Nb Small Fit Write)as(k&K&R&G&Outside).
exists k;split;[exact K|split;[exact R|split;[exact(eq_trans G(f_equal snd Data))|]]].
intros a A;change(memory last a=memory s a);rewrite Outside by exact A;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity.
Qed.
Theorem YbDm {F} (s t:state 64 F)dst w ret:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "w")w ->w2n dst+9<=dimword 64 ->evaluate(YYY,s)=(Some(panSem.Return ret),t) ->YbDe s t dst ret.
Proof.
intros C D W Fit E;destruct(YbDf _ _ _ _ _ _ _ D E)as[Done|Rest];[exact Done|].
destruct(YbDf _ _ _ _ _ _ _ D Rest)as[Done|Long];[exact Done|].
exact(YbDl(Op asm.Add[Const(n2w 128);loc "ll"]) (strlit "w")s t dst w ret C D W Fit Long).
Qed.
Theorem YbDn {F} (s t:state 64 F)dst len ret:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+9<=dimword 64 ->evaluate(Yh guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->YbDe s t dst ret.
Proof.
intros C D Len Fit E;destruct(YbDf _ _ _ _ _ _ _ D E)as[Done|Long];[exact Done|].
exact(YbDl(Op asm.Add[loc "base";Const(n2w 55);loc "ll"]) (strlit "n")s t dst len ret C D Len Fit Long).
Qed.
End QfB.
Module Qmh.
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
Import QaN Qak Qdc QJ.
Local Opaque evaluate Yi.
Import QaD QQ.
Import Parameters SourceSemantics.
Import Qa2 ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qaz QtE QbJ QnP QbX QlM.
Definition YbDo:prog 64:=Call(Some(None,None)) (strlit "state_fresh_tx") [].
Definition YbDp:prog 64:=Assign Global(strlit "bal_index") (Op asm.Add[loc "index";Const(n2w 1)]).
Definition YbDq:=match Yag with Seq _(Seq _ q)=>q|_=>Skip end.
Lemma Yaun:Yag=Seq YbDo(Seq YbDp YbDq).
Proof. reflexivity. Qed.
Import ProtectedGlobal Qa2.
Lemma YbDr {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "bo")=FLOOKUP(globals s)(strlit "bo").
Proof.
intros C E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first YbDI,s)=(Some(panSem.Return ret),t))in E.
destruct(YaE first YbDI s t ret eq_refl E)as(u&A&Tail).
pose proof(YbP(strlit "bo")_(@YbL F(strlit "bo")8)YbDI ltac:(vm_compute;reflexivity)u t _(eq_trans(evaluate_code_invariant _ _ _ _ A)C)Tail)as End;rewrite End.
unfold first in A;rewrite evaluate_eqn in A;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in A.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate A];destruct(clock s=?0);[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;rewrite C in L.
exact(YbL(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))z _ C B).
Qed.
Theorem YbDs {F} (s t:state 64 F)ret:mapped s ->evaluate(Yag,s)=(Some(panSem.Return ret),t) ->exists enc,reached Yag s YbDq enc/\ evaluate(YbDq,enc)=(Some(panSem.Return ret),t) /\ locals enc=locals s/\ FLOOKUP(globals enc)(strlit "bo")=FLOOKUP(globals s)(strlit "bo") /\ (forall cell,YbBK s enc cell).
Proof.
intros M E;rewrite Yaun in E.
destruct(YaE YbDo _ s t ret eq_refl E)as(u&Fresh&Tail).
destruct(YaE YbDp _ u t ret eq_refl Tail)as(enc&Wrote&Run).
assert(R:reached Yag s YbDq enc).
{ rewrite Yaun;eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|apply seq_right_run;exact Wrote]. }
destruct(YbM _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&sh&v&z&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
unfold YbDp in Wrote;rewrite evaluate_eqn in Wrote;cbn[evaluate_body]in Wrote.
destruct(eval _ _)as[idx|]in Wrote;[|discriminate Wrote];destruct(is_valid_value _ _ _ _)in Wrote;[injection Wrote as<-|discriminate Wrote].
eexists;split;[exact R|split;[exact Run|split;[reflexivity|split]]].
- cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact(YbDr(set_locals ls(dec_clock s))z v(proj1 M)Body).
- intro a;intros hp fp sp Ptr Ok Low.
destruct(YbDK(set_locals ls(dec_clock s))z v a M Body hp fp sp Ptr Ok Low)as(next&P&O&Grow&Cell).
exists next;split;[|split;[exact O|split;assumption]].
exact(YbDH(set_locals(locals s)z) (strlit "bal_index")idx _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P).
Qed.
End Qmh.
Module QmY.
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
Import QaN Qdc QJ.
Local Opaque evaluate Yi.
Import Qaj QcY.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX.
Fixpoint length_reader allow(p:prog 64):bool:=match p with|Seq a b=>length_reader allow a&&length_reader allow b|Call None f _=>allow f|_=>Ymo allow p end.
Lemma YbDt {F} allow(Env:@read_env F allow)p:length_reader allow p=true ->@Y3Z F p.
Proof.
induction p;try solve[apply(Ygj _ Env)].
- cbn[length_reader];intros Q s t r C E;apply andb_true_iff in Q as(A&B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o u]eqn:U;pose proof(IHp1 A _ _ _ C U)as Data.
destruct o;[injection E as<- <-;exact Data|].
exact(eq_trans(IHp2 B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ U)C)E)Data).
- destruct o;[apply(Ygj _ Env)|].
intros Q s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock s=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:U;pose proof(Env _ Q _ _ _ _ L(set_locals ls(dec_clock s))_ _ C U)as Data.
destruct o as[[]|];try solve[injection E as<- <-;exact Data].
destruct(negb _);injection E as<- <-;exact Data.
Qed.
Fixpoint reader_env(names:list mlstring):mlstring->bool:=match names with[]=>no_reads|f::tail=>grant f(reader_env tail)end.
Fixpoint check_readers(names:list mlstring):bool:=match names with[]=>true|f::tail=>check_readers tail&&match FLOOKUP Yi f with Some(_,(body,_))=>length_reader(reader_env tail)body|None=>false end end.
Lemma YbDu {F} names:check_readers names=true ->@read_env F(reader_env names).
Proof.
induction names as[|f names IH];[intros _;apply YhD|].
cbn[check_readers reader_env];intros H;apply andb_true_iff in H as(Tail&Head).
apply Ya8l;[auto|];intros vs pc ls sh Look.
unfold lookup_code in Look;destruct(FLOOKUP Yi f)as[[ps[b shape]]|]eqn:D;[|discriminate Head].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
apply(YbDt _(IH Tail)_ Head).
Qed.
Definition YbDv:=map strlit["auth_list_payload_len";"auth_payload_len";"rlp_word_encoded_len";
"tx_u256_encoded_len";"u256_byte_length";"u256_bit_length";"bit_length64";"access_list_payload_len";
"rlp_list_header_len";"rlp_header_len";"rlp_be_len"].
Lemma YbDw:check_readers YbDv=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbDx {F}:@Y3Z F(Yh guestFn_tx_encode_bound).
Proof.
apply(YbDt _(YbDu YbDv YbDw));vm_compute;reflexivity.
Qed.
Definition YbDy:=Yh guestFn_tx_encode_generic.
Definition YbDz:=match YbDy with DecCall _ _ _ _(DecCall _ _ _ _ body)=>body|_=>Skip end.
Definition YbE0:=DecCall(strlit "buf")One(strlit "alloc")[loc "bound"]YbDz.
Lemma YbE1:YbDy=DecCall(strlit "bound")One(strlit "tx_encode_bound")[loc "tx"]YbE0.
Proof. reflexivity. Qed.
End QmY.
Module Qr0.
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
Import Qa1 QU QaN Qak Qdc QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qaa Qaj QcY.
Import Parameters SourceSemantics.
Import Qi2 QdB Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qaz QtE QbJ QbX Qbb QmY QfB Qa2t.
Lemma YbE2 {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_u256_byte_length,s)=(Some(panSem.Return ret),t) ->exists n,ret=ValWord n/\w2n n<=32.
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&bits&mid&last&Args&Look&Call&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "u256_bit_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_bit_length,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YaWv(set_locals ls(dec_clock s))mid bits C Call)as(w& -> &Small).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Nn:Ya entry(strlit "n")w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(n:=word_lsr(w+n2w 7)%w 3).
assert(Result:eval entry(panLang.Shift ast.Lsr(increment(strlit "n")(n2w 7)) (Const(n2w 3)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybh _ _ _ _ Nn);reflexivity. }
destruct(Ymd _ _ _ _ _ Result Run)as(-> &_);exists n;split;[reflexivity|].
unfold n;rewrite w2n_lsr,Yo by(change(dimword 64)with 18446744073709551616;lia);change((w2n w+7)/8<=32);lia.
Qed.
Import QwB QcZ QdB.
Definition YbE3:=Yh guestFn_u256_to_be_min.
Definition YbE4:=match YbE3 with DecCall _ _ _ _(Dec _ _ _(Seq(While _ b)_))=>b|_=>Skip end.
Definition YbE5:=While(Cmp asm.Lower(loc "i")(loc "len"))YbE4.
Lemma YbE6 {F} (s t:state 64 F)r:evaluate(YbE4,s)=(r,t) ->YaBc r.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[YbE4 YbE3 Yh guestFn_u256_to_be_min body evaluate_body]in E.
destruct(eval s _)as[v|];[destruct(bool_decide _)|];try solve[injection E as<- _;exact Logic.I].
lazymatch type of E with context[evaluate(?b,?st)]=>destruct(evaluate(b,st))as[o u]eqn:Bind end;injection E as<- <-.
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(OPT_MMAP _ _)in Bind;[destruct(lookup_code _ _ _)as[[p[ls sh]]|]in Bind|];try solve[injection Bind as<- _;exact Logic.I].
destruct(clock _=?0)in Bind;[injection Bind as<- _;exact Logic.I|];rewrite fix_clock_evaluate in Bind.
destruct(evaluate(p,_))as[[res|]z]eqn:Run in Bind;try destruct res;try solve[injection Bind as<- _;exact Logic.I].
destruct(_&&_)%bool in Bind;[|injection Bind as<- _;exact Logic.I].
lazymatch type of Bind with context[evaluate(?b,?st)]=>destruct(evaluate(b,st))as[a w]eqn:Tail;injection Bind as<- _;exact(Y2U b eq_refl _ _ _ Tail)end.
Qed.
Lemma YbE7 {F} (s t:state 64 F)dst i len:code s=Yi ->Ya s(strlit "out")dst ->Ya s(strlit "i")i ->w2n i<len ->w2n dst+len<=dimword 64 ->evaluate(YbE4,s)=(None,t) ->globals t=globals s/\YdS s t(w2n dst)len.
Proof.
intros C D I Inside Fit E;destruct(YdV _ _ _ _ _ _ E)as(pos&last&_&Bind& ->).
destruct(Yhl _ _ _ _ _ _ _ Bind)as(vs&pc&ls&sh&limb&mid&z&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "u256_limb")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "i",One)],(Yh guestFn_u256_limb,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(C:code(set_var(strlit "pos")pos s)=Yi)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(Ygj no_reads(@YhD F) (Yh guestFn_u256_limb)eq_refl entry mid _ C Call)as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(staged:=st)in*end.
assert(Dst:Ya staged(strlit "out")dst)by(unfold staged,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Idx:Ya staged(strlit "i")i)by(unfold staged,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
destruct(Ya1 _ _ _ _ Body)as(u&Store&End).
assert(A:eval staged(Op asm.Add[loc "out";loc "i"])=Some(ValWord(dst+i)%w))by(cbn[eval loc OPT_MMAP];rewrite Dst,Idx;change(Some(ValWord(dst+(i+n2w 0))%w)=Some(ValWord(dst+i)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(R:w2n dst<=w2n(dst+i)%w<w2n dst+len)by(assert(H:w2n(dst+i)%w=w2n dst+w2n i)by(rewrite<-(n2w_w2n i)at 1;apply Yo;lia);lia).
destruct(YFR _ _ staged u _ _ _ A R Store)as(_&G&Mem).
destruct(YcZ _ _ _ _ End)as(x&_& ->).
split;[exact(eq_trans G(f_equal snd Data))|intros a Out;change(memory u a=memory s a);rewrite Mem by exact Out;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity].
Qed.
Lemma YbE8 {F} (s t:state 64 F)dst len:code s=Yi ->Ya s(strlit "out")dst ->Ya s(strlit "len")len ->w2n dst+w2n len<=dimword 64 ->evaluate(YbE5,s)=(None,t) ->Ya t(strlit "len")len/\globals t=globals s/\YdS s t(w2n dst)(w2n len).
Proof.
remember(clock s)as fuel;revert s t Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t ->C D Len Fit E;unfold YbE5 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:Test.
2:{ injection E as<-;split;[exact Len|split;[reflexivity|intros a _;reflexivity]]. }
apply Bool.negb_true_iff in Test;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(lower_true _ _ _ _ G Nz)as(i&upper&I&U&Inside);change(FLOOKUP(locals s)(strlit "len")=Some(ValWord upper))in U;rewrite Len in U;injection U as<-.
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(YbE4,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YbE6 _ _ _ Step);destruct r;contradiction||discriminate E. }
destruct(YbE7(dec_clock s)u dst i(w2n len)C D I Inside Fit Step)as(G1&Mem1).
pose proof(YhZ(strlit "len")YbE4 0 eq_refl(dec_clock s)len Len)as Lu.
pose proof(YhZ(strlit "out")YbE4 0 eq_refl(dec_clock s)dst D)as Du.
rewrite Step,(proj1 WORD_ADD_0)in Lu,Du.
pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock u<=clock s-1)in T.
destruct(IH(clock u)ltac:(lia)u t eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Du Lu Fit E)as(L&G2&Mem2).
split;[exact L|split;[exact(eq_trans G2 G1)|intros a A;exact(eq_trans(Mem2 a A)(Mem1 a A))]].
Qed.
Theorem YbE9 {F} (s t:state 64 F)dst ret:code s=Yi ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(YbE3,s)=(Some(panSem.Return ret),t) ->exists len,ret=ValWord len/\ w2n len<=32/\globals t=globals s/\YdS s t(w2n dst)(w2n len).
Proof.
intros C D Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&mid&done_&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(YbE2 entry mid v C Call)as(len& -> &Small).
pose proof(YbDt _(@YbDu F YbDv YbDw) (Yh guestFn_u256_byte_length)eq_refl entry mid _ C Call)as Data.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last& [= <-] &Both& ->).
destruct(YdE YbE5 _ _ _ _(fun a b w H=>Yb95 _ _(@YbE6 F)a b _ H)Both)as(u&Loop&Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(L:Ya start(strlit "len")len)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P:Ya start(strlit "out")dst)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
destruct(YbE8 start u dst len(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)P L ltac:(lia)Loop)as(Lu&Gu&Mem).
destruct(Ymd u last(loc "len")len ret Lu Ret)as(-> & ->).
exists len;split;[reflexivity|split;[exact Small|split;[exact(eq_trans Gu(f_equal snd Data))|]]].
intros a A;change(memory u a=memory s a);rewrite Mem by exact A;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity.
Qed.
End Qr0.
Module QP1.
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
Import QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QaZ QaD Qaa.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qaz QtE QbJ QbX Qbb Qec QfB QqB Qd8.
Definition YbEA {F} (s t:state 64 F)dst ret:=ret=ValWord(n2w 1:word 64) /\globals t=globals s/\YdS s t(w2n(dst:word 64))1.
Lemma YbEB {F} value(s t:state 64 F)ret dst:Ya s(strlit "dst")dst ->evaluate(Seq(StoreByte(loc "dst")value)(panLang.Return(Const(n2w 1))),s)=(Some(panSem.Return ret),t) ->YbEA s t dst ret.
Proof.
intros D E;destruct(Yb8x _ _ _ _ _ _ E)as(u&B&Ret).
destruct(Ymd u t(Const(n2w 1)) (n2w 1)ret eq_refl Ret)as(-> & ->).
destruct(YFR(loc "dst")value s u dst(w2n dst)1 D ltac:(lia)B)as(_&G&Mem);split;[reflexivity|split;assumption].
Qed.
Lemma YbEC {F} (s t:state 64 F)dst len ret:Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n len<=55 ->evaluate(Yh guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->YbEA s t dst ret.
Proof.
intros D Len Small E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_write_header body evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Len in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 55:word 64))with 55 in E.
assert(No:(55<? w2n len)=false)by(apply N.ltb_ge;lia);rewrite No in E;cbn[negb]in E.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
lazymatch type of E with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[r|]u]eqn:B end.
{ injection E as -> ->;eapply YbEB;[exact D|exact B]. }
destruct(Ya1 _ _ _ _ B)as(z&_&Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
Qed.
Definition YNk:=Yh guestFn_rlp_encode_bytes.
Definition YbED:=match YNk with Seq _ q=>q|_=>Skip end.
Definition YbEE:=match YbED with DecCall _ _ _ _(Seq c _)=>c|_=>Skip end.
Lemma YbEF {F} (s t:state 64 F)dst len:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "h")(n2w 1) ->Ya s(strlit "n")len ->w2n len<=55 ->w2n dst+56<=dimword 64 ->evaluate(YbEE,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdS s t(w2n dst+1)(w2n len).
Proof.
intros C D H Len Small Fit E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
assert(A:eval s(Op asm.Add[loc "dst";loc "h"])=Some(ValWord(dst+n2w 1)%w))by(cbn[eval loc OPT_MMAP];rewrite D,H;reflexivity).
change(OPT_MMAP(eval s)[Op asm.Add[loc "dst";loc "h"];loc "src";loc "n"]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A in Args;destruct(eval s(loc "src"))as[src|]in Args;[|discriminate Args].
change(eval s(loc "n")=Some(ValWord len))in Len;rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")(dst+n2w 1)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w(w2n len)))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity).
assert(Start:w2n(dst+n2w 1)%w=w2n dst+1)by(apply Yo;lia).
split;[reflexivity|split;[exact(YOk entry z _ C Call)|]].
rewrite<-Start;exact(YXV entry z _(w2n len)val Base Nn ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Start;lia)Call).
Qed.
Lemma YbEG {F} (s t:state 64 F)dst len ret:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n len<=55 ->w2n dst+56<=dimword 64 ->evaluate(YbED,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+w2n len)) /\globals t=globals s/\YdS s t(w2n dst)(1+w2n len).
Proof.
intros C D Len Small Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&h&mid&last&Args&Look&Header&Tail& ->).
cbn[OPT_MMAP eval]in Args;rewrite D,Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEC _ _ _ _ _ Base Nn Small Header)as(-> &G&Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaE YbEE _ bound last ret eq_refl Tail)as(u&Copy&Ret).
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:Ya bound(strlit "h")(n2w 1))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbEF bound u dst len(eq_trans(evaluate_code_invariant _ _ _ _ Header)C)Db Hb Nb Small Fit Copy)as(L&G' &Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(1+w2n len)))).
{ cbn[eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w 1+(len+n2w 0))%w)=Some(ValWord(n2w(1+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(Ymd u last _ _ _ V Ret)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G' G)|]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by(destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.
Lemma YbEH {F} (s t:state 64 F)dst len ret(post:Prop):Ya s(strlit "dst")dst ->Ya s(strlit "n")len -> (YbEA s t dst ret ->post) -> (forall u:state 64 F,code u=code s ->memaddrs u=memaddrs s ->Ya u(strlit "dst")dst ->Ya u(strlit "n")len ->globals u=globals s ->memory u=memory s ->evaluate(YbED,u)=(Some(panSem.Return ret),t) ->post) ->evaluate(YNk,s)=(Some(panSem.Return ret),t) ->post.
Proof.
intros D Len Early Fallback E.
rewrite evaluate_eqn in E;cbn[YNk Yh guestFn_rlp_encode_bytes body evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| |]|]eqn:Cond;try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;exact(Fallback s eq_refl eq_refl D Len eq_refl eq_refl E). }
rewrite(evaluate_eqn(Dec _ _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s(LoadByte(Var Local(strlit "src"))))as[v|]eqn:Byte in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
set(bound:=set_locals(locals s|+ (strlit "b",v))s)in*.
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval bound _)as[[[test]| |]|]eqn:Cmp;try discriminate E;destruct(negb _).
- lazymatch type of E with context[evaluate(?p,bound)]=>destruct(evaluate(p,bound))as[[r|]u]eqn:Arm end.
+injection E as -> <-;destruct(YbEB _ _ _ _ _ Db Arm)as(V&G&Mem);apply Early;exact(conj V(conj G Mem)).
+destruct(Ya1 _ _ _ _ Arm)as(z&_&Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
- rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;lazymatch type of E with evaluate(_,?st)=_=>set(resumed:=st)in*end.
apply(Fallback resumed eq_refl eq_refl);[| |reflexivity|reflexivity|exact E].
all:unfold resumed,bound,Ya;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "b"));rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM,?FLOOKUP_UPDATE;exact D||exact Len.
Qed.
Theorem YbEI {F} (s t:state 64 F)dst len ret:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n len<=55 ->w2n dst+56<=dimword 64 ->evaluate(YNk,s)=(Some(panSem.Return ret),t) ->exists k,1<=k<=1+w2n len/\ret=ValWord(n2w k) /\globals t=globals s/\YdS s t(w2n dst)k.
Proof.
intros C D Len Small Fit E;eapply(YbEH s t dst len ret);[exact D|exact Len| | |exact E].
- intros(R&G&Mem);exists 1;split;[lia|auto].
- intros u Cu _ Du Nu G M Run;destruct(YbEG _ _ _ _ _(eq_trans Cu C)Du Nu Small Fit Run)as(Ret&Gu&Mem).
exists(1+w2n len);split;[lia|split;[exact Ret|split;[congruence|intros a A;rewrite<-M;exact(Mem a A)]]].
Qed.
End QP1.
Module QYI.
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
Import QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QbB QaZ Q4B.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX QD8 Qbb QmY QfB.
Definition cursor_advance:prog 64:=Assign Local(strlit "p")(Op asm.Add[loc "p";loc "w"]).
Definition Y05 e:=Seq(Call(Some(Some(Local,strlit "w"),None))(strlit "rlp_encode_word")[loc "p";e])cursor_advance.
Lemma YbEJ {F} (s t:state 64 F)p e:code s=Yi ->Ya s(strlit "p")p ->w2n p+9<=dimword 64 ->evaluate(Y05 e,s)=(None,t) ->exists n,1<=n<=9/\Ya t(strlit "p")(p+n2w n)%w/\globals t=globals s/\YdS s t(w2n p)n.
Proof.
intros C P Fit E;destruct(Ya1 _ _ _ _ E)as(u&Call&Advance).
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;cbn[OPT_MMAP loc eval]in Call;rewrite P in Call.
destruct(eval s e)as[v|]eqn:V in Call;[|discriminate Call].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
cbn[OPTION_BIND]in Call;unfold lookup_code in Call;rewrite C,Fn in Call;destruct(_&&_)%bool eqn:Accept in Call;[|discriminate Call].
apply Bool.andb_true_iff in Accept as[_ Types];apply bool_decide_spec in Types;inversion Types as[|? ? ? ? _ Tail];inversion Tail as[|? ? ? ? Shape _];subst;destruct v as[[w]| |];try discriminate Shape.
destruct(clock s=?0)in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(YYY,?st)]=>set(entry:=st)in*end.
destruct(evaluate(YYY,entry))as[[r|]z]eqn:Run in Call;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as<-|discriminate Call].
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDm entry z p w _ C D W Fit Run)as(n&Bound& -> &Glob&Mem).
destruct(YcZ _ _ _ _ Advance)as(v&Add& ->).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as<-.
exists n;split;[exact Bound|split;[|split;[exact Glob|exact Mem]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition YbEK:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0))) (Y05(YwQ 8))Skip.
Definition YbEL:=match YbDz with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ rest))))=>rest|_=>Skip end.
End QYI.
Module QIM.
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
Import QU QaN Qak Qdc QJ.
Local Opaque evaluate Yi.
Import QaD.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qaz QtE QbJ QbX Qbb QfB QqB Qr0 QP1 Qd6.
Lemma YbEM {F} (s t:state 64 F)hp ret:Ya s(strlit "m")hp ->evaluate(Yh guestFn_heap_release,s)=(Some(panSem.Return ret),t) ->globals t=globals s|+ (strlit "heap_ptr",ValWord hp) /\memory t=memory s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[evaluate_body Yh guestFn_heap_release body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval lookup_kvar]in E;rewrite H in E;destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as _<-;split;reflexivity.
Qed.
Definition YbEN:=Yh guestFn_tx_put_u256.
Theorem YbEO {F} (s t:state 64 F)dst hp ret:code s=Yi ->Ya s(strlit "dst")dst ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n dst+56<=dimword 64 ->evaluate(YbEN,s)=(Some(panSem.Return ret),t) ->exists k,1<=k<=33/\ret=ValWord(n2w k) /\globals t=globals s/\ forall a,(w2n a+8<=w2n dst \/w2n dst+k<=w2n a) ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C D Hp Hi Fit E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOe L0)as ->.
destruct(Ymd(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?st)=_=>set(m:=st)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ E0)as(vs&p1&ls1&sh1&tmp&z1&t1& [= <-] &L1&Allocate&E1& ->).
unfold lookup_code in L1;rewrite(C:code m=Yi),Yex in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?st)=_=>set(alloc:=st)in*end.
assert(Bytes:Ya alloc(strlit "n")(n2w 32))by(unfold alloc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU alloc z1 _ tmp C Bytes Allocate)as(base&At&Room&Lim& -> &Mem1&Gl1).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as<-.
lazymatch type of E1 with evaluate(_,?st)=_=>set(a1:=st)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ E1)as(vs&p2&ls2&sh2&size&z2&t2&Args2&L2&Convert&E2& ->).
assert(C1:code a1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
assert(D2:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(YbE3,One)))by(vm_compute;reflexivity).
assert(Tmp:Ya a1(strlit "tmp")hp)by(unfold a1,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval]in Args2;destruct(FLOOKUP(locals a1)(strlit "v"))as[arg|]in Args2;[|discriminate Args2];rewrite Tmp in Args2;injection Args2 as<-.
unfold lookup_code in L2;rewrite C1,D2 in L2;destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of Convert with evaluate(_,?st)=_=>set(conv:=st)in*end.
assert(Out:Ya conv(strlit "out")hp)by(unfold conv,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room32:w2n hp+32<=dimword 64)by(specialize(Room Hi);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room;pose proof(w2n_lt(Yac hp(n2w 32)));lia).
destruct(YbE9 conv z2 hp size C1 Out Room32 Convert)as(len& -> &Small&Gl2&Mem2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(a2:=st)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ E2)as(vs&p3&ls3&sh3&width&z3&t3&Args3&L3&Encode&E3& ->).
assert(C2:code a2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Convert)C1).
assert(D3:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YNk,One)))by(vm_compute;reflexivity).
assert(Addr:Ya a2(strlit "dst")dst)by(unfold a2,a1,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Source:Ya a2(strlit "tmp")hp)by(unfold a2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tmp).
assert(Count:Ya a2(strlit "n")len)by(unfold a2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval]in Args3;rewrite Addr,Source,Count in Args3;injection Args3 as<-.
unfold lookup_code in L3;rewrite C2,D3 in L3;destruct(_&&_)%bool in L3;[injection L3 as<- <- <-|discriminate L3].
lazymatch type of Encode with evaluate(_,?st)=_=>set(enc:=st)in*end.
assert(De:Ya enc(strlit "dst")dst)by(unfold enc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ne:Ya enc(strlit "n")len)by(unfold enc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEI enc z3 dst len width C2 De Ne ltac:(lia)Fit Encode)as(k&Bound& -> &Gl3&Mem3).
lazymatch type of E3 with evaluate(_,?st)=_=>set(a3:=st)in*end.
destruct(YaE(Call(Some(None,None))(strlit "heap_release")[loc "mark"])_ a3 t3 ret eq_refl E3)as(u&Release&Ret).
destruct(YbM _ _ _ _ _ Release Logic.I)as(vs&p4&ls4&sh4&rv&z4&Args4&L4&Exit&_& ->).
assert(C3:code a3=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)C2).
assert(Saved:Ya a3(strlit "mark")hp)by(unfold a3,a2,a1,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP loc eval]in Args4;rewrite Saved in Args4;injection Args4 as<-.
unfold lookup_code in L4;rewrite C3,YafO in L4;destruct(_&&_)%bool in L4;[injection L4 as<- <- <-|discriminate L4].
lazymatch type of Exit with evaluate(_,?st)=_=>set(rel:=st)in*end.
assert(MarkArg:Ya rel(strlit "m")hp)by(unfold rel,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEM rel z4 hp rv MarkArg Exit)as(Gl4&Mem4).
assert(Width:Ya(set_locals(locals a3)z4)(strlit "w")(n2w k))by(unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ymd _ _(loc "w") (n2w k)_ Width Ret)as(-> & ->).
exists k;split;[lia|split;[reflexivity|split]].
- change(globals z4=globals s);change(globals z4=globals z3|+ (strlit "heap_ptr",ValWord hp))in Gl4.
change(globals z3=globals z2)in Gl3;change(globals z2=globals z1)in Gl2;rewrite Gl4,Gl3,Gl2,Gl1,FUPDATE_EQ.
apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;symmetry;exact Hp|reflexivity].
- intros cell A B;change(memory z4 cell=memory s cell);rewrite Mem4;change(memory z3 cell=memory s cell);rewrite Mem3 by exact A.
change(memory z2 cell=memory s cell);rewrite Mem2 by(destruct B;[left|right];lia);change(memory z1 cell=memory s cell);rewrite Mem1;reflexivity.
Qed.
End QIM.
Module Qa7c.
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
Import QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QbB QaZ.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB QYI QIM.
Definition YbEP(e:exp 64):prog 64:=Call(Some(Some(Local,strlit "w"),None))(strlit "tx_put_u256")[loc "p";e].
Lemma YbEQ {F} (s u t:state 64 F) (base p top:word 64)e:code s=Yi ->Ya s(strlit "p")p ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yy ->w2n base<=w2n p ->w2n p+56<=dimword 64 ->evaluate(YbEP e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->exists n,1<=n<=33/\Ya t(strlit "p")(p+n2w n)%w/\globals t=globals s/\ forall cell,w2n cell+8<=w2n base ->memory t cell=memory s cell.
Proof.
intros C P Hp Range Low Fit Call Advance.
rewrite evaluate_eqn in Call;cbn[YbEP evaluate_body OPT_MMAP loc eval]in Call;rewrite P in Call.
destruct(eval s e)as[scalar|]eqn:Arg in Call;[|discriminate Call].
assert(Fn:FLOOKUP Yi(strlit "tx_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(YbEN,One)))by(vm_compute;reflexivity).
cbn[OPTION_BIND]in Call;unfold lookup_code in Call;rewrite C,Fn in Call;destruct(_&&_)%bool in Call;[|discriminate Call].
destruct(clock s=?0)in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(YbEN,?st)]=>set(entry:=st)in*end.
destruct(evaluate(YbEN,entry))as[[r|]z]eqn:Run in Call;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as<-|discriminate Call].
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEO entry z p top _ C D Hp(proj2 Range)Fit Run)as(n&Bound& -> &G&Mem).
destruct(YcZ _ _ _ _ Advance)as(v&Add& ->).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as<-.
exists n;split;[exact Bound|split;[|split;[exact G|intros cell Below;apply Mem;left;lia]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition scalar_field off:=panLang.Load(Comb[One;One;One;One])(increment(strlit "tx")(n2w off)).
Definition YbER:=match YbEL with Seq _(Seq _ q)=>q|_=>Skip end.
Lemma Y75:YbEL=Seq(YbEP(scalar_field 16))(Seq cursor_advance YbER).
Proof. reflexivity. Qed.
End Qa7c.
Module Qa7d.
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
Import QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QaZ Q4B Qaa.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QmY QqB QYI Qa7c.
Definition field_frame {F} (s t:state 64 F) (base:word 64)begin_ low high:=exists stop,begin_+low<=stop<=begin_+high/\Ya t(strlit "p")(base+n2w stop)%w/\ globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Definition YbES {F} (s:state 64 F) (base top:word 64)offset:=code s=Yi/\Ya s(strlit "p")(base+n2w offset)%w/\ FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) /\w2n base<=w2n top<=w2n Yy.
Definition YbET {F} p low high:=forall(s t:state 64 F)base top offset,YbES s base top offset ->w2n base+offset+high+56<=dimword 64 ->evaluate(p,s)=(None,t) ->field_frame s t base offset low high.
Lemma YbEU {F} e(s u t:state 64 F)base top offset:YbES s base top offset ->w2n base+offset+33+56<=dimword 64 ->evaluate(YbEP e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->field_frame s t base offset 1 33.
Proof.
intros(C&P&Hp&Range)Fit Call Step.
assert(Pos:w2n(base+n2w offset)%w=w2n base+offset)by(apply Yo;lia).
destruct(YbEQ s u t base _ top e C P Hp Range ltac:(lia)ltac:(lia)Call Step)as(n&Nn&T&G&Clean).
exists(offset+n);split;[lia|rewrite<-word_add_n2w,WORD_ADD_ASSOC;auto].
Qed.
Lemma YbEV {F} e:@YbET F(Seq(YbEP e)cursor_advance)1 33.
Proof. intros s t base top off Inputs Fit E;destruct(Ya1 _ _ _ _ E)as(u&A&B);exact(YbEU _ _ _ _ _ _ _ Inputs Fit A B). Qed.
Lemma YbEW {F} e q lo hi:@YbET F q lo hi -> @YbET F(Seq(YbEP e)(Seq cursor_advance q)) (1+lo) (33+hi).
Proof.
intros Tail s t base top off Inputs Fit E;destruct(Ya1 _ _ _ _ E)as(u&A&Rest).
destruct(Ya1 _ _ _ _ Rest)as(v&B&Q).
destruct(YbEU e s u v base top off Inputs ltac:(lia)A B)as(j&J&P&G&Clean).
destruct Inputs as(C&_&Hp&Range).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
destruct(Tail v t base top j ltac:(split;[exact Cv|split;[exact P|rewrite G;auto]])ltac:(lia)Q)as(k&K&T&G' &Clean').
exists k;split;[lia|split;[exact T|split;[congruence|intros a Low;exact(eq_trans(Clean' a Low)(Clean a Low))]]].
Qed.
Lemma field_choice {F} g a b al ah bl bh:@YbET F a al ah ->@YbET F b bl bh -> @YbET F(If g a b) (N.min al bl)(N.max ah bh).
Proof.
intros A B s t base top off Inputs Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[v]| |]|];try discriminate E;destruct(negb _)in E.
- destruct(A _ _ _ _ _ Inputs ltac:(lia)E)as(k&Range&Rest);exists k;split;[lia|exact Rest].
- destruct(B _ _ _ _ _ Inputs ltac:(lia)E)as(k&Range&Rest);exists k;split;[lia|exact Rest].
Qed.
Definition fee_fields:=match YbER with Seq fees _=>fees|_=>Skip end.
Theorem YbEX {F}:@YbET F fee_fields 1 66.
Proof.
unfold fee_fields,YbER,YbEL,YbDz,YbDy,Yh;cbn[guestFn_tx_encode_generic body].
exact(field_choice _ _ _ 1 33(1+1)(33+33) (YbEV _) (YbEW _ _ _ _(YbEV _))).
Qed.
Definition YbEY:=match YbER with Seq _(Seq _(Seq _ rest))=>rest|_=>Skip end.
Definition YbEZ:=Call(Some(Some(Local,strlit "w"),None))(strlit "rlp_encode_word")[loc "p";YwQ 144].
End Qa7d.
Module QYJ.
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
Import QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QbB QaZ Q7w Q4B Qaa.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QfB QqB QP1 QYI Qa7d.
Definition YbEa:=Yh guestFn_tx_put_to.
Lemma YbEb {F} (s t:state 64 F)dst ret:code s=Yi ->Ya s(strlit "dst")dst ->w2n dst+56<=dimword 64 ->evaluate(YbEa,s)=(Some(panSem.Return ret),t) ->exists k,1<=k<=21/\ret=ValWord(n2w k) /\globals t=globals s/\YdS s t(w2n dst)k.
Proof.
intros C D Fit E;destruct(YbDf _ _ _ _ _ _ _ D E)as[(k&B&R)|Tail].
{ exists k;split;[lia|exact R]. }
rewrite evaluate_eqn in Tail;cbn[evaluate_body OPT_MMAP eval]in Tail;rewrite D in Tail.
destruct(FLOOKUP(locals s)(strlit "to"))as[to_|]in Tail;[|discriminate Tail];cbn[OPTION_BIND]in Tail.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YNk,One)))by(vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_&&_)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0)in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(YNk,?st)]=>set(entry:=st)in*end.
destruct(evaluate(YNk,entry))as[[r|]z]eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _)in Tail;[discriminate Tail|injection Tail as -> <-].
assert(Base:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Len:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(YbEI entry z dst(n2w 20)ret C Base Len ltac:(change(20<=55);lia)Fit Run).
Qed.
Definition YOT f(es:list(exp 64)):=Call(Some(Some(Local,strlit "w"),None))f es.
Lemma YbEc {F} f es(s u:state 64 F):evaluate(YOT f es,s)=(None,u) ->exists vs pc ls sh val z,OPT_MMAP(eval s)es=Some vs/\lookup_code(code s)f vs=Some(pc,(ls,sh)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ u=set_var(strlit "w")val(set_locals(locals s)z).
Proof.
intro Call;rewrite evaluate_eqn in Call;cbn[YOT evaluate_body]in Call.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Call];destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate Call].
destruct(clock s=?0);[discriminate Call|];rewrite fix_clock_evaluate in Call.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as<-|discriminate Call].
eexists _,_,_,_,_,_;repeat split;eassumption.
Qed.
Lemma YbEd {F} (s z t:state 64 F)p k:Ya s(strlit "p")p ->evaluate(cursor_advance,set_var(strlit "w")(ValWord(n2w k))(set_locals(locals s)z))=(None,t) ->Ya t(strlit "p")(p+n2w k)%w/\globals t=globals z/\memory t=memory z.
Proof.
intros P A;destruct(YcZ _ _ _ _ A)as(val&Add& ->).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as<-.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity|auto].
Qed.
Definition YbEe:=YOT(strlit "tx_put_to")[loc "p";YwQ 152].
Lemma YbEf {F} (s u t:state 64 F)base top off:YbES s base top off ->w2n base+off+21+56<=dimword 64 ->evaluate(YbEe,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->field_frame s t base off 1 21.
Proof.
intros(C&P&_&_)Fit E A.
destruct(YbEc _ _ _ _ E)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord(base+n2w off)%w))in P;rewrite P in Args;destruct(eval s(YwQ 152))as[recipient|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "tx_put_to")=Some([(strlit "dst",One);(strlit "to",One)],(YbEa,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")(base+n2w off)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pos:w2n(base+n2w off)%w=w2n base+off)by(apply Yo;lia).
destruct(YbEb entry z _ val C D ltac:(lia)Run)as(k&Bound& -> &G&Clean).
destruct(YbEd _ _ _ _ k P A)as(T&G' &M).
exists(off+k);split;[lia|split;[rewrite<-word_add_n2w,WORD_ADD_ASSOC;exact T|split;[exact(eq_trans G' G)|intros a Low;rewrite M;apply Clean;left;lia]]].
Qed.
Definition YbEg:=match YbEY with Seq _(Seq _ q)=>q|_=>Skip end.
Definition YbEh:=match YbEg with Seq _(Seq _ q)=>q|_=>Skip end.
End QYJ.
Module QoK.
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
Import QN QT QU Qdc QfB Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7a Qax.
Lemma YbEi {F} (s t:state 64 F)len ret:code s=Yi ->Ya s(strlit "n")len ->evaluate(Yh guestFn_rlp_header_len,s)=(Some(panSem.Return ret),t) ->exists w,1<=w<=9/\ret=ValWord(n2w w).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_header_len body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[v]| |]|];try discriminate E;destruct(negb _).
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;injection E as<- _;exists 1;split;[lia|reflexivity].
- rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&L&Measure&End&_).
cbn[OPT_MMAP eval]in Args;rewrite Nn in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(V:Ya entry(strlit "v")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDR entry z len val V Measure)as(n& -> &B).
lazymatch type of End with evaluate(_,?st)=_=>set(resumed:=st)in*end.
assert(R:eval resumed(Op asm.Add[Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ unfold resumed;cbn[eval OPT_MMAP loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(@ValWord 64(n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exists(1+n);split;[lia|exact(proj1(Ymd _ _ _ _ _ R End))].
Qed.
Theorem YbEj {F} (s t:state 64 F)len ret:code s=Yi ->Ya s(strlit "payload_len")len ->evaluate(Yh guestFn_rlp_list_header_len,s)=(Some(panSem.Return ret),t) ->exists w,1<=w<=9/\ret=ValWord(n2w w).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_list_header_len body evaluate_body OPT_MMAP eval]in E;rewrite Nn in E;cbn[OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "rlp_header_len")=Some([(strlit "n",One)],(Yh guestFn_rlp_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh _,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_rlp_header_len,entry))as[[r|]u]eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
apply(YbEi entry u len ret C);[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Run].
Qed.
End QoK.
Module Qqj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import QhO.
Import lemmas.
Definition YbEk(v:panSem.v 64):=exists n,v=ValWord(n2w n) /\ n<=33.
Lemma early_size {F} g n p:n<=33 ->@YaMh F YbEk p -> @YaMh F YbEk(Seq(If g(panLang.Return(Const(n2w n)))Skip)p).
Proof.
intros Bound Rest s t val E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _);[rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;injection E as<- _;exists n;auto|].
rewrite(evaluate_eqn Skip)in E;exact(Rest s t val E).
Qed.
End Qqj.
Module Qo1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QbB.
Import asm.
Definition YwL:=strlit "payload".
Definition YbEl:=match Yh guestFn__node_rlp_finish with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq(If _(Dec _ _ _(Seq p _))_)_)))))=>p|_=>panLang.Skip end.
Definition YbEm:=match YbEl with While _ p=>p|_=>panLang.Skip end.
Lemma YbEn {F} (s t:state 64 F)key n m:Ya s YwL(n2w n) ->Ya s key(n2w m) ->evaluate(Assign Local YwL(Op Add[Var Local YwL;Var Local key]),s)=(None,t) ->Ya t YwL(n2w(n+m)).
Proof.
intros Nn Mm E;destruct(YcZ _ _ _ _ E)as(v&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Nn,Mm in A.
change(Some(@ValWord 64(n2w n+(n2w m+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0),word_add_n2w in A;injection A as<-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qo1.
Module Qsv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QU.
Open Scope N_scope.
Import panLang.
Import Qa1 QT QJ.
Local Opaque evaluate.
Import Qaz.
Import Ast.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import asm.
Import Qo1 Qam QaH Qao Qbb.
Definition YbEo:=match Yh guestFn__node_rlp_begin with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ p))))=>p|_=>panLang.Skip end.
Definition YbEp {F} (s t:state 64 F)fr:=memory t(fr+n2w 40)%w=panSem.Word(n2w 0) /\forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Lemma YbEq {F} (s t:state 64 F)fr ret:Ya s(strlit "fr")fr ->Ya s(strlit "cbuf")(n2w 0) ->Ya s(strlit "clen")(n2w 0) ->Ya s YwL(n2w 0) ->evaluate(YbEo,s)=(Some(panSem.Return ret),t) ->YbEp s t fr.
Proof.
intros Fr Buf Len Pay E.
destruct(YcY _ _ _ _ _ _ E)as(u&A&E1).
destruct(YcY _ _ _ _ _ _ E1)as(v&B&E2).
destruct(YcY _ _ _ _ _ _ E2)as(z&C&Ret).
pose proof(YpX _ _ _ Ret)as ->.
assert(Lu:locals u=locals s)by(lazymatch type of A with evaluate(?p,_)=_=>apply fmap_eq_flookup;intro k;exact(Ybf k p eq_refl s u None A I)end).
assert(Lv:locals v=locals s)by(lazymatch type of B with evaluate(?p,_)=_=>rewrite<-Lu;apply fmap_eq_flookup;intro k;exact(Ybf k p eq_refl u v None B I)end).
assert(Fu:Ya u(strlit "fr")fr)by(unfold Ya;rewrite Lu;exact Fr).
assert(Fv:Ya v(strlit "fr")fr)by(unfold Ya;rewrite Lv;exact Fr).
assert(L:Ya u(strlit "clen")(n2w 0))by(unfold Ya;rewrite Lu;exact Len).
assert(P:Ya v YwL(n2w 0))by(unfold Ya;rewrite Lv;exact Pay).
destruct(YbS s u _(Var Local(strlit "cbuf"))_(n2w 0) (Ybh s _ fr(n2w 24)Fr)Buf A)as(_&_&OtherA).
destruct(YbS u v _(Var Local(strlit "clen"))_(n2w 0) (Ybh u _ fr(n2w 32)Fu)L B)as(_&_&OtherB).
destruct(YbS v z _(Var Local(strlit "payload"))_(n2w 0) (Ybh v _ fr(n2w 40)Fv)P C)as(_&Cell&OtherC).
split;[exact Cell|intros a D1 D2 D3;change(memory z a=memory s a);rewrite OtherC,OtherB,OtherA by assumption;reflexivity].
Qed.
Definition YbEr:=panLang.Load One(increment(strlit "node")(n2w 0)):exp 64.
Theorem YbEs {F} (s t:state 64 F)fr ret:Ya s(strlit "fr")fr ->eval s YbEr=Some(ValWord(n2w 3)) ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->YbEp s t fr.
Proof.
intros Fr Tag E;destruct(returned_decl _ _ _ _ _ _ _ E)as(tag&u&Read&A& ->).
change(eval s YbEr=Some tag)in Read;rewrite Tag in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(x&v& [= <-] &B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(y&z& [= <-] &C& ->).
destruct(returned_decl _ _ _ _ _ _ _ C)as(zz&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry(strlit "k")(n2w 3))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body eval]in Run;rewrite K in Run;change(evaluate(YbEo,entry)=(Some(panSem.Return ret),last))in Run|| (change(evaluate(panLang.Skip,entry))with(None,entry)in Run;change(evaluate(YbEo,entry)=(Some(panSem.Return ret),last))in Run).
change(YbEp entry last fr);eapply YbEq;[| | | |exact Run];unfold entry,YwL,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr||reflexivity.
Qed.
End Qsv.
Module Qsr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qo1 QmY Qaj.
Definition YbEt:exp 64:=panLang.Load One(increment(strlit "node")(n2w 168)).
Definition YbEu:exp 64:=panLang.Load One(increment(strlit "node")(n2w 160)).
Definition YbEv:=DecCall(strlit "vl2")One(strlit "rlp_value_encoded_len")[YbEu;YbEt] (Assign Local YwL(Op Add[Var Local YwL;Var Local(strlit "vl2")])).
Definition YP3:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YbEl YbEv).
Definition scan_readers:=map strlit["node_ref_len";"mpt_fail"].
Lemma YbEw {F}:@Y3Z F YbEl.
Proof. apply(YbDt(reader_env scan_readers) (YbDu scan_readers ltac:(vm_compute;reflexivity)));vm_compute;reflexivity. Qed.
End Qsr.
Module Q6R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Definition YbEx:exp 64:=Op asm.Add[Var Local(strlit "hl");Var Local(strlit "payload")].
Definition buffer_tail:=match Yh guestFn__node_rlp_finish with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ p)))))))=>p|_=>Skip end.
Definition YbEy:=DecCall(strlit "buf")One(strlit "alloc")[YbEx]buffer_tail.
End Q6R.
