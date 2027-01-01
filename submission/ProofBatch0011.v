From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0005 ProofBatch0010 ProofBatch0003 ProofBatch0004 ProofBatch0006 ProofBatch0008 ProofBatch0001 ProofBatch0007 ProofBatch0009.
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
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend Require wordLang.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics.ffi Require ffi.
Module QBQ.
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
Import QT QU QN Qbe QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr7 Qbe Qao Qay QbT Qt2 Qjj QZ QbM Qa8 Qk9 QnS Qlw QqT QQ Qix.
Definition YaZ6:=match Yh guestFn_htab_new_leaf with|DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition Y3y:=Dec(strlit "klen")One(Ye9 0) (Dec(strlit "stride")One(Ye9 8) (Seq YaZ4 YaZ6)).
Lemma Y1G:Yh guestFn_htab_new_leaf=DecCall(strlit "n")One(strlit "htab_new_node") [Var Local(strlit "t")]Y3y.
Proof. reflexivity. Qed.
Example leaf_stores_quote:Yda Ytj YaZ6=Some 69.
Proof. vm_compute;reflexivity. Qed.
Definition Yr8 size:=size/8+size mod 8.
Lemma YaZ7 {F} (s:state 64 F)tab size:mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 0)%w ->Yl s tab 0=panSem.Word(n2w size) ->size+32<dimword 64 ->QbT.Ybq s Y3y(129+96*Yr8 size).
Proof.
intros Map T Dom Cell Fit r t k E Good W.
replace(129+96*Yr8 size)with((1+operand_steps(Ye9 0))+((1+operand_steps(Ye9 8))+(1+((49+96*Yr8 size)+69))))by(change(5+(5+(1+(49+96*Yr8 size+69)))=129+96*Yr8 size);lia).
eapply Ypt;[|exact E|exact Good|exact W].
intros len Read;rewrite(YdB _ _ _ _ T Dom Cell)in Read;injection Read as<-.
intros u o h U Ok H;eapply Ypt;[|exact U|exact Ok|exact H].
intros stride _ u2 o2 h2 E2 Ok2 W2;eapply(YGO YaZ4 YaZ6(49+96*Yr8 size)69(set_var(strlit "stride")stride(set_var(strlit "klen") (ValWord(n2w size))s)));[exact Map| |exact(YdY Ytj Ywd _ _ leaf_stores_quote)|exact E2|exact Ok2|exact W2].
set(st:=set_var(strlit "stride")stride(set_var(strlit "klen") (ValWord(n2w size))s)).
assert(L:Ya st(strlit "klen") (n2w size))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
replace(49+96*Yr8 size)with(11+(38+96*Yr8 size))by lia.
exact(YaZ3 st Y3z(Var Local(strlit "key")) (Var Local(strlit "klen"))size(proj1 Map)L Fit).
Qed.
Lemma YaZ8 {F} key sh f es q(s t:state 64 F)out k:evaluate(DecCall key sh f es q,s)=(Some(panSem.Return out),t) ->source_work YA(DecCall key sh f es q)s=Some k ->exists vs b ls rt val z u j h,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ source_work YA b(set_locals ls(dec_clock s))=Some j/\ let cont:=set_var key val(set_locals(locals s)z)in evaluate(q,cont)=(Some(panSem.Return out),u) /\ source_work YA q cont=Some h/\ k=YA(DecCall key sh f es q)+(j+h).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(b,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(cont:=st)in*end.
destruct(evaluate(q,cont))as[o u]eqn:Q;injection E as ->_.
destruct(Yaz YA b entry)as(j&J);rewrite J in W.
destruct(Yaz YA q cont)as(h&H);rewrite H in W;injection W as<-.
do 9 eexists;repeat split;eassumption||reflexivity.
Qed.
Import Qa7.
Definition YEg {F} (s:state 64 F)tab next cap:=forall off w,(off,w)=(72,n2w 0) \/ (off,w)=(64,next) \/ (off,w)=(80,cap) ->memaddrs s(tab+n2w off)%w/\ Yl s tab off=panSem.Word w.
Theorem YaZ9 {F} (s t:state 64 F)tab next cap size out k:mapped s ->Ya s(strlit "t")tab ->YEg s tab next cap ->w2n next<=w2n cap ->memaddrs s(tab+n2w 0)%w ->Yl s tab 0=panSem.Word(n2w size) ->size+32<dimword 64 ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return out),t) ->source_work YA(Yh guestFn_htab_new_leaf)s=Some k ->k<=171+96*Yr8 size.
Proof.
intros Map T Fields Fit Dom Cell Small Run W;rewrite Y1G in Run,W.
destruct(YaZ8 _ _ _ _ _ _ _ _ _ Run W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaZ1 entry z tab next cap val ltac:(reflexivity)Fields Fit Call)as(-> &_&Other&Grade).
change(source_work YA(Yh guestFn_htab_new_node)entry=Some j)in J;rewrite Grade in J;injection J as<-.
set(cont:=set_var(strlit "n") (ValWord next) (set_locals(locals s)z))in*.
assert(Mz:mapped z)by exact(YI _ _ _ _ Call(Map:mapped entry)).
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Dc:memaddrs cont(tab+n2w 0)%w)by(change(memaddrs z(tab+n2w 0)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact Dom).
assert(Cellc:Yl cont tab 0=panSem.Word(n2w size)).
{ change(memory z(tab+n2w 0)%w=panSem.Word(n2w size));rewrite Other;[exact Cell|intro Eq;apply YdI in Eq;try reflexivity;discriminate]. }
pose proof(YaZ7 cont tab size Mz Tc Dc Cellc Small _ _ _ Tail ltac:(discriminate)H)as Cost.
change(2+(40+h)<=171+96*Yr8 size);lia.
Qed.
End QBQ.
Module Qdr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT Qa1 Q7p Qt2 Qbg QiF Qjj QZ QdS Qay QbM Qlw QbT Qn0.
Open Scope N_scope.
Definition YeB {F} (s:state 64 F)tab:=Yl s tab 56=panSem.Word(n2w 0).
Lemma YaZA {F} (s:state 64 F)tab v:Ya s(strlit "t")tab ->YeB s tab ->eval s(Ye9 56)=Some v ->v=ValWord(n2w 0).
Proof.
intros T Root E;unfold Ye9 in E;cbn[eval]in E;rewrite(Ybj _ _ _ _ T)in E.
cbn[ValWord mem_load mem_load_f is_wf_shape]in E;destruct(classical_dec _)in E;try discriminate E.
unfold YeB,Yl in Root;rewrite Root in E;now injection E.
Qed.
Lemma YaZB {F} (s:state 64 F) :Ya s(strlit "n") (n2w 0) ->eval s(YDR(strlit "n"))=Some(ValWord(n2w 0)).
Proof. intro N;cbn[YDR eval];rewrite N;reflexivity. Qed.
Lemma YaZC {F} (s t:state 64 F)tab out:Ya s(strlit "t")tab ->YeB s tab ->evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return out),t) ->out=ValWord(n2w 0).
Proof.
intros T Root E;destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&_u&_&U& ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(nodes&_v&_&V& ->).
set(pre:=set_var(strlit "nodes")nodes(set_var(strlit "keybits")bits s))in*.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|apply Yat;[discriminate|exact T]]).
destruct(returned_decl _ _ _ _ _ _ _ V)as(root&z&Read&Body& ->).
pose proof(YaZA pre tab root Tp Root Read)as ->.
set(entry:=set_var(strlit "n") (ValWord(n2w 0))pre)in*.
assert(N:Ya entry(strlit "n") (n2w 0))by apply YaS.
change(evaluate(Seq YCF(panLang.Return(Var Local(strlit "n"))),entry)=(Some(panSem.Return out),z))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;assert(Off:evaluate(YCF,entry)=(None,entry))by exact(YaGd _ leaf_body entry(YaZB _ N));rewrite fix_clock_evaluate,Off,(evaluate_eqn(panLang.Return _))in Body.
cbn[evaluate_body eval]in Body;rewrite N in Body;destruct(_<=?_)in Body;[now injection Body|discriminate Body].
Qed.
Lemma YaZD {F} (s:state 64 F)tab:Ya s(strlit "t")tab ->YeB s tab ->QbT.Ybq s(Yh guestFn_htab_find_leaf)24.
Proof.
intros T Root r t k Run Good Work.
eapply(Ypt(strlit "keybits")One YaYZ _ s t r k 17);[|exact Run|exact Good|exact Work].
intros bits _ u o h U Ok H;set(one:=set_var(strlit "keybits")bits s)in*.
eapply(Ypt(strlit "nodes")One(Ye9 40)_ one u o h 12);[|exact U|exact Ok|exact H].
intros nodes _ v p j V Nt J;set(two:=set_var(strlit "nodes")nodes one)in*.
assert(Tp:Ya two(strlit "t")tab)by(apply Yat;[discriminate|apply Yat;[discriminate|exact T]]).
eapply(Ypt(strlit "n")One(Ye9 56)_ two v p j 7);[|exact V|exact Nt|exact J].
intros root Read z o0 q Z G W;pose proof(YaZA two tab root Tp Root Read)as ->.
set(entry:=set_var(strlit "n") (ValWord(n2w 0))two)in*.
refine((Yr1 entry YCF(panLang.Return(Var Local(strlit "n")))4 2 _ _)o0 z q Z G W).
- intros res fin h0 _ _ Work0;rewrite YaO in Work0;cbn[YCF work_layer]in Work0;unfold QaP.Yam in Work0;assert(N:Ya entry(strlit "n") (n2w 0))by apply YaS;rewrite(YaZB entry N)in Work0;now injection Work0 as<-.
- intros mid _ res fin h0 _ _ Work0;rewrite YaO in Work0;now injection Work0 as<-.
Qed.
End Qdr.
Module Qae.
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
Import QT QU Qam Qfg Qiy QaK QaO QZ.
Open Scope N_scope.
Import QiF Qad Qax QN Qa7 Qe6.
Local Opaque evaluate Yi.
Definition Yn {F} (s:state 64 F)p:=FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p).
Lemma YaZE {F} k e q(s t:state 64 F)p bytes ret:code s=Yi ->Yn s p ->w2n p<=w2n Yy ->eval s e=Some(ValWord bytes) ->evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)next,locals entry=locals s|+ (k,ValWord p) /\ memory entry=memory s/\ code entry=Yi/\ Yn entry next/\ w2n p+w2n bytes<=w2n next/\ w2n next<=w2n Yy/\ evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t.
Proof.
intros C Hp Fit V E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&final&A&L&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(Yd8 st z bytes val C ltac:(reflexivity)Alloc)as(base&Start&Room&Lim& -> &Mem&G)end.
change(Yn s base)in Start;unfold Yn in Start,Hp;rewrite Hp in Start;injection Start as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yac p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Definition YaZF d:exp 64:=Panop Mul[Op Add[Var Local(strlit "ncap");Const(n2w 1)];Const(n2w d)].
Lemma YaZG {F} (s:state 64 F)cap d:Ya s(strlit "ncap") (n2w cap) ->eval s(YaZF d)=Some(ValWord(n2w((cap+1)*d))).
Proof.
intro C;cbn[YaZF eval extra.OPT_MMAP];rewrite C.
change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*n2w d)%w)=Some(ValWord(n2w((cap+1)*d))));rewrite(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Definition YaZH:=DecCall(strlit "nodes")One(strlit "alloc") [YaZF 32] (Seq(write_field 40(Var Local(strlit "nodes"))) (YaYo(strlit "alloc"))).
Definition YaZI:=Seq(write_field 48(Var Local(strlit "order")))YaYm.
Definition YaZJ order cap:YaAP:=(48,order)::YaYl cap.
Lemma YaZK {F} (s:state 64 F)tab order cap:Ya s(strlit "t")tab ->Ya s(strlit "order")order ->Ya s(strlit "ncap")cap ->store_trace s tab(ValWord tab) (YaZJ order cap)YaZI.
Proof.
intros T O C;split;[|exact(YaYp _ _ _ T C)].
intros u L;split;[apply Ybj|];unfold Ya in*;cbn[eval];rewrite L;assumption.
Qed.
Definition Ynf(tab nodes order:word 64)cap:=w2n tab+88<=w2n nodes/\ w2n nodes+(cap+1)*32<=w2n order/\ w2n order+(cap+1)*8<=w2n Yy.
Theorem YaZL {F} (s t:state 64 F)tab nodes cap ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "ncap") (n2w cap) ->Yn s nodes ->w2n tab+88<=w2n nodes ->w2n nodes<=w2n Yy -> (cap+1)*32<dimword 64 ->evaluate(YaZH,s)=(Some(panSem.Return ret),t) ->exists order,ret=ValWord tab/\ Ynf tab nodes order cap/\ Yl t tab 40=panSem.Word nodes/\ Yl t tab 48=panSem.Word order/\ Yl t tab 56=panSem.Word(n2w 0) /\ Yl t tab 64=panSem.Word(n2w 1) /\ Yl t tab 72=panSem.Word(n2w 0) /\ Yl t tab 80=panSem.Word(n2w cap) /\ (forall off,off<40 ->Yl t tab off=Yl s tab off).
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct(YaZE _ _ _ _ _ _ _ _ C Hp Fit(YaZG _ _ 32 Cap)E)as(u&final&order&Lu&Mu&Cu&Ou&Room&Limit&Run&Out).
assert(Tu:Ya u(strlit "t")tab/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as(Tu&Nu&Capu).
destruct(Yc4 _ _ _ _ _ _ Run)as(v&Put&Tail).
destruct(YbT _ _ _(Var Local(strlit "nodes"))_ _(Ybj u _ _(n2w 40)Tu)Nu Put)as(_&Node&Other).
destruct(Ybr _ _ _ _ Put)as[Lv Gv].
assert(Ov:Yn v order)by(unfold Yn;rewrite Gv;exact Ou).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cu).
assert(Kv:Ya v(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lv;exact Capu).
destruct(YaZE _ _ _ _ _ _ _ _ Cv Ov Limit(YaZG v cap 8 Kv)Tail)as(w&z&stop&Lw&Mw&_&_&OrdRoom&End&Init&Mfinal).
assert(W:Ya w(strlit "t")tab/\ Ya w(strlit "order")order/\ Ya w(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as(Tw&Ow&Kw).
destruct(YaAQ w w z _ _ _ YaZI ret eq_refl(YaZK _ _ _ _ Tw Ow Kw)Init)as(-> &_&Writes).
rewrite !w2n_n2w,N.mod_small in Room by exact Counts;rewrite w2n_n2w,N.mod_small in OrdRoom by lia.
exists order;split;[reflexivity|split;[unfold Ynf;lia|]].
assert(Read:forall off,off<dimword 64 ->Yl t tab off=offset_value(YaZJ order(n2w cap))off(Yl v tab off)).
{ intros off Bound;unfold Yl;rewrite<-Out,<-Mfinal,Writes,YXF;[rewrite Mw;reflexivity|exact Bound|repeat constructor]. }
repeat split.
- rewrite Read by reflexivity;exact Node.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- intros off Small;rewrite Read by(change(off<18446744073709551616);lia).
cbn[YaZJ YaYl offset_value];unfold Yl;rewrite Other.
+rewrite Mu;repeat match goal with|-context[if ?i=? ?j then _ else _]=>destruct(N.eqb_spec i j);[lia|]end;reflexivity.
+intro Eq;apply YdI in Eq;[lia|change(off<18446744073709551616);lia|reflexivity].
Qed.
Lemma YaZM tab nodes order cap idx pos:Ynf tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->let tag:=Yb6 nodes idx(n2w 24)in let ordinal:=Yf8 order pos in(tab+n2w 48)%w<>tag/\ tag<>ordinal/\ tag<>(tab+n2w 24)%w/\ ordinal<>(tab+n2w 24)%w/\ tag<>(tab+n2w 56)%w.
Proof.
intros(Header&Nodes&Order)Ix Pos tag ordinal.
change(w2n Yy)with 2952790016 in Order.
assert(NF:w2n tag=w2n nodes+w2n idx*32+24).
{ apply(YsI nodes idx(n2w 24)cap);[change(w2n nodes+(cap+1)*32<=18446744073709551616);lia|exact Ix|reflexivity]. }
assert(OF:w2n ordinal=w2n order+w2n pos*8).
{ unfold ordinal,Yf8,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
assert(Field:forall off,off<88 ->w2n(tab+n2w off)%w=w2n tab+off).
{ intros off Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
repeat split;intro Eq;apply(f_equal w2n)in Eq;rewrite ?Field in Eq by reflexivity;lia.
Qed.
Corollary YaZN {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret:Ynf tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->memaddrs s(tab+n2w 48)%w ->Yl s tab 48=panSem.Word order ->evaluate(YaYd,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\ YkV t nodes idx 24(bytes*n2w 8)%w/\ memory t(Yf8 order pos)=panSem.Word idx/\ Yl t tab 24=panSem.Word(pos+n2w 1)%w.
Proof.
intros R I P T B Id K Ps D O E;destruct(YaZM _ _ _ _ _ _ R I P)as(A&G&H&L&_).
exact(YaYi _ _ _ _ _ _ _ _ _ T B Id K Ps D O A G H L E).
Qed.
End Qae.
Module QBi.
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
Import QT QU Qam QaK QaO QZ.
Open Scope N_scope.
Import QiF Qad QN Qa7.
Local Opaque evaluate Yi.
Import Qae.
Fixpoint YaZO(fs:list(N*exp 64)) (q:prog 64):=match fs with| []=>q| (off,e)::tail=>Seq(write_field off e)(YaZO tail q)end.
Fixpoint header_values {F} (s:state 64 F) (fs:list(N*exp 64)) (ws:YaAP):Prop:=match fs,ws with| [],[]=>True| (off,e)::tail,(j,w)::rest=>off=j/\ (forall u:state 64 F,locals u=locals s ->eval u e=Some(ValWord w)) /\ header_values s tail rest|_,_=>False end.
Lemma YaZP {F} (orig:state 64 F)tab fs ws tail:header_values orig fs ws ->forall(s t:state 64 F)ret,locals s=locals orig ->Ya orig(strlit "t")tab ->evaluate(YaZO fs tail,s)=(Some(panSem.Return ret),t) ->exists u,locals u=locals s/\ globals u=globals s/\ code u=code s/\ (forall a,memory u a=written_value tab ws a(memory s a)) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert ws;induction fs as[|[off e]fs IH];intros ws Check s t ret L T E;destruct ws as[|[j w]ws];try contradiction.
- exists s;repeat split;assumption||reflexivity.
- destruct Check as(<- &W&More);destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&Run).
assert(Ts:Ya s(strlit "t")tab)by(unfold Ya;rewrite L;exact T).
destruct(YbT _ _ _ _ _ _(Ybj s _ _(n2w off)Ts) (W s L)Put)as(_&New&Old).
destruct(Ybr _ _ _ _ Put)as(Lu&Gu).
destruct(IH _ More u t ret(eq_trans Lu L)T Run)as(v&Lv&Gv&Cv&Mem&End).
exists v;split;[congruence|split;[congruence|split;[exact(eq_trans Cv(evaluate_code_invariant _ _ _ _ Put))|split;[|exact End]]]].
intro a;rewrite Mem;cbn[written_value];destruct(decide _)as[->|D];[rewrite New|rewrite Old by exact D];reflexivity.
Qed.
Definition YaZQ:list(N*exp 64):=[(0,Var Local(strlit "key_len"));(8,Var Local(strlit "stride"));(16,Var Local(strlit "cap"));(24,Const(n2w 0))].
Definition YaZR:exp 64:=Panop Mul[Op Add[Var Local(strlit "ncap");Const(n2w 1)];Var Local(strlit "stride")].
Definition YaZS:=DecCall(strlit "keys")One(strlit "alloc") [YaZR] (Seq(write_field 32(Var Local(strlit "keys")))YaZH).
Definition YaZT:=YaZO YaZQ YaZS.
Definition YaZU len stride cap:YaAP:=[(0,len);(8,stride);(16,cap);(24,n2w 0)].
Definition YaZV {F} (t:state 64 F)tab(nodes:word 64)cap:=exists keys stride,Yl t tab 8=panSem.Word stride/\ Yl t tab 32=panSem.Word keys/\ w2n tab+88<=w2n keys/\ w2n keys+w2n(n2w(cap+1)*stride)%w<=w2n nodes.
Definition YaZW {F} (t:state 64 F)tab len cap:=exists nodes order,Ynf tab nodes order cap/\ Yl t tab 0=panSem.Word len/\ Yl t tab 24=panSem.Word(n2w 0) /\ Yl t tab 40=panSem.Word nodes/\ Yl t tab 48=panSem.Word order/\ Yl t tab 56=panSem.Word(n2w 0) /\ Yl t tab 64=panSem.Word(n2w 1) /\ Yl t tab 72=panSem.Word(n2w 0) /\ Yl t tab 80=panSem.Word(n2w cap) /\ YaZV t tab nodes cap.
Theorem YaZX {F} (s t:state 64 F)tab keys len stride raw cap ret:code s=Yi ->Yn s keys ->w2n tab+88<=w2n keys ->w2n keys<=w2n Yy ->Ya s(strlit "t")tab ->Ya s(strlit "key_len")len ->Ya s(strlit "stride")stride ->Ya s(strlit "cap")raw ->Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->evaluate(YaZT,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\ YaZW t tab len cap.
Proof.
intros C Hp HFit Fit T L S R K Small Run.
assert(Values:header_values s YaZQ(YaZU len stride raw)).
{ unfold YaZQ,YaZU;cbn[header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption||reflexivity. }
destruct(YaZP s tab _ _ _ Values s t ret eq_refl T Run)as(u&Lu&Gu&Cu&Init&KeyRun).
assert(bytes:eval u YaZR=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[YaZR eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yn u keys)by(unfold Yn;rewrite Gu;exact Hp).
destruct(YaZE _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)as(v&last&nodes&Lv&Mv&Cv&Nv&KeyRoom&NodeFit&Stores&End).
assert(Tv:Ya v(strlit "t")tab/\ Ya v(strlit "keys")keys/\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv&Key&Kv);destruct(Yc4 _ _ _ _ _ _ Stores)as(z&Put&Tail).
destruct(YbT _ _ _(Var Local(strlit "keys"))_ _(Ybj v _ _(n2w 32)Tv)Key Put)as(_&KeySlot&Old).
destruct(Ybr _ _ _ _ Put)as(Lz&Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yn z nodes)by(unfold Yn;rewrite Gz;exact Nv).
destruct(YaZL z last tab nodes cap ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)Tz Kz Nz ltac:(lia)NodeFit Small Tail)as(order& -> &Ranges&No&Or&Root&Next&Free&Capacity&Lower).
split;[reflexivity|exists nodes,order;unfold Yl in*;rewrite<-End;split;[exact Ranges|]].
assert(Keys:YaZV t tab nodes cap).
{ exists keys,stride;unfold Yl;rewrite<-End;split.
- rewrite Lower by reflexivity;rewrite Old,Mv,Init,YXF;try reflexivity;try solve[repeat constructor];intro Eq;apply YdI in Eq;try reflexivity;discriminate.
- split;[rewrite Lower by reflexivity;exact KeySlot|auto]. }
repeat split;try assumption;rewrite Lower by reflexivity;rewrite Old,Mv,Init,YXF;try reflexivity;try solve[repeat constructor];intro Eq;apply YdI in Eq;try reflexivity;discriminate.
Qed.
End QBi.
Module Qa2v.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import QeQ.
Open Scope N_scope.
Import QU.
Import QT.
Import string.
Import Ast.
Definition ci:=strlit "i".
Definition cn:=strlit "n".
Definition YaZY:=match Yh guestFn_memeq with|Dec _ _ _(Seq(If g(Seq a(Seq b(Seq c(Seq(While _ wide) (While _ word)))))_) (Seq(While _ bytes) (Seq(While _ last) (panLang.Return r)))) => (Build_scan_parts g wide word bytes last r,(a,b,c)) |_=>(Build_scan_parts(Const(n2w 0))panLang.Skip panLang.Skip panLang.Skip panLang.Skip(Const(n2w 0)),(panLang.Skip,panLang.Skip,panLang.Skip))end.
Definition YaZZ:=let parts:=fst YaZY in let '(a,b,c):=snd YaZY in Dec ci One(Const(n2w 0)) (Seq(If(alignment_test parts) (Seq a(Seq b(Seq c(Seq(chunk ci cn 32(wide_block parts)) (chunk ci cn 8(word_block parts))))))panLang.Skip) (scan_suffix ci cn parts)).
Lemma YaZa:YaZZ=Yh guestFn_memeq. Proof. reflexivity. Qed.
Fixpoint break_free(p:prog 64):bool:=match p with|Seq a b|If _ a b=>break_free a&&break_free b|Assign Local _ _|panLang.Return _|panLang.Skip=>true|_=>false end.
Lemma break_free_sound {F} p:break_free p=true ->forall(s t:state 64 F),evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;cbn[break_free];intros C st final E;try discriminate C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
all:try solve[discriminate E].
- destruct v;try discriminate C;destruct(eval st _)in E;try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
- rewrite fix_clock_evaluate in E;apply Bool.andb_true_iff in C as[A B].
destruct(evaluate(p1,st))as[[r|]u]eqn:R in E;[injection E as -> ->;exact(IHp1 A _ _ R)|exact(IHp2 B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st _)as[[[w]|fs|nm fs]|]in E;try discriminate E;destruct(negb _)in E;[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct(eval st _)in E;try discriminate E;destruct(_<=?_)in E;discriminate E.
Qed.
Definition YaZb d body:=counter_effect ci body=Some d/\ counter_effect cn body=Some 0/\ source_cost body=Some 0/\ break_free body=true.
Lemma YaZc {F} x size d full body:x<=size ->0<d ->size+d<dimword 64 -> (full=false ->d=1) ->YaZb d body -> @segment F ci cn size x(While(chunk_guard ci cn d full)body) (chunk_count x size d) (YC1 x size d).
Proof.
intros Le D Fit Unit(I&N&Free&B)s Cur;apply(Ya0V ci cn body d full size D Fit Unit I N Free(break_free_sound _ B)x s Le Cur).
Qed.
Lemma YaZd {F} size x p:counter_effect ci p=Some 0 ->counter_effect cn p=Some 0 ->source_cost p=Some 0 -> @segment F ci cn size x p 0 x.
Proof.
intros I N Z s[Ix Len];pose proof(YqD _ _ _ I s _ Ix)as J;pose proof(YqD _ _ _ N s _ Len)as L;pose proof(YGj _ _ Z s)as K;destruct(evaluate(p,s))as[res u];split;[exact K|intros ->;cbn[Ywl]in J,L;rewrite(proj1 WORD_ADD_0)in J,L;split;assumption].
Qed.
Definition YTS:=fst YaZY.
Definition cmp20:=fst(fst(snd YaZY)).
Definition cmp32:=snd(fst(snd YaZY)).
Definition cmp52:=snd(snd YaZY).
Lemma YaZe:YaZb 32(wide_block YTS) /\ YaZb 8(word_block YTS) /\ YaZb 8(byte_block YTS) /\ YaZb 1(last_byte YTS).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YaZf {F} (s:state 64 F)size:Ya s cn(n2w size) ->size+32<dimword 64 ->clock s<=size/8+size mod 8+clock(snd(evaluate(Yh guestFn_memeq,s))).
Proof.
intros Nw Fit;rewrite<-Ya0h.
destruct YaZe as(Wide&Word&Byte&Last).
set(y:=YC1 0 size 32);set(z:=YC1 y size 8).
assert(Y:y<=size)by(apply Ya0Y;lia).
assert(Z:z<=size)by(apply Ya0Y;lia).
assert(Suffix:forall x,x<=size -> @segment F ci cn size x(scan_suffix ci cn YTS) (Ya0b x size)size).
{ intros x Le;unfold scan_suffix,Ya0b,chunk;eapply Ya0X;[apply YaZc;[assumption|lia|lia|discriminate|exact Byte]|].
rewrite<- (N.add_0_r(chunk_count(YC1 x size 8)size 1))at 1;eapply Ya0X.
- apply YaZc;[apply Ya0Y|..];lia||assumption.
- intros st C;rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _);[destruct(_<=?_)|];cbn[clock empty_locals set_locals];split;[lia|discriminate|lia|discriminate|lia|discriminate]. }
set(blocks:=Seq(chunk ci cn 32(wide_block YTS)) (chunk ci cn 8(word_block YTS))).
assert(Aligned:@segment F ci cn size 0 blocks(chunk_count 0 size 32+chunk_count y size 8)z).
{ unfold blocks,chunk;eapply Ya0X;apply YaZc;try assumption;lia||discriminate. }
set(pre:=Seq cmp20(Seq cmp32(Seq cmp52 blocks))).
assert(Prefix:@segment F ci cn size 0 pre(chunk_count 0 size 32+chunk_count y size 8)z).
{ unfold pre;do 3(apply(Ya0X ci cn size 0 _ 0 0);[apply YaZd;reflexivity|]);exact Aligned. }
set(main:=Seq(If(alignment_test YTS)pre panLang.Skip) (scan_suffix ci cn YTS)).
assert(Checked:@segment F ci cn size 0 main(scan_cost size)size).
{ unfold main,scan_cost;fold y z;apply Ya0d.
- eapply Ya0X;[exact Prefix|apply Suffix,Z].
- intro st;intro Cur;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);exact(Suffix 0(N.le_0_l _)st Cur). }
change(clock s<=scan_cost size+clock(snd(evaluate(Dec ci One(Const(n2w 0))main,s)))).
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(bool_decide _);[|cbn[snd];lia].
set(entry:=set_locals _ s);assert(C:cursor entry ci cn 0 size).
{ unfold cursor,entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact Nw]. }
specialize(Checked entry C);destruct(evaluate(main,entry))as[r t];exact(proj1 Checked).
Qed.
End Qa2v.
Module Qa2w.
Import Base.
Import words.
Import panSem.
Import QT QU Qa2v Qkn Qao Qay.
Import Ast.
Open Scope N_scope.
Definition YYB size:=match loop_prices YA(Yh guestFn_memeq)with|Some(base,rate)=>Some(base+rate*(size/8+size mod 8)) |None=>None end.
Lemma YaZg {F} (s:state 64 F)size price k:YYB size=Some price ->Ya s cn(n2w size) ->size+32<dimword 64 ->source_work YA(Yh guestFn_memeq)s=Some k ->k<=price.
Proof.
unfold YYB;destruct(loop_prices _ _)as[[base rate]|]eqn:Quote;[|discriminate].
intros[= <-]N Fit Work;pose proof(YaE8 _ _ _ _ s k Quote Work)as Bound.
pose proof(YaZf s size N Fit);nia.
Qed.
End Qa2w.
Module Qa2x.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import QeQ.
Open Scope N_scope.
Import QU.
Import QT.
Import string.
Import Ast.
Import Qa2v Qa2w Qao Qkn Qay QbM.
Import panProps.
Definition YaZh:=match Yh guestFn_htab_del with|Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(Dec _ _ _ q))))=>q|_=>panLang.Skip end.
Definition YaZi:=match YaZh with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YaZj:=match YaZh with DecCall _ _ _ es _=>es|_=>[]end.
Definition YaZk size:=match YYB size,loop_prices YA YaZi with|Some c,Some(b,0)=>Some(YA YaZh+(c+b)) |_,_=>None end.
Definition YaZl {F} (s:state 64 F):=FLOOKUP(code s) (strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)).
Lemma YaZm {F} (s:state 64 F)size price k:YaZl s ->Ya s(strlit "klen") (n2w size) ->size+32<dimword 64 ->YaZk size=Some price ->source_work YA YaZh s=Some k ->k<=price.
Proof.
intros Fn Len Fit;unfold YaZk.
destruct(YYB size)as[cp|]eqn:CP;[|discriminate].
destruct(loop_prices YA YaZi)as[[base rate]|]eqn:Q;[|discriminate].
destruct rate;[|discriminate];intros[= <-]W.
change YaZh with(DecCall(strlit "eq")One(strlit "memeq")YaZj YaZi)in W.
change(YA YaZh)with(YA(DecCall(strlit "eq")One(strlit "memeq")YaZj YaZi)).
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in W;[|injection W as<-;change(YA YaZh<=YA YaZh+(cp+base));lia].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in W;[|injection W as<-;change(YA YaZh<=YA YaZh+(cp+base));lia].
unfold lookup_code in L;unfold YaZl in Fn;rewrite Fn in L.
cbv beta iota zeta delta[YaZj YaZh Yh guestFn_htab_del body]in A.
cbn[extra.OPT_MMAP]in A.
repeat match type of A with context[eval s ?e] =>first[change(eval s e)with(FLOOKUP(locals s)(strlit "klen"))in A;rewrite Len in A|destruct(eval s e)eqn:? in A;try discriminate A]end.
injection A as<-;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
destruct(clock s=?0)in W;[injection W as<-;change(YA YaZh<=YA YaZh+(cp+base));lia|].
lazymatch type of W with context[evaluate(?p,?st)]=>set(entry:=st)in*;destruct(evaluate(p,entry))as[res u]eqn:Run in W end.
lazymatch type of W with context[source_work _ ?p entry]=>change p with(Yh guestFn_memeq)in W end.
destruct(Yaz YA(Yh guestFn_memeq)entry)as[h H];rewrite H in W.
assert(Arg:Ya entry cn(n2w size))by reflexivity.
pose proof(YaZg entry size cp h CP Arg Fit H)as Bound.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;change(YA YaZh+(h+0)<=YA YaZh+(cp+base));lia].
destruct(_&&_)%bool in W;[|injection W as<-;change(YA YaZh+(h+0)<=YA YaZh+(cp+base));lia].
lazymatch type of W with context[source_work _ YaZi ?st]=>destruct(Yaz YA YaZi st)as[j J];rewrite J in W;pose proof(YaE8 _ _ _ _ st j Q J)as Tail end.
injection W as<-;change(YA YaZh+(h+j)<=YA YaZh+(cp+base));lia.
Qed.
End Qa2x.
Module Qa2y.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import QeQ.
Open Scope N_scope.
Import QU.
Import QT.
Import string.
Import Ast.
Import Qao Qay QbM.
Import panProps.
Import Qa2x.
Definition YaZn n:exp 64:=panLang.Load One(increment(strlit "t") (n2w n)).
Definition no_leaf:exp 64:=Cmp Equal(Var Local(strlit "leaf")) (Const(n2w 0)).
Definition YaZo:=If no_leaf(panLang.Return(Const(n2w 0)))panLang.Skip.
Definition after_lookup:=Seq YaZo(Dec(strlit "keys")One(YaZn 32)YaZh).
Definition YaZp:=DecCall(strlit "leaf")One(strlit "htab_find_leaf") [Var Local(strlit "t");Var Local(strlit "key")]after_lookup.
Lemma deletion_shape:Yh guestFn_htab_del=Dec(strlit "klen")One(YaZn 0) (Dec(strlit "stride")One(YaZn 8)YaZp).
Proof. reflexivity. Qed.
Lemma YaZq {F} (s:state 64 F)size price k:YaZl s ->Ya s(strlit "klen") (n2w size) ->size+32<dimword 64 ->YaZk size=Some price ->source_work YA after_lookup s=Some k ->k<=11+price.
Proof.
intros Fn Len Fit Quote W;rewrite YaO in W;unfold after_lookup in W;cbn[work_layer]in W.
rewrite(evaluate_eqn YaZo)in W;cbn[YaZo evaluate_body]in W.
destruct(eval s no_leaf)as[[[w]|fs|nm fs]|]eqn:G in W;cbn[YaZo work_layer]in W;rewrite ?G in W;try(injection W as<-;change(5<=11+price);lia).
destruct(negb _)in W.
- rewrite(evaluate_eqn(panLang.Return _))in W;cbn[evaluate_body eval]in W;destruct(_<=?_)in W;injection W as<-;change(7<=11+price);lia.
- rewrite(evaluate_eqn panLang.Skip)in W;cbn[evaluate_body]in W.
destruct(eval s(YaZn 32))as[v|]eqn:V in W;[destruct(bool_decide _)in W|];try(injection W as<-;change(11<=11+price);lia).
set(entry:=set_var(strlit "keys")v s).
assert(Le:Ya entry(strlit "klen") (n2w size))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(Yaz YA YaZh entry)as[h H].
pose proof(YaZm entry size price h Fn Le Fit Quote H)as Bound.
rewrite YaO in H;fold entry in W.
change(work_layer YA(source_work YA)YaZh(set_locals(locals s|+ (strlit "keys",v))s))with(work_layer YA(source_work YA)YaZh entry)in W.
rewrite H in W;injection W as<-;change(1+(5+(5+h))<=11+price);lia.
Qed.
Definition YaZr {F} (s:state 64 F):=FLOOKUP(code s) (strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)).
Definition YaZs {F} (s:state 64 F)tab price:=forall ls,let entry:=set_locals ls(dec_clock s)in Ya entry(strlit "t")tab ->forall r u h,evaluate(Yh guestFn_htab_find_leaf,entry)=(r,u) ->r<>Some TimeOut ->source_work YA(Yh guestFn_htab_find_leaf)entry=Some h ->h<=price.
Lemma YaZt {F} (s:state 64 F)tab size price leaf_price r t k:YaZl s ->YaZr s ->Ya s(strlit "t")tab ->Ya s(strlit "klen") (n2w size) ->size+32<dimword 64 ->YaZk size=Some price ->YaZs s tab leaf_price ->evaluate(YaZp,s)=(r,t) ->r<>Some TimeOut ->source_work YA YaZp s=Some k ->k<=3+(leaf_price+(11+price)).
Proof.
intros Fn Lfn T K Fit Quote Paid E Good W;unfold YaZp in E,W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
cbn[extra.OPT_MMAP eval]in W,E;rewrite T in W,E;destruct(FLOOKUP(locals s) (strlit "key"))as[key|]eqn:Key;[|injection W as<-;change(3<=3+(leaf_price+(11+price)));lia].
cbn[option.OPTION_BIND Basics.compose]in W,E;unfold lookup_code in W,E;unfold YaZr in Lfn;rewrite Lfn in W,E.
destruct(_&&_)%bool;[|injection W as<-;change(3<=3+(leaf_price+(11+price)));lia].
destruct(clock s=?0);[injection W as<-;change(3<=3+(leaf_price+(11+price)));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?p,?st)]=>set(entry:=st)in*;destruct(evaluate(p,entry))as[out mid]eqn:Run end.
assert(Ok:out<>Some TimeOut)by(intro Eq;subst out;injection E as<- _;contradiction).
destruct(Yaz YA(Yh guestFn_htab_find_leaf)entry)as[h H];rewrite H in W.
lazymatch type of Run with evaluate(_,entry)=_=>unfold entry in Run at 1 end.
lazymatch type of Run with evaluate(_,set_locals ?ls _)=_=>pose proof(Paid ls ltac:(reflexivity)out mid h Run Ok H)as Bound end.
destruct out as[out|];[destruct out|];cbn beta iota in W;try(injection W as<-;change(3+(h+0)<=3+(leaf_price+(11+price)));lia).
destruct(_&&_)%bool in W;[|injection W as<-;change(3+(h+0)<=3+(leaf_price+(11+price)));lia].
lazymatch type of W with context[source_work _ after_lookup ?st]=>set(cont:=st)in W end.
assert(Code:YaZl cont).
{ unfold YaZl in*;change(code cont)with(code mid);rewrite(evaluate_code_invariant _ _ _ _ Run);exact Fn. }
assert(Len:Ya cont(strlit "klen") (n2w size))by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(Yaz YA after_lookup cont)as[j J];rewrite J in W.
pose proof(YaZq cont size price j Code Len Fit Quote J);injection W as<-;change(3+(h+j)<=3+(leaf_price+(11+price)));lia.
Qed.
Definition YaZu lookup size:=option_map(fun c=>5+(5+(3+(lookup+(11+c))))) (YaZk size).
Theorem YaZv {F} (s:state 64 F)tab size lookup price r t k:YaZl s ->YaZr s ->Ya s(strlit "t")tab ->eval s(YaZn 0)=Some(ValWord(n2w size)) ->size+32<dimword 64 ->YaZs s tab lookup ->YaZu lookup size=Some price ->evaluate(Yh guestFn_htab_del,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh guestFn_htab_del)s=Some k ->k<=price.
Proof.
intros Fn Lfn T Size Fit Paid;unfold YaZu;destruct(YaZk size)as[c|]eqn:Quote;[|discriminate].
intros[= <-]E Good W;rewrite deletion_shape in W,E;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Size in E,W;cbn[ValWord shape_of]in W,E.
rewrite(proj2(bool_decide_spec(One=One))eq_refl)in W,E;cbn iota in W,E.
set(first:=set_var(strlit "klen") (ValWord(n2w size))s).
change(set_locals(locals s|+ (strlit "klen",ValWord(n2w size)))s)with first in E,W.
lazymatch type of E with context[evaluate(?p,first)]=>destruct(evaluate(p,first))as[out u]eqn:Run in E end;injection E as ->_.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval first(YaZn 8))as[stride|]eqn:V;[|injection W as<-;change(10<=5+(5+(3+(lookup+(11+c)))));lia].
destruct(bool_decide _)eqn:Sh in Run;rewrite Sh in W;[|injection W as<-;change(10<=5+(5+(3+(lookup+(11+c)))));lia].
set(entry:=set_var(strlit "stride")stride first).
change(set_locals(locals first|+ (strlit "stride",stride))first)with entry in W,Run.
destruct(evaluate(YaZp,entry))as[res z]eqn:Site in Run;injection Run as ->_.
assert(Te:Ya entry(strlit "t")tab/\ Ya entry(strlit "klen") (n2w size)).
{ unfold entry,first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact T|reflexivity]. }
destruct(Yaz YA YaZp entry)as[h H].
pose proof(YaZt entry tab size c lookup r z h Fn Lfn(proj1 Te) (proj2 Te)Fit Quote Paid Site Good H)as Bound.
rewrite YaO in H;rewrite H in W;injection W as<-;change(5+(5+h)<=5+(5+(3+(lookup+(11+c)))));lia.
Qed.
End Qa2y.
Module Qa2z.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU QT QZ QQ Qao Qay Qiy Qt2 Qa2y Qa2x.
Open Scope N_scope.
Theorem YaZw {F} (s:state 64 F)tab size nodes root live tag price r t k:mapped s ->Ya s(strlit "t")tab ->size+32<dimword 64 -> (forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->memaddrs s(tab+n2w off)%w/\ Yl s tab off=panSem.Word w) -> (root<>n2w 0 ->YpQ s nodes(n2w size*n2w 8)%w live tag/\ live root) ->YaZu(YMj root(size*8))size=Some price ->evaluate(Yh guestFn_htab_del,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh guestFn_htab_del)s=Some k ->k<=price.
Proof.
intros M T Fit H O Calc E Nt W.
apply(YaZv s tab size(YMj root(size*8))price r t k);try assumption.
- unfold YaZl;rewrite(proj1 M);vm_compute;reflexivity.
- unfold YaZr;rewrite(proj1 M);vm_compute;reflexivity.
- destruct(H 0(n2w size)ltac:(auto))as[D V];exact(YdB _ _ _ _ T D V).
- intros ls entry Te;apply(YaYc entry tab(n2w size)nodes root live tag(size*8));[exact M|exact Te|exact H|exact O|].
rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.
End Qa2z.
Module QZY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ QaK.
Import asm.
Import QaO QmZ.
Definition YaZx {F} (entry:state 64 F)tab(p:prog 64):=forall(s t:state 64 F),locals s=locals entry ->evaluate(p,s)=(None,t) ->locals t=locals entry/\ Yl t tab 24=Yl s tab 24.
Lemma YaZy {F} (entry:state 64 F)tab a b:YaZx entry tab a ->YaZx entry tab b ->YaZx entry tab(Seq a b).
Proof.
intros A B s t L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]u]eqn:R;[discriminate E|].
destruct(A _ _ L R)as[Lu Mu];destruct(B _ _ Lu E)as[Lt Mt];split;congruence.
Qed.
Lemma YaZz {F} (entry:state 64 F)tab g a b:YaZx entry tab a ->YaZx entry tab b ->YaZx entry tab(If g a b).
Proof.
intros A B s t L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try discriminate E;destruct(negb _)in E;auto.
Qed.
Lemma Yaa0 {F} (entry:state 64 F)tab off src v: (tab+n2w 24)%w<>(tab+off)%w ->Ya entry(strlit "t")tab ->Ya entry src v ->YaZx entry tab(panLang.Store(increment(strlit "t")off) (Var Local src)).
Proof.
intros D T V s t L E;split;[exact(eq_trans(proj1(Ybr _ _ _ _ E))L)|].
assert(Ts:Ya s(strlit "t")tab)by(unfold Ya;rewrite L;exact T).
assert(Vs:eval s(Var Local src)=Some(ValWord v))by(cbn[eval];rewrite L;exact V).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _ _ Ts)Vs E)as(_&_&U);exact(U _ D).
Qed.
End QZY.
Module QpE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qjj.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0.
Inductive truncate_reached {F} (start:state 64 F):state 64 F ->Prop:= |truncate_first:truncate_reached start start|truncate_next s u:truncate_reached start s ->Yam YIV s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->truncate_reached start u.
Lemma Yaa1 {F} (s:state 64 F)tab saved current v:Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->memaddrs s(tab+n2w 24)%w ->Yl s tab 24=panSem.Word current ->eval s YIV=Some(ValWord v) ->v<>n2w 0 ->w2n saved<w2n current.
Proof.
intros T N D M G NZ;unfold YIV in G;cbn[eval]in G;rewrite N,(YaXY _ _ _ T D M)in G.
cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n saved) (w2n current));[assumption|injection G as<-;contradiction].
Qed.
Lemma Yaa2 {F} (s t:state 64 F):evaluate(truncate_body,s)<>(Some panSem.Continue,t).
Proof.
intro E;cbv beta iota zeta delta[truncate_body YKU Yh guestFn_htab_truncate body]in E;do 2(rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;try discriminate E;destruct(bool_decide _)in E;try discriminate E;lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[r ?]eqn:R in E end;injection E as ->_;try clear E;rename R into E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)in E;try discriminate E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]in E;try discriminate E;destruct(_=?_)in E;try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z0]in E;try discriminate E;destruct r;try discriminate E;destruct(negb _)in E;discriminate E.
Qed.
Definition Yaa3 excess:=7+(7+5268402250320)*excess.
Definition Yaa4 {F} (s:state 64 F)tab saved n:=mapped s/\ Ya s(strlit "t")tab/\ Ya s(strlit "n")saved/\ memaddrs s(tab+n2w 24)%w/\ exists current,Yl s tab 24=panSem.Word current/\ n=w2n current-w2n saved.
End QpE.
Module QX9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab Qjj.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH.
Import asm.
Import QmZ QaP Qay Qf0 QbM QpE Qlw QbT Qn0.
Lemma Yaa5 {F} (s:state 64 F)loop_price: (forall v,eval s(Ye9 8)=Some v ->QbT.Ybq(set_var(strlit "stride")v s)YKU loop_price) ->QbT.Ybq s(Yh guestFn_htab_truncate) (5+(1+(loop_price+2))).
Proof.
intros Loop r t k E Good W.
eapply(Ypt(strlit "stride")One(Ye9 8) (Seq YKU(panLang.Return(panLang.Const(n2w 0))))s t r k(1+(loop_price+2)));[|exact E|exact Good|exact W];intros v V u o h U ok H.
refine((Yr1 _ YKU(panLang.Return(panLang.Const(n2w 0)))loop_price 2(Loop v V)_)o u h U ok H).
intros mid _ res finish j _ _ Cost;rewrite YaO in Cost;injection Cost as<-;reflexivity.
Qed.
End QX9.
Module QTE.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU QT QN Qjj QZ QQ Qao Qay Qlw QbT Qiy Qt2 Qa2y Qa2x.
Open Scope N_scope.
Import Qa2z Qro.
Definition Yaa6:=match truncate_body with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Definition Yaa7:=match truncate_body with Dec _ _ _(Dec _ _ e _)=>e|_=>Const(n2w 0)end.
Definition Yaa8:=match truncate_body with Dec _ _ _(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Theorem Yaa9 {F} (s:state 64 F)tab size nodes root live tag price:mapped s ->Ya s(strlit "t")tab ->size+32<dimword 64 -> (forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->memaddrs s(tab+n2w off)%w/\ Yl s tab off=panSem.Word w) -> (root<>n2w 0 ->YpQ s nodes(n2w size*n2w 8)%w live tag/\ live root) ->YaZu(YMj root(size*8))size=Some price ->QbT.Ybq s truncate_body(27+price).
Proof.
intros M T Fit H O Calc r t k E Good W.
replace(27+price)with((1+operand_steps Yaa6)+((1+operand_steps Yaa7)+(YA Yaa8+price)))by(change(7+(10+(10+price))=27+price);lia).
eapply(Ypt(strlit "pos")One Yaa6 _ s t r k _);[|exact E|exact Good|exact W].
intros pos _ u o j U ok J;set(first:=set_var(strlit "pos")pos s)in*.
eapply(Ypt(strlit "leaf")One Yaa7 _ first u o j _);[|exact U|exact ok|exact J].
intros leaf _ v res h V nt K;set(second:=set_var(strlit "leaf")leaf first)in*.
refine((YaX4 second(strlit "htab_del")_ price _)res v h V nt K).
intros vs pc ls sh Args Lookup.
assert(Ts:Ya second(strlit "t")tab)by(unfold second,first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
cbn[extra.OPT_MMAP]in Args;change(eval second(Var Local(strlit "t"))=Some(ValWord tab))in Ts.
rewrite Ts in Args;cbn[option.OPTION_BIND Basics.compose]in Args.
lazymatch type of Args with context[eval second ?e]=>destruct(eval second e)in Args end;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;change(code second)with(code s)in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
intros rr fin total Run GoodRun Work;lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end;eapply(YaZw entry tab size nodes root live tag price rr fin total);[exact M|reflexivity|exact Fit|exact H|exact O|exact Calc|exact Run|exact GoodRun|exact Work].
Qed.
Definition YaaA {F} (s:state 64 F)tab size:=exists nodes root live tag, (forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->memaddrs s(tab+n2w off)%w/\ Yl s tab off=panSem.Word w) /\ (root<>n2w 0 ->YpQ s nodes(n2w size*n2w 8)%w live tag/\ live root).
Corollary YaaB {F} (s:state 64 F)tab size price:mapped s ->Ya s(strlit "t")tab ->size+32<dimword 64 ->YaaA s tab size ->YaZu(YMj(n2w 1) (size*8))size=Some price ->QbT.Ybq s truncate_body(27+price).
Proof.
intros M T Fit(nodes&root&live&tag&Fields&Tree)Calc r t k E Good W.
unfold YaZu in Calc;destruct(YaZk size)as[c|]eqn:C;[|discriminate].
set(actual:=5+(5+(3+(YMj root(size*8)+(11+c))))).
assert(A:YaZu(YMj root(size*8))size=Some actual)by(unfold YaZu;rewrite C;reflexivity).
pose proof(Yaa9 s tab size nodes root live tag actual M T Fit Fields Tree A r t k E Good W)as B.
change(Some(5+(5+(3+(YMj(n2w 1) (size*8)+(11+c)))))=Some price)in Calc;assert(Eq:5+(5+(3+(YMj(n2w 1) (size*8)+(11+c))))=price)by congruence;rewrite<-Eq;unfold actual in B;unfold YMj,YaYa in B|-*;change(bool_decide((n2w 1:word 64)=n2w 0))with false in*;destruct(bool_decide(root=n2w 0));unfold YaYX in*;lia.
Qed.
Import QpE.
End QTE.
Module QQC.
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
Import QT QU QZ.
Open Scope N_scope.
Import QiF Qad QN Qa7.
Local Opaque evaluate Yi.
Import Qae QBi QgI Qa1.
Theorem YaaC {F} (s t:state 64 F)tab len raw ret:code s=Yi ->Yn s tab ->w2n tab<=w2n Yy ->Ya s(strlit "key_len")len ->Ya s(strlit "cap")raw -> (N.max 2(w2n raw)+1)*32<dimword 64 ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\ YaZW t tab len(N.max 2(w2n raw)).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(YaZE _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)as(entry&final&keys&L&M&Cu&Hu&Room&Limit&Tail&End).
change(w2n tab+88<=w2n keys)in Room.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&V&T& ->).
destruct(Yyk _ _ _ _ V)as(stride& ->).
destruct(returned_decl _ _ _ _ _ _ _ T)as(v&z&Vc&Guard& ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as<-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")raw)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
change(w2n(n2w 2:word 64))with 2 in Guard.
assert(Result:ret=ValWord tab/\ YaZW z tab len(N.max 2(w2n raw))).
{ destruct(N.ltb_spec(w2n raw)2)as[Low|High]in Guard.
- cbn[negb]in Guard.
rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
eapply(YaZX _ _ tab keys len stride raw);try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(YaZX before _ tab keys len stride raw);try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
destruct Result as(R&nodes&order&Range&A&B&D&Fd&G).
split;[exact R|exists nodes,order;unfold YaZV,Yl in*;rewrite<-End;exact(conj Range(conj A(conj B(conj D(conj Fd G)))))].
Qed.
End QQC.
Module QXW.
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
Import QT.
Open Scope N_scope.
Import QiF Qad QN Qa7.
Local Opaque evaluate Yi.
Import QgI.
Import Parameters SourceSemantics.
Import Qaa.
Lemma YaaD tab:sourceBase<=w2n tab ->w2n tab<=w2n Yy ->w2n tab mod 8=0 ->forall i,i<88 ->i mod 8=0 ->ordinaryDomain(tab+n2w i)%w.
Proof.
intros Low Hi Al i Bound Ia;change(2701131776<=w2n tab)in Low;change(w2n tab<=2952790016)in Hi.
pose proof(Yq tab i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n tab+i-sourceBase)/8);split.
- change((tab+n2w i)%w=(n2w sourceBase+n2w((w2n tab+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(tab+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n tab+i-2701131776)/8<3888119741);lia.
Qed.
End QXW.
Module Qy1.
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
Import QT QU Qa1 QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr7 Qbe Qao Qay Qe6 QZ QbM Qa8 Qk9 QQ QBQ Qdr Qa7 Qbg.
Definition YaaE {F} (s:state 64 F)tab next cap size:=YEg s tab next cap/\ memaddrs s(tab+n2w 0)%w/\ Yl s tab 0=panSem.Word(n2w size).
Lemma YaaF {F} (s t:state 64 F)tab next cap size:memory t=memory s ->memaddrs t=memaddrs s ->YaaE s tab next cap size ->YaaE t tab next cap size.
Proof. unfold YaaE,YEg,Yl;intros -> ->H;exact H. Qed.
Lemma YaaG:Yda Ytj YaYj=Some 8.
Proof. reflexivity. Qed.
Lemma YaaH {F} (s t:state 64 F)tab next cap size ret k:mapped s ->Ya s(strlit "t")tab ->YaaE s tab next cap size ->w2n next<=w2n cap ->size+32<dimword 64 ->evaluate(Yqr,s)=(Some(panSem.Return ret),t) ->source_work YA Yqr s=Some k ->k<=183+96*Yr8 size.
Proof.
intros Map T(Fields&Dom&Cell)Fit Small E W.
destruct(YaZ8 _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals s) (strlit "key")), (FLOOKUP(locals s) (strlit "value"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZ9 entry z tab next cap size val j Map ltac:(reflexivity)Fields Fit Dom Cell Small Call J)as Bound.
pose proof(YI _ _ _ _ Call(Map:mapped entry))as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(YdY Ytj Ywd _ _ YaaG st _ _ _ Mz Tail ltac:(discriminate)H)as Publish end.
change(4+(j+h)<=183+96*Yr8 size);lia.
Qed.
Lemma YXL {F} key sh e q(s t:state 64 F)out k:evaluate(Dec key sh e q,s)=(Some(panSem.Return out),t) ->source_work YA(Dec key sh e q)s=Some k ->exists v u j,eval s e=Some v/\ evaluate(q,set_var key v s)=(Some(panSem.Return out),u) /\ source_work YA q(set_var key v s)=Some j/\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
set(entry:=set_locals _ s)in*;rewrite<-YaO in W.
destruct(Yaz YA q entry)as(j&J);rewrite J in W.
destruct(evaluate(q,entry))as[r u]eqn:R;injection E as ->_;injection W as<-.
exists v,u,j;auto.
Qed.
Definition YmZ:exp 64:=Cmp Equal(Var Local(strlit "leaf")) (Const(n2w 0)).
Lemma YaaI {F} (s t:state 64 F):evaluate(Yqr,s)<>(None,t).
Proof.
change(evaluate(DecCall(strlit "nl")One(strlit "htab_new_leaf") [Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YaYj,s)<>(None,t));rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z];[destruct r|];try discriminate;destruct(_&&_)%bool;[|discriminate].
unfold YaYj;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|- context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;[discriminate|].
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];destruct(_<=?_);discriminate.
Qed.
Lemma YaaJ {F} (s t:state 64 F)other tab next cap size ret k:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "leaf") (n2w 0) ->YaaE s tab next cap size ->w2n next<=w2n cap ->size+32<dimword 64 ->let p:=Seq(If YmZ Yqr panLang.Skip)other in evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YA p s=Some k ->k<=188+96*Yr8 size.
Proof.
intros M T Zero Fields Bound Small p E W.
assert(G:eval s YmZ=Some(ValWord(n2w 1)))by(cbn[YmZ eval];rewrite Zero;reflexivity).
unfold p in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaO in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in E,W;cbn[evaluate_body]in E,W;rewrite G in E,W.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in*.
destruct(evaluate(Yqr,s))as[[r|]u]eqn:R.
- injection E as -> ->;rewrite<-YaO in W.
destruct(Yaz YA Yqr s)as(j&J);rewrite J in W;injection W as<-.
pose proof(YaaH _ _ _ _ _ _ _ _ M T Fields Bound Small R J).
change(1+(4+j)<=188+96*Yr8 size);lia.
- exact(False_ind _(YaaI s u R)).
Qed.
Import Q7p QdS.
Lemma YaaK {F} (s t:state 64 F)tab out:Ya s(strlit "t")tab ->YeB s tab ->evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return out),t) ->memory t=memory s.
Proof.
intros T Root E;destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&_u&_&U& ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(nodes&_v&_&V& ->).
set(pre:=set_var(strlit "nodes")nodes(set_var(strlit "keybits")bits s))in*.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|apply Yat;[discriminate|exact T]]).
destruct(returned_decl _ _ _ _ _ _ _ V)as(root&z&Read&Body& ->).
pose proof(YaZA pre tab root Tp Root Read)as ->.
set(entry:=set_var(strlit "n") (ValWord(n2w 0))pre)in*.
assert(N:Ya entry(strlit "n") (n2w 0))by apply YaS.
change(evaluate(Seq YCF(panLang.Return(Var Local(strlit "n"))),entry)=(Some(panSem.Return out),z))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;assert(Off:evaluate(YCF,entry)=(None,entry))by exact(YaGd _ leaf_body entry(YaZB _ N));rewrite fix_clock_evaluate,Off,(evaluate_eqn(panLang.Return _))in Body.
cbn[evaluate_body eval]in Body;rewrite N in Body;destruct(_<=?_)in Body;[injection Body as _<-;reflexivity|discriminate Body].
Qed.
Theorem YaaL {F} (s t:state 64 F)tab next cap size ret k:mapped s ->Ya s(strlit "t")tab ->YeB s tab ->YaaE s tab next cap size ->w2n next<=w2n cap ->size+32<dimword 64 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_htab_set)s=Some k ->k<=230+96*Yr8 size.
Proof.
intros Map T Empty Header Bound Small E W.
destruct(YXL _ _ _ _ _ _ _ _ E W)as(len&u&c1&_&E1&W1& ->).
destruct(YXL _ _ _ _ _ _ _ _ E1 W1)as(stride&v&c2&_&E2&W2& ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(YaZ8 _ _ _ _ _ _ _ _ _ E2 W2)as(vs&b&ls&rt&val&z&u2&j&h&A&L&Call&J&Tail&H& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Te:Ya entry(strlit "t")tab)by reflexivity.
pose proof(YaZD entry tab Te Empty _ _ _ Call ltac:(discriminate)J)as Lookup.
pose proof(YaZC entry z tab val Te Empty Call)as ->.
pose proof(YaaK entry z tab _ Te Empty Call)as Mem;change(memory z=memory s)in Mem.
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
pose proof(YI _ _ _ _ Call(Map:mapped entry))as Mz.
destruct(YXL _ _ _ _ _ _ _ _ Tail H)as(keys&last&cost&_&Final&Work& ->).
lazymatch type of Final with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YaaF s st0 _ _ _ _ Mem Dom Header)as H0.
pose proof(YaaJ st0 last _ tab next cap size ret cost Mz T0 Zero H0 Bound Small Final Work)as Price.
change(5+(5+(3+(j+(5+cost))))<=230+96*Yr8 size);lia.
Qed.
Import Parameters.
End Qy1.
Module Qd1.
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
Import QT QU QaO QN Qbe QaZ QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr7 Qbe Qao Qay Qt2 Qjj QZ QbM Qa8 Qk9 Qax QQ Qix QcL Qy1 QBQ QiF Qap.
Definition YaaM name width:exp 64:=Panop Mul[Op Add[Var Local name;Const(n2w 1)];width].
Definition YaaN key off width tail:=DecCall key One(strlit "alloc") [YaaM(strlit "ncap")width] (Seq(copy_call(Var Local key) (Ye9 off) (YaaM(strlit "nodecap")width)) (Seq(write_field off(Var Local key))tail)).
Definition YaaO:=Seq(write_field 16(Panop Mul[Ye9 16;Const(n2w 2)])) (Seq(write_field 80(Var Local(strlit "ncap")))(panLang.Return(Const(n2w 0)))).
Definition YSU:=YaaN(strlit "keys")32(Var Local(strlit "stride")) (YaaN(strlit "nodes")40(Const(n2w 32)) (YaaN(strlit "order")48(Const(n2w 8))YaaO)).
Definition YaaP:exp 64:=Panop Mul[Var Local(strlit "nodecap");Const(n2w 2)].
Lemma grow_shape:Yh guestFn_htab_grow=Dec(strlit "nodecap")One(Ye9 80) (Dec(strlit "ncap")One YaaP(Dec(strlit "stride")One(Ye9 8)YSU)).
Proof. reflexivity. Qed.
Definition YaaQ f:=if bool_decide(f=strlit "trap_with")then Yda Ytj(Yh guestFn_trap_with)else None.
Lemma YaaR {F}:@Ydq F YaaQ.
Proof.
intros f ps b sh n L Q;unfold YaaQ in Q;destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;subst f|discriminate Q].
assert(Fn:FLOOKUP Yi(strlit "trap_with")=Some([(strlit "code",One)],(Yh guestFn_trap_with,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as _<- _;exact(YdY Ytj Ywd _ _ Q).
Qed.
Lemma YaaS {F} p q(s t:state 64 F)ret k: (forall(a b:state 64 F)v,evaluate(p,a)<>(Some(panSem.Return v),b)) ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->source_work YA(Seq p q)s=Some k ->exists u j h,evaluate(p,s)=(None,u) /\ source_work YA p s=Some j/\ evaluate(q,u)=(Some(panSem.Return ret),t) /\ source_work YA q u=Some h/\ k=1+(j+h).
Proof.
intros N E W;destruct(YdO _ _ _ _ _ N E)as(u&A&B).
rewrite YaO in W;cbn[work_layer]in W;rewrite A,<-!YaO in W.
destruct(Yaz YA p s)as(j&J);destruct(Yaz YA q u)as(h&H).
rewrite J,H in W;injection W as<-;exists u,j,h;auto.
Qed.
Definition YyP {F} (s:state 64 F)cap stride:=Ya s(strlit "nodecap") (n2w cap) /\ Ya s(strlit "stride") (n2w stride).
Definition YaaT {F} cap stride p n:=forall(s t:state 64 F)ret k,mapped s ->YyP s cap stride ->evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YA p s=Some k ->k<=n.
Lemma YaaU {F} (s:state 64 F)width cap step:Ya s(strlit "nodecap") (n2w cap) ->eval s width=Some(ValWord(n2w step)) ->eval s(YaaM(strlit "nodecap")width)=Some(ValWord(n2w((cap+1)*step))).
Proof.
intros C X;unfold YaaM;cbn[eval extra.OPT_MMAP];rewrite C,X.
change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*n2w step)%w)=Some(ValWord(n2w((cap+1)*step)))).
rewrite(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Lemma YaaV {F} key off width tail cap stride step budget:key<>strlit "nodecap" ->key<>strlit "stride" ->operand_steps width=1 -> (forall s:state 64 F,YyP s cap stride ->eval s width=Some(ValWord(n2w step))) -> (cap+1)*step+32<dimword 64 -> @YaaT F cap stride tail budget -> @YaaT F cap stride(YaaN key off width tail) (146+96*Yr8((cap+1)*step)+budget).
Proof.
intros K1 K2 Price Width Small Tail s t ret k M Loc E W.
destruct(YaZ8 _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&_&L&Call&J&Run&H& ->).
unfold lookup_code in L;rewrite(proj1 M),Yey in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YdY _ YaaR _ 84(eq_refl:Yda YaaQ(Yh guestFn_alloc)=Some 84)entry _ _ _ M Call ltac:(discriminate)J)as Alloc.
lazymatch type of Run with evaluate(_,?st)=_=>set(copy_st:=st)in*end.
assert(Cpy:YyP copy_st cap stride).
{ destruct Loc as[C S];split;unfold copy_st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(YI _ _ _ _ Call(M:mapped entry))as Mz.
destruct(YaaS _ _ _ _ _ _(YnG(copy_call _ _ _)eq_refl)Run H)as(v&a&d&Copy&A&Store&D& ->).
pose proof(YaZ3 copy_st(Var Local key) (Ye9 off) (YaaM(strlit "nodecap")width) ((cap+1)*step) (proj1 Mz) (YaaU _ _ _ _(proj1 Cpy) (Width _ Cpy))Small _ _ _ Copy ltac:(discriminate)A)as Cost.
destruct(YaaS _ _ _ _ _ _(fun st en rv Q=>YiM(write_field off(Var Local key))eq_refl st en _ Q)Store D)as(w&c&f&Put&C&End&B& ->).
pose proof(proj1(Yy4 _ _ _ _ Copy))as VL;pose proof(proj1(Ybr _ _ _ _ Put))as WL.
assert(Fin:YyP w cap stride)by(unfold YyP,Ya in*;rewrite WL,VL;exact Cpy).
pose proof(YI _ _ _ _ Copy(Mz:mapped copy_st))as Mv.
pose proof(Tail _ _ _ _(YI _ _ _ _ Put Mv)Fin End B)as Last.
rewrite YaO in C;injection C as<-.
change((1+(1+(3+(operand_steps width+0))+0))+(j+(1+(a+(1+(5+f)))))<=146+96*Yr8((cap+1)*step)+budget).
change(a<=(1+(1+(4+((1+(3+(operand_steps width+0)))+0))))+(38+96*Yr8((cap+1)*step)))in Cost;rewrite Price in*;lia.
Qed.
Definition YaaW cap stride:=471+96*(Yr8((cap+1)*stride)+Yr8((cap+1)*32)+Yr8((cap+1)*8)).
Definition Yjl cap stride:=forall w,w=stride \/w=32 \/w=8 -> (cap+1)*w+32<dimword 64.
Lemma YaaX {F} cap stride:Yjl cap stride -> @YaaT F cap stride YSU(146+96*Yr8((cap+1)*stride)+(146+96*Yr8((cap+1)*32)+(146+96*Yr8((cap+1)*8)+19))).
Proof.
intro Fit;unfold YSU.
repeat(apply YaaV;[discriminate|discriminate|reflexivity|intros st C;first[exact(proj2 C)|reflexivity]|apply Fit;auto|]).
intros s t r k M _ E W;exact(YdY _ Ywd _ _(eq_refl:Yda Ytj YaaO=Some 19)s _ _ _ M E ltac:(discriminate)W).
Qed.
Theorem YaaY {F} (s t:state 64 F)tab cap stride ret k:mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yjl cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_htab_grow)s=Some k ->k<=YaaW cap stride.
Proof.
intros M T Dc Cap Ds Str Fit E W;rewrite grow_shape in E,W.
destruct(YXL _ _ _ _ _ _ _ _ E W)as(v&u&a&V&U&A& ->).
rewrite(YdB _ _ _ _ T Dc Cap)in V;injection V as<-.
destruct(YXL _ _ _ _ _ _ _ _ U A)as(n&z&b&_&Z&B& ->).
lazymatch type of Z with evaluate(_,?st)=_=>set(st1:=st)in*end.
assert(T1:Ya st1(strlit "t")tab)by(unfold st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(YXL _ _ _ _ _ _ _ _ Z B)as(v&last&c&V&End&C& ->).
rewrite(YdB st1 tab 8 _ T1 Ds Str)in V;injection V as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st2:=st)in*end.
assert(Loc:YyP st2 cap stride)by(unfold YyP,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(YaaX cap stride Fit st2 last ret c M Loc End C).
change(5+(4+(5+c))<=YaaW cap stride);unfold YaaW;lia.
Qed.
Lemma YaaZ cap words:YaaW cap(8*words)=471+96*((cap+1)*(words+5)).
Proof.
unfold YaaW,Yr8.
replace((cap+1)*(8*words))with(((cap+1)*words)*8)by ring.
replace((cap+1)*32)with(((cap+1)*4)*8)by ring.
rewrite !N.div_mul,!N.mod_mul by discriminate;lia||nia.
Qed.
End Qd1.
Module Qa30.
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
Import QaY QU QT Qa01 Qa8 Qd1 Qn0 QbT Qao QQ.
Open Scope N_scope.
Lemma Yaaa {F} (s:state 64 F)w:Ya s(strlit "len")w ->1073741808<w2n w ->evaluate(length_guard,s)=evaluate(discard "trap_with" [panLang.Const(n2w 8)],s).
Proof.
intros L Big. change length_guard with(If(Cmp Lower(panLang.Const(n2w 1073741808)) (Var Local(strlit "len"))) (discard "trap_with" [panLang.Const(n2w 8)])panLang.Skip).
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite L;cbn[ValWord word_cmp].
rewrite word_lo_w2n. change(w2n(n2w 1073741808:word 64))with 1073741808.
apply N.ltb_lt in Big;rewrite Big;reflexivity.
Qed.
Definition Yaab:=match Yda YaaQ length_guard with Some n=>n|None=>0 end.
Example oversized_guard_checked:Yda YaaQ length_guard=Some Yaab.
Proof. vm_compute;reflexivity. Qed.
Theorem Yaac {F} (s:state 64 F)w:mapped s ->Ya s(strlit "len")w ->1073741808<w2n w ->Ybq s(Seq length_guard Ya2t) (1+(Yaab+0)).
Proof.
intros M L Big. apply Yr1.
- intros r t k;exact(YdY _ YaaR _ _ oversized_guard_checked s r t k M).
- intros u E;rewrite(Yaaa s w L Big)in E.
exact(False_rect _(Ya2r s u _(proj1 M)E)).
Qed.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import QfC Qa0h Qlw Qk9.
Definition Yaad:=ShMemLoad OpW Local(strlit "len") (panLang.Const(n2w(inputStart+8))):prog 64.
Definition Yaae:=2+(1+(YA Yaad+(1+Yaab))).
Theorem Yaaf input(s:state 64 HostMemory):mapped s ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->1073741808<Yy6 input ->Ybq s blob Yaae.
Proof.
intros M Oracle Host Domain Big r t k Run Good Work.
change blob with(Dec(strlit "len")One(panLang.Const(n2w 0)) (Seq Yaad(Seq length_guard Ya2t)))in Run,Work.
refine(Ypt _ _ _ _ _ _ _ _ _ _ Run Good Work).
intros v[= <-]u o h E Nt W.
lazymatch type of E with evaluate(_,?st)=_=>set(start:=st)in*end.
refine(Yr1 start Yaad _(YA Yaad) (1+Yaab)_ _ o u h E Nt W).
- intros res last j;apply(YdY Ytj Ywd);[reflexivity|exact M].
- intros mid R.
assert(D:sh_memaddrs start(n2w(inputStart+8)))by(change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact YaMr).
destruct(YaC4 input Local(strlit "len")start Oracle Host D)as(read&Read& ->).
unfold Yaad in R;rewrite evaluate_eqn in R;cbn[evaluate_body eval lookup_kvar]in R.
assert(Z:Ya start(strlit "len")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in R;change(sh_mem_load Local(strlit "len") (n2w(inputStart+8))0 start=(None,mid))in R;rewrite Read in R;injection R as<-.
rewrite<- (N.add_0_r Yaab);eapply Yaac;[exact M| |exact Big].
unfold Ya;cbn[set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa30.
Module Qny.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qbn Qbx Qao Qay Qa8 Qa7 QmZ.
Local Opaque evaluate.
Import Qjf.
Import QZ QkO QaN Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QSF Qjc Qdo Qbn QcL QbT.
Definition Yaag:=match YYl with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While g b)tail))))=>(g,b,tail) |_=>(Const(n2w 0),panLang.Skip,panLang.Skip)end.
Definition Yaah:=fst(fst Yaag).
Definition YMi:=snd(fst Yaag).
Definition Yu2:=snd Yaag.
Definition Yaai:=let lookup:=YaI Y3p in(Yda lookup YMi,Yda lookup Yu2).
Import QcQ.
Definition YoK:=While Yaah YMi.
Definition YD3(n:word 64):=YeS n-YeS(n2w 0).
Lemma Yaaj {F} (s:state 64 F)index_key bound body count price:nested_stride index_key body=Some 1 ->framed bound body=true ->falls_through body=true -> @Yb1 F YA body price ->mapped s ->Ya s bound count ->Ya s index_key(n2w 0) ->let loop:=While(Cmp Less(Var Local index_key) (Var Local bound))body in QbT.Ybq s loop(YA loop+(YA loop+price)*YD3 count).
Proof.
intros Stride Keeps Falls Paid M Count Start loop r t k E Nt W.
set(P:=fun(st:state 64 F)fuel=>mapped st/\ Ya st bound count/\ exists i,Ya st index_key i/\ fuel=YeS count-YeS i).
eapply(Yos YA(Cmp Less(Var Local index_key) (Var Local bound))body P price); [|split;[exact M|split;[exact Count|exists(n2w 0);auto]]|exact E|exact Nt|exact W].
intros st fuel flag res u(Ms&Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:YeS i<YeS count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
split;[intros h Work;exact(Paid(dec_clock st)res u h Ms B Good Work)|].
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiM body Falls _ _ _ B)|].
pose proof(YhI index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YO9 i 1(YeS count)Lt ltac:(rewrite N.add_0_r;unfold YeS;apply N.mod_lt;discriminate))as Step.
exists(YeS count-YeS(i+n2w 1)%w);split;[lia|split;[exact(YI _ _ _ _ B Ms)|]].
split;[unfold Ya;rewrite(Ybg bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
Qed.
Example checked_log_copy_prices:Yaai=(Some 3825909825808,Some 367210451520120824752790437879189262495054911062657788037370).
Proof. vm_compute;reflexivity. Qed.
Lemma YsQ {F} (s:state 64 F)key p i w v:Ya s key p ->Yl s p i=panSem.Word w ->eval s(panLang.Load One(QU.increment key(n2w i)))=Some v ->v=ValWord w.
Proof.
intros Ptr M E;cbn[eval]in E;rewrite(QU.Ybj s _ _ _ Ptr)in E.
cbn[ValWord mem_load mem_load_f is_wf_shape]in E;destruct(classical_dec _)in E;try discriminate E.
unfold Yl in M;rewrite M in E;injection E as<-;reflexivity.
Qed.
End Qny.
Module Qyn.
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
Import QT Qbn Qao QbA QbM Qa8 QnS Qlw Qay.
Open Scope N_scope.
Section Quote.
Variable site:prog 64->option N.
Fixpoint call_site_quote(callee:mlstring->option N) (p:prog 64) :option N:=match p with|Seq a b=>Yix 1(Yn4(call_site_quote callee a) (call_site_quote callee b)) |If g a b=>Yix(YA p) (YyZ N.max(call_site_quote callee a) (call_site_quote callee b)) |Dec _ _ e q=>Yix(1+operand_steps e) (call_site_quote callee q) |DecCall _ _ f _ q=>Yix(YA p) (Yn4(callee f) (call_site_quote callee q)) |_=>match site p with Some n=>Some n|None=>Yda callee p end end.
Theorem Yaak {F} (site_sound:forall p n,site p=Some n -> @Yb1 F YA p n)callee: @Ydq F callee ->forall p n,call_site_quote callee p=Some n -> @Yb1 F YA p n.
Proof.
intros Env;fix IH 1;intros p n Q;destruct p;cbn[call_site_quote]in Q.
all:try solve[first[eapply(YdY _ Env);exact Q|lazymatch type of Q with context[match site ?p with _=>_ end] =>destruct(site p)eqn:Lit;[injection Q as<-;apply site_sound,Lit|eapply(YdY _ Env);exact Q]end]].
- destruct(call_site_quote callee p)as[b|]eqn:B;try discriminate Q;injection Q as<-.
intros st r t k M E Nt W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v _ u o h;exact(IH _ _ B(set_var m v st)o u h M).
- destruct(call_site_quote callee p1)as[a|]eqn:A,(call_site_quote callee p2)as[b|]eqn:B;try discriminate Q;injection Q as<-.
intros st r t k M;apply(YGO _ _ a b st M(fun r u k=>IH _ _ A st r u k M) (IH _ _ B)).
- destruct(call_site_quote callee p1)as[a|]eqn:A,(call_site_quote callee p2)as[b|]eqn:B;try discriminate Q;injection Q as<-.
intros st r t k M E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[w]| | ]|];try solve[injection W as<-;lia].
destruct(negb _);rewrite<-YaO in W;lazymatch type of E with evaluate(?q,st)=_=>destruct(Yaz YA q st)as[h H];rewrite H in W end;first[pose proof(IH _ _ A st r t h M E Nt H)|pose proof(IH _ _ B st r t h M E Nt H)];injection W as<-;lia.
- destruct(callee m0)as[a|]eqn:A,(call_site_quote callee p)as[b|]eqn:B;try discriminate Q;injection Q as<-.
intros st r t k M;apply(YaKk _ _ _ _ _ a b st(fun _=>True)M).
+intros ps body ret ls L;split;[intros o u h;exact(Env _ _ _ _ _ L A(set_locals ls(dec_clock st))o u h M)|auto].
+intros u ls Mu _ o z h;exact(IH _ _ B(set_locals ls u)o z h Mu).
Qed.
End Quote.
End Qyn.
Module Qa31.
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
Import QaY QU QT Qa8 Qn0 QbT Qao QQ QN.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qlw Qbx.
Import panProps.
Import Qro QnS Qa00.
Local Opaque evaluate Yi.
Import QaP Qbn Qay Qao QbM Qny.
Definition Yaal:=YaK0(YaK0(YaK0 FEMPTY(strlit "ssz_fail")) (strlit "host_input_byte")) (strlit "host_input_le32").
Lemma Yaam {F}:@Ydq F(YaI Yaal).
Proof. unfold Yaal;repeat apply YaK2;exact YaJw. Qed.
Definition Yaan:=(Yda(YaI Yaal)Ya2c,Yda(YaI Yaal)Ya2d,Yda(YaI Yaal)Ya2e).
Example offset_quotes_checked:Yaan=(Some 6,Some 52,Some 15).
Proof. vm_compute;reflexivity. Qed.
Definition Yaao w:=1+(6+(2+(1+((4+56*YD3 w)+15)))).
Theorem Yaap {F} (s:state 64 F)w:mapped s ->Ya s(strlit "n")w ->QbT.Ybq s offsets(Yaao w).
Proof.
intros M Len;unfold Yaao;change offsets with(Seq Ya2c(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")))Ya2d)Ya2e))).
apply Yr1.
- intros r t k;exact(YdY _ Yaam _ _(f_equal(fun x=>fst(fst x))offset_quotes_checked)s r t k M).
- intros u R;pose proof(YqD(strlit "n")Ya2c 0 eq_refl s w Len)as Lu;rewrite R,(proj1 WORD_ADD_0)in Lu.
pose proof(YI _ _ _ _ R M)as Mu;intros r t k E Nt W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W);intros i[= <-]last o j Next Good J.
lazymatch type of Next with evaluate(_,?st)=_=>set(start:=st)in*end.
refine(YGO _ Ya2e(4+56*YD3 w)15 start Mu _ _ o last j Next Good J).
+apply(Yaaj start(strlit "i") (strlit "n")Ya2d w 52 eq_refl eq_refl eq_refl(@YdY F _ Yaam _ _(f_equal(fun x=>snd(fst x))offset_quotes_checked))Mu).
*unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu.
*unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+exact(@YdY F _ Yaam _ _(f_equal snd offset_quotes_checked)).
Qed.
Lemma Yaaq {F} (s:state 64 F)off fixed len w:mapped s ->let site:=discard "ssz_check_offsets" [off;panLang.Const w;fixed;len]in QbT.Ybq s site(YA site+Yaao w).
Proof.
intro M;apply YaX4;intros vs p ls sh A L.
cbn[extra.OPT_MMAP eval]in A;destruct(eval s off)as[a|];[|discriminate A];destruct(eval s fixed)as[b|];[|discriminate A];destruct(eval s len)as[c|];[|discriminate A];injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),offsets_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
apply Yaap;[exact M|reflexivity].
Qed.
Import Qyn.
Definition Yaar(p:prog 64):option N:=match p with|panLang.Call(Some(None,None))f[off;panLang.Const w;fixed;len]=>if bool_decide(f=strlit "ssz_check_offsets")then Some(YA p+Yaao w)else None|_=>None end.
Lemma Yaas {F} p n:Yaar p=Some n -> @Yb1 F YA p n.
Proof.
destruct p;try discriminate;destruct o as[[[dst|] [h|]]|];try discriminate.
destruct l as[|a[|b[|c[|d[|e tl]]]]];try(destruct b);try discriminate.
all:cbn[Yaar];destruct(bool_decide _)eqn:B;try discriminate;apply bool_decide_spec in B;subst.
intros[= <-]s r t k M;exact(Yaaq s _ _ _ _ M r t k).
Qed.
Definition Yaat:=call_site_quote Yaar(YaI Yaal) (Yh guestFn_precheck_host_ssz_header).
Example header_quote_value:Yaat=Some 1823.
Proof. vm_compute;reflexivity. Qed.
Theorem Yaau {F}:@Yb1 F YA(Yh guestFn_precheck_host_ssz_header)1823.
Proof. exact(Yaak Yaar(@Yaas F)_ Yaam _ _ header_quote_value). Qed.
End Qa31.
Module Qa32.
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
Import QU QT Qa01 Qa8 Qd1 Qn0 QbT Qao QQ QN.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qlw Qk9.
Import panProps.
Import Qa30 Qax QnS.
Local Opaque evaluate Yi.
Import Qa1g QaP Qbn Qa0l Qay Qao QbM.
Definition Yaav:=1+YaMj/8.
Definition Yaaw:=4+19*Yaav.
Definition Yaax {F} (s:state 64 F)n:=exists units,Ya s(strlit "i")(n2w(8*units)) /\ units<=YaMj/8/\ n=Yaav-units/\ mapped s/\ sh_memaddrs s=sharedDomain.
Lemma Yaay {F} (s:state 64 F):mapped s ->sh_memaddrs s=sharedDomain ->Ya s(strlit "i")(n2w 0) ->QbT.Ybq s(While copy_guard copy_step)Yaaw.
Proof.
intros M Dom I r t k E Good W.
refine(Yos YA copy_guard copy_step Yaax 15 _ Yaav s r t _ E Good k W).
- intros st n v res u(units&Index&Bound& -> &Map&Sh)G Nz Clock Run Nt;split.
+intros h;exact(YdY Ytj Ywd copy_step 15 eq_refl(dec_clock st)res u h Map Run Nt).
+unfold Yaav.
destruct res as[res|];[destruct res|];try lia.
*exfalso;pose proof(YqD(strlit "i")copy_step 8 eq_refl(dec_clock st)_ Index)as Next;rewrite Run in Next;exact Next.
*assert(NotEdge:units<>YaMj/8).
{ intros ->;exact(YaMl(dec_clock st)u Sh Index Run). }
exists(1+YaMj/8-(units+1));split;[lia|exists(units+1);repeat split].
-- pose proof(YqD(strlit "i")copy_step 8 eq_refl(dec_clock st)_ Index)as Next.
rewrite Run,word_add_n2w in Next;replace(8*(units+1))with(8*units+8)by lia;exact Next.
-- lia.
-- exact(proj1(YI _ _ _ _ Run Map)).
-- exact(proj2(YI _ _ _ _ Run Map)).
-- destruct(evaluate_invariants _ _ _ _ Run)as(_&Keep&_);exact(eq_trans Keep Sh).
- exists 0;split;[exact I|split;[apply N.le_0_l|split;[lia|auto]]].
Qed.
Definition Yaaz:=2+(2+(1+(Yaaw+YA copy_ret))).
Lemma Yab0 {F} (s:state 64 F):mapped s ->sh_memaddrs s=sharedDomain ->QbT.Ybq s copy_tail Yaaz.
Proof.
intros M D r t k E Nt W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W);intros i[= <-]u o h Ei Ni Wi.
refine(Ypt _ _ _ _ _ _ _ _ _ _ Ei Ni Wi);intros w[= <-]z res j Ew Nw Ww.
lazymatch type of Ew with evaluate(_,?st)=_=>set(start:=st)in*end.
apply(YGO(While copy_guard copy_step)copy_ret Yaaw(YA copy_ret)start M)with(r:=res)(t:=z);try assumption.
- apply Yaay;[exact M|exact D|unfold start,Ya;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity].
- exact(@YdY F Ytj Ywd copy_ret _ eq_refl).
Qed.
Definition Yab1:=YA Ya2t+(84+Yaaz).
Lemma Yab2 {F} (s:state 64 F):mapped s ->sh_memaddrs s=sharedDomain ->QbT.Ybq s Ya2t Yab1.
Proof.
intros M D;unfold Yab1.
apply YaKk with(post:=fun u=>sh_memaddrs u=sharedDomain);[exact M| |].
- intros ps p sh ls Fn;rewrite Yey in Fn;injection Fn as<- <- <-;split.
+intros r t k;exact(YdY _ YaaR(Yh guestFn_alloc)84 eq_refl(set_locals ls(dec_clock s))r t k M).
+intros v u R;destruct(evaluate_invariants _ _ _ _ R)as(_&Sh&_);exact(eq_trans Sh D).
- intros u ls Mu Du;exact(Yab0(set_locals ls u)Mu Du).
Qed.
Definition Yab3:=2+(1+(YA Yaad+(1+(Yaab+Yab1)))).
Theorem Yab4 {F} (s:state 64 F):mapped s ->sh_memaddrs s=sharedDomain ->QbT.Ybq s blob Yab3.
Proof.
intros M Dom r t k E Nt W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W);intros w[= <-]u o h R Good J.
lazymatch type of R with evaluate(_,?st)=_=>set(start:=st)in*end.
refine(Yr1 start Yaad _(YA Yaad) (1+(Yaab+Yab1))_ _ o u h R Good J).
- intros res last j;exact(YdY Ytj Ywd Yaad _ eq_refl start res last j M).
- intros mid Read;destruct(evaluate_invariants _ _ _ _ Read)as(_&Sh&_).
pose proof(YI _ _ _ _ Read M)as Mm;apply Yr1.
+intros res last j;exact(YdY _ YaaR _ _ oversized_guard_checked mid res last j Mm).
+intros z G;destruct(evaluate_invariants _ _ _ _ G)as(_&Shared&_).
exact(Yab2 z(YI _ _ _ _ G Mm) (eq_trans Shared(eq_trans Sh Dom))).
Qed.
End Qa32.
Module QOC.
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
Import QaY Q8F Qbn Qbx QQ Qew Qao Qay QT QU Qlw Qn0 QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yab5 size:=option_map(fun price=>11+(4+price)*size) (YaJr YIn 8).
Lemma Yab6 {F} (s t:state 64 F)size r k:mapped s ->Ya s(strlit "key_len") (n2w size) ->size<dimword 64 ->evaluate(Yh guestFn_htab_first_diff,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh guestFn_htab_first_diff)s=Some k ->k<=11+229*size.
Proof.
intros M Len Fit E Ok Work.
replace(11+229*size)with(2+(9+229*size))by lia.
eapply(Ypt(strlit "i")One(Const(n2w 0))_ s t r k(9+229*size));[|exact E|exact Ok|exact Work].
intros z Read u o h Run Good H;injection Read as<-.
set(st:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
replace(9+229*size)with(1+((4+229*size)+4))by lia.
refine((Yr1 st(While Ya5I YIn) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])) (4+229*size)4 _ _)o u h Run Good H).
- intros res fin total Loop Nt W.
set(inv:=fun(p:state 64 F)rem=>mapped p/\ exists i,i<=size/\ rem=size-i/\ cursor p(strlit "i") (strlit "key_len")i size).
eapply(Yos YA Ya5I YIn inv 225);[| |exact Loop|exact Nt|exact W].
+intros p n v out mid(Map&i&Bound& -> &Cur)Guard Nz Cl Body GoodBody.
assert(Go:i<size).
{ destruct Cur as(I&L);cbn[Ya5I local_arg eval]in Guard;rewrite I,L in Guard;cbn[ValWord word_cmp]in Guard.
rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in Guard by lia;destruct(N.ltb_spec i size);[assumption|injection Guard as<-;contradiction]. }
split.
*intros j J;exact(YaJs _ 8 _(eq_refl:YaJr YIn 8=Some 225) (Ya4T _ _ Ya5R) (dec_clock p)_ _ _ Map Body GoodBody J).
*destruct Cur as(I&L).
pose proof(Ya5P(F:=F) (strlit "i") (fun w=>(w+n2w 1)%w)ltac:(discriminate)ltac:(discriminate)eq_refl(Ya5D(strlit "i")Ya5M 1 eq_refl) (dec_clock p)_ I)as Inc.
pose proof(Ya5P(F:=F) (strlit "key_len") (fun w=>w)ltac:(discriminate)ltac:(discriminate)eq_refl(Ya5E(strlit "key_len")Ya5M eq_refl) (dec_clock p)_ L)as Stable.
rewrite Body in Inc,Stable;destruct out as[out|];[destruct out|];try lia;try contradiction.
exists(size-(i+1));split;[lia|split;[exact(YI _ _ _ _ Body Map)|exists(i+1);split;[lia|split;[reflexivity|split;[rewrite<-word_add_n2w;exact Inc|exact Stable]]]]].
+split;[exact M|exists 0;split;[lia|split;[lia|unfold cursor,st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto]]].
- intros mid _ res fin val _ _ Ret;rewrite QbM.YaO in Ret;now injection Ret as<-.
Qed.
Definition Yps:exp 64:=Op Add[Var Local(strlit "keys");Panop Mul[Var Local(strlit "leaf");Var Local(strlit "stride")]].
Definition Yab7 tail:=DecCall(strlit "d")One(strlit "htab_first_diff") [Var Local(strlit "key");Yps;Var Local(strlit "klen")]tail.
End QOC.
Module Qa33.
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
Import Qbn QQ Qao Qay QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH Qiy QvH Qfg Qbg Q7p QaP Qk9 Qa8 QeQ.
Definition Yab8:exp 64:=Cmp NotLower(Var Local(strlit "b")) (Var Local(strlit "d")).
Lemma Yab9 {F} (s:state 64 F)b d:Ya s(strlit "b")b ->Ya s(strlit "d")d ->eval s Yab8=Some(ValWord(if w2n b<?w2n d then n2w 0 else n2w 1)).
Proof.
intros B D;cbn[Yab8 eval];rewrite B,D;cbn[ValWord word_cmp].
change(Some(ValWord(if negb(word_lo b d)then(n2w 1:word 64)else n2w 0))=Some(ValWord(if w2n b<?w2n d then n2w 0 else n2w 1))).
rewrite word_lo_w2n;destruct(w2n b<?w2n d);reflexivity.
Qed.
Lemma YabA {F} (s t:state 64 F)nodes i d b l h r:Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->Ya s(strlit "d")d ->YkV s nodes i 24 b -> (w2n b<w2n d ->YkV s nodes i 8 l/\ YkV s nodes i 16 h) ->evaluate(YLc,s)=(r,t) ->Ykh r=true ->w2n b<w2n d/\ (t=set_var(strlit "n") (ValWord l) (set_var(strlit "p") (ValWord i)s) \/t=set_var(strlit "n") (ValWord h) (set_var(strlit "p") (ValWord i)s)).
Proof.
intros B I D(V&Dom)Links E Repeats.
pose proof(YaYR s nodes i 24 _ b B I V Dom)as Read.
let literal:=eval cbv[YLc YsN Ya6H site Yh guestFn_htab_set panLang.body]in YLc in change YLc with literal in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YJY in Read;rewrite Read in E.
destruct(bool_decide _)in E;[|injection E as<- <-;discriminate Repeats].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st)in*;destruct(evaluate(Seq p q,inner))as[out z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Bi:Ya inner(strlit "b")b)by apply YaS.
assert(Di:Ya inner(strlit "d")d)by(apply Yat;[discriminate|exact D]).
fold Yab8 in Body;rewrite(Yab9 _ _ _ Bi Di)in Body.
destruct(N.ltb_spec(w2n b) (w2n d))as[Lower|Stop].
all:cbn[ValWord]in Body.
2:{ change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body;rewrite(evaluate_eqn panLang.Break)in Body;injection Body as<- <-;discriminate Repeats. }
split;[exact Lower|];destruct(Links Lower)as[(Vl&Dl)(Vh&Dh)].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Ii:Ya inner(strlit "n")i)by(apply Yat;[discriminate|exact I]).
rewrite Ii in Body;destruct(is_valid_value _ _ _ _)in Body;[|injection Body as<- <-;discriminate Repeats].
set(child:=set_var(strlit "p") (ValWord i)inner).
change(set_kvar Local(strlit "p") (ValWord i)inner)with child in Body.
assert(N:Ya child(strlit "nodes")nodes)by(apply Yat;[discriminate|apply Yat;[discriminate|exact B]]).
assert(J:Ya child(strlit "n")i)by(apply Yat;[discriminate|exact Ii]).
rewrite(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
lazymatch type of Body with context[eval ?st ?g]=>destruct(eval st g)as[[[v]| | ]|]in Body end;try(injection Body as<- <-;discriminate Repeats).
destruct(negb _)in Body.
- left;pose proof(YaYQ _ _ child z _ r(YaYR child nodes i 8 _ l N J Vl Dl)Body Repeats)as ->;apply Ya6J;discriminate.
- right;pose proof(YaYQ _ _ child z _ r(YaYR child nodes i 16 _ h N J Vh Dh)Body Repeats)as ->;apply Ya6J;discriminate.
Qed.
Definition YabB width:=4+46*(1+width).
Lemma YabC:Yda Ytj YLc=Some 42.
Proof. vm_compute;reflexivity. Qed.
Theorem YabD {F} (s t:state 64 F)nodes bits live tag i d r k:mapped s ->YpQ s nodes bits live tag ->live i ->Ya s(strlit "nodes")nodes ->Ya s(strlit "d")d ->Ya s(strlit "n")i ->w2n d<=w2n bits ->evaluate(YsN,s)=(r,t) ->r<>Some TimeOut ->source_work YA YsN s=Some k ->k<=4+46*YaYV d(tag i).
Proof.
intros M Order Live B D I Cut E Good Work.
set(inv:=fun(st:state 64 F)j=>mapped st/\ YpQ st nodes bits live tag/\ Ya st(strlit "nodes")nodes/\ Ya st(strlit "d")d/\ exists x,live x/\ Ya st(strlit "n")x/\ j=YaYV d(tag x)).
eapply(Yos YA(YDR(strlit "n"))YLc inv 42); [|unfold inv;split;[exact M|split;[exact Order|split;[exact B|split;[exact D|exists i;auto]]]]|exact E|exact Good|exact Work].
intros st j v res u(Map&O&Nodes&Diff&x&Valid&X& ->)_ _ _ Body Nt;split.
- intros h H;exact(YdY _ Ywd _ _ YabC(dec_clock st)res u h Map Body Nt H).
- assert(Next:Ykh res=true ->exists m,m<YaYV d(tag x) /\ inv u m).
{ intro Rep;destruct(O _ Valid)as(Tag&Width&Edges).
destruct(decide(tag x=bits))as[Eq|Ne].
- exfalso;destruct(YabA(dec_clock st)u nodes x d(tag x)x x res Nodes X Diff Tag ltac:(rewrite Eq;lia)Body Rep)as(Lt&_);rewrite Eq in Lt;lia.
- destruct(Edges Ne)as(l&h&L&H&VL&VH&LtL&LtH).
destruct(YabA(dec_clock st)u nodes x d(tag x)l h res Nodes X Diff Tag ltac:(auto)Body Rep)as(Lt& [->| ->]).
all:lazymatch goal with|-context[set_var _(ValWord ?child) (set_var _ _ _)]=>exists(YaYV d(tag child));split; [unfold YaYV;lia|unfold inv;split;[exact Map|split;[exact O|split; [apply Yat;[discriminate|apply Yat;[discriminate|exact Nodes]]|split; [apply Yat;[discriminate|apply Yat;[discriminate|exact Diff]]|exists child;split;[assumption|split;[apply YaS|reflexivity]]]]]]]end. }
destruct res as[res|];[destruct res|];try(apply Next;reflexivity);unfold YaYV;lia.
Qed.
Corollary YabE {F} (s t:state 64 F)nodes bits live tag i d width r k:mapped s ->YpQ s nodes bits live tag ->live i ->Ya s(strlit "nodes")nodes ->Ya s(strlit "d")d ->Ya s(strlit "n")i ->w2n d<=w2n bits ->w2n d<=width ->evaluate(YsN,s)=(r,t) ->r<>Some TimeOut ->source_work YA YsN s=Some k ->k<=YabB width.
Proof.
intros M O V B D I Cut Size E Nt W;pose proof(YabD _ _ _ _ _ _ _ _ _ _ M O V B D I Cut E Nt W);unfold YabB,YaYV in*;lia.
Qed.
End Qa33.
Module Qa34.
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
Import QaY Q8F QQ Qao Qay QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH QOC QaP Qa1 QcQ.
Definition YabF:exp 64:=Op Add[Panop Mul[Var Local(strlit "i");Const(n2w 8)];Var Local(strlit "j")].
Lemma YabG {F} (s:state 64 F)i j:Ya s(strlit "i") (n2w i) ->Ya s(strlit "j") (n2w j) ->eval s YabF=Some(ValWord(n2w(i*8+j))).
Proof.
intros I J;cbn[YabF eval extra.OPT_MMAP];rewrite I,J.
change(Some(ValWord(((n2w i:word 64)*n2w 8)+(n2w j+n2w 0))%w)=Some(ValWord(n2w(i*8+j)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma YabH {F} (s t:state 64 F)i j v:Ya s(strlit "i") (n2w i) ->Ya s(strlit "j") (n2w j) ->evaluate(bit_body,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w(i*8+j)).
Proof.
intros I J E;let term:=eval cbv[bit_body first_loop YIn scan_body guestFn_htab_first_diff panLang.body]in bit_body in change bit_body with term in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| | ]|]in E end;try discriminate E;destruct(negb _)in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;fold YabF in E;rewrite(YabG _ _ _ I J)in E;destruct(_<=?_)in E;try discriminate E;congruence.
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
Qed.
Lemma YabI {F} (s t:state 64 F)i j v:j<=8 ->Ya s(strlit "i") (n2w i) ->Ya s(strlit "j") (n2w j) ->evaluate(While Ya5J bit_body,s)=(Some(panSem.Return v),t) ->exists b,b<8/\ v=ValWord(n2w(i*8+b)).
Proof.
remember(clock s)as fuel;revert s Heqfuel j;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->j Bound I J E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s Ya5J=Some(ValWord(if j<?8 then n2w 1 else n2w 0))).
{ cbn[Ya5J local_arg eval];rewrite J;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 j);[lia|].
change(9223372036854775808<=?8)with false.
destruct(N.ltb_spec j 8), (Z.ltb_spec(Z.of_N j) (Z.of_N 8));try lia;reflexivity. }
rewrite G in E;destruct(N.ltb_spec j 8)as[Go|];[|discriminate E].
cbn[ValWord]in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
pose proof(YqD(strlit "i")bit_body 0 eq_refl(dec_clock s)_ I)as Keep.
pose proof(YqD(strlit "j")bit_body 1 eq_refl(dec_clock s)_ J)as Step.
destruct(evaluate(bit_body,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;cbn[Ywl]in Keep,Step;try contradiction.
- assert(v0=v)by congruence;subst v0;exists j;split;[exact Go|exact(YabH(dec_clock s)u i j v I J B)].
- pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite(proj1 WORD_ADD_0)in Keep;rewrite word_add_n2w in Step;exact(IH(clock u)ltac:(lia)u eq_refl(j+1)ltac:(lia)Keep Step E).
Qed.
Lemma YabJ {F} (s t:state 64 F)i v:Ya s(strlit "i") (n2w i) ->evaluate(YIn,s)=(Some(panSem.Return v),t) ->exists b,b<8/\ v=ValWord(n2w(i*8+b)).
Proof.
intros I E;rewrite diff_structure in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&final&_&Run&_).
set(pre:=set_var(strlit "x")x s)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If branch_guard Ya5L panLang.Skip,pre))as[[r|]u]eqn:B; [injection Run as ->_|unfold Ya5M in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;try discriminate Run;destruct(is_valid_value _ _ _ _)in Run;discriminate Run].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval pre branch_guard)as[[[w]| | ]|]in B;try discriminate B.
destruct(negb _)in B;[|rewrite evaluate_eqn in B;discriminate B].
destruct(returned_decl _ _ _ _ _ _ _ B)as(zero&z& [= <-] &Loop&_).
lazymatch type of Loop with evaluate(_,?st)=_=>apply(YabI st z i 0 v);[lia| | |exact Loop]end;unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity.
Qed.
Lemma YabK {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma YabL {F} (s t:state 64 F):evaluate(YIn,s)<>(Some panSem.Break,t).
Proof.
intro E;rewrite diff_structure,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval _ _)in E;try discriminate E;destruct(bool_decide _)in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct(evaluate(Seq p q,st))as[out u]eqn:R in E end.
injection E as ->_;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in R;cbn[evaluate_body]in R.
destruct(eval _ _)as[[[w]| | ]|]in R;try discriminate R;destruct(negb _)in R.
- unfold Ya5L in R;rewrite(evaluate_eqn(Dec _ _ _ _))in R;cbn[evaluate_body eval]in R;destruct(bool_decide _)in R;try discriminate R.
lazymatch type of R with context[evaluate(While ?g ?p,?st)]=>destruct(evaluate(While g p,st))as[[o|]z]eqn:Loop in R end.
+injection R as ->_;exact(YabK _ _ _ _ Loop).
+unfold Ya5M in R;rewrite(evaluate_eqn(Assign _ _ _))in R;cbn[evaluate_body]in R;destruct(eval _ _)in R;try discriminate R;destruct(is_valid_value _ _ _ _)in R;discriminate R.
- rewrite(evaluate_eqn panLang.Skip)in R;cbn[evaluate_body]in R;unfold Ya5M in R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval _ _)in R;try discriminate R;destruct(is_valid_value _ _ _ _)in R;discriminate R.
Qed.
Definition YabM {F} (t:state 64 F)size(r:option(panSem.result 64)):=match r with|None=>Ya t(strlit "key_len") (n2w size) |Some(panSem.Return v)=>exists i,i<size*8/\ v=ValWord(n2w i) |_=>True end.
Lemma YabN {F} (s t:state 64 F)size i r:i<=size ->size<dimword 64 ->cursor s(strlit "i") (strlit "key_len")i size ->evaluate(While Ya5I YIn,s)=(r,t) ->YabM t size r.
Proof.
remember(clock s)as fuel;revert s Heqfuel i;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->i Bound Fit[I L]E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s Ya5I=Some(ValWord(if i<?size then n2w 1 else n2w 0))).
{ cbn[Ya5I local_arg eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity. }
rewrite G in E;destruct(N.ltb_spec i size)as[Go|Done].
2:{ injection E as<- <-;exact L. }
cbn[ValWord]in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact Logic.I|apply N.eqb_neq in Z].
pose proof(Ya5P(F:=F) (strlit "i") (fun w=>(w+n2w 1)%w)ltac:(discriminate)ltac:(discriminate)eq_refl(Ya5D(strlit "i")Ya5M 1 eq_refl) (dec_clock s)_ I)as Inc.
pose proof(Ya5P(F:=F) (strlit "key_len") (fun w=>w)ltac:(discriminate)ltac:(discriminate)eq_refl(Ya5E(strlit "key_len")Ya5M eq_refl) (dec_clock s)_ L)as Stable.
destruct(evaluate(YIn,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try contradiction;try solve[injection E as<- <-;exact Logic.I].
- exact(False_ind _(YabL _ _ B)).
- injection E as<- <-;destruct(YabJ(dec_clock s)u i _ I B)as(b&Low&V);exists(i*8+b);split;[lia|exact V].
- rewrite word_add_n2w in Inc;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl.
exact(IH(clock u)ltac:(lia)u eq_refl(i+1)ltac:(lia)Fit(conj Inc Stable)E).
Qed.
Theorem YabO {F} (s t:state 64 F)size ret:Ya s(strlit "key_len") (n2w size) ->size*8<dimword 64 ->evaluate(Yh guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->exists d,ret=ValWord d/\ w2n d<=size*8.
Proof.
intros L Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&u& [= <-] &Body&_).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
assert(Cur:cursor entry(strlit "i") (strlit "key_len")0 size)by(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq(While Ya5I YIn) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(While Ya5I YIn,entry))as[[o|]v]eqn:Loop.
- injection Body as ->_;destruct(YabN entry v size 0 _ ltac:(lia)ltac:(lia)Cur Loop)as(index&Small& ->).
eexists;split;[reflexivity|rewrite w2n_n2w,N.mod_small by lia;lia].
- pose proof(YabN entry v size 0 _ ltac:(lia)ltac:(lia)Cur Loop)as Len;change(Ya v(strlit "key_len") (n2w size))in Len.
rewrite evaluate_eqn in Body;cbn[evaluate_body eval extra.OPT_MMAP]in Body;rewrite Len in Body;change((Some(panSem.Return(ValWord((n2w size:word 64)*n2w 8)%w)),empty_locals v)=(Some(panSem.Return ret),u))in Body.
injection Body as<- _;eexists;split;[reflexivity|change(w2n((n2w size:word 64)*n2w 8)%w<=size*8);rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Fit;lia].
Qed.
Import QBQ Qa0B Qbg QsX Qab.
Theorem YabP {F} (s t:state 64 F)tail size price ret k:mapped s ->Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->Yab5 size=Some price ->evaluate(Yab7 tail,s)=(Some(panSem.Return ret),t) ->source_work YA(Yab7 tail)s=Some k ->exists(cont u:state 64 F)d h,cont=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s) /\ Ya cont(strlit "d")d/\ w2n d<=size*8/\ mapped cont/\ evaluate(tail,cont)=(Some(panSem.Return ret),u) /\ source_work YA tail cont=Some h/\ k<=8+price+h.
Proof.
intros M Size Fit P E W;change(Some(11+229*size)=Some price)in P;injection P as<-.
destruct(YaZ8 _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Run&J&Tail&H& ->).
cbn[extra.OPT_MMAP]in A;change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Size;rewrite Size in A.
destruct(eval s(Var Local(strlit "key"))),(eval s Yps);try discriminate A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),(proj1 database_declarations)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>pose proof(Yab6 st z size _ j M eq_refl ltac:(lia)Run ltac:(discriminate)J)as Bound;destruct(YabO st z size _ eq_refl Fit Run)as(d& -> &Width);pose proof(@YCM F _(fun x=>x) (fun _=>false)ltac:(intros f Fail;discriminate Fail) (Yh guestFn_htab_first_diff)eq_refl st z _(proj1 M)Run)as Frame;pose proof(YI _ st _ _ Run M)as Map end.
do 4 eexists;split;[|split;[|split;[exact Width|split;[|split;[exact Tail|split;[exact H|change(8+(j+h)<=8+(11+229*size)+h);lia]]]]]]; [apply YaXo;[reflexivity|exact Frame]|apply YaS|exact Map].
Qed.
End Qa34.
Module QBn.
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
Import Qao QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH QOC QaP Qa33 QvH.
Definition Yve(offset:N):exp 64:=panLang.Load One(Op Add[Var Local(strlit "t");Const(n2w offset)]).
Definition YE7 tail:=Dec(strlit "nodes")One(Yve 40) (Dec(strlit "p")One(Const(n2w 0)) (Dec(strlit "n")One(Yve 56) (Seq YsN tail))).
Definition Y87 {F} (s:state 64 F)nodes root:=set_var(strlit "n") (ValWord root) (set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)).
Definition YabQ size:=option_map(fun search=>8+search+((1+operand_steps(Yve 40))+(2+((1+operand_steps(Yve 56))+ (1+YabB(8*size)))))) (Yab5 size).
End QBn.
Module Qa35.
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
Import QT QU QaO Qa1 QN Qbe QaZ QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr7 Qbe Qt2 Qam QZ QbM Qax Qix QiF Qap Qd1 QaK.
Definition YabR {F} (p:prog 64):=forall(s t:state 64 F)tab next ret,Ya s(strlit "t")tab ->Ya s(strlit "ncap")next ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Yl t tab 80=panSem.Word next.
Lemma YabS {F}:@YabR F YaaO.
Proof.
intros s t tab next ret T N E.
destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&Tail).
destruct(Ybr _ _ _ _ Put)as(L&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite L;exact T).
assert(Nu:Ya u(strlit "ncap")next)by(unfold Ya;rewrite L;exact N).
destruct(Yc4 _ _ _ _ _ _ Tail)as(v&Wrote&Ret).
destruct(YbT _ _ _(Var Local(strlit "ncap"))_ _(Ybj _ _ _(n2w 80)Tu)Nu Wrote)as(_&Cell&_).
rewrite(Yqg _ _ _ Ret);exact Cell.
Qed.
Lemma YabT {F} key off width q:key<>strlit "t" ->key<>strlit "ncap" -> @YabR F q -> @YabR F(YaaN key off width q).
Proof.
intros K1 K2 Next s t tab cap ret T N E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&_&_&_&Run& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(st0:=st)in*end.
destruct(YdO _ _ _ _ _(YnG(copy_call _ _ _)eq_refl)Run)as(v&Copy&Stores).
destruct(Yy4 _ _ _ _ Copy)as(Lv&_).
destruct(Yc4 _ _ _ _ _ _ Stores)as(w&Put&Tail).
destruct(Ybr _ _ _ _ Put)as(Lw&_).
apply(Next w u tab cap ret);[| |exact Tail];unfold Ya;rewrite Lw,Lv;unfold st0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YabU {F}:@YabR F YSU.
Proof. unfold YSU;repeat(apply YabT;[discriminate|discriminate|]);apply YabS. Qed.
Theorem doubled_capacity {F} (s t:state 64 F)tab cap ret:Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->Yl t tab 80=panSem.Word(n2w(2*cap)).
Proof.
intros T D C E;rewrite grow_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&Read&Body& ->).
rewrite(YdB _ _ _ _ T D C)in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&Double&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in Double;rewrite FLOOKUP_UPDATE in Double.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in Double;rewrite word_mul_n2w,N.mul_comm in Double;injection Double as<-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(stride&last&_&End& ->).
lazymatch type of End with evaluate(_,?st)=_=>apply(YabU st last tab(n2w(2*cap))ret);[| |exact End]end;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity.
Qed.
End Qa35.
Module Qtu.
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
Import QT QU QN Qbe QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr7 Qbe Qao Qay Qt2 Qjj QZ QbM Qa8 Qk9 QqT QQ QcL Qy1 QiF Qbg Qap Qd1.
Definition YabV:=match Yh guestFn_htab_new_node with Dec _ _ _(Seq(If _ a _)_)=>a|_=>panLang.Skip end.
Definition YabW:=match Yh guestFn_htab_new_node with Dec _ _ _(Seq _(Dec _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition Yub:prog 64:=Call(Some(None,None)) (strlit "htab_grow") [Var Local(strlit "t")].
Definition YabX:=Dec(strlit "next")One(Ye9 64) (Seq(If YzQ Yub panLang.Skip)YabW).
Lemma YabY:Yh guestFn_htab_new_node=Dec(strlit "f")One(Ye9 72) (Seq(If YHJ YabV panLang.Skip)YabX).
Proof. reflexivity. Qed.
Lemma YabZ {F} (s t:state 64 F)tab cap stride k:mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yjl cap stride ->evaluate(Yub,s)=(None,t) ->source_work YA Yub s=Some k ->k<=2+YaaW cap stride.
Proof.
intros M T Dc C Ds S Fit E W;unfold Yub in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
cbn[extra.OPT_MMAP eval]in E,W;rewrite T in E,W;cbn[option.OPTION_BIND Basics.compose]in E,W.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E,W;rewrite(proj1 M),Fn in E,W;destruct(_&&_)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]z]eqn:R;[destruct r|];try discriminate E.
destruct(Yaz YA(Yh guestFn_htab_grow)entry)as(j&J);rewrite J in W;injection W as<-.
pose proof(YaaY entry z tab cap stride _ j M ltac:(reflexivity)Dc C Ds S Fit R J).
change(2+(j+0)<=2+YaaW cap stride);lia.
Qed.
Lemma Yaba {F} (s t:state 64 F)g a q ret k:eval s g=Some(ValWord(n2w 0)) ->evaluate(Seq(If g a panLang.Skip)q,s)=(Some(panSem.Return ret),t) ->source_work YA(Seq(If g a panLang.Skip)q)s=Some k ->exists h,evaluate(q,s)=(Some(panSem.Return ret),t) /\ source_work YA q s=Some h/\ k=3+operand_steps g+h.
Proof.
intros G E W;pose proof(YaYy _ _ _ _ _ _ G E)as R.
rewrite YaO in W;cbn[work_layer]in W;rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W;rewrite G in W.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in W;rewrite(evaluate_eqn panLang.Skip)in W.
cbn[evaluate_body ValWord]in W.
assert(Zero:bool_decide((n2w 0:word 64)=n2w 0)=true)by(apply bool_decide_spec;reflexivity).
rewrite Zero in W;cbn[negb]in W;rewrite<-YaO in W.
destruct(Yaz YA q s)as(h&H);rewrite H in W;injection W as<-.
exists h;split;[exact R|split;[exact H|change(1+((1+operand_steps g+1)+h)=3+operand_steps g+h);lia]].
Qed.
Lemma Yabb {F} (s t:state 64 F):evaluate(YabV,s)<>(None,t).
Proof.
unfold YabV;cbn[Yh guestFn_htab_new_node body];do 2(rewrite(evaluate_eqn(Dec _ _ _ _));cbn[evaluate_body];destruct(eval _ _);[destruct(bool_decide _)|];try discriminate).
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;[discriminate|].
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body];destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
Qed.
Definition Yabc(free next:word 64)cap stride:=if bool_decide(free=n2w 0)then if cap<? w2n next then 41+YaaW cap stride else 40 else 31.
Lemma Yabd {F} (s t:state 64 F)tab cap stride ret k:mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yjl cap stride ->eval s YzQ=Some(ValWord(n2w 1)) ->let p:=Seq(If YzQ Yub panLang.Skip)YabW in evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YA p s=Some k ->k<=25+YaaW cap stride.
Proof.
intros M T Dc C Ds S Fit G p E W.
destruct(YaaS _ _ _ _ _ _(fun a b v R=>YiM(If YzQ Yub panLang.Skip)eq_refl a b _ R)E W)as(u&j&h&Guard&J&End&H& ->).
pose proof(YI _ _ _ _ Guard M)as Mu.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite G in Guard.
rewrite YaO in J;cbn[work_layer]in J;rewrite G in J.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard,J.
rewrite<-YaO in J;destruct(Yaz YA Yub s)as(a&A);rewrite A in J;injection J as<-.
pose proof(YabZ _ _ _ _ _ _ M T Dc C Ds S Fit Guard A)as Cost.
pose proof(YdY _ Ywd _ _(eq_refl:Yda Ytj YabW=Some 15)u _ _ _ Mu End ltac:(discriminate)H)as Last.
change(1+(7+a+h)<=25+YaaW cap stride);lia.
Qed.
Theorem Yabe {F} (s t:state 64 F)tab free next cap stride ret k:mapped s ->Ya s(strlit "t")tab -> (forall off w,(off,w)=(72,free) \/ (off,w)=(64,next) \/ (off,w)=(80,n2w cap) \/ (off,w)=(8,n2w stride) ->memaddrs s(tab+n2w off)%w/\ Yl s tab off=panSem.Word w) ->cap<dimword 64 ->Yjl cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_htab_new_node)s=Some k ->k<=Yabc free next cap stride.
Proof.
intros M T Fields Small Fits E W.
destruct(Fields _ _(or_introl eq_refl))as(Df&Fv).
destruct(Fields _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
destruct(Fields _ _(or_intror(or_intror(or_introl eq_refl))))as(Dc&Cv).
destruct(Fields _ _(or_intror(or_intror(or_intror eq_refl))))as(Ds&Sv).
unfold Yabc;rewrite YabY in E,W.
destruct(YXL _ _ _ _ _ _ _ _ E W)as(f&last&a&Read&Body&A& ->).
rewrite(YdB _ _ _ _ T Df Fv)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord free)s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(F1:Ya one(strlit "f")free)by apply YaS.
destruct(bool_decide(free=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst free.
assert(G:eval one YHJ=Some(ValWord(n2w 0)))by(cbn[YHJ eval];rewrite F1;reflexivity).
destruct(Yaba _ _ _ _ _ _ _ G Body A)as(b&Rest&B& ->).
destruct(YXL _ _ _ _ _ _ _ _ Rest B)as(v&u&c&Read&End&C& ->).
change(eval one(Ye9 64)=Some v)in Read;rewrite(YdB _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(N2:Ya two(strlit "next")next)by apply YaS.
assert(Test:eval two YzQ=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold YzQ;cbn[eval];rewrite(YdB two tab 80 _ T2 Dc Cv),N2;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,(N.mod_small _ _ Small);reflexivity. }
destruct(cap<?w2n next).
+pose proof(Yabd two u tab cap stride ret c M T2 Dc Cv Ds Sv Fits Test End C).
change(5+(6+(5+c))<=41+YaaW cap stride);lia.
+destruct(Yaba _ _ _ _ _ _ _ Test End C)as(d&Fin&D& ->).
pose proof(YdY _ Ywd _ _(eq_refl:Yda Ytj YabW=Some 15)two _ _ _ M Fin ltac:(discriminate)D).
change(5+(6+(5+(9+d)))<=40);lia.
- assert(G:eval one YHJ=Some(ValWord(n2w 1)))by(cbn[YHJ eval];rewrite F1;cbn[ValWord word_cmp];rewrite Z;reflexivity).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
rewrite YaO in A;cbn[work_layer]in A;rewrite(evaluate_eqn(If _ _ _))in A;cbn[evaluate_body]in A;rewrite G in A.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body,A.
destruct(evaluate(YabV,one))as[[r|]u]eqn:R;[injection Body as -> ->|exact(False_ind _(Yabb one u R))].
rewrite<-YaO in A;destruct(Yaz YA YabV one)as(j&J);rewrite J in A;injection A as<-.
pose proof(YdY _ Ywd _ _(eq_refl:Yda Ytj YabV=Some 21)one _ _ _ M R ltac:(discriminate)J).
change(5+(1+(4+j))<=31);lia.
Qed.
End Qtu.
Module QeE.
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
Import QT QU QN Qao Qay QBQ Qtu Qd1 QQ Qa8 Qk9 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ydd {F} (s:state 64 F)tab free next cap stride:=forall off w,(off,w)=(72,free) \/ (off,w)=(64,next) \/ (off,w)=(80,n2w cap) \/ (off,w)=(8,n2w stride) ->memaddrs s(tab+n2w off)%w/\ Yl s tab off=panSem.Word w.
Definition Yabf:=match Yh guestFn_htab_new_internal with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Yabg:Yda Ytj Yabf=Some 43.
Proof. reflexivity. Qed.
Lemma Yabh {F} (s t:state 64 F)tab free next cap stride q ret k n:mapped s ->Ya s(strlit "t")tab ->Ydd s tab free next cap stride ->cap<dimword 64 ->Yjl cap stride -> (forall(entry z:state 64 F)idx,mapped entry ->Ya entry(strlit "t")tab ->memory entry=memory s ->memaddrs entry=memaddrs s ->globals entry=globals s ->evaluate(Yh guestFn_htab_new_node,entry)=(Some(panSem.Return idx),z) ->let cont:=set_var(strlit "n")idx(set_locals(locals s)z)in forall u h,evaluate(q,cont)=(Some(panSem.Return ret),u) ->source_work YA q cont=Some h ->h<=n) ->let p:=DecCall(strlit "n")One(strlit "htab_new_node") [Var Local(strlit "t")]q in evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YA p s=Some k ->k<=2+Yabc free next cap stride+n.
Proof.
intros M T Head Fit Sizes Post p E W.
destruct(YaZ8 _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(Yabe entry z tab free next cap stride val j M ltac:(reflexivity)Head Fit Sizes Call J).
pose proof(Post entry z val M ltac:(reflexivity)eq_refl eq_refl eq_refl Call u h Tail H).
change(2+(j+h)<=2+Yabc free next cap stride+n);lia.
Qed.
Theorem Yabi {F} (s t:state 64 F)tab free next cap stride ret k:mapped s ->Ya s(strlit "t")tab ->Ydd s tab free next cap stride ->cap<dimword 64 ->Yjl cap stride ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_htab_new_internal)s=Some k ->k<=45+Yabc free next cap stride.
Proof.
intros M T Fields Fit Sizes E W;replace(45+Yabc free next cap stride)with(2+Yabc free next cap stride+43)by lia.
eapply(Yabh s t tab free next cap stride Yabf ret k 43 M T Fields Fit Sizes);[|exact E|exact W].
intros entry z idx Map _ _ _ _ Call;cbv zeta;intros u h End Work.
pose proof(YI _ _ _ _ Call Map)as Mz.
lazymatch type of End with evaluate(_,?st)=_=>exact(YdY Ytj Ywd _ _ Yabg st _ _ _ Mz End ltac:(discriminate)Work)end.
Qed.
End QeE.
Module QAI.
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
Import QQ Qao Qay QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH QaP QeE Qtu QBQ Qk9 Qa8 QeQ Qd1.
Definition YjD:=site[nested;nested;nested;nested;right_seq;nested;right_seq;nested;nested;nested;nested;right_seq] (Yh guestFn_htab_set).
Definition Ypc:=match YjD with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yvo:=match Ypc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yabj:=Yda Ytj Yvo.
Lemma Yabk:Yabj=Some 93.
Proof. vm_compute;reflexivity. Qed.
Definition Yabl free next cap stride:=3+(45+Yabc free next cap stride)+93.
Theorem Yabm {F} (s t:state 64 F)tab free next cap stride ret k:mapped s ->Ya s(strlit "t")tab ->Ydd s tab free next cap stride ->cap<dimword 64 ->Yjl cap stride ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->source_work YA Ypc s=Some k ->k<=Yabl free next cap stride.
Proof.
intros M T Head Fit Sizes E W.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal") [Var Local(strlit "t");Var Local(strlit "d")]Yvo)in E,W.
destruct(YaZ8 _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Call&J&Tail&H& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;destruct(FLOOKUP(locals s) (strlit "d"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yabi st z tab free next cap stride val j M eq_refl Head Fit Sizes Call J)as ACost;pose proof(YI _ st _ _ Call M)as Map end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(YdY Ytj Ywd Yvo 93 Yabk st _ _ _ Map Tail ltac:(discriminate)H)as Relink end.
change(3+(j+h)<=Yabl free next cap stride);unfold Yabl;lia.
Qed.
End QAI.
Module Qeu.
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
Import QT QN Qbe Qaa QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr7 Qbe Qam QbM Qix.
Import Parameters.
Definition Yabn:=copy_call(Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20)).
Definition Yabo:=copy_call(Op Add[Var Global(strlit "sk_buf");Const(n2w 20)]) (Var Local(strlit "key")) (Const(n2w 32)).
Definition Yabp:prog 64:=panLang.Return(Var Global(strlit "sk_buf")).
Import Ql3 Qab Qap.
Lemma Yabq {F} a b: @global_frame F a -> @global_frame F b -> @global_frame F(Seq a b).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[o|]u]eqn:R;[injection E as<- <-;exact(A _ _ _ C R)|].
exact(eq_trans(B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)E) (A _ _ _ C R)).
Qed.
Lemma Yabr {F} g a b:@global_frame F a -> @global_frame F b -> @global_frame F(If g a b).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity];destruct(negb _);[exact(A _ _ _ C E)|exact(B _ _ _ C E)].
Qed.
Lemma Yabs {F} k sh e p: @global_frame F p -> @global_frame F(Dec k sh e p).
Proof.
intros P s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(bool_decide _)|];try solve[injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as<- <-;lazymatch type of R with evaluate(_,?st)=_=>exact(P st u _ C R)end.
Qed.
Lemma YOW {F}:@global_frame F(Yh guestFn_memcpy).
Proof.
apply Yabs;repeat first[apply Yabq|apply Yabr|apply(@Ya8f F _ globals)|apply elementary_globals;reflexivity].
Qed.
Lemma YC2 {F}:@global_env F(fun f=>bool_decide(f=strlit "memcpy")).
Proof.
intros f Is;apply bool_decide_spec in Is;subst f;intros vs p ls sh L.
unfold lookup_code in L;rewrite(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact YOW.
Qed.
Lemma YjU {F} (s t:state 64 F)buf ret:code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ Yeh s t(w2n buf)52.
Proof.
intros C Buf Fit E.
pose proof(globals_check_sound _ YC2(Yh guestFn_sk_make)eq_refl s t _ C E)as G.
change(evaluate(Seq Yabn(Seq Yabo Yabp),s)=(Some(panSem.Return ret),t))in E.
destruct(YdO _ _ _ _ _(YnG Yabn eq_refl)E)as(u&One&Tail).
destruct(YdO _ _ _ _ _(YnG Yabo eq_refl)Tail)as(v&Two&End).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ One)C).
assert(Gu:globals u=globals s)by exact(globals_check_sound _ YC2 Yabn eq_refl _ _ _ C One).
assert(D:eval u(Op Add[Var Global(strlit "sk_buf");Const(n2w 20)])=Some(ValWord(buf+n2w 20)%w)).
{ apply YdQ;rewrite Gu;exact Buf. }
pose proof(Yq buf 20 ltac:(lia))as Sum.
destruct(copy_call_range s u(Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20))buf 20 C Buf eq_refl eq_refl ltac:(lia)One)as(_&M1).
destruct(copy_call_range u v _ _(Const(n2w 32))_ 32 Cu D eq_refl eq_refl ltac:(rewrite Sum;lia)Two)as(_&M2).
unfold Yabp in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
split;[exact G|intros a R;change(memory v a=memory s a);rewrite M2 by(rewrite Sum;lia);apply M1;lia].
Qed.
End Qeu.
Module QpR.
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
Import QT QU QN Qd1 Qjj QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QaK QaO Qa1 QaA Qam QN QT Qix Qt2 Qa7 QaZ Qap Qeu Ql3 Qbe.
Definition Yabt {F} (s t:state 64 F)tab cap field:=Yl t tab field=if field=?80 then panSem.Word(n2w(2*cap))else Yl s tab field.
Definition Yabu {F} field cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,code s=Yi ->Ya s(strlit "t")tab ->YyP s cap stride ->Ya s(strlit "ncap") (n2w(2*cap)) ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->evaluate(q,s)=(Some(panSem.Return ret),t) ->Yabt s t tab cap field.
Lemma Yabv {F} (s:state 64 F)name width n d:Ya s name(n2w n) ->eval s width=Some(ValWord(n2w d)) ->eval s(YaaM name width)=Some(ValWord(n2w((n+1)*d))).
Proof.
intros N D;unfold YaaM;cbn[eval extra.OPT_MMAP];rewrite N,D.
change(Some(ValWord(((n2w n:word 64)+(n2w 1+n2w 0))*n2w d)%w)=Some(ValWord(n2w((n+1)*d)))).
rewrite(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Definition YM4 {F} (s:state 64 F)tab heap cap stride:=code s=Yi/\ Ya s(strlit "t")tab/\ YyP s cap stride/\ Ya s(strlit "ncap") (n2w(2*cap)) /\ Yn s heap/\ w2n tab+88<=w2n heap/\ w2n heap<=w2n Yy.
Lemma Yabw {F} key off width q cap stride d(s t:state 64 F)tab heap ret:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off<88 -> (forall s:state 64 F,YyP s cap stride ->eval s width=Some(ValWord(n2w d))) -> (2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->YM4 s tab heap cap stride ->evaluate(YaaN key off width q,s)=(Some(panSem.Return ret),t) ->exists next(w fin:state 64 F),YM4 w tab next cap stride/\ w2n heap+(2*cap+1)*d<=w2n next/\ Yl w tab off=panSem.Word heap/\ (forall field,field+8<=88 ->field<>off ->Yl w tab field=Yl s tab field) /\ evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small(Code&T&Loc&N&Hp&Below&Limit)E.
destruct(YaZE key _ _ s t heap _ ret Code Hp Limit(Yabv _ _ _ _ _ N(Width _ Loc))E)as(u&fin&next&Lu&Mu&Cu&Hu&Space&Lim&Run&Result).
assert(U:Ya u(strlit "t")tab/\ YyP u cap stride/\ Ya u(strlit "ncap") (n2w(2*cap)) /\ Ya u key heap).
{ destruct Loc as(Old&Str);unfold YyP,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu&Locu&Nu&Dest).
destruct(YdO _ _ _ _ _(YnG(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key) (Ye9 off)_ heap((cap+1)*d)Cu Dest(YaaU _ _ _ _(proj1 Locu) (Width _ Locu))Small Room Copy)as(Lv&Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YC2(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(Yc4 _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbT _ _ _(Var Local key)_ _(Ybj v _ _(n2w off)Tv)Dv Put)as(_&Slot&Other).
destruct(Ybr _ _ _ _ Put)as(Lw&Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:YyP w cap stride)by(unfold YyP,Ya in*;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yn w next)by(unfold Yn;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold YM4;repeat first[assumption|solve[lia]|split]|].
split;[exact Space|split;[exact Slot|split;[|auto]]].
intros field Range Different;unfold Yl;rewrite Other,Outside,Mu;[reflexivity|left;rewrite Yq by(pose proof(w2n_lt heap);lia);lia|].
intro Eq;apply YdI in Eq;[lia|change(field<18446744073709551616);lia|change(off<18446744073709551616);lia].
Qed.
Lemma Yabx {F} key off width q cap stride d field:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off<88 ->field<>off ->field+8<=88 -> (forall s:state 64 F,YyP s cap stride ->eval s width=Some(ValWord(n2w d))) -> (2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 -> @Yabu F field cap stride q -> @Yabu F field cap stride(YaaN key off width q).
Proof.
intros Kt Ks Kn Kc Off Different Range Width Large Small Rest s t tab heap ret Code T Loc N Hp Below Limit E.
destruct(Yabw key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small(conj Code(conj T(conj Loc(conj N(conj Hp(conj Below Limit))))))E)as(next&w&fin& (Cw&Tw&Locw&Nw&Hw&Low&Lim) &Space&Slot&Keep&End&Result).
pose proof(Rest w fin tab next ret Cw Tw Locw Nw Hw Low Lim End)as Last.
unfold Yabt in*;unfold Yl in*;rewrite<-Result.
rewrite Last;destruct(field=?80);[reflexivity|apply Keep;assumption].
Qed.
Lemma Yaby {F} cap stride field:field<>16 ->field<88 -> @Yabu F field cap stride YaaO.
Proof.
intros Diff Range s t tab heap ret _ T _ N _ _ _ E.
destruct(Yc4 _ _ _ _ _ _ E)as(u&First&Tail).
destruct(Yvb _ _ _ _ First)as(v&V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(Ye9 16))as[[[w]| | ]|];try discriminate V;injection V as<-;eauto. }
destruct Word as(w& ->).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _(n2w 16)T)V First)as(_&_&Other1).
destruct(Ybr _ _ _ _ First)as(Lu&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(Yc4 _ _ _ _ _ _ Tail)as(z&Put&Ret).
destruct(YbT _ _ _(Var Local(strlit "ncap"))_ _(Ybj _ _ _(n2w 80)Tu)Nu Put)as(_&Stored&Other2).
unfold Yabt,Yl;rewrite(Yqg _ _ _ Ret);cbn[memory empty_locals set_locals].
destruct(N.eqb_spec field 80)as[->|D];[exact Stored|rewrite Other2,Other1;[reflexivity| |];intro Eq;apply YdI in Eq;try reflexivity;try(change(field<18446744073709551616);lia);lia].
Qed.
Definition YjV cap stride:=forall d,d=stride \/d=32 \/d=8 -> (2*cap+1)*d<dimword 64.
Theorem Yabz {F} (s t:state 64 F)tab heap cap stride field ret: (field=0 \/field=8 \/field=64 \/field=72 \/field=80) ->code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->Yabt s t tab cap field.
Proof.
intros Field Code T Hp Low Lim D C Ds S Fits Large E.
assert(Post:@Yabu F field cap stride YSU).
{ unfold YSU;apply(Yabx _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(Yabx _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(Yabx _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply Yaby;lia. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(YdB _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(YdB pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(Post st last tab heap ret);try exact Code;try exact Hp;try assumption end;unfold YyP,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QpR.
