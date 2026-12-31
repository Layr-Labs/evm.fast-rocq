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
Module QAK.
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
Import QT QU QN Qbb QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqB Qbb Qap QaA Qb5 Qr7 Qib QZ QbY Qbe QlH Qq5 Qmz QQ QhT.
Definition YaZD:=match Yh guestFn_htab_new_leaf with|DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition Y3B:=Dec(strlit "klen")One(YeX 0) (Dec(strlit "stride")One(YeX 8) (Seq YaZB YaZD)).
Lemma Y5y:Yh guestFn_htab_new_leaf=DecCall(strlit "n")One(strlit "htab_new_node") [Var Local(strlit "t")]Y3B.
Proof. reflexivity. Qed.
Example leaf_stores_quote:Ydr Yvu YaZD=Some 69.
Proof. vm_compute;reflexivity. Qed.
Definition Yt6 size:=size/8+size mod 8.
Lemma YaZE {F} (s:state 64 F)tab size:mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 0)%w ->Yj s tab 0=panSem.Word(n2w size) ->size+32<dimword 64 ->Qb5.Ybr s Y3B(129+96*Yt6 size).
Proof.
intros Map T Dom Cell Fit r t k E Good W.
replace(129+96*Yt6 size)with((1+operand_steps(YeX 0))+((1+operand_steps(YeX 8))+(1+((49+96*Yt6 size)+69))))by(change(5+(5+(1+(49+96*Yt6 size+69)))=129+96*Yt6 size);lia).
eapply YpU;[|exact E|exact Good|exact W].
intros len Read;rewrite(Ydv _ _ _ _ T Dom Cell)in Read;injection Read as<-.
intros u o h U Ok H;eapply YpU;[|exact U|exact Ok|exact H].
intros stride _ u2 o2 h2 E2 Ok2 W2;eapply(YGP YaZB YaZD(49+96*Yt6 size)69(set_var(strlit "stride")stride(set_var(strlit "klen") (ValWord(n2w size))s)));[exact Map| |exact(YeF Yvu Yzf _ _ leaf_stores_quote)|exact E2|exact Ok2|exact W2].
set(st:=set_var(strlit "stride")stride(set_var(strlit "klen") (ValWord(n2w size))s)).
assert(L:Ya st(strlit "klen") (n2w size))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
replace(49+96*Yt6 size)with(11+(38+96*Yt6 size))by lia.
exact(YaZA st Y1u(Var Local(strlit "key")) (Var Local(strlit "klen"))size(proj1 Map)L Fit).
Qed.
Lemma YaZF {F} key sh f es q(s t:state 64 F)out k:evaluate(DecCall key sh f es q,s)=(Some(panSem.Return out),t) ->source_work YF(DecCall key sh f es q)s=Some k ->exists vs b ls rt val z u j h,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ source_work YF b(set_locals ls(dec_clock s))=Some j/\ let cont:=set_var key val(set_locals(locals s)z)in evaluate(q,cont)=(Some(panSem.Return out),u) /\ source_work YF q cont=Some h/\ k=YF(DecCall key sh f es q)+(j+h).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(b,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(cont:=st)in*end.
destruct(evaluate(q,cont))as[o u]eqn:Q;injection E as ->_.
destruct(YaD YF b entry)as(j&J);rewrite J in W.
destruct(YaD YF q cont)as(h&H);rewrite H in W;injection W as<-.
do 9 eexists;repeat split;eassumption||reflexivity.
Qed.
Import Qa6.
Definition YE2 {F} (s:state 64 F)tab next cap:=forall off w,(off,w)=(72,n2w 0) \/ (off,w)=(64,next) \/ (off,w)=(80,cap) ->memaddrs s(tab+n2w off)%w/\ Yj s tab off=panSem.Word w.
End QAK.
Module Qdg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT Qa1 Q7e Qr7 Qbc QhS Qib QZ QdA QaA QbY Qmz Qb5 Qpt.
Open Scope N_scope.
Definition Yej {F} (s:state 64 F)tab:=Yj s tab 56=panSem.Word(n2w 0).
Lemma YaZG {F} (s:state 64 F)tab v:Ya s(strlit "t")tab ->Yej s tab ->eval s(YeX 56)=Some v ->v=ValWord(n2w 0).
Proof.
intros T Root E;unfold YeX in E;cbn[eval]in E;rewrite(Ybh _ _ _ _ T)in E.
cbn[ValWord mem_load mem_load_f is_wf_shape]in E;destruct(classical_dec _)in E;try discriminate E.
unfold Yej,Yj in Root;rewrite Root in E;now injection E.
Qed.
Lemma YaZH {F} (s:state 64 F) :Ya s(strlit "n") (n2w 0) ->eval s(YCO(strlit "n"))=Some(ValWord(n2w 0)).
Proof. intro N;cbn[YCO eval];rewrite N;reflexivity. Qed.
Lemma YaZI {F} (s t:state 64 F)tab out:Ya s(strlit "t")tab ->Yej s tab ->evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return out),t) ->out=ValWord(n2w 0).
Proof.
intros T Root E;destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&_u&_&U& ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(nodes&_v&_&V& ->).
set(pre:=set_var(strlit "nodes")nodes(set_var(strlit "keybits")bits s))in*.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|apply Yat;[discriminate|exact T]]).
destruct(returned_decl _ _ _ _ _ _ _ V)as(root&z&Read&Body& ->).
pose proof(YaZG pre tab root Tp Root Read)as ->.
set(entry:=set_var(strlit "n") (ValWord(n2w 0))pre)in*.
assert(N:Ya entry(strlit "n") (n2w 0))by apply YaT.
change(evaluate(Seq YBx(panLang.Return(Var Local(strlit "n"))),entry)=(Some(panSem.Return out),z))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;assert(Off:evaluate(YBx,entry)=(None,entry))by exact(YaGi _ leaf_body entry(YaZH _ N));rewrite fix_clock_evaluate,Off,(evaluate_eqn(panLang.Return _))in Body.
cbn[evaluate_body eval]in Body;rewrite N in Body;destruct(_<=?_)in Body;[now injection Body|discriminate Body].
Qed.
Lemma YaZJ {F} (s:state 64 F)tab:Ya s(strlit "t")tab ->Yej s tab ->Qb5.Ybr s(Yh guestFn_htab_find_leaf)24.
Proof.
intros T Root r t k Run Good Work.
eapply(YpU(strlit "keybits")One YaYg _ s t r k 17);[|exact Run|exact Good|exact Work].
intros bits _ u o h U Ok H;set(one:=set_var(strlit "keybits")bits s)in*.
eapply(YpU(strlit "nodes")One(YeX 40)_ one u o h 12);[|exact U|exact Ok|exact H].
intros nodes _ v p j V Nt J;set(two:=set_var(strlit "nodes")nodes one)in*.
assert(Tp:Ya two(strlit "t")tab)by(apply Yat;[discriminate|apply Yat;[discriminate|exact T]]).
eapply(YpU(strlit "n")One(YeX 56)_ two v p j 7);[|exact V|exact Nt|exact J].
intros root Read z o0 q Z G W;pose proof(YaZG two tab root Tp Root Read)as ->.
set(entry:=set_var(strlit "n") (ValWord(n2w 0))two)in*.
refine((YrZ entry YBx(panLang.Return(Var Local(strlit "n")))4 2 _ _)o0 z q Z G W).
- intros res fin h0 _ _ Work0;rewrite YaW in Work0;cbn[YBx work_layer]in Work0;unfold QaR.Yan in Work0;assert(N:Ya entry(strlit "n") (n2w 0))by apply YaT;rewrite(YaZH entry N)in Work0;now injection Work0 as<-.
- intros mid _ res fin h0 _ _ Work0;rewrite YaW in Work0;now injection Work0 as<-.
Qed.
End Qdg.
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
Import QT QU Qam QeU QhR QaH QaM QZ.
Open Scope N_scope.
Import QhS Qad Qax QN Qa6 QeL.
Local Opaque evaluate Yi.
Definition Yn {F} (s:state 64 F)p:=FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p).
Lemma YaZK {F} k e q(s t:state 64 F)p bytes ret:code s=Yi ->Yn s p ->w2n p<=w2n Yy ->eval s e=Some(ValWord bytes) ->evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)next,locals entry=locals s|+ (k,ValWord p) /\ memory entry=memory s/\ code entry=Yi/\ Yn entry next/\ w2n p+w2n bytes<=w2n next/\ w2n next<=w2n Yy/\ evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t.
Proof.
intros C Hp Fit V E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&final&A&L&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z bytes val C ltac:(reflexivity)Alloc)as(base&Start&Room&Lim& -> &Mem&G)end.
change(Yn s base)in Start;unfold Yn in Start,Hp;rewrite Hp in Start;injection Start as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yac p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Definition YaZL d:exp 64:=Panop Mul[Op Add[Var Local(strlit "ncap");Const(n2w 1)];Const(n2w d)].
Lemma YaZM {F} (s:state 64 F)cap d:Ya s(strlit "ncap") (n2w cap) ->eval s(YaZL d)=Some(ValWord(n2w((cap+1)*d))).
Proof.
intro C;cbn[YaZL eval extra.OPT_MMAP];rewrite C.
change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*n2w d)%w)=Some(ValWord(n2w((cap+1)*d))));rewrite(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Definition YaZN:=DecCall(strlit "nodes")One(strlit "alloc") [YaZL 32] (Seq(write_field 40(Var Local(strlit "nodes"))) (YaYv(strlit "alloc"))).
Definition YaZO:=Seq(write_field 48(Var Local(strlit "order")))YaYt.
Definition YaZP order cap:YaAT:=(48,order)::YaYs cap.
Lemma YaZQ {F} (s:state 64 F)tab order cap:Ya s(strlit "t")tab ->Ya s(strlit "order")order ->Ya s(strlit "ncap")cap ->store_trace s tab(ValWord tab) (YaZP order cap)YaZO.
Proof.
intros T O C;split;[|exact(YaYw _ _ _ T C)].
intros u L;split;[apply Ybh|];unfold Ya in*;cbn[eval];rewrite L;assumption.
Qed.
Definition YmQ(tab nodes order:word 64)cap:=w2n tab+88<=w2n nodes/\ w2n nodes+(cap+1)*32<=w2n order/\ w2n order+(cap+1)*8<=w2n Yy.
Theorem YaZR {F} (s t:state 64 F)tab nodes cap ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "ncap") (n2w cap) ->Yn s nodes ->w2n tab+88<=w2n nodes ->w2n nodes<=w2n Yy -> (cap+1)*32<dimword 64 ->evaluate(YaZN,s)=(Some(panSem.Return ret),t) ->exists order,ret=ValWord tab/\ YmQ tab nodes order cap/\ Yj t tab 40=panSem.Word nodes/\ Yj t tab 48=panSem.Word order/\ Yj t tab 56=panSem.Word(n2w 0) /\ Yj t tab 64=panSem.Word(n2w 1) /\ Yj t tab 72=panSem.Word(n2w 0) /\ Yj t tab 80=panSem.Word(n2w cap) /\ (forall off,off<40 ->Yj t tab off=Yj s tab off).
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct(YaZK _ _ _ _ _ _ _ _ C Hp Fit(YaZM _ _ 32 Cap)E)as(u&final&order&Lu&Mu&Cu&Ou&Room&Limit&Run&Out).
assert(Tu:Ya u(strlit "t")tab/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as(Tu&Nu&Capu).
destruct(YcY _ _ _ _ _ _ Run)as(v&Put&Tail).
destruct(YbS _ _ _(Var Local(strlit "nodes"))_ _(Ybh u _ _(n2w 40)Tu)Nu Put)as(_&Node&Other).
destruct(Ybl _ _ _ _ Put)as[Lv Gv].
assert(Ov:Yn v order)by(unfold Yn;rewrite Gv;exact Ou).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cu).
assert(Kv:Ya v(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lv;exact Capu).
destruct(YaZK _ _ _ _ _ _ _ _ Cv Ov Limit(YaZM v cap 8 Kv)Tail)as(w&z&stop&Lw&Mw&_&_&OrdRoom&End&Init&Mfinal).
assert(W:Ya w(strlit "t")tab/\ Ya w(strlit "order")order/\ Ya w(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as(Tw&Ow&Kw).
destruct(YaAU w w z _ _ _ YaZO ret eq_refl(YaZQ _ _ _ _ Tw Ow Kw)Init)as(-> &_&Writes).
rewrite !w2n_n2w,N.mod_small in Room by exact Counts;rewrite w2n_n2w,N.mod_small in OrdRoom by lia.
exists order;split;[reflexivity|split;[unfold YmQ;lia|]].
assert(Read:forall off,off<dimword 64 ->Yj t tab off=offset_value(YaZP order(n2w cap))off(Yj v tab off)).
{ intros off Bound;unfold Yj;rewrite<-Out,<-Mfinal,Writes,YVJ;[rewrite Mw;reflexivity|exact Bound|repeat constructor]. }
repeat split.
- rewrite Read by reflexivity;exact Node.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- intros off Small;rewrite Read by(change(off<18446744073709551616);lia).
cbn[YaZP YaYs offset_value];unfold Yj;rewrite Other.
+rewrite Mu;repeat match goal with|-context[if ?i=? ?j then _ else _]=>destruct(N.eqb_spec i j);[lia|]end;reflexivity.
+intro Eq;apply Ydy in Eq;[lia|change(off<18446744073709551616);lia|reflexivity].
Qed.
Lemma YaZS tab nodes order cap idx pos:YmQ tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->let tag:=YbZ nodes idx(n2w 24)in let ordinal:=YfO order pos in(tab+n2w 48)%w<>tag/\ tag<>ordinal/\ tag<>(tab+n2w 24)%w/\ ordinal<>(tab+n2w 24)%w/\ tag<>(tab+n2w 56)%w.
Proof.
intros(Header&Nodes&Order)Ix Pos tag ordinal.
change(w2n Yy)with 2952790016 in Order.
assert(NF:w2n tag=w2n nodes+w2n idx*32+24).
{ apply(Yr4 nodes idx(n2w 24)cap);[change(w2n nodes+(cap+1)*32<=18446744073709551616);lia|exact Ix|reflexivity]. }
assert(OF:w2n ordinal=w2n order+w2n pos*8).
{ unfold ordinal,YfO,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
assert(Field:forall off,off<88 ->w2n(tab+n2w off)%w=w2n tab+off).
{ intros off Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
repeat split;intro Eq;apply(f_equal w2n)in Eq;rewrite ?Field in Eq by reflexivity;lia.
Qed.
Corollary YaZT {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret:YmQ tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->memaddrs s(tab+n2w 48)%w ->Yj s tab 48=panSem.Word order ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\ Ylx t nodes idx 24(bytes*n2w 8)%w/\ memory t(YfO order pos)=panSem.Word idx/\ Yj t tab 24=panSem.Word(pos+n2w 1)%w.
Proof.
intros R I P T B Id K Ps D O E;destruct(YaZS _ _ _ _ _ _ R I P)as(A&G&H&L&_).
exact(YaYp _ _ _ _ _ _ _ _ _ T B Id K Ps D O A G H L E).
Qed.
End Qae.
Module QzF.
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
Import QT QU Qam QaH QaM QZ.
Open Scope N_scope.
Import QhS Qad QN Qa6.
Local Opaque evaluate Yi.
Import Qae.
Fixpoint YaZU(fs:list(N*exp 64)) (q:prog 64):=match fs with| []=>q| (off,e)::tail=>Seq(write_field off e)(YaZU tail q)end.
Fixpoint header_values {F} (s:state 64 F) (fs:list(N*exp 64)) (ws:YaAT):Prop:=match fs,ws with| [],[]=>True| (off,e)::tail,(j,w)::rest=>off=j/\ (forall u:state 64 F,locals u=locals s ->eval u e=Some(ValWord w)) /\ header_values s tail rest|_,_=>False end.
Lemma YaZV {F} (orig:state 64 F)tab fs ws tail:header_values orig fs ws ->forall(s t:state 64 F)ret,locals s=locals orig ->Ya orig(strlit "t")tab ->evaluate(YaZU fs tail,s)=(Some(panSem.Return ret),t) ->exists u,locals u=locals s/\ globals u=globals s/\ code u=code s/\ (forall a,memory u a=written_value tab ws a(memory s a)) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert ws;induction fs as[|[off e]fs IH];intros ws Check s t ret L T E;destruct ws as[|[j w]ws];try contradiction.
- exists s;repeat split;assumption||reflexivity.
- destruct Check as(<- &W&More);destruct(YcY _ _ _ _ _ _ E)as(u&Put&Run).
assert(Ts:Ya s(strlit "t")tab)by(unfold Ya;rewrite L;exact T).
destruct(YbS _ _ _ _ _ _(Ybh s _ _(n2w off)Ts) (W s L)Put)as(_&New&Old).
destruct(Ybl _ _ _ _ Put)as(Lu&Gu).
destruct(IH _ More u t ret(eq_trans Lu L)T Run)as(v&Lv&Gv&Cv&Mem&End).
exists v;split;[congruence|split;[congruence|split;[exact(eq_trans Cv(evaluate_code_invariant _ _ _ _ Put))|split;[|exact End]]]].
intro a;rewrite Mem;cbn[written_value];destruct(decide _)as[->|D];[rewrite New|rewrite Old by exact D];reflexivity.
Qed.
Definition YaZW:list(N*exp 64):=[(0,Var Local(strlit "key_len"));(8,Var Local(strlit "stride"));(16,Var Local(strlit "cap"));(24,Const(n2w 0))].
Definition YaZX:exp 64:=Panop Mul[Op Add[Var Local(strlit "ncap");Const(n2w 1)];Var Local(strlit "stride")].
Definition YaZY:=DecCall(strlit "keys")One(strlit "alloc") [YaZX] (Seq(write_field 32(Var Local(strlit "keys")))YaZN).
Definition YaZZ:=YaZU YaZW YaZY.
Definition YaZa len stride cap:YaAT:=[(0,len);(8,stride);(16,cap);(24,n2w 0)].
Definition YaZb {F} (t:state 64 F)tab(nodes:word 64)cap:=exists keys stride,Yj t tab 8=panSem.Word stride/\ Yj t tab 32=panSem.Word keys/\ w2n tab+88<=w2n keys/\ w2n keys+w2n(n2w(cap+1)*stride)%w<=w2n nodes.
Definition YaZc {F} (t:state 64 F)tab len cap:=exists nodes order,YmQ tab nodes order cap/\ Yj t tab 0=panSem.Word len/\ Yj t tab 24=panSem.Word(n2w 0) /\ Yj t tab 40=panSem.Word nodes/\ Yj t tab 48=panSem.Word order/\ Yj t tab 56=panSem.Word(n2w 0) /\ Yj t tab 64=panSem.Word(n2w 1) /\ Yj t tab 72=panSem.Word(n2w 0) /\ Yj t tab 80=panSem.Word(n2w cap) /\ YaZb t tab nodes cap.
Theorem YaZd {F} (s t:state 64 F)tab keys len stride raw cap ret:code s=Yi ->Yn s keys ->w2n tab+88<=w2n keys ->w2n keys<=w2n Yy ->Ya s(strlit "t")tab ->Ya s(strlit "key_len")len ->Ya s(strlit "stride")stride ->Ya s(strlit "cap")raw ->Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->evaluate(YaZZ,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\ YaZc t tab len cap.
Proof.
intros C Hp HFit Fit T L S R K Small Run.
assert(Values:header_values s YaZW(YaZa len stride raw)).
{ unfold YaZW,YaZa;cbn[header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption||reflexivity. }
destruct(YaZV s tab _ _ _ Values s t ret eq_refl T Run)as(u&Lu&Gu&Cu&Init&KeyRun).
assert(bytes:eval u YaZX=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[YaZX eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yn u keys)by(unfold Yn;rewrite Gu;exact Hp).
destruct(YaZK _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)as(v&last&nodes&Lv&Mv&Cv&Nv&KeyRoom&NodeFit&Stores&End).
assert(Tv:Ya v(strlit "t")tab/\ Ya v(strlit "keys")keys/\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv&Key&Kv);destruct(YcY _ _ _ _ _ _ Stores)as(z&Put&Tail).
destruct(YbS _ _ _(Var Local(strlit "keys"))_ _(Ybh v _ _(n2w 32)Tv)Key Put)as(_&KeySlot&Old).
destruct(Ybl _ _ _ _ Put)as(Lz&Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yn z nodes)by(unfold Yn;rewrite Gz;exact Nv).
destruct(YaZR z last tab nodes cap ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)Tz Kz Nz ltac:(lia)NodeFit Small Tail)as(order& -> &Ranges&No&Or&Root&Next&Free&Capacity&Lower).
split;[reflexivity|exists nodes,order;unfold Yj in*;rewrite<-End;split;[exact Ranges|]].
assert(Keys:YaZb t tab nodes cap).
{ exists keys,stride;unfold Yj;rewrite<-End;split.
- rewrite Lower by reflexivity;rewrite Old,Mv,Init,YVJ;try reflexivity;try solve[repeat constructor];intro Eq;apply Ydy in Eq;try reflexivity;discriminate.
- split;[rewrite Lower by reflexivity;exact KeySlot|auto]. }
repeat split;try assumption;rewrite Lower by reflexivity;rewrite Old,Mv,Init,YVJ;try reflexivity;try solve[repeat constructor];intro Eq;apply Ydy in Eq;try reflexivity;discriminate.
Qed.
End QzF.
Module Qa2w.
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
Import Qe3.
Open Scope N_scope.
Import QU.
Import QT.
Import string.
Import Ast.
Definition ci:=strlit "i".
Definition cn:=strlit "n".
Definition YaZe:=match Yh guestFn_memeq with|Dec _ _ _(Seq(If g(Seq a(Seq b(Seq c(Seq(While _ wide) (While _ word)))))_) (Seq(While _ bytes) (Seq(While _ last) (panLang.Return r)))) => (Build_scan_parts g wide word bytes last r,(a,b,c)) |_=>(Build_scan_parts(Const(n2w 0))panLang.Skip panLang.Skip panLang.Skip panLang.Skip(Const(n2w 0)),(panLang.Skip,panLang.Skip,panLang.Skip))end.
Definition YaZf:=let parts:=fst YaZe in let '(a,b,c):=snd YaZe in Dec ci One(Const(n2w 0)) (Seq(If(alignment_test parts) (Seq a(Seq b(Seq c(Seq(chunk ci cn 32(wide_block parts)) (chunk ci cn 8(word_block parts))))))panLang.Skip) (scan_suffix ci cn parts)).
Lemma YaZg:YaZf=Yh guestFn_memeq. Proof. reflexivity. Qed.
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
Definition YaZh d body:=counter_effect ci body=Some d/\ counter_effect cn body=Some 0/\ source_cost body=Some 0/\ break_free body=true.
Lemma YaZi {F} x size d full body:x<=size ->0<d ->size+d<dimword 64 -> (full=false ->d=1) ->YaZh d body -> @segment F ci cn size x(While(chunk_guard ci cn d full)body) (chunk_count x size d) (YBP x size d).
Proof.
intros Le D Fit Unit(I&N&Free&B)s Cur;apply(Ya0U ci cn body d full size D Fit Unit I N Free(break_free_sound _ B)x s Le Cur).
Qed.
Lemma YaZj {F} size x p:counter_effect ci p=Some 0 ->counter_effect cn p=Some 0 ->source_cost p=Some 0 -> @segment F ci cn size x p 0 x.
Proof.
intros I N Z s[Ix Len];pose proof(YpR _ _ _ I s _ Ix)as J;pose proof(YpR _ _ _ N s _ Len)as L;pose proof(YE1 _ _ Z s)as K;destruct(evaluate(p,s))as[res u];split;[exact K|intros ->;cbn[Yvs]in J,L;rewrite(proj1 WORD_ADD_0)in J,L;split;assumption].
Qed.
Definition YSh:=fst YaZe.
Definition cmp20:=fst(fst(snd YaZe)).
Definition cmp32:=snd(fst(snd YaZe)).
Definition cmp52:=snd(snd YaZe).
Lemma YaZk:YaZh 32(wide_block YSh) /\ YaZh 8(word_block YSh) /\ YaZh 8(byte_block YSh) /\ YaZh 1(last_byte YSh).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YaZl {F} (s:state 64 F)size:Ya s cn(n2w size) ->size+32<dimword 64 ->clock s<=size/8+size mod 8+clock(snd(evaluate(Yh guestFn_memeq,s))).
Proof.
intros Nw Fit;rewrite<-Ya0g.
destruct YaZk as(Wide&Word&Byte&Last).
set(y:=YBP 0 size 32);set(z:=YBP y size 8).
assert(Y:y<=size)by(apply Ya0X;lia).
assert(Z:z<=size)by(apply Ya0X;lia).
assert(Suffix:forall x,x<=size -> @segment F ci cn size x(scan_suffix ci cn YSh) (Ya0a x size)size).
{ intros x Le;unfold scan_suffix,Ya0a,chunk;eapply Ya0W;[apply YaZi;[assumption|lia|lia|discriminate|exact Byte]|].
rewrite<- (N.add_0_r(chunk_count(YBP x size 8)size 1))at 1;eapply Ya0W.
- apply YaZi;[apply Ya0X|..];lia||assumption.
- intros st C;rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _);[destruct(_<=?_)|];cbn[clock empty_locals set_locals];split;[lia|discriminate|lia|discriminate|lia|discriminate]. }
set(blocks:=Seq(chunk ci cn 32(wide_block YSh)) (chunk ci cn 8(word_block YSh))).
assert(Aligned:@segment F ci cn size 0 blocks(chunk_count 0 size 32+chunk_count y size 8)z).
{ unfold blocks,chunk;eapply Ya0W;apply YaZi;try assumption;lia||discriminate. }
set(pre:=Seq cmp20(Seq cmp32(Seq cmp52 blocks))).
assert(Prefix:@segment F ci cn size 0 pre(chunk_count 0 size 32+chunk_count y size 8)z).
{ unfold pre;do 3(apply(Ya0W ci cn size 0 _ 0 0);[apply YaZj;reflexivity|]);exact Aligned. }
set(main:=Seq(If(alignment_test YSh)pre panLang.Skip) (scan_suffix ci cn YSh)).
assert(Checked:@segment F ci cn size 0 main(scan_cost size)size).
{ unfold main,scan_cost;fold y z;apply Ya0c.
- eapply Ya0W;[exact Prefix|apply Suffix,Z].
- intro st;intro Cur;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);exact(Suffix 0(N.le_0_l _)st Cur). }
change(clock s<=scan_cost size+clock(snd(evaluate(Dec ci One(Const(n2w 0))main,s)))).
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(bool_decide _);[|cbn[snd];lia].
set(entry:=set_locals _ s);assert(C:cursor entry ci cn 0 size).
{ unfold cursor,entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact Nw]. }
specialize(Checked entry C);destruct(evaluate(main,entry))as[r t];exact(proj1 Checked).
Qed.
End Qa2w.
Module Qa2x.
Import Base.
Import words.
Import panSem.
Import QT QU Qa2w QkF Qap QaA.
Import Ast.
Open Scope N_scope.
Definition YXT size:=match loop_prices YF(Yh guestFn_memeq)with|Some(base,rate)=>Some(base+rate*(size/8+size mod 8)) |None=>None end.
Lemma YaZm {F} (s:state 64 F)size price k:YXT size=Some price ->Ya s cn(n2w size) ->size+32<dimword 64 ->source_work YF(Yh guestFn_memeq)s=Some k ->k<=price.
Proof.
unfold YXT;destruct(loop_prices _ _)as[[base rate]|]eqn:Quote;[|discriminate].
intros[= <-]N Fit Work;pose proof(YaEC _ _ _ _ s k Quote Work)as Bound.
pose proof(YaZl s size N Fit);nia.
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
Import Qe3.
Open Scope N_scope.
Import QU.
Import QT.
Import string.
Import Ast.
Import Qa2w Qa2x Qap QkF QaA QbY.
Import panProps.
Definition YaZn:=match Yh guestFn_htab_del with|Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(Dec _ _ _ q))))=>q|_=>panLang.Skip end.
Definition YaZo:=match YaZn with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YaZp:=match YaZn with DecCall _ _ _ es _=>es|_=>[]end.
Definition YaZq size:=match YXT size,loop_prices YF YaZo with|Some c,Some(b,0)=>Some(YF YaZn+(c+b)) |_,_=>None end.
Definition YaZr {F} (s:state 64 F):=FLOOKUP(code s) (strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)).
Lemma YaZs {F} (s:state 64 F)size price k:YaZr s ->Ya s(strlit "klen") (n2w size) ->size+32<dimword 64 ->YaZq size=Some price ->source_work YF YaZn s=Some k ->k<=price.
Proof.
intros Fn Len Fit;unfold YaZq.
destruct(YXT size)as[cp|]eqn:CP;[|discriminate].
destruct(loop_prices YF YaZo)as[[base rate]|]eqn:Q;[|discriminate].
destruct rate;[|discriminate];intros[= <-]W.
change YaZn with(DecCall(strlit "eq")One(strlit "memeq")YaZp YaZo)in W.
change(YF YaZn)with(YF(DecCall(strlit "eq")One(strlit "memeq")YaZp YaZo)).
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in W;[|injection W as<-;change(YF YaZn<=YF YaZn+(cp+base));lia].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in W;[|injection W as<-;change(YF YaZn<=YF YaZn+(cp+base));lia].
unfold lookup_code in L;unfold YaZr in Fn;rewrite Fn in L.
cbv beta iota zeta delta[YaZp YaZn Yh guestFn_htab_del body]in A.
cbn[extra.OPT_MMAP]in A.
repeat match type of A with context[eval s ?e] =>first[change(eval s e)with(FLOOKUP(locals s)(strlit "klen"))in A;rewrite Len in A|destruct(eval s e)eqn:? in A;try discriminate A]end.
injection A as<-;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
destruct(clock s=?0)in W;[injection W as<-;change(YF YaZn<=YF YaZn+(cp+base));lia|].
lazymatch type of W with context[evaluate(?p,?st)]=>set(entry:=st)in*;destruct(evaluate(p,entry))as[res u]eqn:Run in W end.
lazymatch type of W with context[source_work _ ?p entry]=>change p with(Yh guestFn_memeq)in W end.
destruct(YaD YF(Yh guestFn_memeq)entry)as[h H];rewrite H in W.
assert(Arg:Ya entry cn(n2w size))by reflexivity.
pose proof(YaZm entry size cp h CP Arg Fit H)as Bound.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;change(YF YaZn+(h+0)<=YF YaZn+(cp+base));lia].
destruct(_&&_)%bool in W;[|injection W as<-;change(YF YaZn+(h+0)<=YF YaZn+(cp+base));lia].
lazymatch type of W with context[source_work _ YaZo ?st]=>destruct(YaD YF YaZo st)as[j J];rewrite J in W;pose proof(YaEC _ _ _ _ st j Q J)as Tail end.
injection W as<-;change(YF YaZn+(h+j)<=YF YaZn+(cp+base));lia.
Qed.
End Qa2y.
Module Qa2z.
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
Import Qe3.
Open Scope N_scope.
Import QU.
Import QT.
Import string.
Import Ast.
Import Qap QaA QbY.
Import panProps.
Import Qa2y.
Definition YaZt n:exp 64:=panLang.Load One(increment(strlit "t") (n2w n)).
Definition no_leaf:exp 64:=Cmp Equal(Var Local(strlit "leaf")) (Const(n2w 0)).
Definition YaZu:=If no_leaf(panLang.Return(Const(n2w 0)))panLang.Skip.
Definition after_lookup:=Seq YaZu(Dec(strlit "keys")One(YaZt 32)YaZn).
Definition YaZv:=DecCall(strlit "leaf")One(strlit "htab_find_leaf") [Var Local(strlit "t");Var Local(strlit "key")]after_lookup.
Lemma deletion_shape:Yh guestFn_htab_del=Dec(strlit "klen")One(YaZt 0) (Dec(strlit "stride")One(YaZt 8)YaZv).
Proof. reflexivity. Qed.
Lemma YaZw {F} (s:state 64 F)size price k:YaZr s ->Ya s(strlit "klen") (n2w size) ->size+32<dimword 64 ->YaZq size=Some price ->source_work YF after_lookup s=Some k ->k<=11+price.
Proof.
intros Fn Len Fit Quote W;rewrite YaW in W;unfold after_lookup in W;cbn[work_layer]in W.
rewrite(evaluate_eqn YaZu)in W;cbn[YaZu evaluate_body]in W.
destruct(eval s no_leaf)as[[[w]|fs|nm fs]|]eqn:G in W;cbn[YaZu work_layer]in W;rewrite ?G in W;try(injection W as<-;change(5<=11+price);lia).
destruct(negb _)in W.
- rewrite(evaluate_eqn(panLang.Return _))in W;cbn[evaluate_body eval]in W;destruct(_<=?_)in W;injection W as<-;change(7<=11+price);lia.
- rewrite(evaluate_eqn panLang.Skip)in W;cbn[evaluate_body]in W.
destruct(eval s(YaZt 32))as[v|]eqn:V in W;[destruct(bool_decide _)in W|];try(injection W as<-;change(11<=11+price);lia).
set(entry:=set_var(strlit "keys")v s).
assert(Le:Ya entry(strlit "klen") (n2w size))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(YaD YF YaZn entry)as[h H].
pose proof(YaZs entry size price h Fn Le Fit Quote H)as Bound.
rewrite YaW in H;fold entry in W.
change(work_layer YF(source_work YF)YaZn(set_locals(locals s|+ (strlit "keys",v))s))with(work_layer YF(source_work YF)YaZn entry)in W.
rewrite H in W;injection W as<-;change(1+(5+(5+h))<=11+price);lia.
Qed.
Definition YaZx {F} (s:state 64 F):=FLOOKUP(code s) (strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)).
Definition YaZy {F} (s:state 64 F)tab price:=forall ls,let entry:=set_locals ls(dec_clock s)in Ya entry(strlit "t")tab ->forall r u h,evaluate(Yh guestFn_htab_find_leaf,entry)=(r,u) ->r<>Some TimeOut ->source_work YF(Yh guestFn_htab_find_leaf)entry=Some h ->h<=price.
Lemma YaZz {F} (s:state 64 F)tab size price leaf_price r t k:YaZr s ->YaZx s ->Ya s(strlit "t")tab ->Ya s(strlit "klen") (n2w size) ->size+32<dimword 64 ->YaZq size=Some price ->YaZy s tab leaf_price ->evaluate(YaZv,s)=(r,t) ->r<>Some TimeOut ->source_work YF YaZv s=Some k ->k<=3+(leaf_price+(11+price)).
Proof.
intros Fn Lfn T K Fit Quote Paid E Good W;unfold YaZv in E,W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
cbn[extra.OPT_MMAP eval]in W,E;rewrite T in W,E;destruct(FLOOKUP(locals s) (strlit "key"))as[key|]eqn:Key;[|injection W as<-;change(3<=3+(leaf_price+(11+price)));lia].
cbn[option.OPTION_BIND Basics.compose]in W,E;unfold lookup_code in W,E;unfold YaZx in Lfn;rewrite Lfn in W,E.
destruct(_&&_)%bool;[|injection W as<-;change(3<=3+(leaf_price+(11+price)));lia].
destruct(clock s=?0);[injection W as<-;change(3<=3+(leaf_price+(11+price)));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?p,?st)]=>set(entry:=st)in*;destruct(evaluate(p,entry))as[out mid]eqn:Run end.
assert(Ok:out<>Some TimeOut)by(intro Eq;subst out;injection E as<- _;contradiction).
destruct(YaD YF(Yh guestFn_htab_find_leaf)entry)as[h H];rewrite H in W.
lazymatch type of Run with evaluate(_,entry)=_=>unfold entry in Run at 1 end.
lazymatch type of Run with evaluate(_,set_locals ?ls _)=_=>pose proof(Paid ls ltac:(reflexivity)out mid h Run Ok H)as Bound end.
destruct out as[out|];[destruct out|];cbn beta iota in W;try(injection W as<-;change(3+(h+0)<=3+(leaf_price+(11+price)));lia).
destruct(_&&_)%bool in W;[|injection W as<-;change(3+(h+0)<=3+(leaf_price+(11+price)));lia].
lazymatch type of W with context[source_work _ after_lookup ?st]=>set(cont:=st)in W end.
assert(Code:YaZr cont).
{ unfold YaZr in*;change(code cont)with(code mid);rewrite(evaluate_code_invariant _ _ _ _ Run);exact Fn. }
assert(Len:Ya cont(strlit "klen") (n2w size))by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(YaD YF after_lookup cont)as[j J];rewrite J in W.
pose proof(YaZw cont size price j Code Len Fit Quote J);injection W as<-;change(3+(h+j)<=3+(leaf_price+(11+price)));lia.
Qed.
Definition Yaa0 lookup size:=option_map(fun c=>5+(5+(3+(lookup+(11+c))))) (YaZq size).
Theorem Yaa1 {F} (s:state 64 F)tab size lookup price r t k:YaZr s ->YaZx s ->Ya s(strlit "t")tab ->eval s(YaZt 0)=Some(ValWord(n2w size)) ->size+32<dimword 64 ->YaZy s tab lookup ->Yaa0 lookup size=Some price ->evaluate(Yh guestFn_htab_del,s)=(r,t) ->r<>Some TimeOut ->source_work YF(Yh guestFn_htab_del)s=Some k ->k<=price.
Proof.
intros Fn Lfn T Size Fit Paid;unfold Yaa0;destruct(YaZq size)as[c|]eqn:Quote;[|discriminate].
intros[= <-]E Good W;rewrite deletion_shape in W,E;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Size in E,W;cbn[ValWord shape_of]in W,E.
rewrite(proj2(bool_decide_spec(One=One))eq_refl)in W,E;cbn iota in W,E.
set(first:=set_var(strlit "klen") (ValWord(n2w size))s).
change(set_locals(locals s|+ (strlit "klen",ValWord(n2w size)))s)with first in E,W.
lazymatch type of E with context[evaluate(?p,first)]=>destruct(evaluate(p,first))as[out u]eqn:Run in E end;injection E as ->_.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval first(YaZt 8))as[stride|]eqn:V;[|injection W as<-;change(10<=5+(5+(3+(lookup+(11+c)))));lia].
destruct(bool_decide _)eqn:Sh in Run;rewrite Sh in W;[|injection W as<-;change(10<=5+(5+(3+(lookup+(11+c)))));lia].
set(entry:=set_var(strlit "stride")stride first).
change(set_locals(locals first|+ (strlit "stride",stride))first)with entry in W,Run.
destruct(evaluate(YaZv,entry))as[res z]eqn:Site in Run;injection Run as ->_.
assert(Te:Ya entry(strlit "t")tab/\ Ya entry(strlit "klen") (n2w size)).
{ unfold entry,first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact T|reflexivity]. }
destruct(YaD YF YaZv entry)as[h H].
pose proof(YaZz entry tab size c lookup r z h Fn Lfn(proj1 Te) (proj2 Te)Fit Quote Paid Site Good H)as Bound.
rewrite YaW in H;rewrite H in W;injection W as<-;change(5+(5+h)<=5+(5+(3+(lookup+(11+c)))));lia.
Qed.
End Qa2z.
Module Qa30.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU QT QZ QQ Qap QaA QhR Qr7 Qa2z Qa2y.
Open Scope N_scope.
Theorem Yaa2 {F} (s:state 64 F)tab size nodes root live tag price r t k:mapped s ->Ya s(strlit "t")tab ->size+32<dimword 64 -> (forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->memaddrs s(tab+n2w off)%w/\ Yj s tab off=panSem.Word w) -> (root<>n2w 0 ->YrH s nodes(n2w size*n2w 8)%w live tag/\ live root) ->Yaa0(YPu root(size*8))size=Some price ->evaluate(Yh guestFn_htab_del,s)=(r,t) ->r<>Some TimeOut ->source_work YF(Yh guestFn_htab_del)s=Some k ->k<=price.
Proof.
intros M T Fit H O Calc E Nt W.
apply(Yaa1 s tab size(YPu root(size*8))price r t k);try assumption.
- unfold YaZr;rewrite(proj1 M);vm_compute;reflexivity.
- unfold YaZx;rewrite(proj1 M);vm_compute;reflexivity.
- destruct(H 0(n2w size)ltac:(auto))as[D V];exact(Ydv _ _ _ _ T D V).
- intros ls entry Te;apply(YaYj entry tab(n2w size)nodes root live tag(size*8));[exact M|exact Te|exact H|exact O|].
rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.
End Qa30.
Module QXR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdP QZ QaH.
Import asm.
Import QaM QlW.
Definition Yaa3 {F} (entry:state 64 F)tab(p:prog 64):=forall(s t:state 64 F),locals s=locals entry ->evaluate(p,s)=(None,t) ->locals t=locals entry/\ Yj t tab 24=Yj s tab 24.
Lemma Yaa4 {F} (entry:state 64 F)tab a b:Yaa3 entry tab a ->Yaa3 entry tab b ->Yaa3 entry tab(Seq a b).
Proof.
intros A B s t L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]u]eqn:R;[discriminate E|].
destruct(A _ _ L R)as[Lu Mu];destruct(B _ _ Lu E)as[Lt Mt];split;congruence.
Qed.
Lemma Yaa5 {F} (entry:state 64 F)tab g a b:Yaa3 entry tab a ->Yaa3 entry tab b ->Yaa3 entry tab(If g a b).
Proof.
intros A B s t L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try discriminate E;destruct(negb _)in E;auto.
Qed.
Lemma Yaa6 {F} (entry:state 64 F)tab off src v: (tab+n2w 24)%w<>(tab+off)%w ->Ya entry(strlit "t")tab ->Ya entry src v ->Yaa3 entry tab(panLang.Store(increment(strlit "t")off) (Var Local src)).
Proof.
intros D T V s t L E;split;[exact(eq_trans(proj1(Ybl _ _ _ _ E))L)|].
assert(Ts:Ya s(strlit "t")tab)by(unfold Ya;rewrite L;exact T).
assert(Vs:eval s(Var Local src)=Some(ValWord v))by(cbn[eval];rewrite L;exact V).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _ _ Ts)Vs E)as(_&_&U);exact(U _ D).
Qed.
End QXR.
Module Qqm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qib.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdP QZ.
Import asm.
Import QlW QQ QaR QfC.
Inductive truncate_reached {F} (start:state 64 F):state 64 F ->Prop:= |truncate_first:truncate_reached start start|truncate_next s u:truncate_reached start s ->Yan YOL s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->truncate_reached start u.
Lemma Yaa7 {F} (s:state 64 F)tab saved current v:Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->memaddrs s(tab+n2w 24)%w ->Yj s tab 24=panSem.Word current ->eval s YOL=Some(ValWord v) ->v<>n2w 0 ->w2n saved<w2n current.
Proof.
intros T N D M G NZ;unfold YOL in G;cbn[eval]in G;rewrite N,(YaXg _ _ _ T D M)in G.
cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n saved) (w2n current));[assumption|injection G as<-;contradiction].
Qed.
Lemma Yaa8 {F} (s t:state 64 F):evaluate(truncate_body,s)<>(Some panSem.Continue,t).
Proof.
intro E;cbv beta iota zeta delta[truncate_body YUL Yh guestFn_htab_truncate body]in E;do 2(rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;try discriminate E;destruct(bool_decide _)in E;try discriminate E;lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[r ?]eqn:R in E end;injection E as ->_;try clear E;rename R into E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)in E;try discriminate E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]in E;try discriminate E;destruct(_=?_)in E;try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z0]in E;try discriminate E;destruct r;try discriminate E;destruct(negb _)in E;discriminate E.
Qed.
Definition Yaa9 excess:=7+(7+5268402250320)*excess.
Definition YaaA {F} (s:state 64 F)tab saved n:=mapped s/\ Ya s(strlit "t")tab/\ Ya s(strlit "n")saved/\ memaddrs s(tab+n2w 24)%w/\ exists current,Yj s tab 24=panSem.Word current/\ n=w2n current-w2n saved.
End Qqm.
Module QWl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab Qib.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdP.
Import asm.
Import QlW QaR QaA QfC QbY Qqm Qmz Qb5 Qpt.
Lemma YaaB {F} (s:state 64 F)loop_price: (forall v,eval s(YeX 8)=Some v ->Qb5.Ybr(set_var(strlit "stride")v s)YUL loop_price) ->Qb5.Ybr s(Yh guestFn_htab_truncate) (5+(1+(loop_price+2))).
Proof.
intros Loop r t k E Good W.
eapply(YpU(strlit "stride")One(YeX 8) (Seq YUL(panLang.Return(panLang.Const(n2w 0))))s t r k(1+(loop_price+2)));[|exact E|exact Good|exact W];intros v V u o h U ok H.
refine((YrZ _ YUL(panLang.Return(panLang.Const(n2w 0)))loop_price 2(Loop v V)_)o u h U ok H).
intros mid _ res finish j _ _ Cost;rewrite YaW in Cost;injection Cost as<-;reflexivity.
Qed.
End QWl.
Module QTD.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU QT QN Qib QZ QQ Qap QaA Qmz Qb5 QhR Qr7 Qa2z Qa2y.
Open Scope N_scope.
Import Qa30 QtH.
Definition YaaC:=match truncate_body with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Definition YaaD:=match truncate_body with Dec _ _ _(Dec _ _ e _)=>e|_=>Const(n2w 0)end.
Definition YaaE:=match truncate_body with Dec _ _ _(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Theorem YaaF {F} (s:state 64 F)tab size nodes root live tag price:mapped s ->Ya s(strlit "t")tab ->size+32<dimword 64 -> (forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->memaddrs s(tab+n2w off)%w/\ Yj s tab off=panSem.Word w) -> (root<>n2w 0 ->YrH s nodes(n2w size*n2w 8)%w live tag/\ live root) ->Yaa0(YPu root(size*8))size=Some price ->Qb5.Ybr s truncate_body(27+price).
Proof.
intros M T Fit H O Calc r t k E Good W.
replace(27+price)with((1+operand_steps YaaC)+((1+operand_steps YaaD)+(YF YaaE+price)))by(change(7+(10+(10+price))=27+price);lia).
eapply(YpU(strlit "pos")One YaaC _ s t r k _);[|exact E|exact Good|exact W].
intros pos _ u o j U ok J;set(first:=set_var(strlit "pos")pos s)in*.
eapply(YpU(strlit "leaf")One YaaD _ first u o j _);[|exact U|exact ok|exact J].
intros leaf _ v res h V nt K;set(second:=set_var(strlit "leaf")leaf first)in*.
refine((YaXC second(strlit "htab_del")_ price _)res v h V nt K).
intros vs pc ls sh Args Lookup.
assert(Ts:Ya second(strlit "t")tab)by(unfold second,first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
cbn[extra.OPT_MMAP]in Args;change(eval second(Var Local(strlit "t"))=Some(ValWord tab))in Ts.
rewrite Ts in Args;cbn[option.OPTION_BIND Basics.compose]in Args.
lazymatch type of Args with context[eval second ?e]=>destruct(eval second e)in Args end;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;change(code second)with(code s)in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
intros rr fin total Run GoodRun Work;lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end;eapply(Yaa2 entry tab size nodes root live tag price rr fin total);[exact M|reflexivity|exact Fit|exact H|exact O|exact Calc|exact Run|exact GoodRun|exact Work].
Qed.
Definition YaaG {F} (s:state 64 F)tab size:=exists nodes root live tag, (forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->memaddrs s(tab+n2w off)%w/\ Yj s tab off=panSem.Word w) /\ (root<>n2w 0 ->YrH s nodes(n2w size*n2w 8)%w live tag/\ live root).
Corollary YaaH {F} (s:state 64 F)tab size price:mapped s ->Ya s(strlit "t")tab ->size+32<dimword 64 ->YaaG s tab size ->Yaa0(YPu(n2w 1) (size*8))size=Some price ->Qb5.Ybr s truncate_body(27+price).
Proof.
intros M T Fit(nodes&root&live&tag&Fields&Tree)Calc r t k E Good W.
unfold Yaa0 in Calc;destruct(YaZq size)as[c|]eqn:C;[|discriminate].
set(actual:=5+(5+(3+(YPu root(size*8)+(11+c))))).
assert(A:Yaa0(YPu root(size*8))size=Some actual)by(unfold Yaa0;rewrite C;reflexivity).
pose proof(YaaF s tab size nodes root live tag actual M T Fit Fields Tree A r t k E Good W)as B.
change(Some(5+(5+(3+(YPu(n2w 1) (size*8)+(11+c)))))=Some price)in Calc;assert(Eq:5+(5+(3+(YPu(n2w 1) (size*8)+(11+c))))=price)by congruence;rewrite<-Eq;unfold actual in B;unfold YPu,YaYh in B|-*;change(bool_decide((n2w 1:word 64)=n2w 0))with false in*;destruct(bool_decide(root=n2w 0));unfold YaYe in*;lia.
Qed.
Import Qqm.
End QTD.
Module QP4.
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
Import QhS Qad QN Qa6.
Local Opaque evaluate Yi.
Import Qae QzF Qgv Qa1.
Theorem YaaI {F} (s t:state 64 F)tab len raw ret:code s=Yi ->Yn s tab ->w2n tab<=w2n Yy ->Ya s(strlit "key_len")len ->Ya s(strlit "cap")raw -> (N.max 2(w2n raw)+1)*32<dimword 64 ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\ YaZc t tab len(N.max 2(w2n raw)).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(YaZK _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)as(entry&final&keys&L&M&Cu&Hu&Room&Limit&Tail&End).
change(w2n tab+88<=w2n keys)in Room.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&V&T& ->).
destruct(Yx1 _ _ _ _ V)as(stride& ->).
destruct(returned_decl _ _ _ _ _ _ _ T)as(v&z&Vc&Guard& ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as<-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")raw)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
change(w2n(n2w 2:word 64))with 2 in Guard.
assert(Result:ret=ValWord tab/\ YaZc z tab len(N.max 2(w2n raw))).
{ destruct(N.ltb_spec(w2n raw)2)as[Low|High]in Guard.
- cbn[negb]in Guard.
rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
eapply(YaZd _ _ tab keys len stride raw);try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(YaZd before _ tab keys len stride raw);try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
destruct Result as(R&nodes&order&Range&A&B&D&Fd&G).
split;[exact R|exists nodes,order;unfold YaZb,Yj in*;rewrite<-End;exact(conj Range(conj A(conj B(conj D(conj Fd G)))))].
Qed.
End QP4.
Module QWG.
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
Import QhS Qad QN Qa6.
Local Opaque evaluate Yi.
Import Qgv.
Import Parameters SourceSemantics.
Import Qaa.
Lemma YaaJ tab:sourceBase<=w2n tab ->w2n tab<=w2n Yy ->w2n tab mod 8=0 ->forall i,i<88 ->i mod 8=0 ->ordinaryDomain(tab+n2w i)%w.
Proof.
intros Low Hi Al i Bound Ia;change(2701131776<=w2n tab)in Low;change(w2n tab<=2952790016)in Hi.
pose proof(Yo tab i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n tab+i-sourceBase)/8);split.
- change((tab+n2w i)%w=(n2w sourceBase+n2w((w2n tab+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(tab+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n tab+i-2701131776)/8<3888119741);lia.
Qed.
End QWG.
Module QxM.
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
Import QT QU Qa1 QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqB Qbb Qap QaA QeL QbY Qbe QlH Qdg Qa6 Qbc.
Lemma YaaK:Ydr Yvu YaYq=Some 8.
Proof. reflexivity. Qed.
Lemma YaaL {F} key sh e q(s t:state 64 F)out k:evaluate(Dec key sh e q,s)=(Some(panSem.Return out),t) ->source_work YF(Dec key sh e q)s=Some k ->exists v u j,eval s e=Some v/\ evaluate(q,set_var key v s)=(Some(panSem.Return out),u) /\ source_work YF q(set_var key v s)=Some j/\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
set(entry:=set_locals _ s)in*;rewrite<-YaW in W.
destruct(YaD YF q entry)as(j&J);rewrite J in W.
destruct(evaluate(q,entry))as[r u]eqn:R;injection E as ->_;injection W as<-.
exists v,u,j;auto.
Qed.
Definition Ynf:exp 64:=Cmp Equal(Var Local(strlit "leaf")) (Const(n2w 0)).
Lemma YaaM {F} (s t:state 64 F):evaluate(Ysx,s)<>(None,t).
Proof.
change(evaluate(DecCall(strlit "nl")One(strlit "htab_new_leaf") [Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YaYq,s)<>(None,t));rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z];[destruct r|];try discriminate;destruct(_&&_)%bool;[|discriminate].
unfold YaYq;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|- context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;[discriminate|].
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];destruct(_<=?_);discriminate.
Qed.
Import Q7e QdA.
Lemma YaaN {F} (s t:state 64 F)tab out:Ya s(strlit "t")tab ->Yej s tab ->evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return out),t) ->memory t=memory s.
Proof.
intros T Root E;destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&_u&_&U& ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(nodes&_v&_&V& ->).
set(pre:=set_var(strlit "nodes")nodes(set_var(strlit "keybits")bits s))in*.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|apply Yat;[discriminate|exact T]]).
destruct(returned_decl _ _ _ _ _ _ _ V)as(root&z&Read&Body& ->).
pose proof(YaZG pre tab root Tp Root Read)as ->.
set(entry:=set_var(strlit "n") (ValWord(n2w 0))pre)in*.
assert(N:Ya entry(strlit "n") (n2w 0))by apply YaT.
change(evaluate(Seq YBx(panLang.Return(Var Local(strlit "n"))),entry)=(Some(panSem.Return out),z))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;assert(Off:evaluate(YBx,entry)=(None,entry))by exact(YaGi _ leaf_body entry(YaZH _ N));rewrite fix_clock_evaluate,Off,(evaluate_eqn(panLang.Return _))in Body.
cbn[evaluate_body eval]in Body;rewrite N in Body;destruct(_<=?_)in Body;[injection Body as _<-;reflexivity|discriminate Body].
Qed.
Import Parameters.
End QxM.
Module Qej.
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
Import QT QU QaM QN Qbb QaZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqB Qbb Qap QaA Qr7 Qib QZ QbY Qbe QlH Qax QQ QhT QcE QxM QAK QhS Qao.
Definition YaaO name width:exp 64:=Panop Mul[Op Add[Var Local name;Const(n2w 1)];width].
Definition YaaP key off width tail:=DecCall key One(strlit "alloc") [YaaO(strlit "ncap")width] (Seq(copy_call(Var Local key) (YeX off) (YaaO(strlit "nodecap")width)) (Seq(write_field off(Var Local key))tail)).
Definition YaaQ:=Seq(write_field 16(Panop Mul[YeX 16;Const(n2w 2)])) (Seq(write_field 80(Var Local(strlit "ncap")))(panLang.Return(Const(n2w 0)))).
Definition YRq:=YaaP(strlit "keys")32(Var Local(strlit "stride")) (YaaP(strlit "nodes")40(Const(n2w 32)) (YaaP(strlit "order")48(Const(n2w 8))YaaQ)).
Definition YaaR:exp 64:=Panop Mul[Var Local(strlit "nodecap");Const(n2w 2)].
Lemma grow_shape:Yh guestFn_htab_grow=Dec(strlit "nodecap")One(YeX 80) (Dec(strlit "ncap")One YaaR(Dec(strlit "stride")One(YeX 8)YRq)).
Proof. reflexivity. Qed.
Definition YaaS f:=if bool_decide(f=strlit "trap_with")then Ydr Yvu(Yh guestFn_trap_with)else None.
Lemma YaaT {F}:@Ydp F YaaS.
Proof.
intros f ps b sh n L Q;unfold YaaS in Q;destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;subst f|discriminate Q].
assert(Fn:FLOOKUP Yi(strlit "trap_with")=Some([(strlit "code",One)],(Yh guestFn_trap_with,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as _<- _;exact(YeF Yvu Yzf _ _ Q).
Qed.
Lemma YaaU {F} p q(s t:state 64 F)ret k: (forall(a b:state 64 F)v,evaluate(p,a)<>(Some(panSem.Return v),b)) ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->source_work YF(Seq p q)s=Some k ->exists u j h,evaluate(p,s)=(None,u) /\ source_work YF p s=Some j/\ evaluate(q,u)=(Some(panSem.Return ret),t) /\ source_work YF q u=Some h/\ k=1+(j+h).
Proof.
intros N E W;destruct(YdE _ _ _ _ _ N E)as(u&A&B).
rewrite YaW in W;cbn[work_layer]in W;rewrite A,<-!YaW in W.
destruct(YaD YF p s)as(j&J);destruct(YaD YF q u)as(h&H).
rewrite J,H in W;injection W as<-;exists u,j,h;auto.
Qed.
Definition Yx0 {F} (s:state 64 F)cap stride:=Ya s(strlit "nodecap") (n2w cap) /\ Ya s(strlit "stride") (n2w stride).
Definition YaaV {F} cap stride p n:=forall(s t:state 64 F)ret k,mapped s ->Yx0 s cap stride ->evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YF p s=Some k ->k<=n.
Lemma YaaW {F} (s:state 64 F)width cap step:Ya s(strlit "nodecap") (n2w cap) ->eval s width=Some(ValWord(n2w step)) ->eval s(YaaO(strlit "nodecap")width)=Some(ValWord(n2w((cap+1)*step))).
Proof.
intros C X;unfold YaaO;cbn[eval extra.OPT_MMAP];rewrite C,X.
change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*n2w step)%w)=Some(ValWord(n2w((cap+1)*step)))).
rewrite(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Lemma YaaX {F} key off width tail cap stride step budget:key<>strlit "nodecap" ->key<>strlit "stride" ->operand_steps width=1 -> (forall s:state 64 F,Yx0 s cap stride ->eval s width=Some(ValWord(n2w step))) -> (cap+1)*step+32<dimword 64 -> @YaaV F cap stride tail budget -> @YaaV F cap stride(YaaP key off width tail) (146+96*Yt6((cap+1)*step)+budget).
Proof.
intros K1 K2 Price Width Small Tail s t ret k M Loc E W.
destruct(YaZF _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&_&L&Call&J&Run&H& ->).
unfold lookup_code in L;rewrite(proj1 M),Yex in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YeF _ YaaT _ 84(eq_refl:Ydr YaaS(Yh guestFn_alloc)=Some 84)entry _ _ _ M Call ltac:(discriminate)J)as Alloc.
lazymatch type of Run with evaluate(_,?st)=_=>set(copy_st:=st)in*end.
assert(Cpy:Yx0 copy_st cap stride).
{ destruct Loc as[C S];split;unfold copy_st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(YI _ _ _ _ Call(M:mapped entry))as Mz.
destruct(YaaU _ _ _ _ _ _(Ync(copy_call _ _ _)eq_refl)Run H)as(v&a&d&Copy&A&Store&D& ->).
pose proof(YaZA copy_st(Var Local key) (YeX off) (YaaO(strlit "nodecap")width) ((cap+1)*step) (proj1 Mz) (YaaW _ _ _ _(proj1 Cpy) (Width _ Cpy))Small _ _ _ Copy ltac:(discriminate)A)as Cost.
destruct(YaaU _ _ _ _ _ _(fun st en rv Q=>YiI(write_field off(Var Local key))eq_refl st en _ Q)Store D)as(w&c&f&Put&C&End&B& ->).
pose proof(proj1(YyN _ _ _ _ Copy))as VL;pose proof(proj1(Ybl _ _ _ _ Put))as WL.
assert(Fin:Yx0 w cap stride)by(unfold Yx0,Ya in*;rewrite WL,VL;exact Cpy).
pose proof(YI _ _ _ _ Copy(Mz:mapped copy_st))as Mv.
pose proof(Tail _ _ _ _(YI _ _ _ _ Put Mv)Fin End B)as Last.
rewrite YaW in C;injection C as<-.
change((1+(1+(3+(operand_steps width+0))+0))+(j+(1+(a+(1+(5+f)))))<=146+96*Yt6((cap+1)*step)+budget).
change(a<=(1+(1+(4+((1+(3+(operand_steps width+0)))+0))))+(38+96*Yt6((cap+1)*step)))in Cost;rewrite Price in*;lia.
Qed.
Definition YaaY cap stride:=471+96*(Yt6((cap+1)*stride)+Yt6((cap+1)*32)+Yt6((cap+1)*8)).
Definition Yj8 cap stride:=forall w,w=stride \/w=32 \/w=8 -> (cap+1)*w+32<dimword 64.
Lemma YaaZ {F} cap stride:Yj8 cap stride -> @YaaV F cap stride YRq(146+96*Yt6((cap+1)*stride)+(146+96*Yt6((cap+1)*32)+(146+96*Yt6((cap+1)*8)+19))).
Proof.
intro Fit;unfold YRq.
repeat(apply YaaX;[discriminate|discriminate|reflexivity|intros st C;first[exact(proj2 C)|reflexivity]|apply Fit;auto|]).
intros s t r k M _ E W;exact(YeF _ Yzf _ _(eq_refl:Ydr Yvu YaaQ=Some 19)s _ _ _ M E ltac:(discriminate)W).
Qed.
Theorem Yaaa {F} (s t:state 64 F)tab cap stride ret k:mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->Yj8 cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->source_work YF(Yh guestFn_htab_grow)s=Some k ->k<=YaaY cap stride.
Proof.
intros M T Dc Cap Ds Str Fit E W;rewrite grow_shape in E,W.
destruct(YaaL _ _ _ _ _ _ _ _ E W)as(v&u&a&V&U&A& ->).
rewrite(Ydv _ _ _ _ T Dc Cap)in V;injection V as<-.
destruct(YaaL _ _ _ _ _ _ _ _ U A)as(n&z&b&_&Z&B& ->).
lazymatch type of Z with evaluate(_,?st)=_=>set(st1:=st)in*end.
assert(T1:Ya st1(strlit "t")tab)by(unfold st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(YaaL _ _ _ _ _ _ _ _ Z B)as(v&last&c&V&End&C& ->).
rewrite(Ydv st1 tab 8 _ T1 Ds Str)in V;injection V as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st2:=st)in*end.
assert(Loc:Yx0 st2 cap stride)by(unfold Yx0,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(YaaZ cap stride Fit st2 last ret c M Loc End C).
change(5+(4+(5+c))<=YaaY cap stride);unfold YaaY;lia.
Qed.
Lemma Yaab cap words:YaaY cap(8*words)=471+96*((cap+1)*(words+5)).
Proof.
unfold YaaY,Yt6.
replace((cap+1)*(8*words))with(((cap+1)*words)*8)by ring.
replace((cap+1)*32)with(((cap+1)*4)*8)by ring.
rewrite !N.div_mul,!N.mod_mul by discriminate;lia||nia.
Qed.
End Qej.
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
Import QaY QU QT Qa01 Qbe Qej Qpt Qb5 Qap QQ.
Open Scope N_scope.
Lemma Yaac {F} (s:state 64 F)w:Ya s(strlit "len")w ->1073741808<w2n w ->evaluate(length_guard,s)=evaluate(discard "trap_with" [panLang.Const(n2w 8)],s).
Proof.
intros L Big. change length_guard with(If(Cmp Lower(panLang.Const(n2w 1073741808)) (Var Local(strlit "len"))) (discard "trap_with" [panLang.Const(n2w 8)])panLang.Skip).
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite L;cbn[ValWord word_cmp].
rewrite word_lo_w2n. change(w2n(n2w 1073741808:word 64))with 1073741808.
apply N.ltb_lt in Big;rewrite Big;reflexivity.
Qed.
Definition Yaad:=match Ydr YaaS length_guard with Some n=>n|None=>0 end.
Example oversized_guard_checked:Ydr YaaS length_guard=Some Yaad.
Proof. vm_compute;reflexivity. Qed.
Theorem Yaae {F} (s:state 64 F)w:mapped s ->Ya s(strlit "len")w ->1073741808<w2n w ->Ybr s(Seq length_guard Ya2r) (1+(Yaad+0)).
Proof.
intros M L Big. apply YrZ.
- intros r t k;exact(YeF _ YaaT _ _ oversized_guard_checked s r t k M).
- intros u E;rewrite(Yaac s w L Big)in E.
exact(False_rect _(Ya2p s u _(proj1 M)E)).
Qed.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import QfZ Qa0i Qmz QlH.
Definition Yaaf:=ShMemLoad OpW Local(strlit "len") (panLang.Const(n2w(inputStart+8))):prog 64.
Definition Yaag:=2+(1+(YF Yaaf+(1+Yaad))).
Theorem Yaah input(s:state 64 HostMemory):mapped s ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->1073741808<YAE input ->Ybr s blob Yaag.
Proof.
intros M Oracle Host Domain Big r t k Run Good Work.
change blob with(Dec(strlit "len")One(panLang.Const(n2w 0)) (Seq Yaaf(Seq length_guard Ya2r)))in Run,Work.
refine(YpU _ _ _ _ _ _ _ _ _ _ Run Good Work).
intros v[= <-]u o h E Nt W.
lazymatch type of E with evaluate(_,?st)=_=>set(start:=st)in*end.
refine(YrZ start Yaaf _(YF Yaaf) (1+Yaad)_ _ o u h E Nt W).
- intros res last j;apply(YeF Yvu Yzf);[reflexivity|exact M].
- intros mid R.
assert(D:sh_memaddrs start(n2w(inputStart+8)))by(change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact YaMy).
destruct(YaC8 input Local(strlit "len")start Oracle Host D)as(read&Read& ->).
unfold Yaaf in R;rewrite evaluate_eqn in R;cbn[evaluate_body eval lookup_kvar]in R.
assert(Z:Ya start(strlit "len")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in R;change(sh_mem_load Local(strlit "len") (n2w(inputStart+8))0 start=(None,mid))in R;rewrite Read in R;injection R as<-.
rewrite<- (N.add_0_r Yaad);eapply Yaae;[exact M| |exact Big].
unfold Ya;cbn[set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa31.
Module QmX.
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
Import QT QN QU QQ QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qbu QbQ Qap QaA Qbe Qa6 QlW.
Local Opaque evaluate.
Import QiN.
Import QZ QjF QaO QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QSX Qkc QdB Qbu QcE Qb5.
Definition Yaai:=match YWi with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While g b)tail))))=>(g,b,tail) |_=>(Const(n2w 0),panLang.Skip,panLang.Skip)end.
Definition Yaaj:=fst(fst Yaai).
Definition YKL:=snd(fst Yaai).
Definition Yvg:=snd Yaai.
Definition Yaak:=let lookup:=YaN Y1l in(Ydr lookup YKL,Ydr lookup Yvg).
Import QcZ.
Definition Yo0:=While Yaaj YKL.
Definition YGz(n:word 64):=Ye6 n-Ye6(n2w 0).
Lemma Yaal {F} (s:state 64 F)index_key bound body count price:nested_stride index_key body=Some 1 ->framed bound body=true ->falls_through body=true -> @Yb9 F YF body price ->mapped s ->Ya s bound count ->Ya s index_key(n2w 0) ->let loop:=While(Cmp Less(Var Local index_key) (Var Local bound))body in Qb5.Ybr s loop(YF loop+(YF loop+price)*YGz count).
Proof.
intros Stride Keeps Falls Paid M Count Start loop r t k E Nt W.
set(P:=fun(st:state 64 F)fuel=>mapped st/\ Ya st bound count/\ exists i,Ya st index_key i/\ fuel=Ye6 count-Ye6 i).
eapply(YnU YF(Cmp Less(Var Local index_key) (Var Local bound))body P price); [|split;[exact M|split;[exact Count|exists(n2w 0);auto]]|exact E|exact Nt|exact W].
intros st fuel flag res u(Ms&Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye6 i<Ye6 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
split;[intros h Work;exact(Paid(dec_clock st)res u h Ms B Good Work)|].
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiI body Falls _ _ _ B)|].
pose proof(YhZ index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQT i 1(Ye6 count)Lt ltac:(rewrite N.add_0_r;unfold Ye6;apply N.mod_lt;discriminate))as Step.
exists(Ye6 count-Ye6(i+n2w 1)%w);split;[lia|split;[exact(YI _ _ _ _ B Ms)|]].
split;[unfold Ya;rewrite(Ybf bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
Qed.
Example checked_log_copy_prices:Yaak=(Some 3825909825808,Some 367210451520120824752790437879189262495054911062657788037370).
Proof. vm_compute;reflexivity. Qed.
Lemma YtG {F} (s:state 64 F)key p i w v:Ya s key p ->Yj s p i=panSem.Word w ->eval s(panLang.Load One(QU.increment key(n2w i)))=Some v ->v=ValWord w.
Proof.
intros Ptr M E;cbn[eval]in E;rewrite(QU.Ybh s _ _ _ Ptr)in E.
cbn[ValWord mem_load mem_load_f is_wf_shape]in E;destruct(classical_dec _)in E;try discriminate E.
unfold Yj in M;rewrite M in E;injection E as<-;reflexivity.
Qed.
End QmX.
Module QBt.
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
Import QT Qbu Qap QbP QbY Qbe Qq5 Qmz QaA.
Open Scope N_scope.
Section Quote.
Variable site:prog 64->option N.
Fixpoint call_site_quote(callee:mlstring->option N) (p:prog 64) :option N:=match p with|Seq a b=>YiW 1(Yog(call_site_quote callee a) (call_site_quote callee b)) |If g a b=>YiW(YF p) (YyJ N.max(call_site_quote callee a) (call_site_quote callee b)) |Dec _ _ e q=>YiW(1+operand_steps e) (call_site_quote callee q) |DecCall _ _ f _ q=>YiW(YF p) (Yog(callee f) (call_site_quote callee q)) |_=>match site p with Some n=>Some n|None=>Ydr callee p end end.
Theorem Yaam {F} (site_sound:forall p n,site p=Some n -> @Yb9 F YF p n)callee: @Ydp F callee ->forall p n,call_site_quote callee p=Some n -> @Yb9 F YF p n.
Proof.
intros Env;fix IH 1;intros p n Q;destruct p;cbn[call_site_quote]in Q.
all:try solve[first[eapply(YeF _ Env);exact Q|lazymatch type of Q with context[match site ?p with _=>_ end] =>destruct(site p)eqn:Lit;[injection Q as<-;apply site_sound,Lit|eapply(YeF _ Env);exact Q]end]].
- destruct(call_site_quote callee p)as[b|]eqn:B;try discriminate Q;injection Q as<-.
intros st r t k M E Nt W;refine(YpU _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v _ u o h;exact(IH _ _ B(set_var m v st)o u h M).
- destruct(call_site_quote callee p1)as[a|]eqn:A,(call_site_quote callee p2)as[b|]eqn:B;try discriminate Q;injection Q as<-.
intros st r t k M;apply(YGP _ _ a b st M(fun r u k=>IH _ _ A st r u k M) (IH _ _ B)).
- destruct(call_site_quote callee p1)as[a|]eqn:A,(call_site_quote callee p2)as[b|]eqn:B;try discriminate Q;injection Q as<-.
intros st r t k M E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[w]| | ]|];try solve[injection W as<-;lia].
destruct(negb _);rewrite<-YaW in W;lazymatch type of E with evaluate(?q,st)=_=>destruct(YaD YF q st)as[h H];rewrite H in W end;first[pose proof(IH _ _ A st r t h M E Nt H)|pose proof(IH _ _ B st r t h M E Nt H)];injection W as<-;lia.
- destruct(callee m0)as[a|]eqn:A,(call_site_quote callee p)as[b|]eqn:B;try discriminate Q;injection Q as<-.
intros st r t k M;apply(YaKq _ _ _ _ _ a b st(fun _=>True)M).
+intros ps body ret ls L;split;[intros o u h;exact(Env _ _ _ _ _ L A(set_locals ls(dec_clock st))o u h M)|auto].
+intros u ls Mu _ o z h;exact(IH _ _ B(set_locals ls u)o z h Mu).
Qed.
End Quote.
End QBt.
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
Import QaY QU QT Qbe Qpt Qb5 Qap QQ QN.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qmz QbQ.
Import panProps.
Import QtH Qq5 Qa00.
Local Opaque evaluate Yi.
Import QaR Qbu QaA Qap QbY QmX.
Definition Yaan:=YaK5(YaK5(YaK5 FEMPTY(strlit "ssz_fail")) (strlit "host_input_byte")) (strlit "host_input_le32").
Lemma Yaao {F}:@Ydp F(YaN Yaan).
Proof. unfold Yaan;repeat apply YaK7;exact YaK1. Qed.
Definition Yaap:=(Ydr(YaN Yaan)Ya2b,Ydr(YaN Yaan)Y77,Ydr(YaN Yaan)Ya2c).
Example offset_quotes_checked:Yaap=(Some 6,Some 52,Some 15).
Proof. vm_compute;reflexivity. Qed.
Definition Yaaq w:=1+(6+(2+(1+((4+56*YGz w)+15)))).
Theorem Yaar {F} (s:state 64 F)w:mapped s ->Ya s(strlit "n")w ->Qb5.Ybr s offsets(Yaaq w).
Proof.
intros M Len;unfold Yaaq;change offsets with(Seq Ya2b(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")))Y77)Ya2c))).
apply YrZ.
- intros r t k;exact(YeF _ Yaao _ _(f_equal(fun x=>fst(fst x))offset_quotes_checked)s r t k M).
- intros u R;pose proof(YpR(strlit "n")Ya2b 0 eq_refl s w Len)as Lu;rewrite R,(proj1 WORD_ADD_0)in Lu.
pose proof(YI _ _ _ _ R M)as Mu;intros r t k E Nt W.
refine(YpU _ _ _ _ _ _ _ _ _ _ E Nt W);intros i[= <-]last o j Next Good J.
lazymatch type of Next with evaluate(_,?st)=_=>set(start:=st)in*end.
refine(YGP _ Ya2c(4+56*YGz w)15 start Mu _ _ o last j Next Good J).
+apply(Yaal start(strlit "i") (strlit "n")Y77 w 52 eq_refl eq_refl eq_refl(@YeF F _ Yaao _ _(f_equal(fun x=>snd(fst x))offset_quotes_checked))Mu).
*unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu.
*unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+exact(@YeF F _ Yaao _ _(f_equal snd offset_quotes_checked)).
Qed.
Lemma Yaas {F} (s:state 64 F)off fixed len w:mapped s ->let site:=discard "ssz_check_offsets" [off;panLang.Const w;fixed;len]in Qb5.Ybr s site(YF site+Yaaq w).
Proof.
intro M;apply YaXC;intros vs p ls sh A L.
cbn[extra.OPT_MMAP eval]in A;destruct(eval s off)as[a|];[|discriminate A];destruct(eval s fixed)as[b|];[|discriminate A];destruct(eval s len)as[c|];[|discriminate A];injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),offsets_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
apply Yaar;[exact M|reflexivity].
Qed.
Import QBt.
Definition Yaat(p:prog 64):option N:=match p with|panLang.Call(Some(None,None))f[off;panLang.Const w;fixed;len]=>if bool_decide(f=strlit "ssz_check_offsets")then Some(YF p+Yaaq w)else None|_=>None end.
Lemma Yaau {F} p n:Yaat p=Some n -> @Yb9 F YF p n.
Proof.
destruct p;try discriminate;destruct o as[[[dst|] [h|]]|];try discriminate.
destruct l as[|a[|b[|c[|d[|e tl]]]]];try(destruct b);try discriminate.
all:cbn[Yaat];destruct(bool_decide _)eqn:B;try discriminate;apply bool_decide_spec in B;subst.
intros[= <-]s r t k M;exact(Yaas s _ _ _ _ M r t k).
Qed.
Definition Yaav:=call_site_quote Yaat(YaN Yaan) (Yh guestFn_precheck_host_ssz_header).
Example header_quote_value:Yaav=Some 1823.
Proof. vm_compute;reflexivity. Qed.
Theorem Yaaw {F}:@Yb9 F YF(Yh guestFn_precheck_host_ssz_header)1823.
Proof. exact(Yaam Yaat(@Yaau F)_ Yaao _ _ header_quote_value). Qed.
End Qa32.
Module Qa33.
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
Import QU QT Qa01 Qbe Qej Qpt Qb5 Qap QQ QN.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qmz QlH.
Import panProps.
Import Qa31 Qax Qq5.
Local Opaque evaluate Yi.
Import Qa1h QaR Qbu Qa0m QaA Qap QbY.
Definition Yaax:=1+YaMq/8.
Definition Yaay:=4+19*Yaax.
Definition Yaaz {F} (s:state 64 F)n:=exists units,Ya s(strlit "i")(n2w(8*units)) /\ units<=YaMq/8/\ n=Yaax-units/\ mapped s/\ sh_memaddrs s=sharedDomain.
Lemma Yab0 {F} (s:state 64 F):mapped s ->sh_memaddrs s=sharedDomain ->Ya s(strlit "i")(n2w 0) ->Qb5.Ybr s(While copy_guard copy_step)Yaay.
Proof.
intros M Dom I r t k E Good W.
refine(YnU YF copy_guard copy_step Yaaz 15 _ Yaax s r t _ E Good k W).
- intros st n v res u(units&Index&Bound& -> &Map&Sh)G Nz Clock Run Nt;split.
+intros h;exact(YeF Yvu Yzf copy_step 15 eq_refl(dec_clock st)res u h Map Run Nt).
+unfold Yaax.
destruct res as[res|];[destruct res|];try lia.
*exfalso;pose proof(YpR(strlit "i")copy_step 8 eq_refl(dec_clock st)_ Index)as Next;rewrite Run in Next;exact Next.
*assert(NotEdge:units<>YaMq/8).
{ intros ->;exact(YaMs(dec_clock st)u Sh Index Run). }
exists(1+YaMq/8-(units+1));split;[lia|exists(units+1);repeat split].
-- pose proof(YpR(strlit "i")copy_step 8 eq_refl(dec_clock st)_ Index)as Next.
rewrite Run,word_add_n2w in Next;replace(8*(units+1))with(8*units+8)by lia;exact Next.
-- lia.
-- exact(proj1(YI _ _ _ _ Run Map)).
-- exact(proj2(YI _ _ _ _ Run Map)).
-- destruct(evaluate_invariants _ _ _ _ Run)as(_&Keep&_);exact(eq_trans Keep Sh).
- exists 0;split;[exact I|split;[apply N.le_0_l|split;[lia|auto]]].
Qed.
Definition Yab1:=2+(2+(1+(Yaay+YF copy_ret))).
Lemma Yab2 {F} (s:state 64 F):mapped s ->sh_memaddrs s=sharedDomain ->Qb5.Ybr s copy_tail Yab1.
Proof.
intros M D r t k E Nt W.
refine(YpU _ _ _ _ _ _ _ _ _ _ E Nt W);intros i[= <-]u o h Ei Ni Wi.
refine(YpU _ _ _ _ _ _ _ _ _ _ Ei Ni Wi);intros w[= <-]z res j Ew Nw Ww.
lazymatch type of Ew with evaluate(_,?st)=_=>set(start:=st)in*end.
apply(YGP(While copy_guard copy_step)copy_ret Yaay(YF copy_ret)start M)with(r:=res)(t:=z);try assumption.
- apply Yab0;[exact M|exact D|unfold start,Ya;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity].
- exact(@YeF F Yvu Yzf copy_ret _ eq_refl).
Qed.
Definition Yab3:=YF Ya2r+(84+Yab1).
Lemma Yab4 {F} (s:state 64 F):mapped s ->sh_memaddrs s=sharedDomain ->Qb5.Ybr s Ya2r Yab3.
Proof.
intros M D;unfold Yab3.
apply YaKq with(post:=fun u=>sh_memaddrs u=sharedDomain);[exact M| |].
- intros ps p sh ls Fn;rewrite Yex in Fn;injection Fn as<- <- <-;split.
+intros r t k;exact(YeF _ YaaT(Yh guestFn_alloc)84 eq_refl(set_locals ls(dec_clock s))r t k M).
+intros v u R;destruct(evaluate_invariants _ _ _ _ R)as(_&Sh&_);exact(eq_trans Sh D).
- intros u ls Mu Du;exact(Yab2(set_locals ls u)Mu Du).
Qed.
Definition Yab5:=2+(1+(YF Yaaf+(1+(Yaad+Yab3)))).
Theorem Yab6 {F} (s:state 64 F):mapped s ->sh_memaddrs s=sharedDomain ->Qb5.Ybr s blob Yab5.
Proof.
intros M Dom r t k E Nt W.
refine(YpU _ _ _ _ _ _ _ _ _ _ E Nt W);intros w[= <-]u o h R Good J.
lazymatch type of R with evaluate(_,?st)=_=>set(start:=st)in*end.
refine(YrZ start Yaaf _(YF Yaaf) (1+(Yaad+Yab3))_ _ o u h R Good J).
- intros res last j;exact(YeF Yvu Yzf Yaaf _ eq_refl start res last j M).
- intros mid Read;destruct(evaluate_invariants _ _ _ _ Read)as(_&Sh&_).
pose proof(YI _ _ _ _ Read M)as Mm;apply YrZ.
+intros res last j;exact(YeF _ YaaT _ _ oversized_guard_checked mid res last j Mm).
+intros z G;destruct(evaluate_invariants _ _ _ _ G)as(_&Shared&_).
exact(Yab4 z(YI _ _ _ _ G Mm) (eq_trans Shared(eq_trans Sh Dom))).
Qed.
End Qa33.
Module QNL.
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
Import QaY Q64 Qbu QbQ QQ QeH Qap QaA QT QU Qmz Qpt QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yab7 size:=option_map(fun price=>11+(4+price)*size) (YaJw YG8 8).
Lemma Yab8 {F} (s t:state 64 F)size r k:mapped s ->Ya s(strlit "key_len") (n2w size) ->size<dimword 64 ->evaluate(Yh guestFn_htab_first_diff,s)=(r,t) ->r<>Some TimeOut ->source_work YF(Yh guestFn_htab_first_diff)s=Some k ->k<=11+229*size.
Proof.
intros M Len Fit E Ok Work.
replace(11+229*size)with(2+(9+229*size))by lia.
eapply(YpU(strlit "i")One(Const(n2w 0))_ s t r k(9+229*size));[|exact E|exact Ok|exact Work].
intros z Read u o h Run Good H;injection Read as<-.
set(st:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
replace(9+229*size)with(1+((4+229*size)+4))by lia.
refine((YrZ st(While Ya5H YG8) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])) (4+229*size)4 _ _)o u h Run Good H).
- intros res fin total Loop Nt W.
set(inv:=fun(p:state 64 F)rem=>mapped p/\ exists i,i<=size/\ rem=size-i/\ cursor p(strlit "i") (strlit "key_len")i size).
eapply(YnU YF Ya5H YG8 inv 225);[| |exact Loop|exact Nt|exact W].
+intros p n v out mid(Map&i&Bound& -> &Cur)Guard Nz Cl Body GoodBody.
assert(Go:i<size).
{ destruct Cur as(I&L);cbn[Ya5H local_arg eval]in Guard;rewrite I,L in Guard;cbn[ValWord word_cmp]in Guard.
rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in Guard by lia;destruct(N.ltb_spec i size);[assumption|injection Guard as<-;contradiction]. }
split.
*intros j J;exact(YaJx _ 8 _(eq_refl:YaJw YG8 8=Some 225) (Ya4R _ _ Ya5Q) (dec_clock p)_ _ _ Map Body GoodBody J).
*destruct Cur as(I&L).
pose proof(Ya5O(F:=F) (strlit "i") (fun w=>(w+n2w 1)%w)ltac:(discriminate)ltac:(discriminate)eq_refl(Ya5C(strlit "i")Ya5L 1 eq_refl) (dec_clock p)_ I)as Inc.
pose proof(Ya5O(F:=F) (strlit "key_len") (fun w=>w)ltac:(discriminate)ltac:(discriminate)eq_refl(Ya5D(strlit "key_len")Ya5L eq_refl) (dec_clock p)_ L)as Stable.
rewrite Body in Inc,Stable;destruct out as[out|];[destruct out|];try lia;try contradiction.
exists(size-(i+1));split;[lia|split;[exact(YI _ _ _ _ Body Map)|exists(i+1);split;[lia|split;[reflexivity|split;[rewrite<-word_add_n2w;exact Inc|exact Stable]]]]].
+split;[exact M|exists 0;split;[lia|split;[lia|unfold cursor,st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto]]].
- intros mid _ res fin val _ _ Ret;rewrite QbY.YaW in Ret;now injection Ret as<-.
Qed.
Definition Ypd:exp 64:=Op Add[Var Local(strlit "keys");Panop Mul[Var Local(strlit "leaf");Var Local(strlit "stride")]].
Definition Yab9 tail:=DecCall(strlit "d")One(strlit "htab_first_diff") [Var Local(strlit "key");Ypd;Var Local(strlit "klen")]tail.
End QNL.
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
Import Qbu QQ Qap QaA QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QhR QwQ QeU Qbc Q7e QaR QlH Qbe Qe3.
Definition YabA:exp 64:=Cmp NotLower(Var Local(strlit "b")) (Var Local(strlit "d")).
Lemma YabB {F} (s:state 64 F)b d:Ya s(strlit "b")b ->Ya s(strlit "d")d ->eval s YabA=Some(ValWord(if w2n b<?w2n d then n2w 0 else n2w 1)).
Proof.
intros B D;cbn[YabA eval];rewrite B,D;cbn[ValWord word_cmp].
change(Some(ValWord(if negb(word_lo b d)then(n2w 1:word 64)else n2w 0))=Some(ValWord(if w2n b<?w2n d then n2w 0 else n2w 1))).
rewrite word_lo_w2n;destruct(w2n b<?w2n d);reflexivity.
Qed.
Lemma YabC {F} (s t:state 64 F)nodes i d b l h r:Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->Ya s(strlit "d")d ->Ylx s nodes i 24 b -> (w2n b<w2n d ->Ylx s nodes i 8 l/\ Ylx s nodes i 16 h) ->evaluate(YJO,s)=(r,t) ->YkU r=true ->w2n b<w2n d/\ (t=set_var(strlit "n") (ValWord l) (set_var(strlit "p") (ValWord i)s) \/t=set_var(strlit "n") (ValWord h) (set_var(strlit "p") (ValWord i)s)).
Proof.
intros B I D(V&Dom)Links E Repeats.
pose proof(YaYY s nodes i 24 _ b B I V Dom)as Read.
let literal:=eval cbv[YJO Ys0 Ya6G site Yh guestFn_htab_set panLang.body]in YJO in change YJO with literal in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YIv in Read;rewrite Read in E.
destruct(bool_decide _)in E;[|injection E as<- <-;discriminate Repeats].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st)in*;destruct(evaluate(Seq p q,inner))as[out z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Bi:Ya inner(strlit "b")b)by apply YaT.
assert(Di:Ya inner(strlit "d")d)by(apply Yat;[discriminate|exact D]).
fold YabA in Body;rewrite(YabB _ _ _ Bi Di)in Body.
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
- left;pose proof(YaYX _ _ child z _ r(YaYY child nodes i 8 _ l N J Vl Dl)Body Repeats)as ->;apply Ya6I;discriminate.
- right;pose proof(YaYX _ _ child z _ r(YaYY child nodes i 16 _ h N J Vh Dh)Body Repeats)as ->;apply Ya6I;discriminate.
Qed.
Definition YabD width:=4+46*(1+width).
Lemma YabE:Ydr Yvu YJO=Some 42.
Proof. vm_compute;reflexivity. Qed.
Theorem YabF {F} (s t:state 64 F)nodes bits live tag i d r k:mapped s ->YrH s nodes bits live tag ->live i ->Ya s(strlit "nodes")nodes ->Ya s(strlit "d")d ->Ya s(strlit "n")i ->w2n d<=w2n bits ->evaluate(Ys0,s)=(r,t) ->r<>Some TimeOut ->source_work YF Ys0 s=Some k ->k<=4+46*YaYc d(tag i).
Proof.
intros M Order Live B D I Cut E Good Work.
set(inv:=fun(st:state 64 F)j=>mapped st/\ YrH st nodes bits live tag/\ Ya st(strlit "nodes")nodes/\ Ya st(strlit "d")d/\ exists x,live x/\ Ya st(strlit "n")x/\ j=YaYc d(tag x)).
eapply(YnU YF(YCO(strlit "n"))YJO inv 42); [|unfold inv;split;[exact M|split;[exact Order|split;[exact B|split;[exact D|exists i;auto]]]]|exact E|exact Good|exact Work].
intros st j v res u(Map&O&Nodes&Diff&x&Valid&X& ->)_ _ _ Body Nt;split.
- intros h H;exact(YeF _ Yzf _ _ YabE(dec_clock st)res u h Map Body Nt H).
- assert(Next:YkU res=true ->exists m,m<YaYc d(tag x) /\ inv u m).
{ intro Rep;destruct(O _ Valid)as(Tag&Width&Edges).
destruct(decide(tag x=bits))as[Eq|Ne].
- exfalso;destruct(YabC(dec_clock st)u nodes x d(tag x)x x res Nodes X Diff Tag ltac:(rewrite Eq;lia)Body Rep)as(Lt&_);rewrite Eq in Lt;lia.
- destruct(Edges Ne)as(l&h&L&H&VL&VH&LtL&LtH).
destruct(YabC(dec_clock st)u nodes x d(tag x)l h res Nodes X Diff Tag ltac:(auto)Body Rep)as(Lt& [->| ->]).
all:lazymatch goal with|-context[set_var _(ValWord ?child) (set_var _ _ _)]=>exists(YaYc d(tag child));split; [unfold YaYc;lia|unfold inv;split;[exact Map|split;[exact O|split; [apply Yat;[discriminate|apply Yat;[discriminate|exact Nodes]]|split; [apply Yat;[discriminate|apply Yat;[discriminate|exact Diff]]|exists child;split;[assumption|split;[apply YaT|reflexivity]]]]]]]end. }
destruct res as[res|];[destruct res|];try(apply Next;reflexivity);unfold YaYc;lia.
Qed.
Corollary YabG {F} (s t:state 64 F)nodes bits live tag i d width r k:mapped s ->YrH s nodes bits live tag ->live i ->Ya s(strlit "nodes")nodes ->Ya s(strlit "d")d ->Ya s(strlit "n")i ->w2n d<=w2n bits ->w2n d<=width ->evaluate(Ys0,s)=(r,t) ->r<>Some TimeOut ->source_work YF Ys0 s=Some k ->k<=YabD width.
Proof.
intros M O V B D I Cut Size E Nt W;pose proof(YabF _ _ _ _ _ _ _ _ _ _ M O V B D I Cut E Nt W);unfold YabD,YaYc in*;lia.
Qed.
End Qa34.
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
Import QaY Q64 QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QaR Qa1 QcZ.
Definition YabH:exp 64:=Op Add[Panop Mul[Var Local(strlit "i");Const(n2w 8)];Var Local(strlit "j")].
Lemma YabI {F} (s:state 64 F)i j:Ya s(strlit "i") (n2w i) ->Ya s(strlit "j") (n2w j) ->eval s YabH=Some(ValWord(n2w(i*8+j))).
Proof.
intros I J;cbn[YabH eval extra.OPT_MMAP];rewrite I,J.
change(Some(ValWord(((n2w i:word 64)*n2w 8)+(n2w j+n2w 0))%w)=Some(ValWord(n2w(i*8+j)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma YabJ {F} (s t:state 64 F)i j v:Ya s(strlit "i") (n2w i) ->Ya s(strlit "j") (n2w j) ->evaluate(bit_body,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w(i*8+j)).
Proof.
intros I J E;let term:=eval cbv[bit_body first_loop YG8 scan_body guestFn_htab_first_diff panLang.body]in bit_body in change bit_body with term in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| | ]|]in E end;try discriminate E;destruct(negb _)in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;fold YabH in E;rewrite(YabI _ _ _ I J)in E;destruct(_<=?_)in E;try discriminate E;congruence.
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
Qed.
Lemma YabK {F} (s t:state 64 F)i j v:j<=8 ->Ya s(strlit "i") (n2w i) ->Ya s(strlit "j") (n2w j) ->evaluate(While Ya5I bit_body,s)=(Some(panSem.Return v),t) ->exists b,b<8/\ v=ValWord(n2w(i*8+b)).
Proof.
remember(clock s)as fuel;revert s Heqfuel j;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->j Bound I J E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s Ya5I=Some(ValWord(if j<?8 then n2w 1 else n2w 0))).
{ cbn[Ya5I local_arg eval];rewrite J;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 j);[lia|].
change(9223372036854775808<=?8)with false.
destruct(N.ltb_spec j 8), (Z.ltb_spec(Z.of_N j) (Z.of_N 8));try lia;reflexivity. }
rewrite G in E;destruct(N.ltb_spec j 8)as[Go|];[|discriminate E].
cbn[ValWord]in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
pose proof(YpR(strlit "i")bit_body 0 eq_refl(dec_clock s)_ I)as Keep.
pose proof(YpR(strlit "j")bit_body 1 eq_refl(dec_clock s)_ J)as Step.
destruct(evaluate(bit_body,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;cbn[Yvs]in Keep,Step;try contradiction.
- assert(v0=v)by congruence;subst v0;exists j;split;[exact Go|exact(YabJ(dec_clock s)u i j v I J B)].
- pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite(proj1 WORD_ADD_0)in Keep;rewrite word_add_n2w in Step;exact(IH(clock u)ltac:(lia)u eq_refl(j+1)ltac:(lia)Keep Step E).
Qed.
Lemma YabL {F} (s t:state 64 F)i v:Ya s(strlit "i") (n2w i) ->evaluate(YG8,s)=(Some(panSem.Return v),t) ->exists b,b<8/\ v=ValWord(n2w(i*8+b)).
Proof.
intros I E;rewrite diff_structure in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&final&_&Run&_).
set(pre:=set_var(strlit "x")x s)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If branch_guard Ya5K panLang.Skip,pre))as[[r|]u]eqn:B; [injection Run as ->_|unfold Ya5L in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;try discriminate Run;destruct(is_valid_value _ _ _ _)in Run;discriminate Run].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval pre branch_guard)as[[[w]| | ]|]in B;try discriminate B.
destruct(negb _)in B;[|rewrite evaluate_eqn in B;discriminate B].
destruct(returned_decl _ _ _ _ _ _ _ B)as(zero&z& [= <-] &Loop&_).
lazymatch type of Loop with evaluate(_,?st)=_=>apply(YabK st z i 0 v);[lia| | |exact Loop]end;unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity.
Qed.
Lemma YabM {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma YabN {F} (s t:state 64 F):evaluate(YG8,s)<>(Some panSem.Break,t).
Proof.
intro E;rewrite diff_structure,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval _ _)in E;try discriminate E;destruct(bool_decide _)in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct(evaluate(Seq p q,st))as[out u]eqn:R in E end.
injection E as ->_;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in R;cbn[evaluate_body]in R.
destruct(eval _ _)as[[[w]| | ]|]in R;try discriminate R;destruct(negb _)in R.
- unfold Ya5K in R;rewrite(evaluate_eqn(Dec _ _ _ _))in R;cbn[evaluate_body eval]in R;destruct(bool_decide _)in R;try discriminate R.
lazymatch type of R with context[evaluate(While ?g ?p,?st)]=>destruct(evaluate(While g p,st))as[[o|]z]eqn:Loop in R end.
+injection R as ->_;exact(YabM _ _ _ _ Loop).
+unfold Ya5L in R;rewrite(evaluate_eqn(Assign _ _ _))in R;cbn[evaluate_body]in R;destruct(eval _ _)in R;try discriminate R;destruct(is_valid_value _ _ _ _)in R;discriminate R.
- rewrite(evaluate_eqn panLang.Skip)in R;cbn[evaluate_body]in R;unfold Ya5L in R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval _ _)in R;try discriminate R;destruct(is_valid_value _ _ _ _)in R;discriminate R.
Qed.
Definition YabO {F} (t:state 64 F)size(r:option(panSem.result 64)):=match r with|None=>Ya t(strlit "key_len") (n2w size) |Some(panSem.Return v)=>exists i,i<size*8/\ v=ValWord(n2w i) |_=>True end.
Lemma YabP {F} (s t:state 64 F)size i r:i<=size ->size<dimword 64 ->cursor s(strlit "i") (strlit "key_len")i size ->evaluate(While Ya5H YG8,s)=(r,t) ->YabO t size r.
Proof.
remember(clock s)as fuel;revert s Heqfuel i;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->i Bound Fit[I L]E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s Ya5H=Some(ValWord(if i<?size then n2w 1 else n2w 0))).
{ cbn[Ya5H local_arg eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity. }
rewrite G in E;destruct(N.ltb_spec i size)as[Go|Done].
2:{ injection E as<- <-;exact L. }
cbn[ValWord]in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact Logic.I|apply N.eqb_neq in Z].
pose proof(Ya5O(F:=F) (strlit "i") (fun w=>(w+n2w 1)%w)ltac:(discriminate)ltac:(discriminate)eq_refl(Ya5C(strlit "i")Ya5L 1 eq_refl) (dec_clock s)_ I)as Inc.
pose proof(Ya5O(F:=F) (strlit "key_len") (fun w=>w)ltac:(discriminate)ltac:(discriminate)eq_refl(Ya5D(strlit "key_len")Ya5L eq_refl) (dec_clock s)_ L)as Stable.
destruct(evaluate(YG8,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try contradiction;try solve[injection E as<- <-;exact Logic.I].
- exact(False_ind _(YabN _ _ B)).
- injection E as<- <-;destruct(YabL(dec_clock s)u i _ I B)as(b&Low&V);exists(i*8+b);split;[lia|exact V].
- rewrite word_add_n2w in Inc;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl.
exact(IH(clock u)ltac:(lia)u eq_refl(i+1)ltac:(lia)Fit(conj Inc Stable)E).
Qed.
Theorem YabQ {F} (s t:state 64 F)size ret:Ya s(strlit "key_len") (n2w size) ->size*8<dimword 64 ->evaluate(Yh guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->exists d,ret=ValWord d/\ w2n d<=size*8.
Proof.
intros L Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&u& [= <-] &Body&_).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
assert(Cur:cursor entry(strlit "i") (strlit "key_len")0 size)by(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq(While Ya5H YG8) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(While Ya5H YG8,entry))as[[o|]v]eqn:Loop.
- injection Body as ->_;destruct(YabP entry v size 0 _ ltac:(lia)ltac:(lia)Cur Loop)as(index&Small& ->).
eexists;split;[reflexivity|rewrite w2n_n2w,N.mod_small by lia;lia].
- pose proof(YabP entry v size 0 _ ltac:(lia)ltac:(lia)Cur Loop)as Len;change(Ya v(strlit "key_len") (n2w size))in Len.
rewrite evaluate_eqn in Body;cbn[evaluate_body eval extra.OPT_MMAP]in Body;rewrite Len in Body;change((Some(panSem.Return(ValWord((n2w size:word 64)*n2w 8)%w)),empty_locals v)=(Some(panSem.Return ret),u))in Body.
injection Body as<- _;eexists;split;[reflexivity|change(w2n((n2w size:word 64)*n2w 8)%w<=size*8);rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Fit;lia].
Qed.
Import Qab.
End Qa35.
Module QAh.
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
Import Qap QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QNL QaR Qa34 QwQ.
Definition YxP(offset:N):exp 64:=panLang.Load One(Op Add[Var Local(strlit "t");Const(n2w offset)]).
Definition YFY tail:=Dec(strlit "nodes")One(YxP 40) (Dec(strlit "p")One(Const(n2w 0)) (Dec(strlit "n")One(YxP 56) (Seq Ys0 tail))).
Definition YabR {F} (s:state 64 F)nodes root:=set_var(strlit "n") (ValWord root) (set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)).
Definition YabS size:=option_map(fun search=>8+search+((1+operand_steps(YxP 40))+(2+((1+operand_steps(YxP 56))+ (1+YabD(8*size)))))) (Yab7 size).
End QAh.
Module Qa36.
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
Import QT QU QaM Qa1 QN Qbb QaZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqB Qbb Qr7 Qam QZ QbY Qax QhT QhS Qao Qej QaH.
Definition YabT {F} (p:prog 64):=forall(s t:state 64 F)tab next ret,Ya s(strlit "t")tab ->Ya s(strlit "ncap")next ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Yj t tab 80=panSem.Word next.
Lemma YabU {F}:@YabT F YaaQ.
Proof.
intros s t tab next ret T N E.
destruct(YcY _ _ _ _ _ _ E)as(u&Put&Tail).
destruct(Ybl _ _ _ _ Put)as(L&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite L;exact T).
assert(Nu:Ya u(strlit "ncap")next)by(unfold Ya;rewrite L;exact N).
destruct(YcY _ _ _ _ _ _ Tail)as(v&Wrote&Ret).
destruct(YbS _ _ _(Var Local(strlit "ncap"))_ _(Ybh _ _ _(n2w 80)Tu)Nu Wrote)as(_&Cell&_).
rewrite(YpX _ _ _ Ret);exact Cell.
Qed.
Lemma YabV {F} key off width q:key<>strlit "t" ->key<>strlit "ncap" -> @YabT F q -> @YabT F(YaaP key off width q).
Proof.
intros K1 K2 Next s t tab cap ret T N E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&_&_&_&Run& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(st0:=st)in*end.
destruct(YdE _ _ _ _ _(Ync(copy_call _ _ _)eq_refl)Run)as(v&Copy&Stores).
destruct(YyN _ _ _ _ Copy)as(Lv&_).
destruct(YcY _ _ _ _ _ _ Stores)as(w&Put&Tail).
destruct(Ybl _ _ _ _ Put)as(Lw&_).
apply(Next w u tab cap ret);[| |exact Tail];unfold Ya;rewrite Lw,Lv;unfold st0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YabW {F}:@YabT F YRq.
Proof. unfold YRq;repeat(apply YabV;[discriminate|discriminate|]);apply YabU. Qed.
Theorem doubled_capacity {F} (s t:state 64 F)tab cap ret:Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->Yj t tab 80=panSem.Word(n2w(2*cap)).
Proof.
intros T D C E;rewrite grow_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&Read&Body& ->).
rewrite(Ydv _ _ _ _ T D C)in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&Double&Tail& ->).
cbn[YaaR eval extra.OPT_MMAP set_var set_locals locals]in Double;rewrite FLOOKUP_UPDATE in Double.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in Double;rewrite word_mul_n2w,N.mul_comm in Double;injection Double as<-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(stride&last&_&End& ->).
lazymatch type of End with evaluate(_,?st)=_=>apply(YabW st last tab(n2w(2*cap))ret);[| |exact End]end;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity.
Qed.
End Qa36.
Module Qrw.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqB Qbb Qap QaA Qib QbY QoR QhS Qao.
Definition YabX:=match Yh guestFn_htab_new_node with Dec _ _ _(Seq(If _ a _)_)=>a|_=>panLang.Skip end.
Definition YabY:=match Yh guestFn_htab_new_node with Dec _ _ _(Seq _(Dec _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition Yvb:prog 64:=Call(Some(None,None)) (strlit "htab_grow") [Var Local(strlit "t")].
Definition YabZ:=Dec(strlit "next")One(YeX 64) (Seq(If YA2 Yvb panLang.Skip)YabY).
Lemma Yaba:Yh guestFn_htab_new_node=Dec(strlit "f")One(YeX 72) (Seq(If YI8 YabX panLang.Skip)YabZ).
Proof. reflexivity. Qed.
Lemma Yabb {F} (s t:state 64 F)g a q ret k:eval s g=Some(ValWord(n2w 0)) ->evaluate(Seq(If g a panLang.Skip)q,s)=(Some(panSem.Return ret),t) ->source_work YF(Seq(If g a panLang.Skip)q)s=Some k ->exists h,evaluate(q,s)=(Some(panSem.Return ret),t) /\ source_work YF q s=Some h/\ k=3+operand_steps g+h.
Proof.
intros G E W;pose proof(YaZ5 _ _ _ _ _ _ G E)as R.
rewrite YaW in W;cbn[work_layer]in W;rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W;rewrite G in W.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in W;rewrite(evaluate_eqn panLang.Skip)in W.
cbn[evaluate_body ValWord]in W.
assert(Zero:bool_decide((n2w 0:word 64)=n2w 0)=true)by(apply bool_decide_spec;reflexivity).
rewrite Zero in W;cbn[negb]in W;rewrite<-YaW in W.
destruct(YaD YF q s)as(h&H);rewrite H in W;injection W as<-.
exists h;split;[exact R|split;[exact H|change(1+((1+operand_steps g+1)+h)=3+operand_steps g+h);lia]].
Qed.
Lemma Yabc {F} (s t:state 64 F):evaluate(YabX,s)<>(None,t).
Proof.
unfold YabX;cbn[Yh guestFn_htab_new_node body];do 2(rewrite(evaluate_eqn(Dec _ _ _ _));cbn[evaluate_body];destruct(eval _ _);[destruct(bool_decide _)|];try discriminate).
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;[discriminate|].
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body];destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
Qed.
End Qrw.
Module Qem.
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
Import QT QN Qbe QlH QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ydt {F} (s:state 64 F)tab free next cap stride:=forall off w,(off,w)=(72,free) \/ (off,w)=(64,next) \/ (off,w)=(80,n2w cap) \/ (off,w)=(8,n2w stride) ->memaddrs s(tab+n2w off)%w/\ Yj s tab off=panSem.Word w.
Definition Yabd:=match Yh guestFn_htab_new_internal with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Yabe:Ydr Yvu Yabd=Some 43.
Proof. reflexivity. Qed.
End Qem.
Module QyN.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QaR QlH Qbe Qe3.
Definition Ykg:=site[nested;nested;nested;nested;right_seq;nested;right_seq;nested;nested;nested;nested;right_seq] (Yh guestFn_htab_set).
Definition Ypm:=match Ykg with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yvd:=match Ypm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yabf:=Ydr Yvu Yvd.
Lemma Yabg:Yabf=Some 93.
Proof. vm_compute;reflexivity. Qed.
End QyN.
Module Qd8.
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
Import QT QN Qbb Qaa Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqB Qbb Qam QbY QhT.
Import Parameters.
Definition Yabh:=copy_call(Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20)).
Definition Yabi:=copy_call(Op Add[Var Global(strlit "sk_buf");Const(n2w 20)]) (Var Local(strlit "key")) (Const(n2w 32)).
Definition Yabj:prog 64:=panLang.Return(Var Global(strlit "sk_buf")).
Import Qk1 Qab Qao.
Lemma Yabk {F} a b: @global_frame F a -> @global_frame F b -> @global_frame F(Seq a b).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[o|]u]eqn:R;[injection E as<- <-;exact(A _ _ _ C R)|].
exact(eq_trans(B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)E) (A _ _ _ C R)).
Qed.
Lemma Yabl {F} g a b:@global_frame F a -> @global_frame F b -> @global_frame F(If g a b).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity];destruct(negb _);[exact(A _ _ _ C E)|exact(B _ _ _ C E)].
Qed.
Lemma Yabm {F} k sh e p: @global_frame F p -> @global_frame F(Dec k sh e p).
Proof.
intros P s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(bool_decide _)|];try solve[injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as<- <-;lazymatch type of R with evaluate(_,?st)=_=>exact(P st u _ C R)end.
Qed.
Lemma YOk {F}:@global_frame F(Yh guestFn_memcpy).
Proof.
apply Yabm;repeat first[apply Yabk|apply Yabl|apply(@Ya8i F _ globals)|apply elementary_globals;reflexivity].
Qed.
Lemma YBQ {F}:@global_env F(fun f=>bool_decide(f=strlit "memcpy")).
Proof.
intros f Is;apply bool_decide_spec in Is;subst f;intros vs p ls sh L.
unfold lookup_code in L;rewrite(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact YOk.
Qed.
Lemma YjL {F} (s t:state 64 F)buf ret:code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ YdS s t(w2n buf)52.
Proof.
intros C Buf Fit E.
pose proof(globals_check_sound _ YBQ(Yh guestFn_sk_make)eq_refl s t _ C E)as G.
change(evaluate(Seq Yabh(Seq Yabi Yabj),s)=(Some(panSem.Return ret),t))in E.
destruct(YdE _ _ _ _ _(Ync Yabh eq_refl)E)as(u&One&Tail).
destruct(YdE _ _ _ _ _(Ync Yabi eq_refl)Tail)as(v&Two&End).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ One)C).
assert(Gu:globals u=globals s)by exact(globals_check_sound _ YBQ Yabh eq_refl _ _ _ C One).
assert(D:eval u(Op Add[Var Global(strlit "sk_buf");Const(n2w 20)])=Some(ValWord(buf+n2w 20)%w)).
{ apply YdJ;rewrite Gu;exact Buf. }
pose proof(Yo buf 20 ltac:(lia))as Sum.
destruct(copy_call_range s u(Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20))buf 20 C Buf eq_refl eq_refl ltac:(lia)One)as(_&M1).
destruct(copy_call_range u v _ _(Const(n2w 32))_ 32 Cu D eq_refl eq_refl ltac:(rewrite Sum;lia)Two)as(_&M2).
unfold Yabj in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
split;[exact G|intros a R;change(memory v a=memory s a);rewrite M2 by(rewrite Sum;lia);apply M1;lia].
Qed.
End Qd8.
Module Qn4.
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
Import QT QU QN Qej Qib QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qaa Qad QaH QaM Qa1 Qaz Qam QN QT QhT Qr7 Qa6 QaZ Qao Qd8 Qk1 Qbb.
Definition Yabn {F} (s t:state 64 F)tab cap field:=Yj t tab field=if field=?80 then panSem.Word(n2w(2*cap))else Yj s tab field.
Definition Yabo {F} field cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,code s=Yi ->Ya s(strlit "t")tab ->Yx0 s cap stride ->Ya s(strlit "ncap") (n2w(2*cap)) ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->evaluate(q,s)=(Some(panSem.Return ret),t) ->Yabn s t tab cap field.
Lemma Yabp {F} (s:state 64 F)name width n d:Ya s name(n2w n) ->eval s width=Some(ValWord(n2w d)) ->eval s(YaaO name width)=Some(ValWord(n2w((n+1)*d))).
Proof.
intros N D;unfold YaaO;cbn[eval extra.OPT_MMAP];rewrite N,D.
change(Some(ValWord(((n2w n:word 64)+(n2w 1+n2w 0))*n2w d)%w)=Some(ValWord(n2w((n+1)*d)))).
rewrite(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Definition YLv {F} (s:state 64 F)tab heap cap stride:=code s=Yi/\ Ya s(strlit "t")tab/\ Yx0 s cap stride/\ Ya s(strlit "ncap") (n2w(2*cap)) /\ Yn s heap/\ w2n tab+88<=w2n heap/\ w2n heap<=w2n Yy.
Lemma Yabq {F} key off width q cap stride d(s t:state 64 F)tab heap ret:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off<88 -> (forall s:state 64 F,Yx0 s cap stride ->eval s width=Some(ValWord(n2w d))) -> (2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->YLv s tab heap cap stride ->evaluate(YaaP key off width q,s)=(Some(panSem.Return ret),t) ->exists next(w fin:state 64 F),YLv w tab next cap stride/\ w2n heap+(2*cap+1)*d<=w2n next/\ Yj w tab off=panSem.Word heap/\ (forall field,field+8<=88 ->field<>off ->Yj w tab field=Yj s tab field) /\ evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small(Code&T&Loc&N&Hp&Below&Limit)E.
destruct(YaZK key _ _ s t heap _ ret Code Hp Limit(Yabp _ _ _ _ _ N(Width _ Loc))E)as(u&fin&next&Lu&Mu&Cu&Hu&Space&Lim&Run&Result).
assert(U:Ya u(strlit "t")tab/\ Yx0 u cap stride/\ Ya u(strlit "ncap") (n2w(2*cap)) /\ Ya u key heap).
{ destruct Loc as(Old&Str);unfold Yx0,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu&Locu&Nu&Dest).
destruct(YdE _ _ _ _ _(Ync(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key) (YeX off)_ heap((cap+1)*d)Cu Dest(YaaW _ _ _ _(proj1 Locu) (Width _ Locu))Small Room Copy)as(Lv&Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YBQ(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcY _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbS _ _ _(Var Local key)_ _(Ybh v _ _(n2w off)Tv)Dv Put)as(_&Slot&Other).
destruct(Ybl _ _ _ _ Put)as(Lw&Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:Yx0 w cap stride)by(unfold Yx0,Ya in*;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yn w next)by(unfold Yn;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold YLv;repeat first[assumption|solve[lia]|split]|].
split;[exact Space|split;[exact Slot|split;[|auto]]].
intros field Range Different;unfold Yj;rewrite Other,Outside,Mu;[reflexivity|left;rewrite Yo by(pose proof(w2n_lt heap);lia);lia|].
intro Eq;apply Ydy in Eq;[lia|change(field<18446744073709551616);lia|change(off<18446744073709551616);lia].
Qed.
Lemma Yabr {F} key off width q cap stride d field:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off<88 ->field<>off ->field+8<=88 -> (forall s:state 64 F,Yx0 s cap stride ->eval s width=Some(ValWord(n2w d))) -> (2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 -> @Yabo F field cap stride q -> @Yabo F field cap stride(YaaP key off width q).
Proof.
intros Kt Ks Kn Kc Off Different Range Width Large Small Rest s t tab heap ret Code T Loc N Hp Below Limit E.
destruct(Yabq key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small(conj Code(conj T(conj Loc(conj N(conj Hp(conj Below Limit))))))E)as(next&w&fin& (Cw&Tw&Locw&Nw&Hw&Low&Lim) &Space&Slot&Keep&End&Result).
pose proof(Rest w fin tab next ret Cw Tw Locw Nw Hw Low Lim End)as Last.
unfold Yabn in*;unfold Yj in*;rewrite<-Result.
rewrite Last;destruct(field=?80);[reflexivity|apply Keep;assumption].
Qed.
Lemma Yabs {F} cap stride field:field<>16 ->field<88 -> @Yabo F field cap stride YaaQ.
Proof.
intros Diff Range s t tab heap ret _ T _ N _ _ _ E.
destruct(YcY _ _ _ _ _ _ E)as(u&First&Tail).
destruct(Yug _ _ _ _ First)as(v&V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(YeX 16))as[[[w]| | ]|];try discriminate V;injection V as<-;eauto. }
destruct Word as(w& ->).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _(n2w 16)T)V First)as(_&_&Other1).
destruct(Ybl _ _ _ _ First)as(Lu&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(YcY _ _ _ _ _ _ Tail)as(z&Put&Ret).
destruct(YbS _ _ _(Var Local(strlit "ncap"))_ _(Ybh _ _ _(n2w 80)Tu)Nu Put)as(_&Stored&Other2).
unfold Yabn,Yj;rewrite(YpX _ _ _ Ret);cbn[memory empty_locals set_locals].
destruct(N.eqb_spec field 80)as[->|D];[exact Stored|rewrite Other2,Other1;[reflexivity| |];intro Eq;apply Ydy in Eq;try reflexivity;try(change(field<18446744073709551616);lia);lia].
Qed.
Definition Ykk cap stride:=forall d,d=stride \/d=32 \/d=8 -> (2*cap+1)*d<dimword 64.
Theorem Yabt {F} (s t:state 64 F)tab heap cap stride field ret: (field=0 \/field=8 \/field=64 \/field=72 \/field=80) ->code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->Yabn s t tab cap field.
Proof.
intros Field Code T Hp Low Lim D C Ds S Fits Large E.
assert(Post:@Yabo F field cap stride YRq).
{ unfold YRq;apply(Yabr _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(Yabr _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(Yabr _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply Yabs;lia. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydv _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaR eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydv pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(Post st last tab heap ret);try exact Code;try exact Hp;try assumption end;unfold Yx0,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qn4.
