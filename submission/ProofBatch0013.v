From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0012 ProofBatch0004 ProofBatch0009 ProofBatch0005 ProofBatch0007 ProofBatch0003 ProofBatch0008 ProofBatch0001 ProofBatch0011 ProofBatch0010.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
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

Module Qad.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Definition Yo {F} (s:state 64 F)p:=FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p).
Lemma Yb0t {F} k e q(s t:state 64 F)p bytes ret:
code s=Yi -> Yo s p -> w2n p<=w2n Yy -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)next,locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=Yi /\ Yo entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n Yy /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t.
Proof.
intros C Hp Fit V E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st z bytes val C ltac:(reflexivity)Alloc)
as(base & Start & Room & Lim & -> & Mem & G)end.
change(Yo s base)in Start;unfold Yo in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yaa p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Definition Yea4 d:exp 64:=Panop Mul[Op Add[Var Local(strlit "ncap");Const(n2w 1)];Const(n2w d)].
Lemma YcfR {F} (s:state 64 F)cap d:Ya s(strlit "ncap") (n2w cap) ->
eval s(Yea4 d)=Some(ValWord(n2w((cap+1)*d))).
Proof.
intro C;cbn[Yea4 eval extra.OPT_MMAP];rewrite C.
change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*n2w d)%w)=Some(ValWord(n2w((cap+1)*d))));
rewrite(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Definition YdhI:=DecCall(strlit "nodes")One(strlit "alloc") [Yea4 32]
(Seq(write_field 40(Var Local(strlit "nodes"))) (Ygf7(strlit "alloc"))).
Definition YctU:=Seq(write_field 48(Var Local(strlit "order")))YdTy.
Definition YdIY order cap:YavD:=(48,order)::YdTE cap.
Lemma YeMY {F} (s:state 64 F)tab order cap:
Ya s(strlit "t")tab -> Ya s(strlit "order")order -> Ya s(strlit "ncap")cap ->
store_trace s tab(ValWord tab) (YdIY order cap)YctU.
Proof.
intros T O C;split;[|exact(YgYv _ _ _ T C)].
intros u L;split;[apply Ybc|];unfold Ya in *;cbn[eval];rewrite L;assumption.
Qed.
Definition YlR(tab nodes order:word 64)cap :=
w2n tab+88<=w2n nodes /\ w2n nodes+(cap+1)*32<=w2n order /\ w2n order+(cap+1)*8<=w2n Yy.
Theorem Yeaa {F} (s t:state 64 F)tab nodes cap ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "ncap") (n2w cap) ->
Yo s nodes -> w2n tab+88<=w2n nodes -> w2n nodes<=w2n Yy -> (cap+1)*32<dimword 64 ->
evaluate(YdhI,s)=(Some(panSem.Return ret),t) ->
exists order,ret=ValWord tab /\ YlR tab nodes order cap /\
Yj t tab 40=panSem.Word nodes /\ Yj t tab 48=panSem.Word order /\ Yj t tab 56=panSem.Word(n2w 0) /\
Yj t tab 64=panSem.Word(n2w 1) /\ Yj t tab 72=panSem.Word(n2w 0) /\ Yj t tab 80=panSem.Word(n2w cap) /\
(forall off,off<40 -> Yj t tab off=Yj s tab off).
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct(Yb0t _ _ _ _ _ _ _ _ C Hp Fit(YcfR _ _ 32 Cap)E)
as(u & final & order & Lu & Mu & Cu & Ou & Room & Limit & Run & Out).
assert(Tu:Ya u(strlit "t")tab /\ Ya u(strlit "nodes")nodes /\ Ya u(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as(Tu & Nu & Capu).
destruct(YcM _ _ _ _ _ _ Run)as(v & Put & Tail).
destruct(YbE _ _ _(Var Local(strlit "nodes"))_ _(Ybc u _ _(n2w 40)Tu)Nu Put)as(_ & Node & Other).
destruct(Ybi _ _ _ _ Put)as[Lv Gv].
assert(Ov:Yo v order)by(unfold Yo;rewrite Gv;exact Ou).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cu).
assert(Kv:Ya v(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lv;exact Capu).
destruct(Yb0t _ _ _ _ _ _ _ _ Cv Ov Limit(YcfR v cap 8 Kv)Tail)as(w & z & stop & Lw & Mw & _ & _ & OrdRoom & End & Init & Mfinal).
assert(W:Ya w(strlit "t")tab /\ Ya w(strlit "order")order /\ Ya w(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as(Tw & Ow & Kw).
destruct(Yah4 w w z _ _ _ YctU ret eq_refl(YeMY _ _ _ _ Tw Ow Kw)Init)as(-> & _ & Writes).
rewrite !w2n_n2w,N.mod_small in Room by exact Counts;rewrite w2n_n2w,N.mod_small in OrdRoom by lia.
exists order;split;[reflexivity|split;[unfold YlR;lia|]].
assert(Read:forall off,off<dimword 64 -> Yj t tab off=offset_value(YdIY order(n2w cap))off(Yj v tab off)).
{ intros off Bound;unfold Yj;rewrite <-Out,<-Mfinal,Writes,YSp;[rewrite Mw;reflexivity|exact Bound|repeat constructor]. }
repeat split.
- rewrite Read by reflexivity;exact Node.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- intros off Small;rewrite Read by(change(off<18446744073709551616);lia).
cbn[YdIY YdTE offset_value];unfold Yj;rewrite Other.
+ rewrite Mu;repeat match goal with |-context[if ?i=? ?j then _ else _]=>destruct(N.eqb_spec i j);[lia|]end;reflexivity.
+ intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity].
Qed.
Lemma YcqZ tab nodes order cap idx pos :
YlR tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
let tag:=YbJ nodes idx(n2w 24)in let ordinal:=Ye8 order pos in
(tab+n2w 48)%w<>tag /\ tag<>ordinal /\ tag<>(tab+n2w 24)%w /\ ordinal<>(tab+n2w 24)%w /\ tag<>(tab+n2w 56)%w.
Proof.
intros(Header & Nodes & Order)Ix Pos tag ordinal.
change(w2n Yy)with 2952790016 in Order.
assert(NF:w2n tag=w2n nodes+w2n idx*32+24).
{ apply(YqO nodes idx(n2w 24)cap);[change(w2n nodes+(cap+1)*32<=18446744073709551616);lia|exact Ix|reflexivity]. }
assert(OF:w2n ordinal=w2n order+w2n pos*8).
{ unfold ordinal,Ye8,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64))with 8;
change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
assert(Field:forall off,off<88 -> w2n(tab+n2w off)%w=w2n tab+off).
{ intros off Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
repeat split;intro Eq;apply(f_equal w2n)in Eq;rewrite ?Field in Eq by reflexivity;lia.
Qed.
Corollary YjCZ {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret:
YlR tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
Ya s(strlit "t")tab -> Ya s(strlit "nodes")nodes -> Ya s(strlit "n")idx ->
Ya s(strlit "klen")bytes -> Ya s(strlit "pos")pos ->
memaddrs s(tab+n2w 48)%w -> Yj s tab 48=panSem.Word order ->
evaluate(YbgC,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ Ykm t nodes idx 24(bytes*n2w 8)%w /\
memory t(Ye8 order pos)=panSem.Word idx /\ Yj t tab 24=panSem.Word(pos+n2w 1)%w.
Proof.
intros R I P T B Id K Ps D O E;destruct(YcqZ _ _ _ _ _ _ R I P)as(A & G & H & L & _).
exact(Yghz _ _ _ _ _ _ _ _ _ T B Id K Ps D O A G H L E).
Qed.
End Qad.

Module Qtc.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Import Qad.
Fixpoint Ybsq(fs:list(N*exp 64)) (q:prog 64):=match fs with
| []=>q | (off,e)::tail=>Seq(write_field off e)(Ybsq tail q)end.
Fixpoint header_values {F} (s:state 64 F) (fs:list(N*exp 64)) (ws:YavD):Prop:=
match fs,ws with
| [],[]=>True
| (off,e)::tail,(j,w)::rest=>off=j /\ (forall u:state 64 F,locals u=locals s -> eval u e=Some(ValWord w)) /\ header_values s tail rest
| _,_=>False end.
Lemma YdyV {F} (orig:state 64 F)tab fs ws tail:
header_values orig fs ws -> forall(s t:state 64 F)ret,locals s=locals orig -> Ya orig(strlit "t")tab ->
evaluate(Ybsq fs tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ code u=code s /\
(forall a,memory u a=written_value tab ws a(memory s a)) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert ws;induction fs as[|[off e]fs IH];intros ws Check s t ret L T E;destruct ws as[|[j w]ws];try contradiction.
- exists s;repeat split;assumption || reflexivity.
- destruct Check as(<- & W & More);destruct(YcM _ _ _ _ _ _ E)as(u & Put & Run).
assert(Ts:Ya s(strlit "t")tab)by(unfold Ya;rewrite L;exact T).
destruct(YbE _ _ _ _ _ _(Ybc s _ _(n2w off)Ts) (W s L)Put)as(_ & New & Old).
destruct(Ybi _ _ _ _ Put)as(Lu & Gu).
destruct(IH _ More u t ret(eq_trans Lu L)T Run)as(v & Lv & Gv & Cv & Mem & End).
exists v;split;[congruence|split;[congruence|split;[exact(eq_trans Cv(evaluate_code_invariant _ _ _ _ Put))|split;[|exact End]]]].
intro a;rewrite Mem;cbn[written_value];destruct(decide _)as[->|D];[rewrite New|rewrite Old by exact D];reflexivity.
Qed.
Definition YbnO:list(N*exp 64):=[(0,Var Local(strlit "key_len"));(8,Var Local(strlit "stride"));(16,Var Local(strlit "cap"));(24,Const(n2w 0))].
Definition Ybtw:exp 64:=Panop Mul[Op Add[Var Local(strlit "ncap");Const(n2w 1)];Var Local(strlit "stride")].
Definition YhAW:=DecCall(strlit "keys")One(strlit "alloc") [Ybtw]
(Seq(write_field 32(Var Local(strlit "keys")))YdhI).
Definition YdAw:=Ybsq YbnO YhAW.
Definition YbCF len stride cap:YavD:=[(0,len);(8,stride);(16,cap);(24,n2w 0)].
Definition YeDw {F} (t:state 64 F)tab(nodes:word 64)cap:=exists keys stride,
Yj t tab 8=panSem.Word stride /\ Yj t tab 32=panSem.Word keys /\ w2n tab+88<=w2n keys /\
w2n keys+w2n(n2w(cap+1)*stride)%w<=w2n nodes.
Definition YdwS {F} (t:state 64 F)tab len cap:=exists nodes order,
YlR tab nodes order cap /\ Yj t tab 0=panSem.Word len /\ Yj t tab 24=panSem.Word(n2w 0) /\
Yj t tab 40=panSem.Word nodes /\ Yj t tab 48=panSem.Word order /\ Yj t tab 56=panSem.Word(n2w 0) /\
Yj t tab 64=panSem.Word(n2w 1) /\ Yj t tab 72=panSem.Word(n2w 0) /\ Yj t tab 80=panSem.Word(n2w cap) /\
YeDw t tab nodes cap.
Theorem Yf93 {F} (s t:state 64 F)tab keys len stride raw cap ret:
code s=Yi -> Yo s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n Yy ->
Ya s(strlit "t")tab -> Ya s(strlit "key_len")len -> Ya s(strlit "stride")stride ->
Ya s(strlit "cap")raw -> Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(YdAw,s)=(Some(panSem.Return ret),t) -> ret=ValWord tab /\ YdwS t tab len cap.
Proof.
intros C Hp HFit Fit T L S R K Small Run.
assert(Values:header_values s YbnO(YbCF len stride raw)).
{ unfold YbnO,YbCF;cbn[header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption || reflexivity. }
destruct(YdyV s tab _ _ _ Values s t ret eq_refl T Run)as(u & Lu & Gu & Cu & Init & KeyRun).
assert(bytes:eval u Ybtw=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[Ybtw eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yo u keys)by(unfold Yo;rewrite Gu;exact Hp).
destruct(Yb0t _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)
as(v & last & nodes & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End).
assert(Tv:Ya v(strlit "t")tab /\ Ya v(strlit "keys")keys /\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv & Key & Kv);destruct(YcM _ _ _ _ _ _ Stores)as(z & Put & Tail).
destruct(YbE _ _ _(Var Local(strlit "keys"))_ _(Ybc v _ _(n2w 32)Tv)Key Put)as(_ & KeySlot & Old).
destruct(Ybi _ _ _ _ Put)as(Lz & Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yo z nodes)by(unfold Yo;rewrite Gz;exact Nv).
destruct(Yeaa z last tab nodes cap ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)Tz Kz Nz ltac:(lia)NodeFit Small Tail)
as(order & -> & Ranges & No & Or & Root & Next & Free & Capacity & Lower).
split;[reflexivity|exists nodes,order;unfold Yj in *;rewrite <-End;split;[exact Ranges|]].
assert(Keys:YeDw t tab nodes cap).
{ exists keys,stride;unfold Yj;rewrite <-End;split.
- rewrite Lower by reflexivity;rewrite Old,Mv,Init,YSp;try reflexivity;try solve[repeat constructor];
intro Eq;apply Ydg in Eq;try reflexivity;discriminate.
- split;[rewrite Lower by reflexivity;exact KeySlot|auto]. }
repeat split;try assumption;rewrite Lower by reflexivity;rewrite Old,Mv,Init,YSp;try reflexivity;try solve[repeat constructor];
intro Eq;apply Ydg in Eq;try reflexivity;discriminate.
Qed.
End Qtc.

Module QbBW.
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
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.

Import QT.
Import string.
Import Ast.
Definition ci:=strlit "i".
Definition cn:=strlit "n".
Definition YciC:=match Yh guestFn_memeq with
| Dec _ _ _(Seq(If g(Seq a(Seq b(Seq c(Seq(While _ wide) (While _ word)))))_) (Seq(While _ bytes) (Seq(While _ last) (panLang.Return r)))) =>
(Build_scan_parts g wide word bytes last r,(a,b,c))
| _=>(Build_scan_parts(Const(n2w 0))panLang.Skip panLang.Skip panLang.Skip panLang.Skip(Const(n2w 0)),(panLang.Skip,panLang.Skip,panLang.Skip))end.
Definition Yh44:=let parts:=fst YciC in let '(a,b,c):=snd YciC in
Dec ci One(Const(n2w 0)) (Seq(If(alignment_test parts) (Seq a(Seq b(Seq c
(Seq(chunk ci cn 32(wide_block parts)) (chunk ci cn 8(word_block parts))))))panLang.Skip)
(scan_suffix ci cn parts)).
Lemma Yeio:Yh44=Yh guestFn_memeq. Proof. reflexivity. Qed.
Fixpoint break_free(p:prog 64):bool:=match p with
| Seq a b | If _ a b=>break_free a && break_free b
| Assign Local _ _ | panLang.Return _ | panLang.Skip=>true | _=>false end.
Lemma break_free_sound {F} p:break_free p=true -> forall(s t:state 64 F),evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;cbn[break_free];intros C st final E;try discriminate C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
all:try solve[discriminate E].
- destruct v;try discriminate C;destruct(eval st _)in E;try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
- rewrite fix_clock_evaluate in E;apply Bool.andb_true_iff in C as[A B].
destruct(evaluate(p1,st))as[[r|]u]eqn:R in E;[injection E as -> ->;exact(IHp1 A _ _ R)|exact(IHp2 B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st _)as[[[w]|fs|nm fs]|]in E;try discriminate E;destruct(negb _)in E;[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct(eval st _)in E;try discriminate E;destruct(_<=?_)in E;discriminate E.
Qed.
Definition Yci5 d body:=counter_effect ci body=Some d /\ counter_effect cn body=Some 0 /\ source_cost body=Some 0 /\ break_free body=true.
Lemma YcLT {F} x size d full body:x<=size -> 0<d -> size+d<dimword 64 -> (full=false -> d=1) -> Yci5 d body ->
@segment F ci cn size x(While(chunk_guard ci cn d full)body) (chunk_count x size d) (YzR x size d).
Proof.
intros Le D Fit Unit(I & N & Free & B)s Cur;apply(YfDu ci cn body d full size D Fit Unit I N Free(break_free_sound _ B)x s Le Cur).
Qed.
Lemma Yh7d {F} size x p:counter_effect ci p=Some 0 -> counter_effect cn p=Some 0 -> source_cost p=Some 0 ->
@segment F ci cn size x p 0 x.
Proof.
intros I N Z s[Ix Len];pose proof(Yor _ _ _ I s _ Ix)as J;pose proof(Yor _ _ _ N s _ Len)as L;
pose proof(YCX _ _ Z s)as K;destruct(evaluate(p,s))as[res u];split;[exact K|intros ->;cbn[Yuo]in J,L;rewrite(proj1 WORD_ADD_0)in J,L;split;assumption].
Qed.
Definition YOZ:=fst YciC.
Definition cmp20:=fst(fst(snd YciC)).
Definition cmp32:=snd(fst(snd YciC)).
Definition cmp52:=snd(snd YciC).
Lemma Yei5:Yci5 32(wide_block YOZ) /\ Yci5 8(word_block YOZ) /\
Yci5 8(byte_block YOZ) /\ Yci5 1(last_byte YOZ).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjEz {F} (s:state 64 F)size:Ya s cn(n2w size) -> size+32<dimword 64 ->
clock s<=size/8+size mod 8+clock(snd(evaluate(Yh guestFn_memeq,s))).
Proof.
intros Nw Fit;rewrite <-YdVc.
destruct Yei5 as(Wide & Word & Byte & Last).
set(y:=YzR 0 size 32);set(z:=YzR y size 8).
assert(Y:y<=size)by(apply YaM0;lia).
assert(Z:z<=size)by(apply YaM0;lia).
assert(Suffix:forall x,x<=size -> @segment F ci cn size x(scan_suffix ci cn YOZ) (Ycce x size)size).
{ intros x Le;unfold scan_suffix,Ycce,chunk;eapply Ybtn;[apply YcLT;[assumption|lia|lia|discriminate|exact Byte]|].
rewrite <- (N.add_0_r(chunk_count(YzR x size 8)size 1))at 1;eapply Ybtn.
- apply YcLT;[apply YaM0|..];lia || assumption.
- intros st C;rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _);[destruct(_<=?_)|];cbn[clock empty_locals set_locals];split;[lia|discriminate|lia|discriminate|lia|discriminate]. }
set(blocks:=Seq(chunk ci cn 32(wide_block YOZ)) (chunk ci cn 8(word_block YOZ))).
assert(Aligned:@segment F ci cn size 0 blocks(chunk_count 0 size 32+chunk_count y size 8)z).
{ unfold blocks,chunk;eapply Ybtn;apply YcLT;try assumption;lia || discriminate. }
set(pre:=Seq cmp20(Seq cmp32(Seq cmp52 blocks))).
assert(Prefix:@segment F ci cn size 0 pre(chunk_count 0 size 32+chunk_count y size 8)z).
{ unfold pre;do 3(apply(Ybtn ci cn size 0 _ 0 0);[apply Yh7d;reflexivity|]);exact Aligned. }
set(main:=Seq(If(alignment_test YOZ)pre panLang.Skip) (scan_suffix ci cn YOZ)).
assert(Checked:@segment F ci cn size 0 main(scan_cost size)size).
{ unfold main,scan_cost;fold y z;apply Yfxo.
- eapply Ybtn;[exact Prefix|apply Suffix,Z].
- intro st;intro Cur;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);exact(Suffix 0(N.le_0_l _)st Cur). }
change(clock s<=scan_cost size+clock(snd(evaluate(Dec ci One(Const(n2w 0))main,s)))).
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(bool_decide _);[|cbn[snd];lia].
set(entry:=set_locals _ s);assert(C:cursor entry ci cn 0 size).
{ unfold cursor,entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact Nw]. }
specialize(Checked entry C);destruct(evaluate(main,entry))as[r t];exact(proj1 Checked).
Qed.
End QbBW.

Module QaWz.
Import Base.
Import words.
Import panSem.
Import QT QU QbBW Qoy Qay QaH.
Import Ast.
Open Scope N_scope.
Definition YXh size :=
match loop_prices YI(Yh guestFn_memeq)with
| Some(base,rate)=>Some(base+rate*(size/8+size mod 8))
| None=>None end.
Lemma Yci4 {F} (s:state 64 F)size price k :
YXh size=Some price -> Ya s cn(n2w size) ->
size+32<dimword 64 -> source_work YI(Yh guestFn_memeq)s=Some k -> k<=price.
Proof.
unfold YXh;destruct(loop_prices _ _)as[[base rate]|]eqn:Quote;[|discriminate].
intros[= <-]N Fit Work;pose proof(Yas0 _ _ _ _ s k Quote Work)as Bound.
pose proof(YjEz s size N Fit);nia.
Qed.
End QaWz.

Module QbFk.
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
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.

Import QT.
Import string.
Import Ast.
Import QbBW QaWz Qay Qoy QaH QdG.
Import panProps.
Definition Y7t:=match Yh guestFn_htab_del with
| Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(Dec _ _ _ q))))=>q
| _=>panLang.Skip end.
Definition Yci7:=match Y7t with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yei3:=match Y7t with DecCall _ _ _ es _=>es|_=>[]end.
Definition YbWs size:=
match YXh size,loop_prices YI Yci7 with
| Some c,Some(b,0)=>Some(YI Y7t+(c+b))
| _,_=>None end.
Definition YbcN {F} (s:state 64 F):=FLOOKUP(code s) (strlit "memeq")=
Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)).
Lemma YipV {F} (s:state 64 F)size price k :
YbcN s -> Ya s(strlit "klen") (n2w size) -> size+32<dimword 64 ->
YbWs size=Some price -> source_work YI Y7t s=Some k -> k<=price.
Proof.
intros Fn Len Fit;unfold YbWs.
destruct(YXh size)as[cp|]eqn:CP;[|discriminate].
destruct(loop_prices YI Yci7)as[[base rate]|]eqn:Q;[|discriminate].
destruct rate;[|discriminate];intros[= <-]W.
change Y7t with(DecCall(strlit "eq")One(strlit "memeq")Yei3 Yci7)in W.
change(YI Y7t)with(YI(DecCall(strlit "eq")One(strlit "memeq")Yei3 Yci7)).
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in W;[|injection W as <-;change(YI Y7t<=YI Y7t+(cp+base));lia].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in W;[|injection W as <-;change(YI Y7t<=YI Y7t+(cp+base));lia].
unfold lookup_code in L;unfold YbcN in Fn;rewrite Fn in L.
cbv beta iota zeta delta[Yei3 Y7t Yh guestFn_htab_del body]in A.
cbn[extra.OPT_MMAP]in A.
repeat match type of A with context[eval s ?e] => first[change(eval s e)with(FLOOKUP(locals s)(strlit "klen"))in A;rewrite Len in A
| destruct(eval s e)eqn:? in A;try discriminate A]end.
injection A as <-;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
destruct(clock s=?0)in W;[injection W as <-;change(YI Y7t<=YI Y7t+(cp+base));lia|].
lazymatch type of W with context[evaluate(?p,?st)]=>set(entry:=st)in *;destruct(evaluate(p,entry))as[res u]eqn:Run in W end.
lazymatch type of W with context[source_work _ ?p entry]=>change p with(Yh guestFn_memeq)in W end.
destruct(YaQ YI(Yh guestFn_memeq)entry)as[h H];rewrite H in W.
assert(Arg:Ya entry cn(n2w size))by reflexivity.
pose proof(Yci4 entry size cp h CP Arg Fit H)as Bound.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;change(YI Y7t+(h+0)<=YI Y7t+(cp+base));lia].
destruct(_ && _)%bool in W;[|injection W as <-;change(YI Y7t+(h+0)<=YI Y7t+(cp+base));lia].
lazymatch type of W with context[source_work _ Yci7 ?st]=>destruct(YaQ YI Yci7 st)as[j J];rewrite J in W;pose proof(Yas0 _ _ _ _ st j Q J)as Tail end.
injection W as <-;change(YI Y7t+(h+j)<=YI Y7t+(cp+base));lia.
Qed.
End QbFk.

Module QaZz.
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
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.

Import QT.
Import string.
Import Ast.
Import QbBW QaWz Qay Qoy QaH QdG.
Import panProps.
Import QbFk.
Definition YcmW n:exp 64:=panLang.Load One(increment(strlit "t") (n2w n)).
Definition no_leaf:exp 64:=Cmp Equal(Var Local(strlit "leaf")) (Const(n2w 0)).
Definition YdDl:=If no_leaf(panLang.Return(Const(n2w 0)))panLang.Skip.
Definition after_lookup:=Seq YdDl(Dec(strlit "keys")One(YcmW 32)Y7t).
Definition YcrV:=DecCall(strlit "leaf")One(strlit "htab_find_leaf") [Var Local(strlit "t");Var Local(strlit "key")]after_lookup.
Lemma deletion_shape:Yh guestFn_htab_del=
Dec(strlit "klen")One(YcmW 0) (Dec(strlit "stride")One(YcmW 8)YcrV).
Proof. reflexivity. Qed.
Lemma Yhzl {F} (s:state 64 F)size price k :
YbcN s -> Ya s(strlit "klen") (n2w size) -> size+32<dimword 64 ->
YbWs size=Some price -> source_work YI after_lookup s=Some k -> k<=11+price.
Proof.
intros Fn Len Fit Quote W;rewrite Ybn in W;unfold after_lookup in W;cbn[work_layer]in W.
rewrite(evaluate_eqn YdDl)in W;cbn[YdDl evaluate_body]in W.
destruct(eval s no_leaf)as[[[w]|fs|nm fs]|]eqn:G in W;cbn[YdDl work_layer]in W;rewrite ?G in W;
try(injection W as <-;change(5<=11+price);lia).
destruct(negb _)in W.
- rewrite(evaluate_eqn(panLang.Return _))in W;cbn[evaluate_body eval]in W;destruct(_<=?_)in W;injection W as <-;change(7<=11+price);lia.
- rewrite(evaluate_eqn panLang.Skip)in W;cbn[evaluate_body]in W.
destruct(eval s(YcmW 32))as[v|]eqn:V in W;[destruct(bool_decide _)in W|];try(injection W as <-;change(11<=11+price);lia).
set(entry:=set_var(strlit "keys")v s).
assert(Le:Ya entry(strlit "klen") (n2w size))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(YaQ YI Y7t entry)as[h H].
pose proof(YipV entry size price h Fn Le Fit Quote H)as Bound.
rewrite Ybn in H;fold entry in W.
change(work_layer YI(source_work YI)Y7t(set_locals(locals s |+ (strlit "keys",v))s))with(work_layer YI(source_work YI)Y7t entry)in W.
rewrite H in W;injection W as <-;change(1+(5+(5+h))<=11+price);lia.
Qed.
Definition YcrQ {F} (s:state 64 F):=FLOOKUP(code s) (strlit "htab_find_leaf")=
Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)).
Definition Ygls {F} (s:state 64 F)tab price:=forall ls,
let entry:=set_locals ls(dec_clock s)in
Ya entry(strlit "t")tab -> forall r u h,
evaluate(Yh guestFn_htab_find_leaf,entry)=(r,u) -> r<>Some TimeOut ->
source_work YI(Yh guestFn_htab_find_leaf)entry=Some h -> h<=price.
Lemma Yip0 {F} (s:state 64 F)tab size price leaf_price r t k :
YbcN s -> YcrQ s -> Ya s(strlit "t")tab -> Ya s(strlit "klen") (n2w size) ->
size+32<dimword 64 -> YbWs size=Some price -> Ygls s tab leaf_price ->
evaluate(YcrV,s)=(r,t) -> r<>Some TimeOut -> source_work YI YcrV s=Some k ->
k<=3+(leaf_price+(11+price)).
Proof.
intros Fn Lfn T K Fit Quote Paid E Good W;unfold YcrV in E,W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
cbn[extra.OPT_MMAP eval]in W,E;rewrite T in W,E;destruct(FLOOKUP(locals s) (strlit "key"))as[key|]eqn:Key;[|injection W as <-;change(3<=3+(leaf_price+(11+price)));lia].
cbn[option.OPTION_BIND Basics.compose]in W,E;unfold lookup_code in W,E;unfold YcrQ in Lfn;rewrite Lfn in W,E.
destruct(_ && _)%bool;[|injection W as <-;change(3<=3+(leaf_price+(11+price)));lia].
destruct(clock s=?0);[injection W as <-;change(3<=3+(leaf_price+(11+price)));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?p,?st)]=>set(entry:=st)in *;destruct(evaluate(p,entry))as[out mid]eqn:Run end.
assert(Ok:out<>Some TimeOut)by(intro Eq;subst out;injection E as <- _;contradiction).
destruct(YaQ YI(Yh guestFn_htab_find_leaf)entry)as[h H];rewrite H in W.
lazymatch type of Run with evaluate(_,entry)=_=>unfold entry in Run at 1 end.
lazymatch type of Run with evaluate(_,set_locals ?ls _)=_=>pose proof(Paid ls ltac:(reflexivity)out mid h Run Ok H)as Bound end.
destruct out as[out|];[destruct out|];cbn beta iota in W;try(injection W as <-;change(3+(h+0)<=3+(leaf_price+(11+price)));lia).
destruct(_ && _)%bool in W;[|injection W as <-;change(3+(h+0)<=3+(leaf_price+(11+price)));lia].
lazymatch type of W with context[source_work _ after_lookup ?st]=>set(cont:=st)in W end.
assert(Code:YbcN cont).
{ unfold YbcN in *;change(code cont)with(code mid);rewrite(evaluate_code_invariant _ _ _ _ Run);exact Fn. }
assert(Len:Ya cont(strlit "klen") (n2w size))by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(YaQ YI after_lookup cont)as[j J];rewrite J in W.
pose proof(Yhzl cont size price j Code Len Fit Quote J);injection W as <-;change(3+(h+j)<=3+(leaf_price+(11+price)));lia.
Qed.
Definition Y99 lookup size:=option_map(fun c=>5+(5+(3+(lookup+(11+c))))) (YbWs size).
Theorem YevA {F} (s:state 64 F)tab size lookup price r t k :
YbcN s -> YcrQ s -> Ya s(strlit "t")tab ->
eval s(YcmW 0)=Some(ValWord(n2w size)) -> size+32<dimword 64 ->
Ygls s tab lookup -> Y99 lookup size=Some price ->
evaluate(Yh guestFn_htab_del,s)=(r,t) -> r<>Some TimeOut ->
source_work YI(Yh guestFn_htab_del)s=Some k -> k<=price.
Proof.
intros Fn Lfn T Size Fit Paid;unfold Y99;destruct(YbWs size)as[c|]eqn:Quote;[|discriminate].
intros[= <-]E Good W;rewrite deletion_shape in W,E;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Size in E,W;cbn[ValWord shape_of]in W,E.
rewrite(proj2(bool_decide_spec(One=One))eq_refl)in W,E;cbn iota in W,E.
set(first:=set_var(strlit "klen") (ValWord(n2w size))s).
change(set_locals(locals s |+ (strlit "klen",ValWord(n2w size)))s)with first in E,W.
lazymatch type of E with context[evaluate(?p,first)]=>destruct(evaluate(p,first))as[out u]eqn:Run in E end;injection E as -> _.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval first(YcmW 8))as[stride|]eqn:V;[|injection W as <-;change(10<=5+(5+(3+(lookup+(11+c)))));lia].
destruct(bool_decide _)eqn:Sh in Run;rewrite Sh in W;[|injection W as <-;change(10<=5+(5+(3+(lookup+(11+c)))));lia].
set(entry:=set_var(strlit "stride")stride first).
change(set_locals(locals first |+ (strlit "stride",stride))first)with entry in W,Run.
destruct(evaluate(YcrV,entry))as[res z]eqn:Site in Run;injection Run as -> _.
assert(Te:Ya entry(strlit "t")tab /\ Ya entry(strlit "klen") (n2w size)).
{ unfold entry,first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact T|reflexivity]. }
destruct(YaQ YI YcrV entry)as[h H].
pose proof(Yip0 entry tab size c lookup r z h Fn Lfn(proj1 Te) (proj2 Te)Fit Quote Paid Site Good H)as Bound.
rewrite Ybn in H;rewrite H in W;injection W as <-;change(5+(5+h)<=5+(5+(3+(lookup+(11+c)))));lia.
Qed.
End QaZz.

Module Qcpk.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU QT QN Qgn QY QQ Qay QaH Qrp Qdx QgP QmG QaZz QbFk QFl Qdn.
Open Scope N_scope.
Theorem Ygva {F} (s:state 64 F)tab size nodes root live tag price r t k :
mapped s -> Ya s(strlit "t")tab -> size+32<dimword 64 ->
(forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->
memaddrs s(tab+n2w off)%w /\ Yj s tab off=panSem.Word w) ->
(root<>n2w 0 -> Yqv s nodes(n2w size*n2w 8)%w live tag /\ live root) ->
Y99(YMl root(size*8))size=Some price ->
evaluate(Yh guestFn_htab_del,s)=(r,t) -> r<>Some TimeOut ->
source_work YI(Yh guestFn_htab_del)s=Some k -> k<=price.
Proof.
intros M T Fit H O Calc E Nt W.
apply(YevA s tab size(YMl root(size*8))price r t k);try assumption.
- unfold YbcN;rewrite(proj1 M);vm_compute;reflexivity.
- unfold YcrQ;rewrite(proj1 M);vm_compute;reflexivity.
- destruct(H 0(n2w size)ltac:(auto))as[D V];exact(Ydn _ _ _ _ T D V).
- intros ls entry Te;apply(YcW8 entry tab(n2w size)nodes root live tag(size*8));[exact M|exact Te|exact H|exact O|].
rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.


Import Qb6.
End Qcpk.

Module QOP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Definition Ya5D {F} (entry:state 64 F)tab(p:prog 64):=
forall(s t:state 64 F),locals s=locals entry -> evaluate(p,s)=(None,t) ->
locals t=locals entry /\ Yj t tab 24=Yj s tab 24.
Lemma YeDi {F} (entry:state 64 F)tab a b :
Ya5D entry tab a -> Ya5D entry tab b -> Ya5D entry tab(Seq a b).
Proof.
intros A B s t L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]u]eqn:R;[discriminate E|].
destruct(A _ _ L R)as[Lu Mu];destruct(B _ _ Lu E)as[Lt Mt];split;congruence.
Qed.
Lemma Yge2 {F} (entry:state 64 F)tab g a b :
Ya5D entry tab a -> Ya5D entry tab b -> Ya5D entry tab(If g a b).
Proof.
intros A B s t L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try discriminate E;destruct(negb _)in E;auto.
Qed.




Lemma Yge1 {F} (entry:state 64 F)tab off src v :
(tab+n2w 24)%w<>(tab+off)%w -> Ya entry(strlit "t")tab -> Ya entry src v ->
Ya5D entry tab(panLang.Store(increment(strlit "t")off) (Var Local src)).
Proof.
intros D T V s t L E;split;[exact(eq_trans(proj1(Ybi _ _ _ _ E))L)|].
assert(Ts:Ya s(strlit "t")tab)by(unfold Ya;rewrite L;exact T).
assert(Vs:eval s(Var Local src)=Some(ValWord v))by(cbn[eval];rewrite L;exact V).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Ts)Vs E)as(_ & _ & U);exact(U _ D).
Qed.
End QOP.

Module QsH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Inductive truncate_reached {F} (start:state 64 F):state 64 F -> Prop :=
| truncate_first:truncate_reached start start
| truncate_next s u:truncate_reached start s -> Yal YLK s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) -> truncate_reached start u.
Lemma YlDs {F} (s:state 64 F)tab saved current v :
Ya s(strlit "t")tab -> Ya s(strlit "n")saved ->
memaddrs s(tab+n2w 24)%w -> Yj s tab 24=panSem.Word current ->
eval s YLK=Some(ValWord v) -> v<>n2w 0 -> w2n saved<w2n current.
Proof.
intros T N D M G NZ;unfold YLK in G;cbn[eval]in G;rewrite N,(Ydch _ _ _ T D M)in G.
cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n saved) (w2n current));[assumption|injection G as <-;contradiction].
Qed.
Lemma Yddr {F} (s t:state 64 F):evaluate(truncate_body,s)<>(Some panSem.Continue,t).
Proof.
intro E;cbv beta iota zeta delta[truncate_body YRj Yh guestFn_htab_truncate body]in E;do 2(rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval _ _)in E;try discriminate E;destruct(bool_decide _)in E;try discriminate E;
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[r ?]eqn:R in E end;
injection E as -> _;try clear E;rename R into E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)in E;try discriminate E;
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]in E;try discriminate E;destruct(_=?_)in E;try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z0]in E;try discriminate E;destruct r;try discriminate E;destruct(negb _)in E;discriminate E.
Qed.
Definition YabR excess:=7+(7+5268402250320)*excess.
Definition YfIa {F} (s:state 64 F)tab saved n:=
mapped s /\ Ya s(strlit "t")tab /\ Ya s(strlit "n")saved /\
memaddrs s(tab+n2w 24)%w /\ exists current,Yj s tab 24=panSem.Word current /\ n=w2n current-w2n saved.
End QsH.

Module QNH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QoZ QdG QsH Qrp Qdx Qu6 QA7.




Lemma YlDq {F} (s:state 64 F)loop_price :
(forall v,eval s(YeB 8)=Some v ->
Qdx.YbV(set_var(strlit "stride")v s)YRj loop_price) ->
Qdx.YbV s(Yh guestFn_htab_truncate) (5+(1+(loop_price+2))).
Proof.
intros Loop r t k E Good W.
eapply(Yqr(strlit "stride")One(YeB 8) (Seq YRj(panLang.Return(panLang.Const(n2w 0))))s t r k(1+(loop_price+2)));[|exact E|exact Good|exact W];intros v V u o h U ok H.
refine((Ys3 _ YRj(panLang.Return(panLang.Const(n2w 0)))loop_price 2(Loop v V)_)o u h U ok H).
intros mid _ res finish j _ _ Cost;rewrite Ybn in Cost;injection Cost as <-;reflexivity.
Qed.
End QNH.

Module QNv.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU QT QN Qgn QY QQ Qay QaH Qrp Qdx QgP QmG QaZz QbFk QFl Qdn.
Open Scope N_scope.
Import Qcpk.
Import QA7.
Definition Yhku:=match truncate_body with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Definition Yhkv:=match truncate_body with Dec _ _ _(Dec _ _ e _)=>e|_=>Const(n2w 0)end.
Definition YlDp:=match truncate_body with Dec _ _ _(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Theorem YjTL {F} (s:state 64 F)tab size nodes root live tag price :
mapped s -> Ya s(strlit "t")tab -> size+32<dimword 64 ->
(forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->
memaddrs s(tab+n2w off)%w /\ Yj s tab off=panSem.Word w) ->
(root<>n2w 0 -> Yqv s nodes(n2w size*n2w 8)%w live tag /\ live root) ->
Y99(YMl root(size*8))size=Some price ->
Qdx.YbV s truncate_body(27+price).
Proof.
intros M T Fit H O Calc r t k E Good W.
replace(27+price)with
((1+operand_steps Yhku)+((1+operand_steps Yhkv)+(YI YlDp+price)))
by(change(7+(10+(10+price))=27+price);lia).
eapply(Yqr(strlit "pos")One Yhku _ s t r k _);[|exact E|exact Good|exact W].
intros pos _ u o j U ok J;set(first:=set_var(strlit "pos")pos s)in *.
eapply(Yqr(strlit "leaf")One Yhkv _ first u o j _);[|exact U|exact ok|exact J].
intros leaf _ v res h V nt K;set(second:=set_var(strlit "leaf")leaf first)in *.
refine((YaGI second(strlit "htab_del")_ price _)res v h V nt K).
intros vs pc ls sh Args Lookup.
assert(Ts:Ya second(strlit "t")tab)by(unfold second,first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
cbn[extra.OPT_MMAP]in Args;change(eval second(Var Local(strlit "t"))=Some(ValWord tab))in Ts.
rewrite Ts in Args;cbn[option.OPTION_BIND Basics.compose]in Args.
lazymatch type of Args with context[eval second ?e]=>destruct(eval second e)in Args end;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;change(code second)with(code s)in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
intros rr fin total Run GoodRun Work;lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end;
eapply(Ygva entry tab size nodes root live tag price rr fin total);[exact M|reflexivity|exact Fit|exact H|exact O|exact Calc|exact Run|exact GoodRun|exact Work].
Qed.
Definition Ygu2 {F} (s:state 64 F)tab size := exists nodes root live tag,
(forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->
memaddrs s(tab+n2w off)%w /\ Yj s tab off=panSem.Word w) /\
(root<>n2w 0 -> Yqv s nodes(n2w size*n2w 8)%w live tag /\ live root).
Corollary YhOx {F} (s:state 64 F)tab size price :
mapped s -> Ya s(strlit "t")tab -> size+32<dimword 64 -> Ygu2 s tab size ->
Y99(YMl(n2w 1) (size*8))size=Some price ->
Qdx.YbV s truncate_body(27+price).
Proof.
intros M T Fit(nodes & root & live & tag & Fields & Tree)Calc r t k E Good W.
unfold Y99 in Calc;destruct(YbWs size)as[c|]eqn:C;[|discriminate].
set(actual:=5+(5+(3+(YMl root(size*8)+(11+c))))).
assert(A:Y99(YMl root(size*8))size=Some actual)by(unfold Y99;rewrite C;reflexivity).
pose proof(YjTL s tab size nodes root live tag actual M T Fit Fields Tree A r t k E Good W)as B.
change(Some(5+(5+(3+(YMl(n2w 1) (size*8)+(11+c)))))=Some price)in Calc;assert(Eq:5+(5+(3+(YMl(n2w 1) (size*8)+(11+c))))=price)by congruence;rewrite <-Eq;unfold actual in B;unfold YMl,Ya51 in B|-*;
change(bool_decide((n2w 1:word 64)=n2w 0))with false in *;destruct(bool_decide(root=n2w 0));unfold Ycq2 in *;lia.
Qed.
Import QsH QNH.




Import QoZ Qu6.
End QNv.

Module QJ0.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Import Qad.
Import Qtc Qgk QaX.
Theorem Yevk {F} (s t:state 64 F)tab len raw ret :
code s=Yi -> Yo s tab -> w2n tab<=w2n Yy ->
Ya s(strlit "key_len")len -> Ya s(strlit "cap")raw ->
(N.max 2(w2n raw)+1)*32<dimword 64 ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ YdwS t tab len(N.max 2(w2n raw)).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(Yb0t _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)
as(entry & final & keys & L & M & Cu & Hu & Room & Limit & Tail & End).
change(w2n tab+88<=w2n keys)in Room.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & u & V & T & ->).
destruct(Yxb _ _ _ _ V)as(stride & ->).
destruct(returned_decl _ _ _ _ _ _ _ T)as(v & z & Vc & Guard & ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")raw)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
change(w2n(n2w 2:word 64))with 2 in Guard.
assert(Result:ret=ValWord tab /\ YdwS z tab len(N.max 2(w2n raw))).
{ destruct(N.ltb_spec(w2n raw)2)as[Low|High]in Guard.
- cbn[negb]in Guard.
rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
eapply(Yf93 _ _ tab keys len stride raw);try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(Yf93 before _ tab keys len stride raw);try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
destruct Result as(R & nodes & order & Range & A & B & D & Fd & G).
split;[exact R|exists nodes,order;unfold YeDw,Yj in *;rewrite <-End;exact(conj Range(conj A(conj B(conj D(conj Fd G)))))].
Qed.
End QJ0.

Module QPI.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Import Qad.
Import Qtc Qgk QaX.
Import Parameters SourceSemantics.

Import QZ QQ QNv QJ0.
Lemma Yi3j tab :
sourceBase<=w2n tab -> w2n tab<=w2n Yy -> w2n tab mod 8=0 ->
forall i,i<88 -> i mod 8=0 -> ordinaryDomain(tab+n2w i)%w.
Proof.
intros Low Hi Al i Bound Ia;change(2701131776<=w2n tab)in Low;change(w2n tab<=2952790016)in Hi.
pose proof(Yq tab i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n tab+i-sourceBase)/8);split.
- change((tab+n2w i)%w=(n2w sourceBase+n2w((w2n tab+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n(tab+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n tab+i-2701131776)/8<3888119741);lia.
Qed.


Import Qk9 Qay QaH.


Import QfZ Qdx.
End QPI.

Module QsO.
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
Import QnG Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 Qak QY.
Import QdG Qb6 QmE QAi Qrp Qat Qk9 QQ QfZ QaC.
Import QuL QcD Qag Qa7 Qbd.




Lemma YdN1:YdL YvA Ybwx=Some 8.
Proof. reflexivity. Qed.


Lemma YaKm {F} key sh e q(s t:state 64 F)out k :
evaluate(Dec key sh e q,s)=(Some(panSem.Return out),t) -> source_work YI(Dec key sh e q)s=Some k ->
exists v u j,eval s e=Some v /\ evaluate(q,set_var key v s)=(Some(panSem.Return out),u) /\
source_work YI q(set_var key v s)=Some j /\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybn in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
set(entry:=set_locals _ s)in *;rewrite <-Ybn in W.
destruct(YaQ YI q entry)as(j & J);rewrite J in W.
destruct(evaluate(q,entry))as[r u]eqn:R;injection E as -> _;injection W as <-.
exists v,u,j;auto.
Qed.
Definition Ym6:exp 64:=Cmp Equal(Var Local(strlit "leaf")) (Const(n2w 0)).
Lemma YaA8 {F} (s t:state 64 F):evaluate(YrW,s)<>(None,t).
Proof.
change(evaluate(DecCall(strlit "nl")One(strlit "htab_new_leaf") [Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ybwx,s)<>(None,t));rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z];[destruct r|];try discriminate;destruct(_ && _)%bool;[|discriminate].
unfold Ybwx;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |- context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;[discriminate|].
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];destruct(_<=?_);discriminate.
Qed.


Import Q2H Qu6 Qdr QgP.
Lemma YiAA {F} (s t:state 64 F)tab out :
Ya s(strlit "t")tab -> Yd5 s tab ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return out),t) -> memory t=memory s.
Proof.
intros T Root E;destruct(returned_decl _ _ _ _ _ _ _ E)as(bits & _u & _ & U & ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(nodes & _v & _ & V & ->).
set(pre:=set_var(strlit "nodes")nodes(set_var(strlit "keybits")bits s))in *.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|apply Yav;[discriminate|exact T]]).
destruct(returned_decl _ _ _ _ _ _ _ V)as(root & z & Read & Body & ->).
pose proof(Ye2Y pre tab root Tp Root Read)as ->.
set(entry:=set_var(strlit "n") (ValWord(n2w 0))pre)in *.
assert(N:Ya entry(strlit "n") (n2w 0))by apply YaS.
change(evaluate(Seq Yzz(panLang.Return(Var Local(strlit "n"))),entry)=(Some(panSem.Return out),z))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;assert(Off:evaluate(Yzz,entry)=(None,entry))by exact(YbQf _ leaf_body entry(YfkS _ N));rewrite fix_clock_evaluate,Off,(evaluate_eqn(panLang.Return _))in Body.
cbn[evaluate_body eval]in Body;rewrite N in Body;destruct(_<=?_)in Body;[injection Body as _ <-;reflexivity|discriminate Body].
Qed.


Import Qtc QPI Qad Qae.
Import Parameters.
End QsO.

Module Qfi.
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
Import QnG Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 Qak QY.
Import QdG Qb6 QmE QAi Qrp Qat Qk9 QQ QfZ QaC.
Import QcE QsO QuL Qae QgV Qdn Qdt Qbd Qap.
Definition YaBq name width:exp 64:=Panop Mul[Op Add[Var Local name;Const(n2w 1)];width].
Definition YacV key off width tail:=DecCall key One(strlit "alloc") [YaBq(strlit "ncap")width]
(Seq(copy_call(Var Local key) (YeB off) (YaBq(strlit "nodecap")width))
(Seq(write_field off(Var Local key))tail)).
Definition Yarj:=Seq(write_field 16(Panop Mul[YeB 16;Const(n2w 2)]))
(Seq(write_field 80(Var Local(strlit "ncap")))(panLang.Return(Const(n2w 0)))).
Definition YN9:=YacV(strlit "keys")32(Var Local(strlit "stride"))
(YacV(strlit "nodes")40(Const(n2w 32)) (YacV(strlit "order")48(Const(n2w 8))Yarj)).
Definition Yaf6:exp 64:=Panop Mul[Var Local(strlit "nodecap");Const(n2w 2)].
Lemma grow_shape:Yh guestFn_htab_grow=Dec(strlit "nodecap")One(YeB 80)
(Dec(strlit "ncap")One Yaf6(Dec(strlit "stride")One(YeB 8)YN9)).
Proof. reflexivity. Qed.
Definition Yddg f:=if bool_decide(f=strlit "trap_with")then YdL YvA(Yh guestFn_trap_with)else None.
Lemma Yddh {F}:@Ydk F Yddg.
Proof.
intros f ps b sh n L Q;unfold Yddg in Q;destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;subst f|discriminate Q].
assert(Fn:FLOOKUP Yi(strlit "trap_with")=Some([(strlit "code",One)],(Yh guestFn_trap_with,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as _ <- _;exact(Ye7 YvA Yy7 _ _ Q).
Qed.
Lemma Yax6 {F} p q(s t:state 64 F)ret k :
(forall(a b:state 64 F)v,evaluate(p,a)<>(Some(panSem.Return v),b)) ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) -> source_work YI(Seq p q)s=Some k ->
exists u j h,evaluate(p,s)=(None,u) /\ source_work YI p s=Some j /\
evaluate(q,u)=(Some(panSem.Return ret),t) /\ source_work YI q u=Some h /\ k=1+(j+h).
Proof.
intros N E W;destruct(Ydl _ _ _ _ _ N E)as(u & A & B).
rewrite Ybn in W;cbn[work_layer]in W;rewrite A,<-!Ybn in W.
destruct(YaQ YI p s)as(j & J);destruct(YaQ YI q u)as(h & H).
rewrite J,H in W;injection W as <-;exists u,j,h;auto.
Qed.
Definition YwB {F} (s:state 64 F)cap stride:=
Ya s(strlit "nodecap") (n2w cap) /\ Ya s(strlit "stride") (n2w stride).
Definition Ye1R {F} cap stride p n:=forall(s t:state 64 F)ret k,
mapped s -> YwB s cap stride -> evaluate(p,s)=(Some(panSem.Return ret),t) ->
source_work YI p s=Some k -> k<=n.
Lemma YaVN {F} (s:state 64 F)width cap step:
Ya s(strlit "nodecap") (n2w cap) -> eval s width=Some(ValWord(n2w step)) ->
eval s(YaBq(strlit "nodecap")width)=Some(ValWord(n2w((cap+1)*step))).
Proof.
intros C X;unfold YaBq;cbn[eval extra.OPT_MMAP];rewrite C,X.
change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*n2w step)%w)=Some(ValWord(n2w((cap+1)*step)))).
rewrite(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Lemma YiXi {F} key off width tail cap stride step budget:
key<>strlit "nodecap" -> key<>strlit "stride" -> operand_steps width=1 ->
(forall s:state 64 F,YwB s cap stride -> eval s width=Some(ValWord(n2w step))) ->
(cap+1)*step+32<dimword 64 -> @Ye1R F cap stride tail budget ->
@Ye1R F cap stride(YacV key off width tail) (146+96*YsD((cap+1)*step)+budget).
Proof.
intros K1 K2 Price Width Small Tail s t ret k M Loc E W.
destruct(Yczn _ _ _ _ _ _ _ _ _ E W)as(vs & b & ls & rt & val & z & u & j & h & _ & L & Call & J & Run & H & ->).
unfold lookup_code in L;rewrite(proj1 M),Yet in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Ye7 _ Yddh _ 84(eq_refl:YdL Yddg(Yh guestFn_alloc)=Some 84)entry _ _ _ M Call ltac:(discriminate)J)as Alloc.
lazymatch type of Run with evaluate(_,?st)=_=>set(copy_st:=st)in * end.
assert(Cpy:YwB copy_st cap stride).
{ destruct Loc as[C S];split;unfold copy_st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(YP _ _ _ _ Call(M:mapped entry))as Mz.
destruct(Yax6 _ _ _ _ _ _(YlT(copy_call _ _ _)eq_refl)Run H)as(v & a & d & Copy & A & Store & D & ->).
pose proof(Ycjk copy_st(Var Local key) (YeB off) (YaBq(strlit "nodecap")width) ((cap+1)*step)
(proj1 Mz) (YaVN _ _ _ _(proj1 Cpy) (Width _ Cpy))Small _ _ _ Copy ltac:(discriminate)A)as Cost.
destruct(Yax6 _ _ _ _ _ _(fun st en rv Q=>Yih(write_field off(Var Local key))eq_refl st en _ Q)Store D)as(w & c & f & Put & C & End & B & ->).
pose proof(proj1(YxW _ _ _ _ Copy))as VL;pose proof(proj1(Ybi _ _ _ _ Put))as WL.
assert(Fin:YwB w cap stride)by(unfold YwB,Ya in *;rewrite WL,VL;exact Cpy).
pose proof(YP _ _ _ _ Copy(Mz:mapped copy_st))as Mv.
pose proof(Tail _ _ _ _(YP _ _ _ _ Put Mv)Fin End B)as Last.
rewrite Ybn in C;injection C as <-.
change((1+(1+(3+(operand_steps width+0))+0))+(j+(1+(a+(1+(5+f)))))<=146+96*YsD((cap+1)*step)+budget).
change(a<=(1+(1+(4+((1+(3+(operand_steps width+0)))+0))))+(38+96*YsD((cap+1)*step)))in Cost;rewrite Price in *;lia.
Qed.
Definition Ycoc cap stride:=471+96*(YsD((cap+1)*stride)+YsD((cap+1)*32)+YsD((cap+1)*8)).
Definition YjO cap stride:=forall w,w=stride \/ w=32 \/ w=8 -> (cap+1)*w+32<dimword 64.
Lemma YiWT {F} cap stride: YjO cap stride ->
@Ye1R F cap stride YN9
(146+96*YsD((cap+1)*stride)+(146+96*YsD((cap+1)*32)+(146+96*YsD((cap+1)*8)+19))).
Proof.
intro Fit;unfold YN9.
repeat(apply YiXi;[discriminate|discriminate|reflexivity|intros st C;first[exact(proj2 C)|reflexivity]|apply Fit;auto|]).
intros s t r k M _ E W;exact(Ye7 _ Yy7 _ _(eq_refl:YdL YvA Yarj=Some 19)s _ _ _ M E ltac:(discriminate)W).
Qed.
Theorem Yf6Y {F} (s t:state 64 F)tab cap stride ret k :
mapped s -> Ya s(strlit "t")tab ->
memaddrs s(tab+n2w 80)%w -> Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w -> Yj s tab 8=panSem.Word(n2w stride) -> YjO cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_grow)s=Some k -> k<=Ycoc cap stride.
Proof.
intros M T Dc Cap Ds Str Fit E W;rewrite grow_shape in E,W.
destruct(YaKm _ _ _ _ _ _ _ _ E W)as(v & u & a & V & U & A & ->).
rewrite(Ydn _ _ _ _ T Dc Cap)in V;injection V as <-.
destruct(YaKm _ _ _ _ _ _ _ _ U A)as(n & z & b & _ & Z & B & ->).
lazymatch type of Z with evaluate(_,?st)=_=>set(st1:=st)in * end.
assert(T1:Ya st1(strlit "t")tab)by(unfold st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(YaKm _ _ _ _ _ _ _ _ Z B)as(v & last & c & V & End & C & ->).
rewrite(Ydn st1 tab 8 _ T1 Ds Str)in V;injection V as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st2:=st)in * end.
assert(Loc:YwB st2 cap stride)by(unfold YwB,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(YiWT cap stride Fit st2 last ret c M Loc End C).
change(5+(4+(5+c))<=Ycoc cap stride);unfold Ycoc;lia.
Qed.
Lemma YiYe cap words:Ycoc cap(8*words)=471+96*((cap+1)*(words+5)).
Proof.
unfold Ycoc,YsD.
replace((cap+1)*(8*words))with(((cap+1)*words)*8)by ring.
replace((cap+1)*32)with(((cap+1)*4)*8)by ring.
rewrite !N.div_mul,!N.mod_mul by discriminate;lia || nia.
Qed.
End Qfi.

Module QbRm.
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
Lemma YjZc {F} (s:state 64 F)w:
Ya s(strlit "len")w -> 1073741808<w2n w ->
evaluate(length_guard,s)=evaluate(discard "trap_with" [panLang.Const(n2w 8)],s).
Proof.
intros L Big. change length_guard with(If(Cmp Lower(panLang.Const(n2w 1073741808)) (Var Local(strlit "len"))) (discard "trap_with" [panLang.Const(n2w 8)])panLang.Skip).
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite L;cbn[ValWord word_cmp].
rewrite word_lo_w2n. change(w2n(n2w 1073741808:word 64))with 1073741808.
apply N.ltb_lt in Big;rewrite Big;reflexivity.
Qed.
Definition Yb5r:=match YdL Yddg length_guard with Some n=>n|None=>0 end.
Example oversized_guard_checked:YdL Yddg length_guard=Some Yb5r.
Proof. vm_compute;reflexivity. Qed.
Theorem YjZh {F} (s:state 64 F)w:
mapped s -> Ya s(strlit "len")w -> 1073741808<w2n w ->
YbV s(Seq length_guard YbUG) (1+(Yb5r+0)).
Proof.
intros M L Big. apply Ys3.
- intros r t k;exact(Ye7 _ Yddh _ _ oversized_guard_checked s r t k M).
- intros u E;rewrite(YjZc s w L Big)in E.
exact(False_rect _(Yhj1 s u _(proj1 M)E)).
Qed.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qi1 QbMy Qrp Qdn QmE.
Definition Yaqd:=ShMemLoad OpW Local(strlit "len") (panLang.Const(n2w(inputStart+8))):prog 64.
Definition Ygxw:=2+(1+(YI Yaqd+(1+Yb5r))).
Theorem YjZd input(s:state 64 HostMemory):
mapped s -> ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input -> sh_memaddrs s=sharedDomain ->
1073741808<Yyj input -> YbV s blob Ygxw.
Proof.
intros M Oracle Host Domain Big r t k Run Good Work.
change blob with(Dec(strlit "len")One(panLang.Const(n2w 0))
(Seq Yaqd(Seq length_guard YbUG)))in Run,Work.
refine(Yqr _ _ _ _ _ _ _ _ _ _ Run Good Work).
intros v[= <-]u o h E Nt W.
lazymatch type of E with evaluate(_,?st)=_=>set(start:=st)in * end.
refine(Ys3 start Yaqd _(YI Yaqd) (1+Yb5r)_ _ o u h E Nt W).
- intros res last j;apply(Ye7 YvA Yy7);[reflexivity|exact M].
- intros mid R.
assert(D:sh_memaddrs start(n2w(inputStart+8)))by(change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact YcV4).
destruct(YcTH input Local(strlit "len")start Oracle Host D)as(read & Read & ->).
unfold Yaqd in R;rewrite evaluate_eqn in R;cbn[evaluate_body eval lookup_kvar]in R.
assert(Z:Ya start(strlit "len")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in R;change(sh_mem_load Local(strlit "len") (n2w(inputStart+8))0 start=(None,mid))in R;rewrite Read in R;injection R as <-.
rewrite <- (N.add_0_r Yb5r);eapply YjZh;[exact M| |exact Big].
unfold Ya;cbn[set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbRm.

Module QGK.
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
Definition YaNW size:=option_map(fun price=>11+(4+price)*size) (YaHp YFh 8).
Lemma Yit2 {F} (s t:state 64 F)size r k:
mapped s -> Ya s(strlit "key_len") (n2w size) -> size<dimword 64 ->
evaluate(Yh guestFn_htab_first_diff,s)=(r,t) -> r<>Some TimeOut ->
source_work YI(Yh guestFn_htab_first_diff)s=Some k -> k<=11+229*size.
Proof.
intros M Len Fit E Ok Work.
replace(11+229*size)with(2+(9+229*size))by lia.
eapply(Yqr(strlit "i")One(Const(n2w 0))_ s t r k(9+229*size));[|exact E|exact Ok|exact Work].
intros z Read u o h Run Good H;injection Read as <-.
set(st:=set_var(strlit "i") (ValWord(n2w 0))s)in *.
replace(9+229*size)with(1+((4+229*size)+4))by lia.
refine((Ys3 st(While Y7F YFh) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])) (4+229*size)4 _ _)o u h Run Good H).
- intros res fin total Loop Nt W.
set(inv:=fun(p:state 64 F)rem=>mapped p /\ exists i,i<=size /\ rem=size-i /\ cursor p(strlit "i") (strlit "key_len")i size).
eapply(YnI YI Y7F YFh inv 225);[| |exact Loop|exact Nt|exact W].
+ intros p n v out mid(Map & i & Bound & -> & Cur)Guard Nz Cl Body GoodBody.
assert(Go:i<size).
{ destruct Cur as(I & L);cbn[Y7F local_arg eval]in Guard;rewrite I,L in Guard;cbn[ValWord word_cmp]in Guard.
rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in Guard by lia;destruct(N.ltb_spec i size);[assumption|injection Guard as <-;contradiction]. }
split.
* intros j J;exact(Ya4y _ 8 _(eq_refl:YaHp YFh 8=Some 225) (Y9q _ _ Yeot) (dec_clock p)_ _ _ Map Body GoodBody J).
* destruct Cur as(I & L).
pose proof(YbFD(F:=F) (strlit "i") (fun w=>(w+n2w 1)%w)ltac:(discriminate)ltac:(discriminate)eq_refl
(Ybna(strlit "i")YazA 1 eq_refl) (dec_clock p)_ I)as Inc.
pose proof(YbFD(F:=F) (strlit "key_len") (fun w=>w)ltac:(discriminate)ltac:(discriminate)eq_refl
(Ybnb(strlit "key_len")YazA eq_refl) (dec_clock p)_ L)as Stable.
rewrite Body in Inc,Stable;destruct out as[out|];[destruct out|];try lia;try contradiction.
exists(size-(i+1));split;[lia|split;[exact(YP _ _ _ _ Body Map)|exists(i+1);split;[lia|split;[reflexivity|split;[rewrite <-word_add_n2w;exact Inc|exact Stable]]]]].
+ split;[exact M|exists 0;split;[lia|split;[lia|unfold cursor,st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto]]].
- intros mid _ res fin val _ _ Ret;rewrite QdG.Ybn in Ret;now injection Ret as <-.
Qed.
Import QuL QaoU.
Definition YpW:exp 64:=Op Add[Var Local(strlit "keys");Panop Mul[Var Local(strlit "leaf");Var Local(strlit "stride")]].
Definition YcQC tail:=DecCall(strlit "d")One(strlit "htab_first_diff")
[Var Local(strlit "key");YpW;Var Local(strlit "klen")]tail.
End QGK.

Module QaGq.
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
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Definition YcIE:exp 64:=Cmp NotLower(Var Local(strlit "b")) (Var Local(strlit "d")).
Lemma Yecy {F} (s:state 64 F)b d:
Ya s(strlit "b")b -> Ya s(strlit "d")d ->
eval s YcIE=Some(ValWord(if w2n b<?w2n d then n2w 0 else n2w 1)).
Proof.
intros B D;cbn[YcIE eval];rewrite B,D;cbn[ValWord word_cmp].
change(Some(ValWord(if negb(word_lo b d)then(n2w 1:word 64)else n2w 0))=Some(ValWord(if w2n b<?w2n d then n2w 0 else n2w 1))).
rewrite word_lo_w2n;destruct(w2n b<?w2n d);reflexivity.
Qed.
Lemma YaWf {F} (s t:state 64 F)nodes i d b l h r :
Ya s(strlit "nodes")nodes -> Ya s(strlit "n")i -> Ya s(strlit "d")d ->
Ykm s nodes i 24 b -> (w2n b<w2n d -> Ykm s nodes i 8 l /\ Ykm s nodes i 16 h) ->
evaluate(YHJ,s)=(r,t) -> YmW r=true ->
w2n b<w2n d /\
(t=set_var(strlit "n") (ValWord l) (set_var(strlit "p") (ValWord i)s) \/
t=set_var(strlit "n") (ValWord h) (set_var(strlit "p") (ValWord i)s)).
Proof.
intros B I D(V & Dom)Links E Repeats.
pose proof(Yar9 s nodes i 24 _ b B I V Dom)as Read.
let literal:=eval cbv[YHJ YrD Ybs7 site Yh guestFn_htab_set panLang.body]in YHJ in change YHJ with literal in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YGC in Read;rewrite Read in E.
destruct(bool_decide _)in E;[|injection E as <- <-;discriminate Repeats].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st)in *;destruct(evaluate(Seq p q,inner))as[out z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Bi:Ya inner(strlit "b")b)by apply YaS.
assert(Di:Ya inner(strlit "d")d)by(apply Yav;[discriminate|exact D]).
fold YcIE in Body;rewrite(Yecy _ _ _ Bi Di)in Body.
destruct(N.ltb_spec(w2n b) (w2n d))as[Lower|Stop].
all:cbn[ValWord]in Body.
2:{ change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body;rewrite(evaluate_eqn panLang.Break)in Body;injection Body as <- <-;discriminate Repeats. }
split;[exact Lower|];destruct(Links Lower)as[(Vl & Dl)(Vh & Dh)].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Ii:Ya inner(strlit "n")i)by(apply Yav;[discriminate|exact I]).
rewrite Ii in Body;destruct(is_valid_value _ _ _ _)in Body;[|injection Body as <- <-;discriminate Repeats].
set(child:=set_var(strlit "p") (ValWord i)inner).
change(set_kvar Local(strlit "p") (ValWord i)inner)with child in Body.
assert(N:Ya child(strlit "nodes")nodes)by(apply Yav;[discriminate|apply Yav;[discriminate|exact B]]).
assert(J:Ya child(strlit "n")i)by(apply Yav;[discriminate|exact Ii]).
rewrite(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
lazymatch type of Body with context[eval ?st ?g]=>destruct(eval st g)as[[[v]| | ]|]in Body end;try(injection Body as <- <-;discriminate Repeats).
destruct(negb _)in Body.
- left;pose proof(Ybz5 _ _ child z _ r(Yar9 child nodes i 8 _ l N J Vl Dl)Body Repeats)as ->;apply Yczg;discriminate.
- right;pose proof(Ybz5 _ _ child z _ r(Yar9 child nodes i 16 _ h N J Vh Dh)Body Repeats)as ->;apply Yczg;discriminate.
Qed.
Definition Yb1C width:=4+46*(1+width).
Lemma Yjge:YdL YvA YHJ=Some 42.
Proof. vm_compute;reflexivity. Qed.
Theorem YjTQ {F} (s t:state 64 F)nodes bits live tag i d r k :
mapped s -> Yqv s nodes bits live tag -> live i ->
Ya s(strlit "nodes")nodes -> Ya s(strlit "d")d -> Ya s(strlit "n")i ->
w2n d<=w2n bits -> evaluate(YrD,s)=(r,t) -> r<>Some TimeOut -> source_work YI YrD s=Some k ->
k<=4+46*YaFI d(tag i).
Proof.
intros M Order Live B D I Cut E Good Work.
set(inv:=fun(st:state 64 F)j=>mapped st /\ Yqv st nodes bits live tag /\
Ya st(strlit "nodes")nodes /\ Ya st(strlit "d")d /\
exists x,live x /\ Ya st(strlit "n")x /\ j=YaFI d(tag x)).
eapply(YnI YI(YAG(strlit "n"))YHJ inv 42);
[|unfold inv;split;[exact M|split;[exact Order|split;[exact B|split;[exact D|exists i;auto]]]]|exact E|exact Good|exact Work].
intros st j v res u(Map & O & Nodes & Diff & x & Valid & X & ->)_ _ _ Body Nt;split.
- intros h H;exact(Ye7 _ Yy7 _ _ Yjge(dec_clock st)res u h Map Body Nt H).
- assert(Next:YmW res=true -> exists m,m<YaFI d(tag x) /\ inv u m).
{ intro Rep;destruct(O _ Valid)as(Tag & Width & Edges).
destruct(decide(tag x=bits))as[Eq|Ne].
- exfalso;destruct(YaWf(dec_clock st)u nodes x d(tag x)x x res Nodes X Diff Tag ltac:(rewrite Eq;lia)Body Rep)as(Lt & _);rewrite Eq in Lt;lia.
- destruct(Edges Ne)as(l & h & L & H & VL & VH & LtL & LtH).
destruct(YaWf(dec_clock st)u nodes x d(tag x)l h res Nodes X Diff Tag ltac:(auto)Body Rep)as(Lt & [->| ->]).
all:lazymatch goal with |-context[set_var _(ValWord ?child) (set_var _ _ _)]=>exists(YaFI d(tag child));split;
[unfold YaFI;lia|unfold inv;split;[exact Map|split;[exact O|split;
[apply Yav;[discriminate|apply Yav;[discriminate|exact Nodes]]|split;
[apply Yav;[discriminate|apply Yav;[discriminate|exact Diff]]|exists child;split;[assumption|split;[apply YaS|reflexivity]]]]]]]end. }
destruct res as[res|];[destruct res|];try(apply Next;reflexivity);unfold YaFI;lia.
Qed.
Corollary Yjgu {F} (s t:state 64 F)nodes bits live tag i d width r k:
mapped s -> Yqv s nodes bits live tag -> live i -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "d")d -> Ya s(strlit "n")i -> w2n d<=w2n bits -> w2n d<=width ->
evaluate(YrD,s)=(r,t) -> r<>Some TimeOut -> source_work YI YrD s=Some k -> k<=Yb1C width.
Proof.
intros M O V B D I Cut Size E Nt W;pose proof(YjTQ _ _ _ _ _ _ _ _ _ _ M O V B D I Cut E Nt W);unfold Yb1C,YaFI in *;lia.
Qed.
End QaGq.

Module QayG.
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
Definition Yedb:exp 64:=Op Add[Panop Mul[Var Local(strlit "i");Const(n2w 8)];Var Local(strlit "j")].
Lemma YhKt {F} (s:state 64 F)i j :
Ya s(strlit "i") (n2w i) -> Ya s(strlit "j") (n2w j) ->
eval s Yedb=Some(ValWord(n2w(i*8+j))).
Proof.
intros I J;cbn[Yedb eval extra.OPT_MMAP];rewrite I,J.
change(Some(ValWord(((n2w i:word 64)*n2w 8)+(n2w j+n2w 0))%w)=Some(ValWord(n2w(i*8+j)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma Yfvb {F} (s t:state 64 F)i j v:
Ya s(strlit "i") (n2w i) -> Ya s(strlit "j") (n2w j) ->
evaluate(bit_body,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w(i*8+j)).
Proof.
intros I J E;let term:=eval cbv[bit_body first_loop YFh scan_body guestFn_htab_first_diff panLang.body]in bit_body in change bit_body with term in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| | ]|]in E end;try discriminate E;destruct(negb _)in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;fold Yedb in E;rewrite(YhKt _ _ _ I J)in E;destruct(_<=?_)in E;try discriminate E;congruence.
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
Qed.
Lemma YhKr {F} (s t:state 64 F)i j v:
j<=8 -> Ya s(strlit "i") (n2w i) -> Ya s(strlit "j") (n2w j) ->
evaluate(While YaTu bit_body,s)=(Some(panSem.Return v),t) -> exists b,b<8 /\ v=ValWord(n2w(i*8+b)).
Proof.
remember(clock s)as fuel;revert s Heqfuel j;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> j Bound I J E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s YaTu=Some(ValWord(if j<?8 then n2w 1 else n2w 0))).
{ cbn[YaTu local_arg eval];rewrite J;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 j);[lia|].
change(9223372036854775808<=?8)with false.
destruct(N.ltb_spec j 8), (Z.ltb_spec(Z.of_N j) (Z.of_N 8));try lia;reflexivity. }
rewrite G in E;destruct(N.ltb_spec j 8)as[Go|];[|discriminate E].
cbn[ValWord]in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
pose proof(Yor(strlit "i")bit_body 0 eq_refl(dec_clock s)_ I)as Keep.
pose proof(Yor(strlit "j")bit_body 1 eq_refl(dec_clock s)_ J)as Step.
destruct(evaluate(bit_body,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;cbn[Yuo]in Keep,Step;try contradiction.
- assert(v0=v)by congruence;subst v0;exists j;split;[exact Go|exact(Yfvb(dec_clock s)u i j v I J B)].
- pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite(proj1 WORD_ADD_0)in Keep;rewrite word_add_n2w in Step;
exact(IH(clock u)ltac:(lia)u eq_refl(j+1)ltac:(lia)Keep Step E).
Qed.
Lemma YitZ {F} (s t:state 64 F)i v :
Ya s(strlit "i") (n2w i) -> evaluate(YFh,s)=(Some(panSem.Return v),t) ->
exists b,b<8 /\ v=ValWord(n2w(i*8+b)).
Proof.
intros I E;rewrite diff_structure in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x & final & _ & Run & _).
set(pre:=set_var(strlit "x")x s)in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If branch_guard YbbJ panLang.Skip,pre))as[[r|]u]eqn:B;
[injection Run as -> _|unfold YazA in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;try discriminate Run;destruct(is_valid_value _ _ _ _)in Run;discriminate Run].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval pre branch_guard)as[[[w]| | ]|]in B;try discriminate B.
destruct(negb _)in B;[|rewrite evaluate_eqn in B;discriminate B].
destruct(returned_decl _ _ _ _ _ _ _ B)as(zero & z & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>apply(YhKr st z i 0 v);[lia| | |exact Loop]end;
unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
Lemma YgrK {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;
pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma YfPF {F} (s t:state 64 F):evaluate(YFh,s)<>(Some panSem.Break,t).
Proof.
intro E;rewrite diff_structure,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval _ _)in E;try discriminate E;destruct(bool_decide _)in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct(evaluate(Seq p q,st))as[out u]eqn:R in E end.
injection E as -> _;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in R;cbn[evaluate_body]in R.
destruct(eval _ _)as[[[w]| | ]|]in R;try discriminate R;destruct(negb _)in R.
- unfold YbbJ in R;rewrite(evaluate_eqn(Dec _ _ _ _))in R;cbn[evaluate_body eval]in R;destruct(bool_decide _)in R;try discriminate R.
lazymatch type of R with context[evaluate(While ?g ?p,?st)]=>destruct(evaluate(While g p,st))as[[o|]z]eqn:Loop in R end.
+ injection R as -> _;exact(YgrK _ _ _ _ Loop).
+ unfold YazA in R;rewrite(evaluate_eqn(Assign _ _ _))in R;cbn[evaluate_body]in R;destruct(eval _ _)in R;try discriminate R;destruct(is_valid_value _ _ _ _)in R;discriminate R.
- rewrite(evaluate_eqn panLang.Skip)in R;cbn[evaluate_body]in R;unfold YazA in R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval _ _)in R;try discriminate R;destruct(is_valid_value _ _ _ _)in R;discriminate R.
Qed.
Definition Yit1 {F} (t:state 64 F)size(r:option(panSem.result 64)):=match r with
| None=>Ya t(strlit "key_len") (n2w size)
| Some(panSem.Return v)=>exists i,i<size*8 /\ v=ValWord(n2w i)
| _=>True end.
Lemma Yeou {F} (s t:state 64 F)size i r :
i<=size -> size<dimword 64 -> cursor s(strlit "i") (strlit "key_len")i size ->
evaluate(While Y7F YFh,s)=(r,t) -> Yit1 t size r.
Proof.
remember(clock s)as fuel;revert s Heqfuel i;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> i Bound Fit[I L]E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s Y7F=Some(ValWord(if i<?size then n2w 1 else n2w 0))).
{ cbn[Y7F local_arg eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity. }
rewrite G in E;destruct(N.ltb_spec i size)as[Go|Done].
2:{ injection E as <- <-;exact L. }
cbn[ValWord]in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0)eqn:Z;[injection E as <- <-;exact Logic.I|apply N.eqb_neq in Z].
pose proof(YbFD(F:=F) (strlit "i") (fun w=>(w+n2w 1)%w)ltac:(discriminate)ltac:(discriminate)eq_refl
(Ybna(strlit "i")YazA 1 eq_refl) (dec_clock s)_ I)as Inc.
pose proof(YbFD(F:=F) (strlit "key_len") (fun w=>w)ltac:(discriminate)ltac:(discriminate)eq_refl
(Ybnb(strlit "key_len")YazA eq_refl) (dec_clock s)_ L)as Stable.
destruct(evaluate(YFh,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try contradiction;
try solve[injection E as <- <-;exact Logic.I].
- exact(False_ind _(YfPF _ _ B)).
- injection E as <- <-;destruct(YitZ(dec_clock s)u i _ I B)as(b & Low & V);exists(i*8+b);split;[lia|exact V].
- rewrite word_add_n2w in Inc;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl.
exact(IH(clock u)ltac:(lia)u eq_refl(i+1)ltac:(lia)Fit(conj Inc Stable)E).
Qed.
Theorem YfYT {F} (s t:state 64 F)size ret:
Ya s(strlit "key_len") (n2w size) -> size*8<dimword 64 ->
evaluate(Yh guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d /\ w2n d<=size*8.
Proof.
intros L Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & u & [= <-] & Body & _).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in *.
assert(Cur:cursor entry(strlit "i") (strlit "key_len")0 size)by
(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq(While Y7F YFh) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(While Y7F YFh,entry))as[[o|]v]eqn:Loop.
- injection Body as -> _;destruct(Yeou entry v size 0 _ ltac:(lia)ltac:(lia)Cur Loop)as(index & Small & ->).
eexists;split;[reflexivity|rewrite w2n_n2w,N.mod_small by lia;lia].
- pose proof(Yeou entry v size 0 _ ltac:(lia)ltac:(lia)Cur Loop)as Len;change(Ya v(strlit "key_len") (n2w size))in Len.
rewrite evaluate_eqn in Body;cbn[evaluate_body eval extra.OPT_MMAP]in Body;rewrite Len in Body;change((Some(panSem.Return(ValWord((n2w size:word 64)*n2w 8)%w)),empty_locals v)=(Some(panSem.Return ret),u))in Body.
injection Body as <- _;eexists;split;[reflexivity|change(w2n((n2w size:word 64)*n2w 8)%w<=size*8);rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Fit;lia].
Qed.

Import QuL QaoU Qbd.
Import QmM Qac.
End QayG.

Module QvE.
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
Definition Ywq(offset:N):exp 64:=panLang.Load One(Op Add[Var Local(strlit "t");Const(n2w offset)]).
Definition YG9 tail:=Dec(strlit "nodes")One(Ywq 40)
(Dec(strlit "p")One(Const(n2w 0)) (Dec(strlit "n")One(Ywq 56) (Seq YrD tail))).


Definition YabW {F} (s:state 64 F)nodes root:=set_var(strlit "n") (ValWord root)
(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)).



Import QayG.
Definition Ygb3 size:=option_map(fun search=>
8+search+((1+operand_steps(Ywq 40))+(2+((1+operand_steps(Ywq 56))+
(1+Yb1C(8*size)))))) (YaNW size).
End QvE.

Module QcBp.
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
Import QnG Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 Qak QY.
Import QdG Qb6 QmE QAi Qrp Qat Qk9 QQ QfZ QaC.
Import QcE QsO QuL Qae QgV Qdn Qdt Qbd Qap.
Import Qfi QaF.
Definition YdN9 {F} (p:prog 64):=forall(s t:state 64 F)tab next ret,
Ya s(strlit "t")tab -> Ya s(strlit "ncap")next ->
evaluate(p,s)=(Some(panSem.Return ret),t) -> Yj t tab 80=panSem.Word next.
Lemma YiW8 {F}:@YdN9 F Yarj.
Proof.
intros s t tab next ret T N E.
destruct(YcM _ _ _ _ _ _ E)as(u & Put & Tail).
destruct(Ybi _ _ _ _ Put)as(L & _).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite L;exact T).
assert(Nu:Ya u(strlit "ncap")next)by(unfold Ya;rewrite L;exact N).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Wrote & Ret).
destruct(YbE _ _ _(Var Local(strlit "ncap"))_ _(Ybc _ _ _(n2w 80)Tu)Nu Wrote)as(_ & Cell & _).
rewrite(YoG _ _ _ Ret);exact Cell.
Qed.
Lemma YiXh {F} key off width q:key<>strlit "t" -> key<>strlit "ncap" ->
@YdN9 F q -> @YdN9 F(YacV key off width q).
Proof.
intros K1 K2 Next s t tab cap ret T N E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & u & _ & _ & _ & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(st0:=st)in * end.
destruct(Ydl _ _ _ _ _(YlT(copy_call _ _ _)eq_refl)Run)as(v & Copy & Stores).
destruct(YxW _ _ _ _ Copy)as(Lv & _).
destruct(YcM _ _ _ _ _ _ Stores)as(w & Put & Tail).
destruct(Ybi _ _ _ _ Put)as(Lw & _).
apply(Next w u tab cap ret);[| |exact Tail];unfold Ya;rewrite Lw,Lv;unfold st0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YhD2 {F}:@YdN9 F YN9.
Proof. unfold YN9;repeat(apply YiXh;[discriminate|discriminate|]);apply YiW8. Qed.
Theorem doubled_capacity {F} (s t:state 64 F)tab cap ret:
Ya s(strlit "t")tab -> memaddrs s(tab+n2w 80)%w -> Yj s tab 80=panSem.Word(n2w cap) ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
Yj t tab 80=panSem.Word(n2w(2*cap)).
Proof.
intros T D C E;rewrite grow_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(old & z & Read & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & Double & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in Double;rewrite FLOOKUP_UPDATE in Double.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in Double;rewrite word_mul_n2w,N.mul_comm in Double;injection Double as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(stride & last & _ & End & ->).
lazymatch type of End with evaluate(_,?st)=_=>apply(YhD2 st last tab(n2w(2*cap))ret);[| |exact End]end;
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
End QcBp.

Module Qme.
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
Import QnG Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 Qak QY.
Import QdG Qb6 QmE QAi Qrp Qat Qk9 QQ QfZ QaC.
Import QcE QsO QuL Qae QgV Qdn Qdt Qbd Qap.
Import Qfi QaF.
Import QcBp.
Definition YavR:=match Yh guestFn_htab_new_node with Dec _ _ _(Seq(If _ a _)_)=>a|_=>panLang.Skip end.
Definition Yan2:=match Yh guestFn_htab_new_node with Dec _ _ _(Seq _(Dec _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition Yt0:prog 64:=Call(Some(None,None)) (strlit "htab_grow") [Var Local(strlit "t")].
Definition Yfoy:=Dec(strlit "next")One(YeB 64) (Seq(If Yza Yt0 panLang.Skip)Yan2).
Lemma YagK:Yh guestFn_htab_new_node=Dec(strlit "f")One(YeB 72) (Seq(If YG8 YavR panLang.Skip)Yfoy).
Proof. reflexivity. Qed.


Lemma YdXM {F} (s t:state 64 F)g a q ret k:
eval s g=Some(ValWord(n2w 0)) -> evaluate(Seq(If g a panLang.Skip)q,s)=(Some(panSem.Return ret),t) ->
source_work YI(Seq(If g a panLang.Skip)q)s=Some k ->
exists h,evaluate(q,s)=(Some(panSem.Return ret),t) /\ source_work YI q s=Some h /\ k=3+operand_steps g+h.
Proof.
intros G E W;pose proof(YabB _ _ _ _ _ _ G E)as R.
rewrite Ybn in W;cbn[work_layer]in W;rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W;rewrite G in W.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in W;rewrite(evaluate_eqn panLang.Skip)in W.
cbn[evaluate_body ValWord]in W.
assert(Zero:bool_decide((n2w 0:word 64)=n2w 0)=true)by(apply bool_decide_spec;reflexivity).
rewrite Zero in W;cbn[negb]in W;rewrite <-Ybn in W.
destruct(YaQ YI q s)as(h & H);rewrite H in W;injection W as <-.
exists h;split;[exact R|split;[exact H|change(1+((1+operand_steps g+1)+h)=3+operand_steps g+h);lia]].
Qed.
Lemma Ycnw {F} (s t:state 64 F):evaluate(YavR,s)<>(None,t).
Proof.
unfold YavR;cbn[Yh guestFn_htab_new_node body];do 2(rewrite(evaluate_eqn(Dec _ _ _ _));cbn[evaluate_body];
destruct(eval _ _);[destruct(bool_decide _)|];try discriminate).
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;[discriminate|].
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body];destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
Qed.
End Qme.

Module Qds.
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
Definition Ydj {F} (s:state 64 F)tab free next cap stride:=
forall off w,(off,w)=(72,free) \/ (off,w)=(64,next) \/ (off,w)=(80,n2w cap) \/ (off,w)=(8,n2w stride) ->
memaddrs s(tab+n2w off)%w /\ Yj s tab off=panSem.Word w.
Definition YeBL:=match Yh guestFn_htab_new_internal with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YgcH:YdL YvA YeBL=Some 43.
Proof. reflexivity. Qed.
End Qds.

Module QsR.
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
Import QvE Qds Qme QuL QmE Qb6 QhQ Qfi.
Definition Yka:=site[nested;nested;nested;nested;right_seq;nested;right_seq;nested;nested;nested;nested;right_seq] (Yh guestFn_htab_set).
Definition Yo7:=match Yka with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yus:=match Yo7 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yjgo:=YdL YvA Yus.
Lemma Ygb2:Yjgo=Some 93.
Proof. vm_compute;reflexivity. Qed.
End QsR.

Module Qdl.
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
Import QnG Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 Qak QY.
Import QdG Qb6 QmE QAi Qrp Qat Qk9 QQ QfZ QaC.
Import QsO QuL QcD QPI Qtc.
Import Parameters.








Definition Yblq:=copy_call(Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20)).
Definition YbQV:=copy_call(Op Add[Var Global(strlit "sk_buf");Const(n2w 20)]) (Var Local(strlit "key")) (Const(n2w 32)).
Definition YcbT:prog 64:=panLang.Return(Var Global(strlit "sk_buf")).


Import Qik Qac Qap.
Lemma Yf3O {F} a b: @global_frame F a -> @global_frame F b -> @global_frame F(Seq a b).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[o|]u]eqn:R;[injection E as <- <-;exact(A _ _ _ C R)|].
exact(eq_trans(B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)E) (A _ _ _ C R)).
Qed.
Lemma Yf3N {F} g a b:@global_frame F a -> @global_frame F b -> @global_frame F(If g a b).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as <- <-;reflexivity];destruct(negb _);[exact(A _ _ _ C E)|exact(B _ _ _ C E)].
Qed.
Lemma Yf3M {F} k sh e p: @global_frame F p -> @global_frame F(Dec k sh e p).
Proof.
intros P s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(bool_decide _)|];try solve[injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as <- <-;lazymatch type of R with evaluate(_,?st)=_=>exact(P st u _ C R)end.
Qed.
Lemma YMn {F}:@global_frame F(Yh guestFn_memcpy).
Proof.
apply Yf3M;repeat first[apply Yf3O|apply Yf3N|
apply(@YcdL F _ globals)|apply elementary_globals;reflexivity].
Qed.
Lemma YzT {F}:@global_env F(fun f=>bool_decide(f=strlit "memcpy")).
Proof.
intros f Is;apply bool_decide_spec in Is;subst f;intros vs p ls sh L.
unfold lookup_code in L;rewrite(proj2 scan_code_lookup)in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact YMn.
Qed.
Lemma Yjn {F} (s t:state 64 F)buf ret :
code s=Yi -> FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) -> w2n buf+52<=dimword 64 ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ YdA s t(w2n buf)52.
Proof.
intros C Buf Fit E.
pose proof(globals_check_sound _ YzT(Yh guestFn_sk_make)eq_refl s t _ C E)as G.
change(evaluate(Seq Yblq(Seq YbQV YcbT),s)=(Some(panSem.Return ret),t))in E.
destruct(Ydl _ _ _ _ _(YlT Yblq eq_refl)E)as(u & One & Tail).
destruct(Ydl _ _ _ _ _(YlT YbQV eq_refl)Tail)as(v & Two & End).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ One)C).
assert(Gu:globals u=globals s)by exact(globals_check_sound _ YzT Yblq eq_refl _ _ _ C One).
assert(D:eval u(Op Add[Var Global(strlit "sk_buf");Const(n2w 20)])=Some(ValWord(buf+n2w 20)%w)).
{ apply Ydy;rewrite Gu;exact Buf. }
pose proof(Yq buf 20 ltac:(lia))as Sum.
destruct(copy_call_range s u(Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20))buf 20 C Buf eq_refl eq_refl ltac:(lia)One)as(_ & M1).
destruct(copy_call_range u v _ _(Const(n2w 32))_ 32 Cu D eq_refl eq_refl ltac:(rewrite Sum;lia)Two)as(_ & M2).
unfold YcbT in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
split;[exact G|intros a R;change(memory v a=memory s a);rewrite M2 by(rewrite Sum;lia);apply M1;lia].
Qed.
Import QcZ.
End Qdl.

Module QkN.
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
Definition Ybfj {F} (s t:state 64 F)tab cap field :=
Yj t tab field = if field=?80 then panSem.Word(n2w(2*cap))else Yj s tab field.
Definition YcR5 {F} field cap stride(q:prog 64):=
forall(s t:state 64 F)tab heap ret,code s=Yi -> Ya s(strlit "t")tab ->
YwB s cap stride -> Ya s(strlit "ncap") (n2w(2*cap)) ->
Yo s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->
evaluate(q,s)=(Some(panSem.Return ret),t) -> Ybfj s t tab cap field.
Lemma Ya4G {F} (s:state 64 F)name width n d :
Ya s name(n2w n) -> eval s width=Some(ValWord(n2w d)) ->
eval s(YaBq name width)=Some(ValWord(n2w((n+1)*d))).
Proof.
intros N D;unfold YaBq;cbn[eval extra.OPT_MMAP];rewrite N,D.
change(Some(ValWord(((n2w n:word 64)+(n2w 1+n2w 0))*n2w d)%w)=Some(ValWord(n2w((n+1)*d)))).
rewrite(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Definition YJc {F} (s:state 64 F)tab heap cap stride:=
code s=Yi /\ Ya s(strlit "t")tab /\ YwB s cap stride /\
Ya s(strlit "ncap") (n2w(2*cap)) /\ Yo s heap /\
w2n tab+88<=w2n heap /\ w2n heap<=w2n Yy.
Lemma YdRp {F} key off width q cap stride d(s t:state 64 F)tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,YwB s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
YJc s tab heap cap stride ->
evaluate(YacV key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(w fin:state 64 F),YJc w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
Yj w tab off=panSem.Word heap /\ (forall field,field+8<=88 -> field<>off -> Yj w tab field=Yj s tab field) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small(Code & T & Loc & N & Hp & Below & Limit)E.
destruct(Yb0t key _ _ s t heap _ ret Code Hp Limit(Ya4G _ _ _ _ _ N(Width _ Loc))E)
as(u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert(U:Ya u(strlit "t")tab /\ YwB u cap stride /\ Ya u(strlit "ncap") (n2w(2*cap)) /\ Ya u key heap).
{ destruct Loc as(Old & Str);unfold YwB,Ya in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu & Locu & Nu & Dest).
destruct(Ydl _ _ _ _ _(YlT(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key) (YeB off)_ heap((cap+1)*d)Cu Dest(YaVN _ _ _ _(proj1 Locu) (Width _ Locu))Small Room Copy)as(Lv & Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YzT(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcM _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(YbE _ _ _(Var Local key)_ _(Ybc v _ _(n2w off)Tv)Dv Put)as(_ & Slot & Other).
destruct(Ybi _ _ _ _ Put)as(Lw & Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:YwB w cap stride)by(unfold YwB,Ya in *;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yo w next)by(unfold Yo;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold YJc;repeat first[assumption|solve[lia]|split]|].
split;[exact Space|split;[exact Slot|split;[|auto]]].
intros field Range Different;unfold Yj;rewrite Other,Outside,Mu;[reflexivity|left;rewrite Yq by(pose proof(w2n_lt heap);lia);lia|].
intro Eq;apply Ydg in Eq;[lia|change(field<18446744073709551616);lia|change(off<18446744073709551616);lia].
Qed.
Lemma Ycod {F} key off width q cap stride d field :
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> field<>off -> field+8<=88 ->
(forall s:state 64 F,YwB s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
@YcR5 F field cap stride q -> @YcR5 F field cap stride(YacV key off width q).
Proof.
intros Kt Ks Kn Kc Off Different Range Width Large Small Rest s t tab heap ret Code T Loc N Hp Below Limit E.
destruct(YdRp key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small
(conj Code(conj T(conj Loc(conj N(conj Hp(conj Below Limit))))))E)
as(next & w & fin & (Cw & Tw & Locw & Nw & Hw & Low & Lim) & Space & Slot & Keep & End & Result).
pose proof(Rest w fin tab next ret Cw Tw Locw Nw Hw Low Lim End)as Last.
unfold Ybfj in *;unfold Yj in *;rewrite <-Result.
rewrite Last;destruct(field=?80);[reflexivity|apply Keep;assumption].
Qed.
Lemma YcR4 {F} cap stride field:field<>16 -> field<88 -> @YcR5 F field cap stride Yarj.
Proof.
intros Diff Range s t tab heap ret _ T _ N _ _ _ E.
destruct(YcM _ _ _ _ _ _ E)as(u & First & Tail).
destruct(Yuk _ _ _ _ First)as(v & V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(YeB 16))as[[[w]| | ]|];try discriminate V;injection V as <-;eauto. }
destruct Word as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _(n2w 16)T)V First)as(_ & _ & Other1).
destruct(Ybi _ _ _ _ First)as(Lu & _).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(YcM _ _ _ _ _ _ Tail)as(z & Put & Ret).
destruct(YbE _ _ _(Var Local(strlit "ncap"))_ _(Ybc _ _ _(n2w 80)Tu)Nu Put)as(_ & Stored & Other2).
unfold Ybfj,Yj;rewrite(YoG _ _ _ Ret);cbn[memory empty_locals set_locals].
destruct(N.eqb_spec field 80)as[->|D];[exact Stored|rewrite Other2,Other1;[reflexivity| |];intro Eq;apply Ydg in Eq;try reflexivity;try(change(field<18446744073709551616);lia);lia].
Qed.
Definition YjW cap stride:=forall d,d=stride \/ d=32 \/ d=8 -> (2*cap+1)*d<dimword 64.
Theorem Yewx {F} (s t:state 64 F)tab heap cap stride field ret:
(field=0 \/ field=8 \/ field=64 \/ field=72 \/ field=80) ->
code s=Yi -> Ya s(strlit "t")tab -> Yo s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->
memaddrs s(tab+n2w 80)%w -> Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w -> Yj s tab 8=panSem.Word(n2w stride) ->
YjO cap stride -> YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> Ybfj s t tab cap field.
Proof.
intros Field Code T Hp Low Lim D C Ds S Fits Large E.
assert(Post:@YcR5 F field cap stride YN9).
{ unfold YN9;apply(Ycod _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(Ycod _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(Ycod _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply YcR4;lia. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply(Post st last tab heap ret);try exact Code;try exact Hp;try assumption end;
unfold YwB,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QkN.

Module Qid.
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
Lemma YPI {F} (s:state 64 F)a v:eval s(panLang.Load One a)=Some v -> exists x,v=Val x.
Proof.
cbn[eval];destruct(eval s a)as[[[p]| | ]|];try discriminate;cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);destruct(is_wf_shape _ _);intro E;try discriminate E;injection E as <-;eauto.
Qed.
Lemma YaeB {F} (s t:state 64 F)a e addr x:
eval s a=Some(ValWord addr) -> eval s e=Some(Val x) -> evaluate(Store a e,s)=(None,t) ->
forall p,p<>addr -> memory t p=memory s p.
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord flatten mem_stores]in E.
unfold mem_store in E;destruct(classical_dec _);[injection E as <-|discriminate E].
intros p Diff;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma YeLv {F} (s t:state 64 F)tab ret field :
field<64 ->
Ya s(strlit "t")tab -> evaluate(Yan2,s)=(Some(panSem.Return ret),t) -> Yj t tab field=Yj s tab field.
Proof.
intros Below T E;destruct(returned_decl _ _ _ _ _ _ _ E)as(n & u & Read & Run & ->).
destruct(YPI _ _ _ Read)as(x & ->).
set(st:=set_var(strlit "n") (Val x)s)in *.
assert(T1:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(YcM _ _ _ _ _ _ Run)as(v & Put & End).
destruct(Yuk _ _ _ _ Put)as(value & V).
destruct(Qgk.Yxb _ _ _ _ V)as(w & ->).
pose proof(YaeB _ _ _ _ _ _(Ybc _ _ _(n2w 64)T1)V Put)as O.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
apply(O(tab+n2w field)%w);intro Eq;apply Ydg in Eq;[lia|change(field<18446744073709551616);lia|reflexivity].
Qed.
Lemma YjNl {F} (s t:state 64 F)tab ret :
Ya s(strlit "t")tab -> evaluate(Yan2,s)=(Some(panSem.Return ret),t) -> Yj t tab 0=Yj s tab 0.
Proof. apply(YeLv s t tab ret 0);reflexivity. Qed.
Lemma YiRy {F} (s t:state 64 F)tab ret :
Ya s(strlit "t")tab -> evaluate(YavR,s)=(Some(panSem.Return ret),t) -> Yj t tab 0=Yj s tab 0.
Proof.
intros T E;destruct(returned_decl _ _ _ _ _ _ _ E)as(nodes & u & _ & Run & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(nf & v & Read & Writes & ->).
destruct(YPI _ _ _ Read)as(x & ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(T0:Ya start(strlit "t")tab)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(N:eval start(Var Local(strlit "nf"))=Some(Val x))by(unfold start;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcM _ _ _ _ _ _ Writes)as(z & Put & End).
pose proof(YaeB _ _ _ _ _ _(Ybc _ _ _(n2w 72)T0)N Put)as O.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
apply(O(tab+n2w 0)%w);intro Eq;apply Ydg in Eq;try reflexivity;discriminate.
Qed.
Definition YZu {F} (s:state 64 F)tab heap cap stride:=
Yo s heap /\ memaddrs s(tab+n2w 80)%w /\ Yj s tab 80=panSem.Word(n2w cap) /\
memaddrs s(tab+n2w 8)%w /\ Yj s tab 8=panSem.Word(n2w stride).
Lemma YbZ0 {F} (s t:state 64 F)tab heap cap stride field:
(field=0 \/ field=8 \/ field=64 \/ field=72 \/ field=80) ->
code s=Yi -> Ya s(strlit "t")tab -> YZu s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> YjO cap stride -> YjW cap stride ->
evaluate(Yt0,s)=(None,t) -> Ybfj s t tab cap field.
Proof.
intros Field C T(Hp & D & Cap & Ds & S)Low Lim Fit Large E;unfold Yt0 in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as <-.
exact(Yewx entry u tab heap cap stride field _ Field C ltac:(reflexivity)Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Lemma Yewv {F} (s t:state 64 F)tab heap cap stride:
code s=Yi -> Ya s(strlit "t")tab -> YZu s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> YjO cap stride -> YjW cap stride ->
evaluate(Yt0,s)=(None,t) -> Yj t tab 0=Yj s tab 0.
Proof. apply(YbZ0 s t tab heap cap stride 0);auto. Qed.
Theorem YhBc {F} (s t:state 64 F)tab heap cap stride ret:
code s=Yi -> Ya s(strlit "t")tab -> YZu s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> YjO cap stride -> YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) -> Yj t tab 0=Yj s tab 0.
Proof.
intros C T Head Low Lim Fit Large E;rewrite YagK in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(f & u & _ & Run & ->).
set(st:=set_var(strlit "f")f s)in *.
assert(Ts:Ya st(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body]in Run;destruct(eval st YG8)as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- destruct(evaluate(YavR,st))as[[r|]v]eqn:FRun;[injection Run as -> ->;exact(YiRy _ _ _ _ Ts FRun)|exact(False_ind _(Ycnw _ _ FRun))].
- rewrite(evaluate_eqn panLang.Skip)in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(next & v & _ & Tail & ->).
set(pre:=set_var(strlit "next")next st)in *.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact Ts]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(z & Guard & End).
assert(Post:Yj z tab 0=Yj pre tab 0 /\ Ya z(strlit "t")tab).
{ rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval pre Yza)as[[[test]| | ]|]in Guard;try discriminate Guard;destruct(negb _)in Guard.
- split;[exact(Yewv pre z tab heap cap stride C Tp Head Low Lim Fit Large Guard)|].
unfold Ya;rewrite(proj1(YxW _ _ _ _ Guard));exact Tp.
- rewrite evaluate_eqn in Guard;injection Guard as <-;auto. }
destruct Post as(Eq & Tz);exact(eq_trans(YjNl _ _ _ _ Tz End)Eq).
Qed.
End Qid.

Module QlN.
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
Lemma Ydvu {F} (s t:state 64 F)tab next cap stride ret :
Ya s(strlit "t")tab -> Ydj s tab(n2w 0)next cap stride ->
evaluate(Yan2,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ Ydj t tab(n2w 0) (next+n2w 1)%w cap stride.
Proof.
intros T Head Run;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(Head 64 next(or_intror(or_introl eq_refl)))as(Dn & N).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Writes & ->).
change(eval s(YeB 64)=Some v)in Read;rewrite(Ydn _ _ _ _ T Dn N)in Read;injection Read as <-.
set(pre:=set_var(strlit "n") (ValWord next)s)in *.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Np:Ya pre(strlit "n")next)by apply YaS.
destruct(YcM _ _ _ _ _ _ Writes)as(z & Put & End).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _(n2w 64)Tp) (Ybc _ _ _(n2w 1)Np)Put)as(_ & Slot & Other).
destruct(Ybi _ _ _ _ Put)as(L & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L,Np in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[reflexivity|intros off w Case];change(memaddrs z(tab+n2w off)%w /\ memory z(tab+n2w off)%w=panSem.Word w).
change(memaddrs z=memaddrs s)in Dom;rewrite Dom.
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
all:try(split;[exact Dn|exact Slot]).
all:rewrite Other by(intro Eq;apply Ydg in Eq;try reflexivity;discriminate);apply Head;auto.
Qed.
Definition YaXi(next:word 64)cap:=if cap<?w2n next then 2*cap else cap.

Lemma YkeO {F} (s t:state 64 F)tab heap next cap stride :
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "next")next ->
Ydj s tab(n2w 0)next cap stride -> Yo s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> cap<dimword 64 ->
YjO cap stride -> YjW cap stride ->
evaluate(If Yza Yt0 panLang.Skip,s)=(None,t) ->
Ya t(strlit "t")tab /\ Ydj t tab(n2w 0)next(YaXi next cap)stride.
Proof.
intros Code T N Head Hp Low Lim Small Fit Large Run.
destruct(Head _ _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
destruct(Head _ _(or_intror(or_intror(or_intror eq_refl))))as(Ds & S).
assert(Test:eval s Yza=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold Yza;cbn[eval];rewrite(Ydn s tab 80 _ T Dc C),N;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,(N.mod_small _ _ Small);reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Test in Run.
unfold YaXi;destruct(cap<?w2n next).
2:{ change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;auto. }
change(evaluate(Yt0,s)=(None,t))in Run.
assert(G:YZu s tab heap cap stride)by(unfold YZu;auto).
pose proof(fun field Which=>YbZ0 s t tab heap cap stride field Which Code T G Low Lim Fit Large Run)as Post.
split;[unfold Ya;rewrite(proj1(YxW _ _ _ _ Run));exact T|].
intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
all:split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));first[exact Dc|exact Ds|exact(proj1(Head 72 _(or_introl eq_refl)))|exact(proj1(Head 64 _(or_intror(or_introl eq_refl))))]|].
all:unfold Ybfj in Post;rewrite Post by auto;try reflexivity;first[exact S|exact(proj2(Head 72 _(or_introl eq_refl)))|exact(proj2(Head 64 _(or_intror(or_introl eq_refl))))].
Qed.
Theorem YaSt {F} (s t:state 64 F)tab heap next cap stride ret :
code s=Yi -> Ya s(strlit "t")tab ->
Ydj s tab(n2w 0)next cap stride -> Yo s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> cap<dimword 64 ->
YjO cap stride -> YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ Ydj t tab(n2w 0) (next+n2w 1)%w(YaXi next cap)stride.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run.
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
set(two:=set_var(strlit "next") (ValWord next)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(u & Guard & End).
destruct(YkeO two u tab heap next cap stride Code T2(YaS _ _ _)Head Hp Low Lim Small Fit Large Guard)as(Tu & Hu).
exact(Ydvu u finish tab next(YaXi next cap)stride ret Tu Hu End).
Qed.
End QlN.

Module QuM.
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
Definition Year f:=f=8 \/ f=64 \/ f=72 \/ f=80.
Definition Yght {F} (s:state 64 F)tab idx :=
forall(entry z pre fin:state 64 F)ret,
evaluate(Yh guestFn_htab_new_node,entry)=(Some(panSem.Return(ValWord idx)),z) ->
code entry=code s -> Ya entry(strlit "t")tab -> memaddrs entry=memaddrs s ->
memory entry=memory s -> globals entry=globals s -> pre=set_var(strlit "n") (ValWord idx) (set_locals(locals s)z) ->
evaluate(YZH,pre)=(Some(panSem.Return ret),fin) ->
forall field,Year field -> Yj fin tab field=Yj pre tab field.
Lemma YhA9 {F} (s t:state 64 F)tab heap next cap stride ret :
code s=Yi -> Ya s(strlit "t")tab ->
Ydj s tab(n2w 0)next cap stride -> Yo s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy -> cap<dimword 64 ->
YjO cap stride -> YjW cap stride -> Yght s tab next ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Ydj t tab(n2w 0) (next+n2w 1)%w(YaXi next cap)stride.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Frame Run.
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & idx & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YaSt entry z tab heap next cap stride idx Code eq_refl Head Hp Low Lim Small Fit Large Node)as(-> & After).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
intros off val Case;destruct(After off val Case)as(D & V);split.
- change(memaddrs fin(tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact D.
- change(Yj fin tab off=panSem.Word val);rewrite(Frame entry z pre fin ret Node eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Tail);[exact V|].
unfold Year;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];auto.
Qed.
End QuM.

Module QaI.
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
Definition header_frame {F} (s t:state 64 F)tab :=
locals t=locals s /\ memaddrs t=memaddrs s /\ forall off,off<88 -> Yj t tab off=Yj s tab off.
Lemma YexO {F} (s t:state 64 F)tab a e addr value :
eval s a=Some(ValWord addr) -> eval s e=Some(Val value) ->
w2n tab+88<=w2n addr ->
evaluate(Store a e,s)=(None,t) -> header_frame s t tab.
Proof.
intros A V Below Run;split;[exact(proj1(Ybi _ _ _ _ Run))|split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|]].
intros off Low;unfold Yj;apply(YaeB _ _ _ _ _ _ A V Run);intro Eq.
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt addr);lia);lia.
Qed.
Lemma YanJ {F} (s t:state 64 F)tab nodes order idx cap off e value:
YlR tab nodes order cap -> w2n idx<=cap -> w2n off<32 ->
Ya s(strlit "nodes")nodes -> Ya s(strlit "n")idx ->
eval s e=Some(Val value) ->
evaluate(Store(YGC(strlit "n")off)e,s)=(None,t) -> header_frame s t tab.
Proof.
intros(Low & Nodes & End)I O B Id V Run.
apply(YexO _ _ _ _ _ _ _(YBj _ _ _ _ off B Id)V);[|exact Run].
rewrite(YqO _ _ _ cap);[lia|pose proof(w2n_lt order);lia|exact I|exact O].
Qed.
Lemma YjrB {F} (s t:state 64 F)tab nodes order idx pos cap:
YlR tab nodes order cap -> w2n pos<=cap ->
eval s(YeB 48)=Some(ValWord order) -> Ya s(strlit "pos")pos ->
Ya s(strlit "n")idx -> evaluate(Store YdIS(Var Local(strlit "n")),s)=(None,t) ->
header_frame s t tab.
Proof.
intros(Low & Nodes & End)P O Pos I Run.
apply(YexO _ _ _ _ _ _ _(YdIT _ _ _ O Pos) (I:eval s(Var Local(strlit "n"))=Some(ValWord idx)));[|exact Run].
unfold Ye8,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64))with 8.
change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in End;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma Yjrw {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret:
YlR tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
Ya s(strlit "t")tab -> Ya s(strlit "nodes")nodes -> Ya s(strlit "n")idx ->
Ya s(strlit "klen")bytes -> Ya s(strlit "pos")pos ->
memaddrs s(tab+n2w 48)%w -> Yj s tab 48=panSem.Word order ->
evaluate(YbgC,s)=(Some(panSem.Return ret),t) ->
forall off,off<88 -> off<>24 -> Yj t tab off=Yj s tab off.
Proof.
intros Layout Ix Bound T B I K P Dom Old Run off Low Diff;rewrite YcV0 in Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Mark & Tail).
assert(Bits:eval s Ybtx=Some(ValWord(bytes*n2w 8)%w))by(cbn[Ybtx eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct(YanJ s u tab nodes order idx cap(n2w 24)_ _ Layout Ix ltac:(reflexivity)B I Bits Mark)as(L1 & D1 & H1).
assert(Ord:eval u(YeB 48)=Some(ValWord order)).
{ apply(Ydn u tab);[unfold Ya;rewrite L1;exact T|rewrite D1;exact Dom|rewrite H1 by reflexivity;exact Old]. }
destruct(YcM _ _ _ _ _ _ Tail)as(v & Index & Tail2).
destruct(YjrB u v tab nodes order idx pos cap Layout Bound Ord
ltac:(unfold Ya;rewrite L1;exact P)ltac:(unfold Ya;rewrite L1;exact I)Index)as(L2 & D2 & H2).
destruct(YcM _ _ _ _ _ _ Tail2)as(z & Count & End).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite L2,L1;exact T).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite L2,L1;exact P).
destruct(YbE _ _ _ _ _ _(Ybc v _ _(n2w 24)Tv) (Ybc v _ _(n2w 1)Pv)Count)as(_ & _ & Other).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-.
change(memory z(tab+n2w off)%w=Yj s tab off);rewrite Other;[change(Yj v tab off=Yj s tab off);rewrite H2,H1 by exact Low;reflexivity|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity].
Qed.

Definition Yaj {F} (s:state 64 F)tab off value:=
memaddrs s(tab+n2w off)%w /\ Yj s tab off=panSem.Word value.
Lemma Yjrx {F} (s t:state 64 F)tab pos ret :
Ya s(strlit "t")tab -> Ya s(strlit "pos")pos ->
evaluate(YbgC,s)=(Some(panSem.Return ret),t) -> Yaj t tab 24(pos+n2w 1)%w.
Proof.
intros T P Run;rewrite YcV0 in Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & First & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Next & Tail2).
destruct(YcM _ _ _ _ _ _ Tail2)as(z & Count & End).
destruct(Ybi _ _ _ _ First)as[Lu _];destruct(Ybi _ _ _ _ Next)as[Lv _].
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv,Lu;exact T).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite Lv,Lu;exact P).
destruct(YbE _ _ _ _ _ _(Ybc v _ _(n2w 24)Tv) (Ybc v _ _(n2w 1)Pv)Count)as(Dom & New & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Count))as Dz.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-.
split;[change(memaddrs z(tab+n2w 24)%w);rewrite Dz;exact Dom|exact New].
Qed.

Theorem Yjq6 {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:
YlR tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
Ya s(strlit "t")tab -> Ya s(strlit "n")idx -> Ya s(strlit "klen")bytes ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yaj s tab 40 nodes -> Yaj s tab 24 pos -> Yaj s tab 48 order ->
evaluate(Ya5O,s)=(Some(panSem.Return ret),t) ->
Yaj t tab 24(pos+n2w 1)%w /\ forall off,off<88 -> off<>24 -> Yj t tab off=Yj s tab off.
Proof.
intros Layout Ix Bound T I K V(Dn & Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Body & ->).
change(eval s(YeB 40)=Some v)in Read;rewrite(Ydn _ _ _ _ T Dn Mn)in Read;injection Read as <-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in *.
assert(B:Ya one(strlit "nodes")nodes)by apply YaS.
assert(I1:Ya one(strlit "n")idx)by(apply Yav;[discriminate|exact I]).
destruct(YcM _ _ _ _ _ _ Body)as(u & S0 & Tail).
pose proof(YanJ one u tab nodes order idx cap(n2w 0) (Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu & Du & Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcM _ _ _ _ _ _ Tail)as(z & S8 & More).
destruct(YanJ u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz & Dz & Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v & fin & Read & Writes & ->).
change(eval z(YeB 24)=Some v)in Read.
assert(CountZ:Yaj z tab 24 pos).
{ destruct Count as(D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydn _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as <-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in *.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yav;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yav;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcM _ _ _ _ _ _ Writes)as(endst & S16 & Mark).
destruct(YanJ pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le & De & He).
split.
{ change(Yaj fin tab 24(pos+n2w 1)%w).
eapply(Yjrx endst fin tab pos ret);[unfold Ya;rewrite Le;apply Yav;[discriminate|exact Tz]|unfold Ya;rewrite Le;exact P|exact Mark]. }
intros off Low Diff.
assert(OrdE:Yaj endst tab 48 order).
{ destruct Ord as(D & C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Keep:forall f,f<88 -> f<>24 -> Yj fin tab f=Yj endst tab f).
{ eapply(Yjrw endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;
try exact(proj1 OrdE);try exact(proj2 OrdE);unfold Ya;rewrite Le;
first[exact Bp|exact Ip|exact P|apply Yav;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact K]]]]. }
change(Yj fin tab off=Yj s tab off);rewrite Keep,He by assumption;change(Yj z tab off=Yj s tab off);rewrite Hz,Hu by assumption;reflexivity.
Qed.
End QaI.

Module QnO.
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
Definition Yzb {F} (s:state 64 F)tab(idx:word 64)size stride keys nodes order pos cap:=
YlR tab nodes order cap /\ w2n idx<=cap /\ w2n pos<=cap /\
w2n tab+88<=w2n keys /\ w2n keys+w2n idx*stride+size<=w2n nodes /\
size+32<dimword 64 /\
Yaj s tab 0(n2w size) /\ Yaj s tab 8(n2w stride) /\
Yaj s tab 32 keys /\ Yaj s tab 40 nodes /\
Yaj s tab 24 pos /\ Yaj s tab 48 order.
Theorem YdDj {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzb s tab idx size stride keys nodes order pos cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
Yaj t tab 24(pos+n2w 1)%w /\ forall off,off+8<=88 -> off<>24 -> Yj t tab off=Yj s tab off.
Proof.
intros Code T I V(Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last & Read & Tail & ->).
rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w & fin & Read & Body & ->).
rewrite(Ydn _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as <-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yav;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yav;[discriminate|apply YaS]).
destruct(Ydl _ _ _ _ _(YlT Y5R eq_refl)Body)as(u & Copy & Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YbJe two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu & Hu & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 -> Yaj s tab f x -> Yaj u tab f x).
{ intros f x B(D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct(Yjq6 u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores)as(New & Frame).
split;[exact New|intros off Fit Diff;pose proof(Frame off ltac:(lia)Diff)as End].
change(Yj fin tab off=Yj s tab off);rewrite End,Hu by exact Fit;reflexivity.
Qed.
Theorem Yjrd {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzb s tab idx size stride keys nodes order pos cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
forall off,off+8<=88 -> off<>24 -> Yj t tab off=Yj s tab off.
Proof. intros C T I V L E;exact(proj2(YdDj _ _ _ _ _ _ _ _ _ _ _ _ _ C T I V L E)). Qed.


Lemma YbtQ {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap:
memaddrs t=memaddrs s -> (forall off,off<64 -> Yj t tab off=Yj s tab off) ->
Yzb s tab idx size stride keys nodes order pos cap ->
Yzb t tab idx size stride keys nodes order pos cap.
Proof.
intros Dom Keep(Layout & Ix & P & Low & Room & Small & A & B & C & D & E & G).
assert(S:forall off w,off<64 -> Yaj s tab off w -> Yaj t tab off w).
{ intros f w Fit[Valid Value];split;[rewrite Dom|rewrite Keep by exact Fit];assumption. }
unfold Yzb;repeat first[assumption|solve[eapply S;[reflexivity|assumption]]|split].
Qed.
Theorem Yi8b {F} (s:state 64 F)tab idx size stride keys nodes order pos cap value:
code s=Yi -> Ya s(strlit "t")tab -> FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
cap<dimword 64 -> Ydj s tab(n2w 0)idx cap stride ->
Yzb s tab idx size stride keys nodes order pos cap -> Yght s tab idx.
Proof.
intros Code T V Fit Head Layout entry z pre fin ret Node C Te Dom Mem Gl -> Tail field Field.
assert(H:YC0 entry tab idx(n2w cap)).
{ intros off w Case;destruct(Head off w ltac:(destruct Case as[A|[A|A]];auto))as(D & W).
split;[rewrite Dom|unfold Yj in *;rewrite Mem];assumption. }
assert(Ix:w2n idx<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by exact Fit;exact(proj1(proj2 Layout))).
destruct(YaiE entry z tab idx(n2w cap)_ Te H Ix Node)as(_ & _ & Outside).
set(pre:=set_var(strlit "n") (ValWord idx) (set_locals(locals s)z))in *.
assert(Post:Yzb pre tab idx size stride keys nodes order pos cap).
{ apply(YbtQ s pre);[change(memaddrs z=memaddrs s);rewrite(proj1(evaluate_invariants _ _ _ _ Node));exact Dom| |exact Layout].
intros off B;change(memory z(tab+n2w off)%w=memory s(tab+n2w off)%w);rewrite Outside,Mem;[reflexivity|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node),C;exact Code).
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
eapply(Yjrd pre fin tab idx size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Post Tail);unfold Year in Field;lia.
Qed.
End QnO.

Module QwW.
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
Import QkN.
Definition Ybxu {F} (s:state 64 F)tab keys cap stride:=
exists nodes order,YlR tab nodes order(2*cap) /\
w2n tab+88<=w2n keys /\ w2n keys+(2*cap+1)*stride<=w2n nodes /\
Yj s tab 32=panSem.Word keys /\ Yj s tab 40=panSem.Word nodes /\
Yj s tab 48=panSem.Word order.
Lemma YkGa {F} (s t:state 64 F)tab heap cap stride ret:
YJc s tab heap cap stride -> YjO cap stride -> YjW cap stride ->
evaluate(YN9,s)=(Some(panSem.Return ret),t) ->
Ybxu t tab heap cap stride /\ Yj t tab 24=Yj s tab 24.
Proof.
intros Entry Fit Large E;unfold YN9 in E.
pose proof Entry as(_ & _ & _ & _ & _ & Low & _).
destruct(YdRp(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry E)
as(nodes & w & fin & Ew & KeyRoom & Key & KeepK & Run & Result).
destruct(YdRp(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w fin tab nodes ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew Run)
as(order & x & z & Ex & NodeRoom & Node & KeepN & Run2 & Result2).
destruct(YdRp(strlit "order")48(Const(n2w 8))_ cap stride 8 x z tab order ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex Run2)
as(stop & y & last & (Cy & Ty & Loy & Ny & Hp & Ly & Limit) & OrderRoom & Ord & KeepO & Run3 & Result3).
assert(Last:forall f,f=24 \/ f=32 \/ f=40 \/ f=48 -> Yj t tab f=Yj y tab f).
{ intros f Cases;pose proof(YcR4 cap stride f ltac:(lia)ltac:(lia)y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3)as H.
unfold Ybfj,Yj in *;rewrite <-Result,<-Result2,<-Result3,H;destruct(N.eqb_spec f 80);[lia|reflexivity]. }
split;[exists nodes,order;split;[unfold YlR;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite(Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite(Last 40 ltac:(auto)),KeepO by lia;rewrite(Last 48 ltac:(auto));auto.
- rewrite(Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem Yewz {F} (s t:state 64 F)tab heap cap stride ret:
code s=Yi -> Ya s(strlit "t")tab -> Yo s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->
memaddrs s(tab+n2w 80)%w -> Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w -> Yj s tab 8=panSem.Word(n2w stride) ->
YjO cap stride -> YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> Ybxu t tab heap cap stride /\ Yj t tab 24=Yj s tab 24.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YkGa st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YJc;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QwW.
