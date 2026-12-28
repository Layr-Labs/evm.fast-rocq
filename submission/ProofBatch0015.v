From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0006 ProofBatch0014 ProofBatch0011 ProofBatch0005 ProofBatch0007 ProofBatch0009 ProofBatch0013 ProofBatch0012 ProofBatch0003 ProofBatch0008 ProofBatch0001 ProofBatch0010.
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
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.HOL.src.list.src.list Require extra.

Module QnH.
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
Import QU QaJ QaF Qgk QT.
Open Scope N_scope.

Definition YyK(base:mlstring) (a:exp 64) : option N :=
match a with
|Var Local k=>if decide(k=base)then Some 0 else None
|Op Add[Var Local k;Const w]=>if decide(k=base)then Some(w2n w)else None
| _=>None end.
Lemma YamU {F} key a off(s:state 64 F)base :
YyK key a=Some off -> Ya s key base -> eval s a=Some(ValWord(base+n2w off)%w).
Proof.
destruct a;cbn[YyK];try discriminate.
- destruct v;try discriminate;destruct(decide _)as[->|];[|discriminate];intros[= <-]K;rewrite(proj1 WORD_ADD_0);exact K.
- destruct b;try discriminate;destruct l as[|x[|y rest]];try discriminate;destruct x;try discriminate;destruct v;try discriminate;destruct y;try discriminate;destruct rest;try discriminate.
destruct(decide _)as[->|];[|discriminate];intros[= <-]K;rewrite n2w_w2n;apply Ybc,K.
Qed.

Definition Ybyz(e:exp 64) :=
match e with Op _ _|panLang.Shift _ _ _|Const _=>true|_=>false end.
Lemma YbyA {F} e(s:state 64 F)v :
Ybyz e=true -> eval s e=Some v -> exists w,v=ValWord w.
Proof.
destruct e;cbn[Ybyz];try discriminate;intros _ E.
- injection E as <-;eauto.
- eapply Yxb;exact E.
- cbn[eval]in E;destruct(eval s e1)as[[[a]| | ]|],(eval s e2)as[[[b]| | ]|];try discriminate.
destruct(wordLang.word_sh _ _ _)in E;[injection E as <-;eauto|discriminate].
Qed.

 
Fixpoint fixed_stores(base:mlstring) (p:prog 64) : option(list N) :=
match p with
|Seq(Store a e)b=>match YyK base a,fixed_stores base b with
|Some off,Some rest=>if Ybyz e then Some(off::rest)else None |_,_=>None end
|panLang.Return _=>Some[] | _=>None end.
Lemma Ycnd {F} key p offsets :
fixed_stores key p=Some offsets -> forall(s t:state 64 F)base addr r,
Ya s key base -> (forall i,List.In i offsets -> addr<>(base+n2w i)%w) ->
evaluate(p,s)=(r,t) -> memory t addr=memory s addr.
Proof.
revert offsets;induction p;intros offsets Q st t base addr r K Out E;try discriminate Q.
- destruct p1;try discriminate Q;cbn[fixed_stores]in Q.
destruct(YyK key e)as[off|]eqn:A;[|discriminate].
destruct(fixed_stores key p2)as[rest|]eqn:Tail;[|discriminate].
destruct(Ybyz e0)eqn:S;[|discriminate];injection Q as <-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store e e0,st))as[res u]eqn:B.
assert(Frame:locals u=locals st /\ memory u addr=memory st addr).
{ rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite(YamU _ _ _ _ _ A K)in B.
destruct(eval st e0)as[v|]eqn:V;[|injection B as <- <-;auto].
destruct(YbyA _ _ _ S V)as[w ->];cbn[ValWord flatten mem_stores]in B;unfold mem_store in B.
destruct(classical_dec _);[|injection B as <- <-;auto];injection B as <- <-;split;[reflexivity|].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[exfalso;exact(Out off(or_introl eq_refl) (eq_sym Eq))|reflexivity]. }
destruct Frame as(Loc & M);destruct res;[injection E as <- <-;exact M|].
rewrite(IHp2 rest eq_refl u t base addr r);[exact M|unfold Ya;rewrite Loc;exact K|intros i In;apply Out;right;exact In|exact E].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;reflexivity.
Qed.
Example digit_offsets : fixed_stores(strlit "p") (Yh guestFn_u256_to_digits)=Some[0;8;16;24;32;40;48;56].
Proof. reflexivity. Qed.

Import Qg1 QnN.
Definition YcOr key(n:N) : prog 64 :=
While(Cmp Lower(Var Local(strlit "i")) (Const(n2w n)))
(Seq(Store(indexed_address key(strlit "i")8) (Const(n2w 0)))
(Assign Local(strlit "i") (increment(strlit "i") (n2w 1)))).

Lemma Yh3D {F} key n(s t:state 64 F)addr r :
key<>strlit "i" -> n<dimword 64 ->
(forall base i,Ya s key base -> w2n i<n -> addr<>Ygh base i 8) ->
evaluate(YcOr key n,s)=(r,t) -> memory t addr=memory s addr.
Proof.
intros Different Small;unfold YcOr;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st -> Safe Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval st(Cmp _ _ _))as[[[w]| | ]|]eqn:G;try solve[injection Run as <- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection Run as <- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection Run as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(Seq _ _,dec_clock st))as[o u]eqn:B.
pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock st-1)in Time.
assert(Facts:memory u addr=memory st addr /\ FLOOKUP(locals u)key=FLOOKUP(locals st)key).
{ rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
rewrite(evaluate_eqn(Store _ _))in B;cbn[evaluate_body]in B.
destruct(eval(dec_clock st) (indexed_address key(strlit "i")8))as[a|]eqn:A;[|injection B as <- <-;auto].
destruct(YajT _ _ _ _ _ A)as(base & i & Base & Id & ->).
assert(Less:w2n i<n).
{ cbn[eval]in G;rewrite Id in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n,w2n_n2w,N.mod_small in G by exact Small.
destruct(N.ltb_spec(w2n i)n);[assumption|injection G as <-;discriminate Z]. }
cbn[eval ValWord flatten mem_stores]in B;unfold mem_store in B.
destruct(classical_dec _)in B;[|injection B as <- <-;auto].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval _(increment _ _));[destruct(is_valid_value _ _ _ _)|];injection B as <- <-;
split;cbn[set_var set_locals locals set_memory set_clock dec_clock memory];try reflexivity.
all:try solve[rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
all:rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[exfalso;exact(Safe _ _ Base Less(eq_sym Eq))|reflexivity]. }
destruct Facts as(Mem & Slot);destruct o as[[]|];try solve[injection Run as <- <-;exact Mem].
all:refine(eq_trans(IH(clock u)ltac:(lia)u eq_refl _ Run)Mem);
intros base i Base Lt;apply Safe;[unfold Ya in *;rewrite <-Slot;exact Base|exact Lt].
Qed.
End QnH.

Module QrR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QfI Qag Qcv QpY Qkp QnH QU Qg1 QbP.
Open Scope N_scope.

Inductive template :=
| literal(n:N) | local(k:mlstring) | plus(a b:template) | product(a b:template) | lower(a b:template).
Fixpoint expression(pat:template) : exp 64 := match pat with
| literal n=>Const(n2w n) |local k=>Var Local k
|plus a b=>Op Add[expression a;expression b] |product a b=>Panop Mul[expression a;expression b]
|lower a b=>Cmp Lower(expression a) (expression b)end.
Fixpoint matches(pat:template) (e:exp 64) :=match pat,e with
|literal n,Const w=>bool_decide(w=n2w n) |local k,Var Local x=>bool_decide(x=k)
|plus a b,Op Add[x;y]|product a b,Panop Mul[x;y]|lower a b,Cmp Lower x y=>matches a x && matches b y
|_,_=>false end.
Lemma YjDN pat e:matches pat e=true -> e=expression pat.
Proof.
revert e;induction pat;intros e;destruct e;cbn[matches];try discriminate.
- intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct v;try discriminate;intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct b;try discriminate;destruct l as[|x[|y[|z l]]];try discriminate.
intros H;apply Bool.andb_true_iff in H as[A B];rewrite(IHpat1 _ A),(IHpat2 _ B);reflexivity.
- destruct p;try discriminate;destruct l as[|x[|y[|z l]]];try discriminate.
intros H;apply Bool.andb_true_iff in H as[A B];rewrite(IHpat1 _ A),(IHpat2 _ B);reflexivity.
- destruct c;try discriminate;intros H;apply Bool.andb_true_iff in H as[A B];rewrite(IHpat1 _ A),(IHpat2 _ B);reflexivity.
Qed.
Definition Yh3s b := strlit(if b:bool then "q" else "r").
Definition Yh3z b : N := if b:bool then 16 else 8.
Definition Ygda b(p:prog 64) := let i:=local(strlit "i")in match p with
|While g(Seq(Store a e) (Assign Local k next))=>
matches(lower i(literal(Yh3z b)))g && matches(plus(local(Yh3s b)) (product i(literal 8)))a &&
matches(literal 0)e && bool_decide(k=strlit "i") && matches(plus i(literal 1))next
| _=>false end.


Definition Yh3y p:=if Ygda true p then Some true else if Ygda false p then Some false else None.
Definition clear_site p:=match Yh3y p with Some _=>true|_=>false end.



Definition named(a b:mlstring):=bool_decide(a=b).









Local Opaque Yh evaluate Yi.
Lemma lookup_body f ps body sh(vs:list(panSem.v 64))p ls rt :
FLOOKUP Yi f=Some(ps,(body,sh)) -> lookup_code Yi f vs=Some(p,(ls,rt)) -> p=body.
Proof. intros D L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;congruence. Qed.
Definition Yi8Q i := product i(literal 8).
Definition sym k := local(strlit k).
Definition indexed k i := plus(sym k) (Yi8Q i).
Definition YcOR :=
[indexed "q" (sym "j");sym "r";indexed "vn" (sym "i");sym "vn";indexed "un" (sym "m");
indexed "un" (sym "i");sym "un";indexed "un" (plus(sym "i") (sym "j"));
indexed "un" (plus(sym "j") (sym "n"));indexed "r" (sym "i")].
Definition YixS(a e:exp 64) := existsb(fun pat=>matches pat a)YcOR.








Section Blob.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=Yi.










End Blob.
End QrR.

Module QdhQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaf QT QN Qac Qag QfI QrR QJ.
Open Scope N_scope.



Definition YiU9 f := existsb(fun k=>bool_decide(f=strlit k))
["get_account";"get_code";"calculate_blob_gas_price"].










 
End QdhQ.

Module Qam.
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
Import Qhj Qc2 QaM Qa8 QU QJ QT QN QcN Q4S Qid Q7h Qag QY Qaf QdhQ.
Open Scope N_scope.
Definition Yar:=Yh guestFn_process_transaction.
Definition Yr5:=match find_binding(strlit "price")Yar with
|Some(DecCall _ _ _ _ b)=>b | _=>Skip end.


Definition after_gas:=match declaration_named(strlit "gas")Yr5 with
|Some(Dec _ _ _ b)=>b | _=>Skip end.
Definition Yay9: list(exp 64):=[loc "tx";loc "sender"].
Definition YfP:=DecCall(strlit "price") (Comb[One;One;One;One]) (strlit "check_transaction")Yay9 Yr5.
Definition Yjie:=Op Add[RField 0(loc "intrinsic");RField 1(loc "intrinsic")].
Definition Ybcq:=DecCall(strlit "intrinsic") (Comb[One;One;One]) (strlit "validate_transaction")Yay9
(Seq Skip(Dec(strlit "intrinsic_gas")One Yjie YfP)).
Definition Yfy k(p:prog 64):= match p with DecCall x _ _ _ _ =>bool_decide(x=strlit k)|_=>false end.
Definition Ya3x k(p:prog 64):= match p with Dec x _ _ _=>bool_decide(x=strlit k)|_=>false end.






Lemma Yai {F} (s:state 64 F)name(args:list(panSem.v 64))ps body proto b ls rt :
code s=Yi -> FLOOKUP Yi name=Some(ps,(body,proto)) ->
lookup_code(code s)name args=Some(b,(ls,rt)) -> b=body.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;congruence. Qed.



Definition Ysz {F} root(start validation admission debit:state 64 F)checked gas :=
eval admission Yd28=Some(ValWord checked) /\
exists tx,Ya validation(strlit "tx")tx /\ Ya admission(strlit "tx")tx /\
Ya debit(strlit "tx")tx /\ Yj admission tx 144=panSem.Word checked /\
Yj debit tx 144=panSem.Word gas /\
(cell_calls root start(tx+n2w 144)%w YiU9 -> checked=gas).

 



Lemma YkQB {F} root(start launch t:state 64 F)gas i tail ret :
code launch=Yi -> reached root start(Ycbp tail)launch ->
Ya launch(strlit "gas")gas -> Ya launch(strlit "intrinsic_gas")i ->
eval launch(RField 0(loc "intrinsic"))=Some(ValWord i) ->
evaluate(Ycbp tail,launch)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\ Ya u(strlit "gas")gas /\ Ya u(strlit "mgas") (YbNW gas i i) /\
Ya u(strlit "reservoir") (Ycf9 gas i i) /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C R G I Field Run.
destruct(YES _ _ _ _ _ _ _ _ _ R Run)as(exec & l1 & E & _ & D1 & B1).
cbn[sub loc eval extra.OPT_MMAP]in E;rewrite G,I in E;injection E as <-.
destruct(YES _ _ _ _ _ _ _ _ _ D1 B1)as(budget & l2 & V & _ & D2 & B2).
cbn[sub loc eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
destruct(decide(strlit "execution_gas"=strlit "intrinsic"))as[Bad|]in V;[discriminate Bad|]. cbn[eval loc]in Field;rewrite Field in V;injection V as <-.
destruct(YAU _ _ _ _ _ _ _ _ _ _ D2 B2)as(vs & pc & ls & sh & val & z & l3 & A & L & _ & Min & D3 & B3).
cbn[loc eval extra.OPT_MMAP set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A;injection A as <-.
cbn[set_var set_locals code]in L;rewrite C in L.
lazymatch type of Min with evaluate(_,set_locals _ ?st)=_ =>pose proof(YbZ9 true _ _ _ _ _ st _ _ L Min)as -> end.
destruct(YES _ _ _ _ _ _ _ _ _ D3 B3)as(bank & last & BV & _ & DT & BT).
cbn[sub loc eval extra.OPT_MMAP set_var set_locals locals]in BV;rewrite !FLOOKUP_UPDATE in BV;injection BV as <-.
lazymatch type of DT with reached _ _ _ ?u=>exists u,last end.
split;[exact DT|];split;[|split;[|split;[|exact BT]]];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exact G|reflexivity].
Qed.
Lemma returning_launch {F} root(start launch t:state 64 F)gas i tail ret :
code launch=Yi -> reached root start(Ycbp tail)launch ->
Ya launch(strlit "gas")gas -> Ya launch(strlit "intrinsic_gas")i ->
eval launch(RField 0(loc "intrinsic"))=Some(ValWord i) ->
evaluate(Ycbp tail,launch)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\ Ya u(strlit "mgas") (YbNW gas i i) /\
Ya u(strlit "reservoir") (Ycf9 gas i i) /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C R G I V E;destruct(YkQB _ _ _ _ _ _ _ _ C R G I V E)
as(u & last & Site & _ & Reg & Bank & Run);exists u,last;auto.
Qed.
End Qam.

Module Qaa.
Import Base.
Import panSem.
Import QJ.
Lemma Yn {F} root(start:state 64 F)p s q t :
reached root start p s -> reached p s q t -> reached root start q t.
Proof. intros Head Tail;induction Tail;[exact Head|eapply reached_child;eassumption]. Qed.
End Qaa.

Module QhF.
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

Definition YbJs key k:exp 64 :=
if k=?0 then Var Local key else Op Add[Var Local key;Const(n2w k)].
Lemma YaWO {F} (s:state 64 F)key k p:
Ya s key p -> eval s(YbJs key k)=Some(ValWord(p+n2w k)%w).
Proof.
intros P;unfold YbJs;destruct(N.eqb_spec k 0)as[->|_].
- rewrite(proj1 WORD_ADD_0);exact P.
- cbn[eval extra.OPT_MMAP];rewrite P;change(Some(ValWord(p+(n2w k+n2w 0))%w)=Some(ValWord(p+n2w k)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition YML {F} (s t:state 64 F)base size:=
globals t=globals s /\ YdA s t base size.
Lemma Ychd {F} (s t:state 64 F)key off p dst value tail ret base size:
dst=YbJs key off -> Ya s key p -> w2n p+off<dimword 64 ->
base<=w2n p+off<base+size ->
(forall u:state 64 F,Ya u key p -> evaluate(tail,u)=(Some(panSem.Return ret),t) ->
YML u t base size) ->
evaluate(Seq(StoreByte dst value)tail,s)=(Some(panSem.Return ret),t) ->
YML s t base size.
Proof.
intros -> P Fit In IH E.
destruct(Ydl _ _ _ _ _(fun a b v R=>YY6(StoreByte(YbJs key off)value)eq_refl a b _ R)E)as(u & Write & End).
assert(R:base<=w2n(p+n2w off)%w<base+size)by(rewrite Yq by lia;exact In).
destruct(YDQ _ _ s u _ _ _(YaWO _ _ _ _ P)R Write)as(L & G & Outside).
assert(Pu:Ya u key p)by(unfold Ya;rewrite L;exact P).
destruct(IH u Pu End)as(Gt & Ot);split;[congruence|intros a A;rewrite Ot by exact A;exact(Outside a A)].
Qed.
Lemma YbxY {F} (s t:state 64 F)e ret base size:
evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) -> YML s t base size.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);try discriminate;destruct(_<=?_);try discriminate.
intros[= <- <-];split;[reflexivity|intros a A;reflexivity].
Qed.
Lemma st_be32_writes {F} (s t:state 64 F)p ret base size:
Ya s(strlit "p")p -> w2n p+4<=dimword 64 ->
base<=w2n p -> w2n p+4<=base+size ->
evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return ret),t) -> YML s t base size.
Proof.
intros P Fit Lo Hi;unfold Yh;cbn[guestFn_st_be32 body].
eapply(Ychd _ _ _ 0 _ _ _ _ _ _ _ eq_refl P);[lia|lia|intros u P1].
eapply(Ychd _ _ _ 1 _ _ _ _ _ _ _ eq_refl P1);[lia|lia|intros v P2].
eapply(Ychd _ _ _ 2 _ _ _ _ _ _ _ eq_refl P2);[lia|lia|intros w P3].
eapply(Ychd _ _ _ 3 _ _ _ _ _ _ _ eq_refl P3);[lia|lia|intros z P4].
apply YbxY.
Qed.

Import Qac QmM Qgk QcE.
Lemma YeeA {F}:@Yag5 F(Yh guestFn_bswap64).
Proof.
assert(Env:@Ybu6 F _(fun s=>s) (fun _=>false))by(intros f Bad;discriminate Bad).
exact(@YBX F _(fun s=>s) (fun _=>false)Env(Yh guestFn_bswap64)eq_refl).
Qed.
Lemma YdkJ {F} (s t:state 64 F)ret:
evaluate(Yh guestFn_bswap64,s)=(Some(panSem.Return ret),t) -> exists w,ret=ValWord w.
Proof.
intro Run;do 2(lazymatch type of Run with evaluate(?p,_) = _ =>
let E:=fresh in pose proof Run as E;cbv[Yh guestFn_bswap64 body]in E;
lazymatch type of E with evaluate(Seq ?a _,_)=_ =>
destruct(Ydl _ _ _ _ _(fun st en v H=>Yih a eq_refl st en _ H)E)as(? & _ & Run');clear E Run;rename Run' into Run end end).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)as[v|]eqn:V;try discriminate Run.
destruct(_<=?_);try discriminate Run;injection Run as <- _;exact(Yxb _ _ _ _ V).
Qed.

Lemma YaTG {F} f body(s t:state 64 F)dst value tail ret p base size:
FLOOKUP Yi f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->
code s=Yi -> eval s dst=Some(ValWord p) ->
(forall(u z:state 64 F)rv,code u=Yi -> Ya u(strlit "p")p ->
evaluate(body,u)=(Some(panSem.Return rv),z) -> YML u z base size) ->
evaluate(Seq(Call(Some(None,None))f[dst;value])tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ code u=Yi /\ YML s u base size /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Fn Code D Price E.
destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & Args & L & Call & Run).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value);try discriminate Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Price entry z rv Code eq_refl Call)as Effect end.
exists(set_locals(locals s)z);split;[reflexivity|split;[|split;[exact Effect|exact Run]]].
change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code.
Qed.
Lemma Yais {F} (s u t:state 64 F)base size:
YML s u base size -> YML u t base size -> YML s t base size.
Proof. intros(G & U) (G' & T);split;[congruence|intros a R;rewrite T by exact R;exact(U a R)]. Qed.
Lemma YbQ4:FLOOKUP Yi(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YcHi:prog 64:=DecCall(strlit "w")One(strlit "bswap64") [Var Local(strlit "v")]
(Seq(Store(Var Local(strlit "p")) (Var Local(strlit "w"))) (panLang.Return(Const(n2w 0)))).
Lemma YhzZ {F} (s t:state 64 F)p ret base size:
code s=Yi -> Ya s(strlit "p")p -> base<=w2n p -> w2n p+8<=base+size ->
evaluate(YcHi,s)=(Some(panSem.Return ret),t) -> YML s t base size.
Proof.
intros Code P Lo Hi E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & sh & rv & z & u & _ & L & Call & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "bswap64")=Some([(strlit "x",One)],(Yh guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(YdkJ _ _ _ Call)as(w & ->).
pose proof(YeeA(set_locals ls(dec_clock s))_ _ Code Call)as Frame.
destruct(YcM _ _ _ _ _ _ Run)as(v & Write & End).
lazymatch type of Write with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(Base:Ya st0(strlit "p")p)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
assert(Val:Ya st0(strlit "w")w)by apply YaS.
destruct(YbE st0 v(Var Local(strlit "p")) (Var Local(strlit "w"))p w Base Val Write)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Write)as(_ & G).
destruct(YbxY _ _ _ _ base size End)as(Gu & Ou).
assert(Gz:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Mz:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
split;[change(globals u=globals s);change(globals v=globals z)in G;congruence|].
intros a A;change(memory u a=memory s a);rewrite Ou by exact A;rewrite Other by(intro Eq;subst a;lia).
change(memory z a=memory s a);rewrite Mz;reflexivity.
Qed.

Lemma YgVu {F} key sh f es a b v(s t:state 64 F):
evaluate(DecCall key sh f es(Seq(Store a b) (panLang.Return v)),s)<>(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _);try discriminate;
destruct(lookup_code _ _ _)as[[pc[ls rt]]|];try discriminate;destruct(clock s=?0);try discriminate.
rewrite fix_clock_evaluate;destruct(evaluate(pc,_))as[[r|]z];[destruct r|];try discriminate.
destruct(_ && _)%bool;try discriminate;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Store a b,_))as[[r|]z'];try discriminate.
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body];destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
Qed.
Lemma st_be64_writes {F} (s t:state 64 F)p ret base size:
code s=Yi -> Ya s(strlit "p")p -> w2n p+8<=dimword 64 ->
base<=w2n p -> w2n p+8<=base+size ->
evaluate(Yh guestFn_st_be64,s)=(Some(panSem.Return ret),t) -> YML s t base size.
Proof.
intros Code P Fit Lo Hi Run.
cbv[Yh guestFn_st_be64 body]in Run;fold YcHi in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>destruct(eval s g)as[[[v]| | ]|]in Run end;try discriminate Run.
destruct(negb _)in Run.
- destruct(evaluate(YcHi,s))as[[r|]z]eqn:Aligned in Run.
+ injection Run as -> ->;exact(YhzZ _ _ _ _ _ _ Code P Lo Hi Aligned).
+ exfalso;exact(YgVu _ _ _ _ _ _ _ _ _ Aligned).
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
destruct(YaTG _ _ s t(Var Local(strlit "p"))_ _ _ p base size YbQ4 Code P
(fun u z rv _ Pu B=>st_be32_writes u z p rv base size Pu ltac:(lia)Lo ltac:(lia)B)Run)
as(u & Lu & Cu & W & Tail).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite Lu;exact P).
pose proof(YaWO u(strlit "p")4 p Pu)as A.
assert(Off:w2n(p+n2w 4)%w=w2n p+4)by(apply Yq;lia).
destruct(YaTG _ _ _ _ _ _ _ _(p+n2w 4)%w base size YbQ4 Cu A
(fun v z rv _ Pv B=>st_be32_writes v z _ rv base size Pv ltac:(lia)ltac:(lia)ltac:(lia)B)Tail)
as(v' & _ & _ & V & End).
exact(Yais _ _ _ _ _ W(Yais _ _ _ _ _ V(YbxY _ _ _ _ _ _ End))).
Qed.
End QhF.

Module Qrq.
Import Base Classical.
Import finite_map.
Import panLang.
Import panSem.
Import QN QuL Qb6 Qay QaH QQ.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yw5 {F} (s cont:state 64 F)key f es :=
exists vs b ls sh val z,extra.OPT_MMAP(eval s)es=Some vs /\
lookup_code(code s)f vs=Some(b,(ls,sh)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
cont=set_var key val(set_locals(locals s)z).


Lemma YP6 {F} (s cont:state 64 F)key f es:
mapped s -> Yw5 s cont key f es -> mapped cont.
Proof.
intros M(vs & b & ls & sh & val & z & Args & Lookup & Call & ->).
exact(YP _(set_locals ls(dec_clock s))_ _ Call M).
Qed.
End Qrq.

Module QhY.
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
Import Qnr Qbc Qgk QZ QcZ Qa7.
Lemma YI8 {F} (s t:state 64 F)ev ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ forall a,a<>(ev+n2w 64)%w -> a<>(ev+n2w 184)%w -> memory t a=memory s a.
Proof.
intros Ev E;destruct(returned_decl _ _ _ _ _ _ _ E)as(gl & fin & _ & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YK6 _ _ _ _ _ _ _ Run)as(_ & Stores).
destruct(YcM _ _ _ _ _ _ Stores)as(x & Put & Tail).
destruct(Yuk _ _ _ _ Put)as(val & Diff);destruct(Yxb _ _ _ _ Diff)as(v & ->).
destruct(YbE _ _ _ _ _ _(Ydy entry _ ev 64 Ev)Diff Put)as(_ & _ & Other1).
pose proof(proj2(Ybi _ _ _ _ Put))as G1.
destruct(YcM _ _ _ _ _ _ Tail)as(y & Put2 & End).
destruct(Yuk _ _ _ _ Put2)as(val & Sum);destruct(Yxb _ _ _ _ Sum)as(v2 & ->).
assert(Ex:FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YbE _ _ _ _ _ _(Ydy x _ ev 184 Ex)Sum Put2)as(_ & _ & Other2).
pose proof(proj2(Ybi _ _ _ _ Put2))as G2.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-.
split;[change(globals y=globals entry);congruence|intros a D1 D2;change(memory y a=memory entry a);rewrite Other2,Other1 by assumption;reflexivity].
Qed.





Lemma YbaZ {F} (s t:state 64 F)v:
evaluate(Yh guestFn_access_gas_cost,s)=(Some(panSem.Return v),t) ->
v=ValWord(n2w 100) \/ v=ValWord(n2w 3000).
Proof.
intro E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & sh & rv & z & fin & _ & _ & _ & Run & _).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval ?st ?g]=>destruct(eval st g)as[[[w]| | ]|]in Run end;try discriminate Run;destruct(negb _)in Run.
- rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;try discriminate Run;injection Run as <- _;auto.
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;try discriminate Run;injection Run as <- _;auto.
Qed.





Lemma Ya6H {F} f params d sh:
FLOOKUP Yi f=Some(params,(Yh d,sh)) ->
@Yag5 F(Yh d) -> @Yctv F _(fun s=>s)f.
Proof.
intros Fn Pure vs b ls rt L;unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L];exact Pure.
Qed.
End QhY.

Module Qbtb.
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
Import Qnr Qbc Qgk QZ QcZ Qa7.
Import QhY QaZz.
Definition YiZ2:=DecCall(strlit "eq")One(strlit "memeq")
[YpW;Var Local(strlit "key");Var Local(strlit "klen")] (panLang.Return(Var Local(strlit "eq"))).
Definition Ydyp:=Dec(strlit "klen")One(YeB 0) (Dec(strlit "stride")One(YeB 8)
(Dec(strlit "keys")One(YeB 32)YiZ2)).
Definition Ydys:=Seq(If no_leaf(panLang.Return(Const(n2w 0)))panLang.Skip)Ydyp.
Lemma YiZ8:Yh guestFn_htab_has=DecCall(strlit "leaf")One(strlit "htab_find_leaf")
[Var Local(strlit "t");Var Local(strlit "key")]Ydys.
Proof. reflexivity. Qed.
Lemma YiZ3 {F} (s t:state 64 F)tab size ret k price:
mapped s -> Ya s(strlit "t")tab -> Yaj s tab 0(n2w size) -> size+32<dimword 64 ->
YXh size=Some price ->
evaluate(Ydyp,s)=(Some(panSem.Return ret),t) ->
source_work YI Ydyp s=Some k -> k<=25+price.
Proof.
intros M T(D & Len)Fit P E W.
destruct(YaKm _ _ _ _ _ _ _ _ E W)as(v & a & j & Read & Run & J & ->).
rewrite(Ydn _ _ _ _ T D Len)in Read;injection Read as <-.
destruct(YaKm _ _ _ _ _ _ _ _ Run J)as(stride & b & h & _ & Body & H & ->).
destruct(YaKm _ _ _ _ _ _ _ _ Body H)as(keys & c & g & _ & End & G & ->).
lazymatch type of End with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Size:eval pre(Var Local(strlit "klen"))=Some(ValWord(n2w size)))by(unfold pre;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yczn _ _ _ _ _ _ _ _ _ End G)as(vs & fn & ls & sh & rv & z & fin & n & m & Args & L & Call & Cost & Last & LastCost & ->).
cbn[extra.OPT_MMAP]in Args;rewrite Size in Args;destruct(eval pre YpW),(eval pre(Var Local(strlit "key")));try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code pre)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yci4 st size price n P eq_refl Fit Cost)end.
rewrite Ybn in LastCost;injection LastCost as <-;change(5+(5+(5+(8+(n+2))))<=25+price);lia.
Qed.
Lemma YiZ9 {F} (s t:state 64 F)tab size ret k price:
mapped s -> Ya s(strlit "t")tab -> Yaj s tab 0(n2w size) -> size+32<dimword 64 ->
YXh size=Some price -> evaluate(Ydys,s)=(Some(panSem.Return ret),t) ->
source_work YI Ydys s=Some k -> k<=31+price.
Proof.
intros M T L Fit P E W;unfold Ydys in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W;rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s no_leaf)as[[[w]| | ]|]in E,W;try discriminate E;destruct(negb _)in E,W.
- rewrite(evaluate_eqn(panLang.Return _))in W;cbn[evaluate_body eval]in W;destruct(_<=?_)in W;injection W as <-;change(7<=31+price);lia.
- rewrite(evaluate_eqn panLang.Skip)in E,W;cbn[evaluate_body]in E,W;rewrite <-Ybn in W.
destruct(YaQ YI Ydyp s)as(j & J);rewrite J in W;injection W as <-.
pose proof(YiZ3 s t tab size ret j price M T L Fit P E J);change(1+(5+j)<=31+price);lia.
Qed.
Definition YbJ5 size root:=option_map(fun p=>3+YMl root(size*8)+(31+p)) (YXh size).
End Qbtb.

Module Qzz.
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
Import Qnr Qbc Qgk Qa7.
Import QhY QaZz.
Import Qbtb QZ QcZ.














Import GasLimit.
 
Inductive access_debits(rate:N):N -> N -> N -> N -> Prop :=
| access_end available:access_debits rate available available 0 0
| access_paid available before after remaining work rest cold cost:
before<=available -> (cost=100 \/ cost=3000) -> after+cost=before ->
work<=rate*cost -> access_debits rate after remaining rest cold ->
access_debits rate available remaining(work+rest) ((if cost=?3000 then 1 else 0)+cold)
| access_burn available remaining:remaining<=available -> access_debits rate available remaining 0 0
| access_split a b x y m n p q:
access_debits rate a x m p -> access_debits rate b y n q ->
access_debits rate(a+b) (x+y) (m+n) (p+q).
End Qzz.

Module QeN.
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
Import Qnr Qbc Qgk Qa7.
Import QhY QaZz.
Import Qbtb QZ QcZ.
Import Qzz Qiz.
Import Parameters SourceSemantics.
Lemma YDF {F} (s t:state 64 F)ev sp ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s(Ya7(strlit "ev")16)=Some(ValWord sp) ->
evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ Yj t ev 16=panSem.Word(sp-n2w 1)%w /\
forall x,x<>(ev+n2w 16)%w -> memory t x=memory s x.
Proof.
intros Ev Stack E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & fin & Read & Body & ->).
change(eval s(Ya7(strlit "ev")16)=Some v)in Read;rewrite Stack in Read;injection Read as <-.
set(entry:=set_var(strlit "sp")(ValWord sp)s)in *.
destruct(YK6 _ _ _ _ _ _ _ Body)as(_ & Run).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Sp:Ya entry(strlit "sp")sp)by apply YaS.
assert(Sub:eval entry(Op Sub[Var Local(strlit "sp");Const(n2w 1)])=Some(ValWord(sp-n2w 1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Sp;reflexivity).
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Sub in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
destruct(YcM _ _ _ _ _ _ Run)as(u & Write & End).
pose proof(Ybi _ _ _ _ Write)as(_ & Gl).
lazymatch type of Write with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Nsp:eval mid(Var Local(strlit "sp"))=Some(ValWord(sp-n2w 1)%w))by apply YaS.
destruct(YbE _ _ _ _ _ _(Ydy mid _ ev 16 Ev)Nsp Write)as(_ & Slot & Other).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
destruct(eval u _)as[r|];try discriminate End;destruct(_<=?_);try discriminate End;injection End as <- <-.
split;[exact Gl|split;[exact Slot|exact Other]].
Qed.

Import Qrq.
End QeN.

Module QJg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qrq Qzz Qex QQ Qb6 QT Qay QaH Qak QY QaI.
Open Scope N_scope.
Local Opaque evaluate.
Definition balance_tail:=site[nested;nested;nested;right_seq;right_seq] (Yh guestFn_op_balance).
End QJg.

Module QbVW.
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
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Q2H Qex.

Import QDq QFl.
Definition YgBd {F} cursor parent old(s:state 64 F)r t :=
clock t=clock s /\ (YmW r=true -> exists addr,memaddrs s addr /\
t=YMR cursor parent(ValWord old) (panSem.Val(memory s addr))s).
Lemma YkGB {F} cursor parent g l h(s : state 64 F)r t old : Ya s cursor old ->
evaluate(Seq(Assign Local parent(Var Local cursor)) (If g(Assign Local cursor(panLang.Load One l)) (Assign Local cursor(panLang.Load One h))),s)=(r,t) ->
YgBd cursor parent old s r t.
Proof.
intro W. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Assign _ _ _));cbn[evaluate_body eval];rewrite W.
destruct(is_valid_value _ _ _ _); [|intro E;injection E as <- <-;split; [reflexivity|discriminate]].
intro E. exact(Ygki _ _ _ _ _ _ _ E).
Qed.

Lemma YgbP {F} (s : state 64 F)r t old : Ya s(strlit "n")old ->
evaluate(YHJ,s)=(r,t) -> YgBd(strlit "n") (strlit "p")old s r t.
Proof.
intro W. let literal := eval cbv[YHJ YrD Ybs7 site Yh guestFn_htab_set panLang.body]in YHJ in change YHJ with literal.
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with |- context[match eval s ?e with _ => _ end] => destruct(eval s e)as[v|]end;
[|intros E;injection E as <- <-;split; [reflexivity|discriminate]].
destruct(bool_decide _); [|intros E;injection E as <- <-;split; [reflexivity|discriminate]].
match goal with |- context[evaluate(Seq ?first ?second,?st)] =>
set(inner := st);destruct(evaluate(Seq first second,inner))as[o u]eqn:S end.
intros E;injection E as <- <-. rewrite evaluate_eqn in S;cbn[evaluate_body]in S;rewrite fix_clock_evaluate in S.
match type of S with context[evaluate(If ?g panLang.Break panLang.Skip,inner)] =>
rewrite(evaluate_eqn(If g panLang.Break panLang.Skip))in S;cbn[evaluate_body]in S;
destruct(eval inner g)as[[[w]|xs|nm xs]|]end;
try solve[injection S as <- <-;split; [reflexivity|discriminate]].
destruct(negb _).
- rewrite evaluate_eqn in S;cbn[evaluate_body]in S;injection S as <- <-;split; [reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip)in S;cbn[evaluate_body]in S.
assert(I : Ya inner(strlit "n")old).
{ unfold Ya,inner;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;exact W. }
apply(YkGB _ _ _ _ _ _ _ _ old I)in S. destruct S as[C U];split; [exact C|].
intro repeat;destruct(U repeat)as(addr & D & ->). exists addr;split;[exact D|apply Yczg;discriminate].
Qed.

Lemma YeBi {F} (s:state 64 F)r t : evaluate(YrD,s)=(r,t) ->
clock s<=1+clock t \/ exists old addr,Ya s(strlit "n")old /\ memaddrs s addr /\ 0<clock s /\
evaluate(YrD,YMR(strlit "n") (strlit "p") (ValWord old) (panSem.Val(memory s addr)) (dec_clock s))=(r,t).
Proof.
rewrite insert_shape;intro Run.
destruct(FLOOKUP(locals s) (strlit "n"))as[[[old]|fs|nm fs]|]eqn:W.
2-4: rewrite YcH8 in Run;[injection Run as <- <-;left;lia|intros w H;unfold ValWord in H;congruence].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s(YAG(strlit "n")))as[[[v]|fs|nm fs]|]eqn:G;try(injection Run as <- <-;left;lia).
destruct(negb _)in Run;[|injection Run as <- <-;left;lia].
destruct(clock s=?0)eqn:C in Run;[apply N.eqb_eq in C;left;lia|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in Run;destruct(evaluate(YHJ,dec_clock s))as[o u]eqn:B in Run.
destruct(YgbP(dec_clock s)o u old W B)as(Cl & Next);cbn[clock dec_clock set_clock]in Cl.
destruct(YmW o)eqn:A.
- destruct(Next eq_refl)as(addr & Dom & ->);right;exists old,addr;split;[exact W|split;[exact Dom|split;[lia|]]].
destruct o as[exit|];[destruct exit|];try discriminate A;exact Run.
- destruct o as[exit|];[destruct exit|];try discriminate A;injection Run as <- <-;left;lia.
Qed.
Definition YagT:=1+YAg.
Definition YcZ8 {F} (s:state 64 F)i :=
if i=?0 then match FLOOKUP(locals s) (strlit "n")with Some v=>v|None=>ValWord(n2w 0)end
else panSem.Val(memory s(Ybg7(i-1))).
Definition Ybf9 {F} (s:state 64 F)i:=if i=?0 then s else
YMR(strlit "n") (strlit "p") (YcZ8 s(i/YagT)) (YcZ8 s(i mod YagT))s.
Lemma YjfS {F} (s:state 64 F)i old :
Ya(Ybf9 s i) (strlit "n")old -> YcZ8 s(i mod YagT)=ValWord old.
Proof.
unfold Ybf9;destruct(N.eqb_spec i 0)as[->|NZ].
- intro W;change(match FLOOKUP(locals s) (strlit "n")with Some v=>v|None=>ValWord(n2w 0)end=ValWord old);rewrite W;reflexivity.
- unfold YMR,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;intros[= Eq];exact Eq.
Qed.
Definition YdJp p n:=n+p*YagT.
Lemma YjfT {F} (s:state 64 F)p j : j<YAg ->
Ybf9 s(YdJp p(1+j))=
YMR(strlit "n") (strlit "p") (YcZ8 s p) (panSem.Val(memory s(Ybg7 j)))s.
Proof.
intro Small;unfold Ybf9,YdJp;assert(NZ:YagT<>0)by discriminate.
replace(1+j+p*YagT=?0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite N.div_add,N.Div0.mod_add by exact NZ;rewrite N.div_small,N.mod_small by(unfold YagT;lia).
rewrite N.add_0_l;unfold YcZ8 at 2;replace(1+j=?0)with false by(symmetry;apply N.eqb_neq;lia).
replace(1+j-1)with j by lia;reflexivity.
Qed.
Definition YeBg:=1+YagT*YagT.
Theorem YjfR {F}:@Ysi F YrD YeBg.
Proof.
intros s r t M Run Good.
assert(adv:forall i k o u,i<YagT*YagT -> evaluate(YrD,set_clock k(Ybf9 s i))=(o,u) ->
o<>Some TimeOut -> k<=1+clock u \/ exists j,j<YagT*YagT /\ 0<k /\ evaluate(YrD,set_clock(k-1) (Ybf9 s j))=(o,u)).
{ intros i k o u _ E _;destruct(YeBi _ _ _ E)as[Stop|(old & addr & Old & Dom & Pos & Next)];[left;exact Stop|].
pose proof(YjfS s i old Old)as Decode.
assert(D:ordinaryDomain addr).
{ change(memaddrs(Ybf9 s i)addr)in Dom;unfold Ybf9 in Dom;destruct(i=?0);change(memaddrs s addr)in Dom;rewrite(proj2 M)in Dom;exact Dom. }
destruct(Ycsd _ D)as(j & Fit & ->).
right;exists(YdJp(i mod YagT) (1+j));split.
- pose proof(N.mod_lt i YagT ltac:(discriminate)).
assert(1+j<YagT)by(unfold YagT;lia);unfold YdJp;nia.
- split;[exact Pos|];rewrite YjfT by exact Fit;rewrite Decode.
unfold Ybf9 in Next;destruct(i=?0);[exact Next|].
rewrite YgBj in Next;exact Next. }
eapply(Yb07 YrD(Ybf9 s) (YagT*YagT)adv(clock s)0);
[unfold YagT,YAg;lia| |exact Good].
change(evaluate(YrD,set_clock(clock s)s)=(r,t));replace(set_clock(clock s)s)with s by(destruct s;reflexivity);exact Run.
Qed.

Import Qdn Qb6 Qb3 QaH Qgn.
Definition YgbJ(_:exp 64) (_:prog 64):=Some(46*YeBg).
Lemma YjfQ {F}:@loop_obligations YgbJ F(Yh guestFn_htab_set).
Proof.
cbn[Yh guestFn_htab_set body loop_obligations];repeat split;intros extra H;injection H as <-.
change(@Ycm F YI YrD(4+46*YeBg)).
intros s r t k M E good W.
destruct(Yb3d YI(YAG(strlit "n"))YHJ 42(proj2 insert_prices)s)as(j & Loop & Bound).
pose proof(YcBV _ _ _ _ _ Loop)as Work.
change(source_work YI YrD s=Some j)in Work;rewrite W in Work;injection Work as <-.
rewrite <- insert_shape in Bound;rewrite(proj1 insert_prices),E in Bound;cbn[snd]in Bound;pose proof(YjfR s r t M E good);lia.
Qed.
End QbVW.

Module QHs.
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
Definition YbgO(p:prog 64):option N:=
let price b r(w:word 64):= if w2n w+32 <? dimword 64 then Some(YI p+scan_steps b r(w2n w))else None in
match p with
|panLang.Call(Some(None,None))f[dst;len]=>match len with panLang.Const n=>if bool_decide(f=strlit "memzero")then price 36 65 n else None|_=>None end
|panLang.Call(Some(None,None))f[dst;src;len]=>match len with panLang.Const n=>if bool_decide(f=strlit "memcpy")then price 38 96 n else None|_=>None end
|_=>None end.
Lemma YgjF {F} p n:YbgO p=Some n -> @Ycm F YI p n.
Proof.
destruct p;try discriminate;destruct o as[[dst handler]|];try discriminate;destruct dst;try discriminate;destruct handler;try discriminate.
destruct l as[|a[|b[|c[|d rest]]]];try discriminate.
- destruct b;try discriminate;cbn[YbgO];destruct(bool_decide(m=strlit "memzero"))eqn:Name;try discriminate;apply bool_decide_spec in Name;subst m.
destruct(N.ltb_spec(w2n w+32) (dimword 64));try discriminate;intros[= <-]s r t k M;apply(Ycig s a(panLang.Const w) (w2n w)M);[cbn[eval];rewrite n2w_w2n;reflexivity|assumption].
- destruct c;try discriminate;cbn[YbgO];destruct(bool_decide(m=strlit "memcpy"))eqn:Name;try discriminate;apply bool_decide_spec in Name;subst m.
destruct(N.ltb_spec(w2n w+32) (dimword 64));try discriminate;intros[= <-]s r t k M;apply(Yh9v s a b(panLang.Const w) (w2n w)M);[cbn[eval];rewrite n2w_w2n;reflexivity|assumption].
Qed.
Fixpoint scan_site_quote(callee:mlstring->option N) (p:prog 64) : option N:=
match p with
|Seq a b=>Ylp 1(Yto(scan_site_quote callee a) (scan_site_quote callee b))
|If g a b=>Ylp(YI p) (YCC N.max(scan_site_quote callee a) (scan_site_quote callee b))
|Dec _ _ e q=>Ylp(1+operand_steps e) (scan_site_quote callee q)
|DecCall _ _ f _ q=>Ylp(YI p) (Yto(callee f) (scan_site_quote callee q))
|_=>match YbgO p with Some n=>Some n|None=>YdL callee p end end.
Theorem Yg17 {F} callee : @Ydk F callee -> forall p n,scan_site_quote callee p=Some n ->
@Ycm F YI p n.
Proof.
intros Env;fix IH 1;intros p n Q;destruct p;cbn[scan_site_quote]in Q.
all:try solve[first[eapply(Ye7 _ Env);exact Q|
lazymatch type of Q with context[match YbgO ?p with _=>_ end] =>
destruct(YbgO p)eqn:Lit;[injection Q as <-;apply YgjF,Lit|eapply(Ye7 _ Env);exact Q]end]].
- destruct(scan_site_quote callee p)as[b|]eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M E Nt W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v _ u o h;exact(IH _ _ B(set_var m v st)o u h M).
- destruct(scan_site_quote callee p1)as[a|]eqn:A,(scan_site_quote callee p2)as[b|]eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M;apply(YGN _ _ a b st M(fun r u k=>IH _ _ A st r u k M) (IH _ _ B)).
- destruct(scan_site_quote callee p1)as[a|]eqn:A,(scan_site_quote callee p2)as[b|]eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[w]| | ]|];try solve[injection W as <-;lia].
destruct(negb _);rewrite <-Ybn in W;
lazymatch type of E with evaluate(?q,st)=_=>destruct(YaQ YI q st)as[h H];rewrite H in W end;
first[pose proof(IH _ _ A st r t h M E Nt H)|pose proof(IH _ _ B st r t h M E Nt H)];injection W as <-;lia.
- destruct(callee m0)as[a|]eqn:A,(scan_site_quote callee p)as[b|]eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M;apply(YaNr _ _ _ _ _ a b st(fun _=>True)M).
+ intros ps body ret ls L;split;[intros o u h;exact(Env _ _ _ _ _ L A(set_locals ls(dec_clock st))o u h M)|auto].
+ intros u ls Mu _ o z h;exact(IH _ _ B(set_locals ls u)o z h Mu).
Qed.
End QHs.

Module QcBq.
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
Import QPo QAi Qrp.
Import QqD.


Definition YiQB := List.map strlit["generic_call";"generic_create";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_create";"op_create2"].


Local Opaque YXI YaZ.




 
End QcBq.

Module QEW.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Definition lookup_effects := fold_left Yp4
(List.map strlit["memeq";"htab_find_leaf";"htab_get";"nodedb_lookup";"mpt_fail"]) (fun _=>false).
Lemma YcrR {F} : @YMP F lookup_effects.
Proof. apply YbeR;intros f H;discriminate H. Qed.
Definition Y3Y {F} p n := forall s:state 64 F,mapped s -> Y7 s -> YbV s p n.
Definition YaaY {F} name n := forall args p sh,
FLOOKUP Yi name=Some(args,(p,sh)) -> @Y3Y F p n.
Lemma YcJR {F} p n : @Ycm F YI p n -> @Y3Y F p n.
Proof. intros paid s M A r t k;exact(paid s r t k M). Qed.
Lemma Ygvi {F} p q a b : @Y3Y F p a -> @YaFp F p ->
@Y3Y F q b -> @Y3Y F(Seq p q) (1+(a+b)).
Proof.
intros left keep right s M A r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;pose proof(left s M A _ _ _ L good J);injection W as <-;change(1+j<=1+(a+b));lia.
- destruct(YaQ YI q u)as[h H];rewrite H in W.
pose proof(left s M A _ _ _ L ltac:(discriminate)J).
pose proof(right u(YP _ _ _ _ L M) (keep s u None M A L I)_ _ _ E good H).
injection W as <-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma Ygu8 {F} f key sh args q a b : @YaaY F f a ->
(forall params body ret,FLOOKUP Yi f=Some(params,(body,ret)) -> @YaFp F body) ->
@Y3Y F q b -> @Y3Y F(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros paid keep tail s M A;apply(YaNr _ _ _ _ _ a b s(@Y7 F));[exact M| |].
- intros ps p ret ls L;split;[exact(paid _ _ _ L(set_locals ls(dec_clock s))M A)|].
intros v u R;exact(keep _ _ _ L(set_locals ls(dec_clock s))u _ M A R I).
- intros u ls Mu Au;exact(tail(set_locals ls u)Mu Au).
Qed.
Lemma Ygu9 {F} f key sh args q a b : @YaaY F f a ->
@Ycm F YI q b -> @Y3Y F(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros paid tail s M A;apply(YaNr _ _ _ _ _ a b s(fun _=>True));[exact M| |].
- intros ps p ret ls L;split;[exact(paid _ _ _ L(set_locals ls(dec_clock s))M A)|auto].
- intros u ls Mu _ r t k;exact(tail(set_locals ls u)r t k Mu).
Qed.

Lemma YjNd {F} : @YaaY F(strlit "_decode_witness_node")Yctk.
Proof.
intros ps p sh L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;intros s M A;exact(YjT1 s M A).
Qed.

Local Opaque Yi.
Definition YboD allow f := match FLOOKUP Yi f return bool with
| Some(_,(p,_))=>arena_check allow p | None=>false end.
Lemma Yfza {F} allow : @YMP F allow -> forall f,YboD allow f=true ->
forall ps p sh,FLOOKUP Yi f=Some(ps,(p,sh)) -> @YaFp F p.
Proof. intros env f K ps p sh L;unfold YboD in K;rewrite L in K;exact(YvL _ env p K). Qed.

Inductive order_plan := Plain | Sequence(l r:order_plan) | Bind(tail:order_plan) | LastBind.
Section Checker.
Variable ordinary conditional : mlstring->option N.
Variable allow : mlstring->bool.
Fixpoint ordered_quote(plan:order_plan) (p:prog 64) : option N :=
match plan,p with
| Plain,_=>YdL ordinary p
| Sequence l r,Seq x y=>if arena_check allow x then Ylp 1(Yto(ordered_quote l x) (ordered_quote r y))else None
| Bind rest,DecCall _ _ f _ q=>if YboD allow f then Ylp(YI p) (Yto(conditional f) (ordered_quote rest q))else None
| LastBind,DecCall _ _ f _ q=>Ylp(YI p) (Yto(conditional f) (YdL ordinary q))
| _,_=>None end.
Local Opaque YboD arena_check YdL.
Lemma Yb4W {F} :
@Ydk F ordinary -> (forall f n,conditional f=Some n -> @YaaY F f n) ->
@YMP F allow -> forall plan p n,ordered_quote plan p=Some n -> @Y3Y F p n.
Proof.
intros env calls effects plan;induction plan as[|l IHl r IHr|tail IH|];intros p n Q.
- exact(YcJR _ _(Ye7 _ env p n Q)).
- destruct p;cbn[ordered_quote]in Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
destruct(arena_check allow p1)eqn:K;[|discriminate Q].
destruct(ordered_quote l p1)eqn:L,(ordered_quote r p2)eqn:R;try discriminate Q.
injection Q as <-;apply Ygvi;[apply IHl,L|exact(YvL _ effects _ K)|apply IHr,R].
- destruct p;cbn[ordered_quote]in Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
destruct(YboD allow m0)eqn:K;[|discriminate Q].
destruct(conditional m0)eqn:C,(ordered_quote tail p)eqn:T;try discriminate Q.
injection Q as <-;apply Ygu8;[apply calls,C|exact(Yfza _ effects _ K)|apply IH,T].
- destruct p;cbn[ordered_quote]in Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
destruct(conditional m0)eqn:C,(YdL ordinary p)eqn:T;try discriminate Q.
injection Q as <-;apply Ygu9;[apply calls,C|exact(Ye7 _ env _ _ T)].
Qed.
End Checker.
Local Opaque Yctk.
Definition Yfi6 ordinary f := if decide(f=strlit "_decode_witness_node")then Some Yctk else ordinary f.
Lemma YlM7 {F} ordinary : @Ydk F ordinary -> forall f n,Yfi6 ordinary f=Some n -> @YaaY F f n.
Proof.
intros env f n;unfold Yfi6;destruct(decide _)as[->|diff].
- intros eq.
pose proof(f_equal(fun x:option N=>match x with Some v=>v|None=>0 end)eq)as same.
change(Yctk=n)in same.
subst n.
exact(@YjNd F).
- intros cost ps p sh L;apply YcJR;exact(env _ _ _ _ _ L cost).
Qed.
Definition YgHJ :=
let ordinary:=YaZ(affine_prices 2)in
ordered_quote ordinary(Yfi6 ordinary)lookup_effects
(Bind(Sequence Plain(Bind(Sequence Plain LastBind)))) (Yh guestFn_decode_witness_to_mpt).
Definition YaJw := match YgHJ with Some n=>n|None=>0 end.
Example public_decoder_priced : YgHJ=Some YaJw.
Proof. vm_compute;reflexivity. Qed.
Local Opaque affine_prices YaJw.
Theorem Ygvh {F} : @Y3Y F(Yh guestFn_decode_witness_to_mpt)YaJw.
Proof.
exact(Yb4W _ _ _(Y7d 2) (YlM7 _(Y7d 2))YcrR
(Bind(Sequence Plain(Bind(Sequence Plain LastBind))))_ _ public_decoder_priced).
Qed.
End QEW.

Module Qa3J.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Lemma YhI5 {F} p n :
@Y3Y F(drop_declarations p)n -> @Y3Y F p(declaration_work p n).
Proof.
revert p;fix IH 1;intros p paid s M A;destruct p;try exact(paid s M A).
cbn[declaration_work];intros r t k E ok W.
eapply Yqr;[|exact E|exact ok|exact W].
intros v V u o h;match goal with |- evaluate(_,?entry)=_ -> _ => exact(IH p paid entry M A o u h)end.
Qed.
Definition YaDd(ordinary:mlstring->option N)f n name := if decide(name=f)then Some n else ordinary name.
Lemma Yb7p {F} ordinary f n : @Ydk F ordinary -> @YaaY F f n ->
forall name k,YaDd ordinary f n name=Some k -> @YaaY F name k.
Proof.
intros env paid name k;unfold YaDd;destruct(decide _)as[->|diff].
- intros eq;injection eq as <-;exact paid.
- intros cost ps p sh L;apply YcJR;exact(env _ _ _ _ _ L cost).
Qed.


Definition storage_body := Yh guestFn_ws_storage_trie.
Definition Ylna :=
let ordinary:=YaZ(affine_prices 2)in
ordered_quote ordinary(YaDd ordinary(strlit "decode_witness_to_mpt")YaJw)lookup_effects
(Bind(Sequence Plain LastBind)) (drop_declarations storage_body).
Definition YhbV := match Ylna with Some n=>n|None=>0 end.


Definition YhcO := declaration_work storage_body YhbV.
Local Opaque affine_prices YaJw YhbV.
End Qa3J.

Module Qdw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qaw.
Open Scope N_scope.

Definition YsP(w:word 64) :=
sourceBase <= w2n w /\ w2n w <= scratchStart /\ aligned 3 w.

Lemma YM5 : FLOOKUP Yi(strlit "heap_mark") =
Some([],(Yh guestFn_heap_mark,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YbfC : FLOOKUP Yi(strlit "heap_release") =
Some([(strlit "m",One)],(Yh guestFn_heap_release,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.

Lemma YjCd {F} pc ls sh(s t:state 64 F)value :
lookup_code Yi(strlit "heap_mark") []=Some(pc,(ls,sh)) ->
Y7 s -> evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
Y7 t /\ exists w,value=ValWord w /\ YsP w.
Proof.
intros L(hp & fp & sp & P & O)E;unfold lookup_code in L;rewrite YM5 in L;
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
unfold Yh in E;cbn[guestFn_heap_mark body]in E;rewrite evaluate_eqn in E;
cbn[evaluate_body eval lookup_kvar set_locals globals]in E;rewrite(proj1 P)in E;
destruct(_<=?_);[injection E as <- <-|discriminate].
split;[exists hp,fp,sp;auto|exists hp;split;[reflexivity|]].
unfold YsP,YbK in *;tauto.
Qed.

Lemma YgRR {F} pc ls sh(s t:state 64 F)w value :
lookup_code Yi(strlit "heap_release") [ValWord w]=Some(pc,(ls,sh)) ->
YsP w -> Y7 s ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) -> Y7 t.
Proof.
intros L W(hp & fp & sp & P & O)E;unfold lookup_code in L;rewrite YbfC in L;
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
unfold Yh in E;cbn[guestFn_heap_release body]in E;rewrite evaluate_eqn in E;
cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval lookup_kvar]in E.
match type of E with context[match ?x with None=>_ | Some _=>_ end] =>
assert(Arg:x=Some(ValWord w))by
(change(FLOOKUP(FEMPTY |+ (strlit "m",ValWord w)) (strlit "m")=Some(ValWord w));
rewrite FLOOKUP_UPDATE;reflexivity);rewrite Arg in E end.
destruct(is_valid_value _ _ _ _);[|discriminate].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_);[injection E as _ <-|discriminate].
exists w,fp,sp;split.
- unfold YaL;cbn[empty_locals set_locals set_kvar set_global set_globals globals];
rewrite !FLOOKUP_UPDATE;repeat split;apply P || reflexivity.
- unfold YsP,YbK in *;tauto.
Qed.
End Qdw.

Module QdhR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdw QN QQ Qaw QU QbP QaP QiZ.
Local Opaque Yi evaluate.
Open Scope N_scope.

Definition saved_marks {F} (keys:list mlstring) (s:state 64 F) :=
forall key,In key keys -> exists w,Ya s key w /\ YsP w.
Definition YcXC {F} keys p := forall(s t:state 64 F)r,
mapped s -> Y7 s -> saved_marks keys s ->
evaluate(p,s)=(r,t) -> successful r -> Y7 t.

Lemma YkFW {F} keys key : In key keys ->
@YcXC F keys(panLang.Call(Some(None,None)) (strlit "heap_release") [Var Local key]).
Proof.
intros member s t r M A Saved E Ok;destruct(Saved key member)as(w & W & Valid).
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite W in E;cbn[option.OPTION_BIND]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact A].
destruct(clock s=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
pose proof(YgRR _ _ _(dec_clock s)_ _ _ L Valid A B)as Post.
destruct(negb _);injection E as <- <-;exact Post.
Qed.

Lemma Yhxq {F} keys key w(s u:state 64 F) : saved_marks keys s -> YsP w ->
saved_marks(key::keys) (set_var key(ValWord w) (set_locals(locals s)u)).
Proof.
intros Saved V name Member;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Neq];[exists w;auto|];destruct Member as[Eq|I];[congruence|exact(Saved name I)].
Qed.

Lemma YhJO {F} keys key shape tail :
@YcXC F(key::keys)tail ->
@YcXC F keys(DecCall key shape(strlit "heap_mark") []tail).
Proof.
intros P s t r M A Saved E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact A].
destruct(clock s=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction].
destruct(evaluate(tail,_))as[ret z]eqn:T;injection E as <- <-.
destruct(YjCd _ _ _(dec_clock s)_ _ L A B)as(Au & w & -> & V).
match type of T with evaluate(_,?start)=_ => exact(P start _ _(YP _ _ _ _ B M)Au(Yhxq _ _ _ s u Saved V)T Ok)end.
Qed.
End QdhR.

Module QLM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QdhR Qdw QN QQ Qaw QU QbP QaP QiZ.
Local Opaque Yi evaluate.
Open Scope N_scope.

Definition unshadowed key keys := filter(fun k:mlstring=>bool_decide(k<>key))keys.
Lemma Yg0z {F} keys key value(s u:state 64 F) :
saved_marks keys s -> saved_marks(unshadowed key keys) (set_var key value(set_locals(locals s)u)).
Proof.
intros S k H;apply filter_In in H as[I D];apply bool_decide_spec in D;destruct(S k I)as(w & At & V);
exists w;split;[|exact V];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _);congruence.
Qed.

Fixpoint checkpoint_slot key(p:prog 64) :=
match p with
| StoreByte _ _|Store32 _ _=>true
| Seq a b=>checkpoint_slot key a && checkpoint_slot key b
| Dec _ _ _ b | While _ b=>checkpoint_slot key b
| _=>QaP.framed key p end.

Lemma YfCO {F} key p : checkpoint_slot key p=true -> @Ya5E F key p.
Proof.
induction p;cbn[checkpoint_slot];try apply Ybl;try(intro C;apply YbA9,IHp,C).
all: intros C st t r E R;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- destruct(eval st e)as[val|];[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
eapply(Ya8x key m st u);[exact(IHp C _ _ _ B R)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- repeat first[solve[injection E as <- <-;reflexivity]|match type of E with context[match ?v with _=>_ end]=>destruct v end].
- repeat first[solve[injection E as <- <-;reflexivity]|match type of E with context[match ?v with _=>_ end]=>destruct v end].
- rewrite fix_clock_evaluate in E;apply Bool.andb_true_iff in C as[Ca Cb];destruct(evaluate(p1,st))as[[res|]u]eqn:B.
+ injection E as <- <-;exact(IHp1 Ca st _ _ B R).
+ rewrite(IHp2 Cb u _ _ E R);exact(IHp1 Ca st _ _ B I).
Qed.

Definition surviving_marks keys p := filter(fun k=>checkpoint_slot k p)keys.
Lemma YkYe {F} keys p(s u:state 64 F) :
saved_marks keys s -> evaluate(p,s)=(None,u) -> saved_marks(surviving_marks keys p)u.
Proof.
intros S E k H;apply filter_In in H as[I K];destruct(S k I)as(w & At & V);
exists w;split;[unfold Ya;rewrite(YfCO k p K s u None E Logic.I);exact At|exact V].
Qed.

Definition YeZs keys(p:prog 64) :=
match p with panLang.Call(Some(None,None))f[Var Local key] =>
bool_decide(f=strlit "heap_release") && existsb(fun k=>bool_decide(k=key))keys
| _=>false end.
Lemma YkFM {F} keys p : YeZs keys p=true -> @YcXC F keys p.
Proof.
destruct p;try discriminate;destruct o as[[[[kind slot]|][handler|]]|];try discriminate;
destruct l as[|e[|e2 rest]];try discriminate;destruct e;try discriminate;destruct v;try discriminate;
cbn[YeZs];intros C;apply Bool.andb_true_iff in C as[Name Member];
apply bool_decide_spec in Name;subst;apply YkFW;apply existsb_exists in Member as[k[I Eq]];
apply bool_decide_spec in Eq;subst;exact I.
Qed.

Definition YdFG(f:mlstring) (args:list(exp 64)) :=
match args with[]=>bool_decide(f=strlit "heap_mark") | _=>false end.
Lemma YjCv f args : YdFG f args=true -> f=strlit "heap_mark" /\ args=[].
Proof. destruct args;[cbn[YdFG];intros C;apply bool_decide_spec in C;auto|discriminate]. Qed.

Fixpoint marked_check allow keys(p:prog 64) :=
match p with
| Seq a b=>marked_check allow keys a && marked_check allow(surviving_marks keys a)b
| If _ a b=>marked_check allow keys a && marked_check allow keys b
| Dec key _ _ tail=>marked_check allow(unshadowed key keys)tail
| DecCall key _ f args tail=>
if YdFG f args then marked_check allow(key::keys)tail
else allow f && marked_check allow(unshadowed key keys)tail
| _=>arena_check allow p || YeZs keys p end.

Lemma YdFL {F} allow : @YMP F allow -> forall p keys,
marked_check allow keys p=true -> @YcXC F keys p.
Proof.
intros Env p;induction p;intros keys;cbn[marked_check];
try solve[intros C;apply Bool.orb_true_iff in C as[C|C];
[intros st0 t r M A _;apply(YvL allow Env _ C st0 t r M A)|apply YkFM,C]].
- intros C st0 t r M A S E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval st0 e);[|injection E as <- <-;exact A];destruct(bool_decide _);[|injection E as <- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
match type of B with evaluate(_,?st)=_=>exact(IHp _ C st _ _ M A(Yg0z _ _ _ st0 st0 S)B Ok)end.
- intros C st0 t r M A S E Ok;apply Bool.andb_true_iff in C as[Ca Cb];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(p1,st0))as[[res|]u]eqn:B;[injection E as <- <-;exact(IHp1 _ Ca _ _ _ M A S B Ok)|].
exact(IHp2 _ Cb _ _ _(YP _ _ _ _ B M) (IHp1 _ Ca _ _ _ M A S B I) (YkYe _ _ _ _ S B)E Ok).
- intros C st0 t r M A S E Ok;apply Bool.andb_true_iff in C as[Ca Cb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st0 e)as[[[w]| | ]|];try solve[injection E as <- <-;exact A].
destruct(negb _);[exact(IHp1 _ Ca _ _ _ M A S E Ok)|exact(IHp2 _ Cb _ _ _ M A S E Ok)].
- destruct(YdFG _ _)eqn:IsMark;[apply YjCv in IsMark as[-> ->];intros C;apply YhJO,IHp,C|].
intros C st0 t r M A S E Ok;apply Bool.andb_true_iff in C as[Call Tail];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact A].
destruct(clock st0=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:T;injection E as <- <-.
match type of T with evaluate(_,?st)=_=>exact(IHp _ Tail st _ _(YP _ _ _ _ B M)
(Env _ Call _ _ _ _ L(dec_clock st0)_ _ M A B) (Yg0z _ _ _ st0 u S)T Ok)end.
Qed.

Definition YbBU(allow:mlstring->bool)f :=
match FLOOKUP Yi f with
| Some(_,(p,_))=>if marked_check allow[]p then fun name=>if decide(name=f)then true else allow name else allow
| None=>allow end.
Lemma YfWu {F} allow f : @YMP F allow -> @YMP F(YbBU allow f).
Proof.
intros Env;unfold YbBU;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:D;[|exact Env].
destruct(marked_check allow[]body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>exact(YdFL allow Env body[]Check st t _ M A(fun k I=>False_rect _ I)E I)end.
Qed.
Definition YdvW {F} := YoB YbBU(@YMP F) (@YfWu F).
End QLM.

Module Q9K.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qkp QT QbP Qae QhD Qaw Qat QN QQ QsL.
Open Scope N_scope.

Lemma YbTH {F} : @Ybbp F(strlit "alloc").
Proof.
intros vs p ls sh L s t v M(hp & fp & sp & Ptr & Ord)E.
pose proof L as K;unfold lookup_code in K;rewrite Yet in K.
destruct(_ && _)%bool eqn:B;[|discriminate K].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? a ? rest A R1];subst;clear R;inversion R1;subst;clear R1.
destruct a as[[size]| | ];try discriminate A.
destruct(YAB size _ _ _ s t hp fp sp v(proj1 M)Ptr Ord L E)as(_ & _ & P & O & _);exists(Yaa hp size),fp,sp;split;assumption.
Qed.
Lemma YfqV {F} f : @frame_call F f -> @Ybbp F f.
Proof.
intros Fr vs p ls sh L s t v M(hp & fp & sp & P & O)E.
assert(Start:framed s(set_locals ls s)hp fp sp)by
(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
destruct(Fr _ _ _ _ L s _ _ _ _ _ _ Start E)as(_ & Ot & Pt & _);exists hp,fp,sp;auto.
Qed.
Definition Ydh7(f:mlstring) :=
bool_decide(f=strlit "alloc" \/ f=strlit "rlp_item" \/ f=strlit "rlp_validate_items" \/ f=strlit "trap_with").
Lemma YeTd {F} : @YMP F Ydh7.
Proof.
intros f H;apply bool_decide_spec in H;destruct H as[->|[->|[->| ->]]].
- apply YbTH.
- apply YfqV,YXO.
- apply YfqV,Yhmw.
- intros args pc ls rt L s t v M A E;unfold lookup_code in L;rewrite YLJ in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
exfalso;exact(YNE _ _ _ E).
Qed.
Definition YdWR := fold_left Yp4
(map strlit["hdr_bytes_field";"hdr_raw_field";"hdr_uint_field";"bswap64";"u256_from_be";"hdr_u256_field";"hdr_word_field";"rlp_fail";"rlp_decode_fully";"rlp_read_length";"rlp_item_total_unchecked";"rlp_item_header";"rlp_item_total";"rlp_list_count";"rlp_list_to_slices";"decode_header";"keccak_f1600";"keccak_absorb_block";"memcpy";"memzero";"keccak256";"memeq";"validate_headers";"htab_new";"htab_find_leaf";"htab_first_diff";"htab_grow";"htab_new_node";"htab_new_internal";"htab_new_leaf";"htab_set";"nodedb_build";"trap_with";"udivmod";"udiv";"check_gas_limit"])Ydh7.
Lemma YcaL {F} : @YMP F YdWR.
Proof. exact(@YbeR F _ _(@YeTd F)). Qed.
Lemma Yi20 {F} : @Ybbp F(strlit "validate_headers").
Proof. apply YcaL;vm_compute;reflexivity. Qed.
Lemma YfL6 {F} : @Ybbp F(strlit "nodedb_build").
Proof. apply YcaL;vm_compute;reflexivity. Qed.
Lemma YiVc {F} : @Ybbp F(strlit "check_gas_limit").
Proof. apply YcaL;vm_compute;reflexivity. Qed.
End Q9K.

Module QDr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import QpH QbP QLM Q9K QaX QEW Qaix.
Definition YflF := fold_left YbBU
(List.map strlit["mpt_fail";"key_to_nibbles";"trie_walk";"trie_lookup";"ws_account_leaf"])YdWR.
Lemma Yd7d {F} : @YMP F YflF.
Proof. exact(@YdvW F _ _(@YcaL F)). Qed.


Definition account_tail := match drop_declarations(Yh guestFn_decode_account_from_leaf)with
| Seq _ tail=>tail|_=>panLang.Skip end.
Lemma YhvA {F} : @YaFp F account_tail.
Proof. apply(YvL _ Yd7d);vm_compute;reflexivity. Qed.
Definition YbVE cost dst f args := Call(Some(Some(Local,dst),Some(strlit "RlpErr",(strlit "e",
Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w cost)]))))f args : prog 64.
Lemma Yd9m {F} cost dst f args tail(s t:state 64 F)out :
code s=Yi ->
evaluate(Seq(YbVE cost dst f args)tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z,extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code Yi f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
unfold YbVE in E;rewrite(evaluate_eqn(Call _ _ _))in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
rewrite C in E;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate E.
- destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
match type of E with context[evaluate(Call _ _ _,?entry)]=>set(handler:=entry)in * end.
destruct(evaluate(Call _ _ _,handler))as[[r|]u]eqn:H;[injection E as -> ->|].
all:exfalso;exact(Y8e handler _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)H I).
Qed.


Lemma Yhuh {F} : @Ybbp F(strlit "decode_account_from_leaf").
Proof.
intros vs p ls sh L s t v M A E.
assert(D:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
destruct(returned_decl _ _ _ _ _ _ _ E)as(it & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(err & z & _ & T & ->).
match type of T with evaluate(_,?entry)=_ =>
destruct(Yd9m 20(strlit "it") (strlit "rlp_decode_fully")_ account_tail entry z v(proj1 M)T)
as(args & pc & locals & rt & item & out & _ & found & call & tail);
assert(kept:Y7 out)by
(exact(Yd7d(strlit "rlp_decode_fully")ltac:(vm_compute;reflexivity)args pc locals rt found(dec_clock entry)out item M A call))end.
match type of tail with evaluate(_,?entry)=_=>exact(YhvA entry z _(YP _ _ _ _ call M)kept tail I)end.
Qed.

Definition Yfi4 name :=
if decide(name=strlit "decode_account_from_leaf")then true else YflF name.
Lemma YlM2 {F} : @YMP F Yfi4.
Proof.
intros f;unfold Yfi4;destruct(decide _)as[->|diff];[intros _;exact Yhuh|apply Yd7d].
Qed.
Definition YdZP := Yp4 Yfi4(strlit "ws_get_account_optional").
Lemma Yhcr {F} : @YMP F YdZP.
Proof. apply YbYL,YlM2. Qed.
End QDr.

Module Qa2G.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.


Definition Ylne :=
let ordinary:=YaZ(affine_prices 2)in
ordered_quote ordinary(YaDd ordinary(strlit "ws_storage_trie")YhcO)
YdZP(Bind(Bind(Sequence Plain LastBind))) (Yh guestFn_ws_get_storage).
Definition Ydbi := match Ylne with Some n=>n|None=>0 end.


Local Opaque affine_prices Ydbi YhcO.
End Qa2G.

Module QG1.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Section PathPrice.
Variable ordinary prefixes : mlstring->option N.
Variable allow : mlstring->bool.
Variable target : mlstring.
Variable target_price : N.
Fixpoint priced_path(p:prog 64) : option N :=
match p with
| Dec _ _ _ q=>Ylp(YI p) (priced_path q)
| Seq x y=>if arena_check allow x then Ylp 1(Yto(YdL ordinary x) (priced_path y))else None
| DecCall _ _ f _ q=>if decide(f=target)then Ylp(YI p) (Yto(Some target_price) (YdL ordinary q))
else if YboD allow f then Ylp(YI p) (Yto(prefixes f) (priced_path q))else None
| _=>None end.
Local Opaque YdL YboD arena_check.
Lemma Ykgz {F} : @Ydk F ordinary -> (forall f n,prefixes f=Some n -> @YaaY F f n) -> @YMP F allow -> @YaaY F target target_price ->
forall p n,priced_path p=Some n -> @Y3Y F p n.
Proof.
intros env Yc2e effects call;fix IH 1;intros p n;destruct p;cbn[priced_path];intros Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
- destruct(priced_path p)as[b|]eqn:B;[|discriminate Q];injection Q as <-.
intros st M A r t k E ok W;eapply Yqr;[|exact E|exact ok|exact W].
intros v V u o h;match goal with |- evaluate(_,?entry)=_ -> _ => exact(IH p b B entry M A o u h)end.
- destruct(arena_check allow p1)eqn:K;[|discriminate Q].
destruct(YdL ordinary p1)eqn:L,(priced_path p2)eqn:R;try discriminate Q.
injection Q as <-;apply Ygvi;[apply YcJR;exact(Ye7 _ env _ _ L)|exact(YvL _ effects _ K)|exact(IH _ _ R)].
- destruct(decide _)as[->|diff].
+ destruct(YdL ordinary p)eqn:T;[|discriminate Q];injection Q as <-;apply Ygu9;[exact call|exact(Ye7 _ env _ _ T)].
+ destruct(YboD allow m0)eqn:K;[|discriminate Q].
destruct(prefixes m0)eqn:C,(priced_path p)eqn:T;try discriminate Q.
injection Q as <-;apply Ygu8;[|exact(Yfza _ effects _ K)|exact(IH _ _ T)].
exact(Yc2e _ _ C).
Qed.
End PathPrice.
Definition YaXU ordinary := priced_path ordinary ordinary.
Lemma YgBV {F} ordinary allow target price : @Ydk F ordinary -> @YMP F allow ->
@YaaY F target price -> forall p n,YaXU ordinary allow target price p=Some n -> @Y3Y F p n.
Proof.
intros env;apply Ykgz;[exact env|].
intros f n C ps body ret L;apply YcJR;exact(env _ _ _ _ _ L C).
Qed.

Definition Yc7A := fold_left Yp4
(List.map strlit["htab_get";"htab_has";"sk_make";"stor_lookup";"record_pre_state_read";"stack_pop";"st_be32";"st_be64";"u256_to_be32";"is_warm_storage_key";"charge_gas";"warm_storage_key"])
YdZP.
Lemma YdT8 {F} : @YMP F Yc7A.
Proof. exact(@YbeR F _ _(@Yhcr F)). Qed.
Definition Ye3T target price body := YaXU(YaZ(affine_prices 2))Yc7A(strlit target)price(Yh body).
Lemma YkXB {F} target price decl n : @YaaY F(strlit target)price ->
Ye3T target price decl=Some n -> @Y3Y F(Yh decl)n.
Proof. exact(fun call=>YgBV _ _ _ _(Y7d 2)YdT8 call _ _). Qed.



Lemma YgBU ordinary allow target : forall p n,YaXU ordinary allow target 0 p=Some n ->
forall base,YaXU ordinary allow target base p=Some(n+base).
Proof.
fix IH 1;intros p n;destruct p;cbn[YaXU priced_path];fold(YaXU ordinary allow target 0)in *;intros Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
- destruct(YaXU ordinary allow target 0 p)as[b|]eqn:B;[|discriminate Q];injection Q as <-.
intros base;rewrite(IH _ _ B base);unfold Ylp;cbn[option_map];f_equal;lia.
- destruct(arena_check allow p1);[|discriminate Q].
destruct(YdL ordinary p1)as[x|]eqn:L,(YaXU ordinary allow target 0 p2)as[y|]eqn:R;try discriminate Q.
injection Q as <-;intros base;rewrite(IH _ _ R base);change(Some(1+(x+(y+base)))=Some((1+(x+y))+base));f_equal;lia.
- destruct(decide _).
+ destruct(YdL ordinary p);[|discriminate Q];injection Q as <-;intros base;unfold Ylp,Yto,YCC;cbn[option_map];f_equal;lia.
+ destruct(YboD allow m0);[|discriminate Q].
destruct(ordinary m0)eqn:L,(YaXU ordinary allow target 0 p)eqn:R;try discriminate Q.
injection Q as <-;intros base;rewrite(IH _ _ R base);unfold Ylp,Yto,YCC;cbn[option_map];f_equal;lia.
Qed.



Definition YikG := 39813036929749800237961529346879295332800.
Definition YjWs := 19906518464874900119773974669884461661472.
Definition Yled := 19906518464874900118187554688472563149195.


Local Opaque YaXU affine_prices Ydbi.






Lemma YkXx {F} target price decl n : @YaaY F(strlit target)price ->
Ye3T target 0 decl=Some n -> @Y3Y F(Yh decl) (n+price).
Proof.
intros call P;apply(YkXB _ _ _ _ call);exact(YgBU _ _ _ _ _ P price).
Qed.
Definition Yeme := YikG+Ydbi.
Definition Yler := Yled+Yeme.
End QG1.

Module Qb7V.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J.
Import QG1 Qi3 QDr QLM.
Definition YeLt name :=
if decide(name=strlit "_decode_witness_node")then true else Yc7A name.
Lemma YjNi {F} : @YMP F YeLt.
Proof.
intros f;unfold YeLt;destruct(decide _)as[->|diff];[intros _|apply YdT8].
intros vs p ls sh L s t v M(hp & fp & sp & P & O)Run.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct(Ydfd entry t hp fp sp v M P O Run)as(next & Pt & Ot);exists next,fp,sp;auto end.
Qed.
Definition YdYA := fold_left YbBU
(List.map strlit["max";"check_gas";"require_not_static";"nodedb_lookup";"decode_witness_to_mpt";
"ws_storage_root_of";"ws_storage_trie";"ws_get_storage";"get_storage_original"])YeLt.
Lemma Yg9s {F} : @YMP F YdYA.
Proof. exact(@YdvW F _ _(@YjNi F)). Qed.
End Qb7V.

Module QcSI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qbp QxH QG9 Qay QaH Qdt QN QQ QU.
Open Scope N_scope.
Import QXz QT Qb6 Qoy Q2H QZn QfX Qb3 Qb1l.

Import QpK Qdn.



Definition YlGc : list nat := [84;85;240;241;242;244;245;250]%nat.
Definition Yfln(op:N) :=
if List.existsb(Nat.eqb(N.to_nat op))Yj88 then 25591743792530026171549954532815583050611813178151722666355822
else YjOz op.
Definition access_check m b :=
match YgsG m(N.of_nat b)with
|Some n=>n<=?Yfln(N.of_nat b)|None=>List.existsb(Nat.eqb b)YlGc end.
End QcSI.

Module QdhS.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import QG1 QU QgZ Qbp QOO.


Definition Yld2 := 117+(1+(1+Yler)+2).





Import QcSI.
Definition storage_pending := [85;240;241;242;244;245;250]%nat.
Definition Yllu op := if N.eqb op 84 then Yld2 else Yfln op.
End QdhS.

Module QcBr.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G QG1 Qb7V QdhS QgZ Qbp QcSI QU.
Definition Ygwd := YjWs+Ydbi.


Definition write_path orig current :=
let ord:=YaZ(affine_prices 2)in
priced_path ord(YaDd ord(strlit "get_storage_original")orig)YdYA
(strlit "get_storage")current(Yh guestFn_op_sstore).
Definition Yg9G := 4971464577897956904444706464591755261814671496012380777873193+Ygwd+Yeme.


Local Opaque affine_prices Ygwd Yeme Yg9G.


Definition YlhQ := 123+(1+(1+Yg9G)+2).




Definition YiPD := [240;241;242;244;245;250]%nat.
Definition YljT op := if N.eqb op 85 then YlhQ else Yllu op.
End QcBr.

Module QcSJ.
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
Import QPo QAi Qrp.
Import QqD.
Import Qaw QcBq Qbp QcBr Qdx QbP.
Definition YjeI := List.map strlit["frame_new";"frame_open";"frame_exception";"frame_prologue";"frame_start";"start_child"].
Definition YjeU j p:=YXI |+ (strlit "compute_jumpdests",j) |+ (strlit "run_precompile",p).
Definition YhAn j p:=List.fold_left YtH(YjeI++YiQB) (YjeU j p).
Local Opaque YXI YaZ.


Definition YiDP table op := if List.existsb(Nat.eqb(N.to_nat op))YiPD then YgsG table op else Some(YljT op).


Definition Yh7t j p:=let table:=YhAn j p in List.map(fun op=>YiDP table(N.of_nat op))YyO.
Fixpoint maximum_price(qs:list(option N)) : option N:=match qs with
| []=>Some 0 | Some q::tail=>option_map(N.max q) (maximum_price tail) | None::_=>None end.
Definition Yh7u j p:= maximum_price(Yh7t j p).
End QcSJ.

Module Qb7W.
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
Import QbN QaC Qg1 Qa7 QaMD.
Definition Yaaz := match Yh guestFn_compute_jumpdests with
| DecCall _ _ _ _(Seq _(Dec _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition YPl := match Yaaz with While _ p=>p | _=>panLang.Skip end.
Definition Yaj0 := match YPl with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Definition YdBI := match Yaj0 with If _ _(If g _ _)=>g | _=>panLang.Const(n2w 0)end.
Definition YeCt := match Yaj0 with If _ _(If _(Assign _ _ e)_)=>e | _=>panLang.Const(n2w 0)end.
Definition YaL9:=strlit "adv".
Definition adv_ok {F} (s:state 64 F) := exists w,Ya s YaL9 w /\ 1<=w2n w<=33.
Definition Ya7q {F} p := forall(s t:state 64 F),adv_ok s -> evaluate(p,s)=(None,t) -> adv_ok t.
Lemma Yfn8 {F} p : counter_effect YaL9 p=Some 0 -> @Ya7q F p.
Proof.
intros delta s t(w & V & B)E;pose proof(Yor _ _ _ delta s w V)as Stay;rewrite E,(proj1 WORD_ADD_0)in Stay;exists w;auto.
Qed.
Lemma YhyB {F} (w:word 64) : 1<=w2n w<=33 -> @Ya7q F(Assign Local YaL9(panLang.Const w)).
Proof.
intros bound s t _ E;destruct(YcU _ _ _ _ E)as(v & [= <-] & ->).
exists w;split;[unfold YaL9;msg_locals|exact bound].
Qed.
Lemma YhyC {F} p q : @Ya7q F p -> @Ya7q F q -> @Ya7q F(Seq p q).
Proof. intros P Q s t A E;destruct(Ya3 _ _ _ _ E)as(u & L & R);exact(Q u t(P s u A L)R). Qed.
Lemma Yhyz {F} g p q : @Ya7q F p -> @Ya7q F q -> @Ya7q F(If g p q).
Proof.
intros P Q s t A E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(P s t A E)|exact(Q s t A E)].
Qed.
Lemma YhyA {F} key sh e p : key<>YaL9 -> @Ya7q F p -> @Ya7q F(Dec key sh e p).
Proof.
intros diff P s t(w & V & B)E;destruct(YdH _ _ _ _ _ _ E)as(v & u & _ & Body & ->).
assert(A:adv_ok(set_var key v s))by(exists w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B]).
destruct(P _ _ A Body)as(w' & W & Bound);exists w';split;[eapply YcI;eassumption|exact Bound].
Qed.
Ltac jd_constants :=
first[apply Yfn8;reflexivity|apply YhyB;vm_compute;split;discriminate|
apply Yhyz;jd_constants|apply YhyC;jd_constants|apply YhyA;[discriminate|jd_constants]].
Definition YeCs:=match Yaj0 with If _ _(If _ _ p)=>p|_=>panLang.Skip end.
Lemma Yjyt {F} : @Ya7q F YeCs.
Proof. unfold YeCs,Yaj0,YPl,Yaaz;cbn[Yh guestFn_compute_jumpdests body];jd_constants. Qed.

Lemma Yklw {F} (s:state 64 F)op flag :
Ya s(strlit "op")op -> eval s YdBI=Some(ValWord flag) -> flag<>n2w 0 ->
exists w,eval s YeCt=Some(ValWord w) /\ 1<=w2n w<=33.
Proof.
intros Op G NZ;cbn[YdBI Yaj0 YPl Yaaz Yh guestFn_compute_jumpdests body eval extra.OPT_MMAP]in G;rewrite !Op in G;cbn[ValWord]in G.
destruct(word_cmp NotLower op(n2w 96))eqn:L,(word_cmp NotLower(n2w 127)op)eqn:H;
change(Some(ValWord(n2w 0))=Some(ValWord flag))in G || change(Some(ValWord(n2w 1))=Some(ValWord flag))in G;
injection G as <-;try solve[exfalso;apply NZ;reflexivity].
change(negb(word_lo op(n2w 96))=true)in L;change(negb(word_lo(n2w 127)op)=true)in H.
rewrite word_lo_w2n in L,H;change(w2n(n2w 96:word 64))with 96 in L;change(w2n(n2w 127:word 64))with 127 in H.
apply Bool.negb_true_iff,N.ltb_ge in L;apply Bool.negb_true_iff,N.ltb_ge in H.
exists((op-n2w 96)+n2w 2)%w;split.
- cbn[YeCt Yaj0 YPl Yaaz Yh guestFn_compute_jumpdests body eval extra.OPT_MMAP];rewrite Op.
change(Some(ValWord((op-n2w 96)+(n2w 2+n2w 0))%w)=Some(ValWord((op-n2w 96)+n2w 2)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- unfold word_add;rewrite w2n_n2w,word_sub_w2n by(apply WORD_LS;exact L).
change(1<=(w2n op-96+2)mod 18446744073709551616<=33);rewrite N.mod_small by lia;lia.
Qed.
Lemma YgdB {F} (s t:state 64 F)op : Ya s(strlit "op")op -> adv_ok s ->
evaluate(Yaj0,s)=(None,t) -> adv_ok t.
Proof.
intros O A E;set(first:=match Yaj0 with If g _ _=>g|_=>panLang.Const(n2w 0)end).
set(mark:=match Yaj0 with If _ p _=>p|_=>panLang.Skip end).
change(evaluate(If first mark(If YdBI(Assign Local YaL9 YeCt)YeCs),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s first)as[[[v]| | ]|];try discriminate E.
destruct(negb _);[exact(Yfn8 mark eq_refl s t A E)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s YdBI)as[[[flag]| | ]|]eqn:G;try discriminate E.
destruct(bool_decide(flag=n2w 0))eqn:Z;[exact(Yjyt s t A E)|].
assert(NZ:flag<>n2w 0)by(intro eq;apply(proj2(bool_decide_spec _))in eq;congruence).
destruct(Yklw s op flag O G NZ)as(w & W & Bound).
destruct(YcU _ _ _ _ E)as(val & V & ->);rewrite W in V;injection V as <-.
exists w;split;[unfold YaL9;msg_locals|exact Bound].
Qed.
End Qb7W.

Module QbRn.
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
Import QbN QaC Qg1 Qa7 QaMD.
Import Qb7W QiG Qib.
Definition Ybtl : exp 64:=Op Add[Var Local(strlit "code");Var Local(strlit "pc")].
Definition Yadi {F} (s:state 64 F) := match eval s Ybtl with
| Some(Val(Word w))=>heapEnd-N.max sourceBase(w2n w)|_=>0 end.
Lemma YeCr {F} (s t:state 64 F) : mapped s -> evaluate(YPl,s)=(None,t) -> Yadi t<Yadi s.
Proof.
intros M E;destruct(YdH _ _ _ _ _ _ E)as(byte & u & Read & Inner & ->).
change(eval s(LoadByte Ybtl)=Some byte)in Read.
destruct(Y5V true Ybtl s byte(proj2 M)Read)as(addr & Addr & [Low High]).
destruct(YDM _ _ _ _ Addr)as(base & idx & Base & Idx & Eq);injection Eq as ->.
cbn[eval]in Read;rewrite Addr in Read;cbn[ValWord]in Read;destruct(mem_load_byte _ _ _ _);try discriminate Read;injection Read as <-.
match type of Inner with evaluate(_,?u0)=_=>set(opst:=u0)in * end.
destruct(YdH _ _ _ _ _ _ Inner)as(init & final & [= <-] & Run & ->).
match type of Run with evaluate(_,?u0)=_=>set(entry:=u0)in * end.
destruct(Ya3 _ _ _ _ Run)as(mid & Choice & Inc).
change(evaluate(Yaj0,entry)=(None,mid))in Choice.
assert(O:exists op,Ya entry(strlit "op")op)by(unfold entry,opst,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;eexists;reflexivity).
destruct O as[op O].
assert(A:adv_ok entry)by(exists(n2w 1);split;[unfold entry,opst,YaL9;msg_locals|change(1<=1<=33);lia]).
destruct(YgdB entry mid op O A Choice)as(d & D & Small).
change(Ya s(strlit "pc")idx)in Idx;change(Ya s(strlit "code")base)in Base.
assert(I:Ya entry(strlit "pc")idx)by(unfold entry,opst;msg_locals).
pose proof(Yor(strlit "pc")Yaj0 0 eq_refl entry idx I)as Same;rewrite Choice,(proj1 WORD_ADD_0)in Same.
destruct(YcU _ _ _ _ Inc)as(next & Val & ->).
pose proof(Yapq mid(Var Local(strlit "pc")) (Var Local YaL9)idx d Same D)as Sum.
unfold YaL9 in Sum;rewrite Sum in Val;injection Val as <-.
set(endst:=set_var(strlit "pc") (ValWord(idx+d)%w)mid).
assert(Pc:Ya(YcP s(YcP opst endst(strlit "adv")) (strlit "op")) (strlit "pc") (idx+d)%w).
{ apply YcI;[discriminate|apply YcI;[discriminate|unfold endst;msg_locals]]. }
pose proof(Yor(strlit "code")YPl 0 eq_refl s base Base)as Stay.
rewrite E,(proj1 WORD_ADD_0)in Stay;fold endst in Stay.
unfold Yadi;rewrite Addr;unfold Ybtl;rewrite(Yapq _(Var Local(strlit "code")) (Var Local(strlit "pc"))base(idx+d)%w Stay Pc).
cbn[ValWord];rewrite WORD_ADD_ASSOC;unfold word_add at 1;rewrite w2n_n2w.
rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;change heapEnd with 33806089704 in High;lia).
rewrite !N.max_r by lia;lia.
Qed.

Definition YgdC := 1+(heapEnd-sourceBase).
Definition YcU1 callee(g:exp 64) (p:prog 64) :=option_map
(fun cost=>(YI(While g p)+cost)*YgdC) (YdL callee p).
Definition YaOV := Cmp Lower(Var Local(strlit "pc")) (Var Local(strlit "n")) : exp 64.
Lemma YjjY {F} price : @Ycm F YI YPl price ->
let d:=YI Yaaz in @Ycm F YI Yaaz(d+(d+price)*YgdC).
Proof.
intros paid d s r t k M E ok W.
eapply N.le_trans with(m:=d+(d+price)*(1+Yadi s)).
- eapply(YnI YI YaOV YPl(fun st n=>mapped st /\ n=1+Yadi st)price);
[|exact(conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u[Map ->]_ _ _ Run Good;split;[intros h;exact(paid(dec_clock st)res u h Map Run Good)|].
destruct res as[exit|];[destruct exit|];try lia.
+ exfalso;exact(YFQ YPl eq_refl _ _ Run).
+ exists(1+Yadi u);split;[|split;[exact(YP _ _ _ _ Run Map)|reflexivity]].
pose proof(YeCr(dec_clock st)u Map Run)as Lt;change(Yadi(dec_clock st))with(Yadi st)in Lt;lia.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold Yadi.
destruct(eval s Ybtl)as[[[w]| | ]|];try apply N.le_0_l;apply N.sub_le_mono_l,N.le_max_l.
Qed.
Lemma Yjj0 {F} c : @Ydk F c -> @loop_obligations(YcU1 c)F(Yh guestFn_compute_jumpdests).
Proof.
intros env;cbn[Yh guestFn_compute_jumpdests body loop_obligations];repeat split.
intros n Q;change(YcU1 c YaOV YPl=Some n)in Q;unfold YcU1 in Q.
destruct(YdL c YPl)as[price|]eqn:P;[|discriminate Q];injection Q as <-.
exact(YjjY price(@Ye7 F c env YPl price P)).
Qed.
Import QPo.
Definition YdCc := normal_quote_using(YcU1(YaZ YXI)) (YaZ YXI) (Yh guestFn_compute_jumpdests).
Lemma Yjl2 {F} n : YdCc=Some n -> @Ycm F YI(Yh guestFn_compute_jumpdests)n.
Proof. exact(@YAk F(YcU1(YaZ YXI)) (YaZ YXI)YaVR _ n(Yjj0 _ YaVR)). Qed.
Definition Yb12:=5856480360445.
Example checked_jumpdest_quote : YdCc=Some Yb12.
Proof. vm_compute;reflexivity. Qed.
Theorem YeC8 {F} : @Ycm F YI(Yh guestFn_compute_jumpdests)Yb12.
Proof. exact(@Yjl2 F Yb12 checked_jumpdest_quote). Qed.
End QbRn.

Module QdhT.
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
Import QPo QAi Qrp.
Import QqD.
Import Qaw QcBq Qbp QcBr Qdx QbP.
Import QcSJ QbRn.
Definition dispatch_quote p := Yh7u Yb12 p.
End QdhT.
