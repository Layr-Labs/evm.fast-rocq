From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0005 ProofBatch0001 ProofBatch0007 ProofBatch0012 ProofBatch0009 ProofBatch0004 ProofBatch0006 ProofBatch0003 ProofBatch0010 ProofBatch0011 ProofBatch0008.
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
Module Qs5.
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
Import QU QgI QT.
Open Scope N_scope.
Definition YAp(base:mlstring) (a:exp 64) :option N:=match a with|Var Local k=>if decide(k=base)then Some 0 else None|Op Add[Var Local k;Const w]=>if decide(k=base)then Some(w2n w)else None|_=>None end.
Lemma YaeY {F} key a off(s:state 64 F)base:YAp key a=Some off ->Ya s key base ->eval s a=Some(ValWord(base+n2w off)%w).
Proof.
destruct a;cbn[YAp];try discriminate.
- destruct v;try discriminate;destruct(decide _)as[->|];[|discriminate];intros[= <-]K;rewrite(proj1 WORD_ADD_0);exact K.
- destruct b;try discriminate;destruct l as[|x[|y rest]];try discriminate;destruct x;try discriminate;destruct v;try discriminate;destruct y;try discriminate;destruct rest;try discriminate.
destruct(decide _)as[->|];[|discriminate];intros[= <-]K;rewrite n2w_w2n;apply Ybj,K.
Qed.
Definition YaeZ(e:exp 64) :=match e with Op _ _|panLang.Shift _ _ _|Const _=>true|_=>false end.
Lemma Yaea {F} e(s:state 64 F)v:YaeZ e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;cbn[YaeZ];try discriminate;intros _ E.
- injection E as<-;eauto.
- eapply Yyk;exact E.
- cbn[eval]in E;destruct(eval s e1)as[[[a]| | ]|],(eval s e2)as[[[b]| | ]|];try discriminate.
destruct(wordLang.word_sh _ _ _)in E;[injection E as<-;eauto|discriminate].
Qed.
  Fixpoint fixed_stores(base:mlstring) (p:prog 64) :option(list N) :=match p with|Seq(Store a e)b=>match YAp base a,fixed_stores base b with|Some off,Some rest=>if YaeZ e then Some(off::rest)else None|_,_=>None end|panLang.Return _=>Some[] |_=>None end.
Lemma Yaeb {F} key p offsets:fixed_stores key p=Some offsets ->forall(s t:state 64 F)base addr r,Ya s key base -> (forall i,List.In i offsets ->addr<>(base+n2w i)%w) ->evaluate(p,s)=(r,t) ->memory t addr=memory s addr.
Proof.
revert offsets;induction p;intros offsets Q st t base addr r K Out E;try discriminate Q.
- destruct p1;try discriminate Q;cbn[fixed_stores]in Q.
destruct(YAp key e)as[off|]eqn:A;[|discriminate].
destruct(fixed_stores key p2)as[rest|]eqn:Tail;[|discriminate].
destruct(YaeZ e0)eqn:S;[|discriminate];injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store e e0,st))as[res u]eqn:B.
assert(Frame:locals u=locals st/\ memory u addr=memory st addr).
{ rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite(YaeY _ _ _ _ _ A K)in B.
destruct(eval st e0)as[v|]eqn:V;[|injection B as<- <-;auto].
destruct(Yaea _ _ _ S V)as[w ->];cbn[ValWord flatten mem_stores]in B;unfold mem_store in B.
destruct(classical_dec _);[|injection B as<- <-;auto];injection B as<- <-;split;[reflexivity|].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[exfalso;exact(Out off(or_introl eq_refl) (eq_sym Eq))|reflexivity]. }
destruct Frame as(Loc&M);destruct res;[injection E as<- <-;exact M|].
rewrite(IHp2 rest eq_refl u t base addr r);[exact M|unfold Ya;rewrite Loc;exact K|intros i In;apply Out;right;exact In|exact E].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;reflexivity.
Qed.
Example digit_offsets:fixed_stores(strlit "p") (Yh guestFn_u256_to_digits)=Some[0;8;16;24;32;40;48;56].
Proof. reflexivity. Qed.
Import QhC QtK.
Definition Yaec key(n:N) :prog 64:=While(Cmp Lower(Var Local(strlit "i")) (Const(n2w n))) (Seq(Store(indexed_address key(strlit "i")8) (Const(n2w 0))) (Assign Local(strlit "i") (increment(strlit "i") (n2w 1)))).
Lemma Yaed {F} key n(s t:state 64 F)addr r:key<>strlit "i" ->n<dimword 64 -> (forall base i,Ya s key base ->w2n i<n ->addr<>Yg1 base i 8) ->evaluate(Yaec key n,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Different Small;unfold Yaec;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st ->Safe Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval st(Cmp _ _ _))as[[[w]| | ]|]eqn:G;try solve[injection Run as<- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection Run as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection Run as<- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(Seq _ _,dec_clock st))as[o u]eqn:B.
pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock st-1)in Time.
assert(Facts:memory u addr=memory st addr/\ FLOOKUP(locals u)key=FLOOKUP(locals st)key).
{ rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
rewrite(evaluate_eqn(Store _ _))in B;cbn[evaluate_body]in B.
destruct(eval(dec_clock st) (indexed_address key(strlit "i")8))as[a|]eqn:A;[|injection B as<- <-;auto].
destruct(Ya7G _ _ _ _ _ A)as(base&i&Base&Id& ->).
assert(Less:w2n i<n).
{ cbn[eval]in G;rewrite Id in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n,w2n_n2w,N.mod_small in G by exact Small.
destruct(N.ltb_spec(w2n i)n);[assumption|injection G as<-;discriminate Z]. }
cbn[eval ValWord flatten mem_stores]in B;unfold mem_store in B.
destruct(classical_dec _)in B;[|injection B as<- <-;auto].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval _(increment _ _));[destruct(is_valid_value _ _ _ _)|];injection B as<- <-;split;cbn[set_var set_locals locals set_memory set_clock dec_clock memory];try reflexivity.
all:try solve[rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
all:rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[exfalso;exact(Safe _ _ Base Less(eq_sym Eq))|reflexivity]. }
destruct Facts as(Mem&Slot);destruct o as[[]|];try solve[injection Run as<- <-;exact Mem].
all:refine(eq_trans(IH(clock u)ltac:(lia)u eq_refl _ Run)Mem);intros base i Base Lt;apply Safe;[unfold Ya in*;rewrite<-Slot;exact Base|exact Lt].
Qed.
End Qs5.
Module QxR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QfV Qdb Qqb.
Open Scope N_scope.
Inductive template:= |literal(n:N) |local(k:mlstring) |plus(a b:template) |product(a b:template) |lower(a b:template).
Fixpoint expression(pat:template) :exp 64:=match pat with|literal n=>Const(n2w n) |local k=>Var Local k|plus a b=>Op Add[expression a;expression b] |product a b=>Panop Mul[expression a;expression b] |lower a b=>Cmp Lower(expression a) (expression b)end.
Fixpoint matches(pat:template) (e:exp 64) :=match pat,e with|literal n,Const w=>bool_decide(w=n2w n) |local k,Var Local x=>bool_decide(x=k) |plus a b,Op Add[x;y]|product a b,Panop Mul[x;y]|lower a b,Cmp Lower x y=>matches a x&&matches b y|_,_=>false end.
Lemma Yaee pat e:matches pat e=true ->e=expression pat.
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
Definition Yaef b:=strlit(if b:bool then "q" else "r").
Definition Yaeg b:N:=if b:bool then 16 else 8.
Definition Yaeh b(p:prog 64) :=let i:=local(strlit "i")in match p with|While g(Seq(Store a e) (Assign Local k next))=>matches(lower i(literal(Yaeg b)))g&&matches(plus(local(Yaef b)) (product i(literal 8)))a&&matches(literal 0)e&&bool_decide(k=strlit "i") &&matches(plus i(literal 1))next|_=>false end.
Definition Yaei p:=if Yaeh true p then Some true else if Yaeh false p then Some false else None.
Definition clear_site p:=match Yaei p with Some _=>true|_=>false end.
Definition named(a b:mlstring):=bool_decide(a=b).
Definition Yaej f:=named f(strlit "trap_with") ||named f(strlit "divmnu") ||named f(strlit "u256_to_digits") ||arithmetic_function 4 f.
Definition Yaek(allow:mlstring->bool)f:=match FLOOKUP Yi f with|Some(_,(p,_))=>if effect_body clear_site(fun _ _=>false)allow p then grant f allow else allow|None=>allow end.
Definition Yael:=fold_left Yaek(map strlit["udivmod";"digits_divmod";"u256_divmod";"u256_div";"taylor_exponential";"calculate_blob_gas_price"])Yaej.
Example Yaem:Yael(strlit "calculate_blob_gas_price")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh evaluate Yi.
Lemma lookup_body f ps body sh(vs:list(panSem.v 64))p ls rt:FLOOKUP Yi f=Some(ps,(body,sh)) ->lookup_code Yi f vs=Some(p,(ls,rt)) ->p=body.
Proof. intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;congruence. Qed.
Definition Yaen i:=product i(literal 8).
Definition sym k:=local(strlit k).
Definition indexed k i:=plus(sym k) (Yaen i).
Definition Yaeo:= [indexed "q" (sym "j");sym "r";indexed "vn" (sym "i");sym "vn";indexed "un" (sym "m");indexed "un" (sym "i");sym "un";indexed "un" (plus(sym "i") (sym "j"));indexed "un" (plus(sym "j") (sym "n"));indexed "r" (sym "i")].
Definition Yaep(a e:exp 64) :=existsb(fun pat=>matches pat a)Yaeo.
Section Blob.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=Yi.
End Blob.
End QxR.
Module Qa3E.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qab QxR QJ.
Open Scope N_scope.
Definition Yaeq f:=existsb(fun k=>bool_decide(f=strlit k)) ["get_account";"get_code";"calculate_blob_gas_price"].
  End Qa3E.
Module Qak.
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
Import Qda QaM QU QJ QT QN Qdh Qa3C QZ Qaf Qa3E.
Open Scope N_scope.
Definition Yae:=Yh guestFn_process_transaction.
Definition Yun:=match find_binding(strlit "price")Yae with|Some(DecCall _ _ _ _ b)=>b|_=>Skip end.
Definition after_gas:=match declaration_named(strlit "gas")Yun with|Some(Dec _ _ _ b)=>b|_=>Skip end.
Definition Yaer:list(exp 64):=[loc "tx";loc "sender"].
Definition Ygv:=DecCall(strlit "price") (Comb[One;One;One;One]) (strlit "check_transaction")Yaer Yun.
Definition Yaes:=Op Add[RField 0(loc "intrinsic");RField 1(loc "intrinsic")].
Definition Yaet:=DecCall(strlit "intrinsic") (Comb[One;One;One]) (strlit "validate_transaction")Yaer(Seq Skip(Dec(strlit "intrinsic_gas")One Yaes Ygv)).
Definition YfK k(p:prog 64):=match p with DecCall x _ _ _ _=>bool_decide(x=strlit k)|_=>false end.
Definition Yaeu k(p:prog 64):=match p with Dec x _ _ _=>bool_decide(x=strlit k)|_=>false end.
Lemma Yal {F} (s:state 64 F)name(args:list(panSem.v 64))ps body proto b ls rt:code s=Yi ->FLOOKUP Yi name=Some(ps,(body,proto)) ->lookup_code(code s)name args=Some(b,(ls,rt)) ->b=body.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;congruence. Qed.
Definition Yt1 {F} root(start validation admission debit:state 64 F)checked gas:=eval admission Yadd=Some(ValWord checked) /\ exists tx,Ya validation(strlit "tx")tx/\ Ya admission(strlit "tx")tx/\ Ya debit(strlit "tx")tx/\ Yl admission tx 144=panSem.Word checked/\ Yl debit tx 144=panSem.Word gas/\ (cell_calls root start(tx+n2w 144)%w Yaeq ->checked=gas).
  Lemma Yaev {F} root(start launch t:state 64 F)gas i tail ret:code launch=Yi ->reached root start(split_launch tail)launch ->Ya launch(strlit "gas")gas ->Ya launch(strlit "intrinsic_gas")i ->eval launch(RField 0(loc "intrinsic"))=Some(ValWord i) ->evaluate(split_launch tail,launch)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\ Ya u(strlit "gas")gas/\ Ya u(strlit "mgas") (Yadl gas i i) /\ Ya u(strlit "reservoir") (Yadm gas i i) /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C R G I Field Run.
destruct(YDA _ _ _ _ _ _ _ _ _ R Run)as(exec&l1&E&_&D1&B1).
cbn[sub loc eval extra.OPT_MMAP]in E;rewrite G,I in E;injection E as<-.
destruct(YDA _ _ _ _ _ _ _ _ _ D1 B1)as(budget&l2&V&_&D2&B2).
cbn[sub loc eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
destruct(decide(strlit "execution_gas"=strlit "intrinsic"))as[Bad|]in V;[discriminate Bad|]. cbn[eval loc]in Field;rewrite Field in V;injection V as<-.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ D2 B2)as(vs&pc&ls&sh&val&z&l3&A&L&_&Min&D3&B3).
cbn[loc eval extra.OPT_MMAP set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A;injection A as<-.
cbn[set_var set_locals code]in L;rewrite C in L.
lazymatch type of Min with evaluate(_,set_locals _ ?st)=_=>pose proof(Yadb true _ _ _ _ _ st _ _ L Min)as ->end.
destruct(YDA _ _ _ _ _ _ _ _ _ D3 B3)as(bank&last&BV&_&DT&BT).
cbn[sub loc eval extra.OPT_MMAP set_var set_locals locals]in BV;rewrite !FLOOKUP_UPDATE in BV;injection BV as<-.
lazymatch type of DT with reached _ _ _ ?u=>exists u,last end.
split;[exact DT|];split;[|split;[|split;[|exact BT]]];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exact G|reflexivity].
Qed.
Lemma returning_launch {F} root(start launch t:state 64 F)gas i tail ret:code launch=Yi ->reached root start(split_launch tail)launch ->Ya launch(strlit "gas")gas ->Ya launch(strlit "intrinsic_gas")i ->eval launch(RField 0(loc "intrinsic"))=Some(ValWord i) ->evaluate(split_launch tail,launch)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\ Ya u(strlit "mgas") (Yadl gas i i) /\ Ya u(strlit "reservoir") (Yadm gas i i) /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C R G I V E;destruct(Yaev _ _ _ _ _ _ _ _ C R G I V E)as(u&last&Site&_&Reg&Bank&Run);exists u,last;auto.
Qed.
End Qak.
Module QY.
Import Base.
Import panSem.
Import QJ.
Lemma reached_trans {F} root(start:state 64 F)p s q t:reached root start p s ->reached p s q t ->reached root start q t.
Proof. intros Head Tail;induction Tail;[exact Head|eapply reached_child;eassumption]. Qed.
End QY.
Module Qhm.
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
Import Qbe QvV QT Qax QU Qaa QaA Qap QN QdS Qam QaK QaO Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yaew key k:exp 64:=if k=?0 then Var Local key else Op Add[Var Local key;Const(n2w k)].
Lemma Yaex {F} (s:state 64 F)key k p:Ya s key p ->eval s(Yaew key k)=Some(ValWord(p+n2w k)%w).
Proof.
intros P;unfold Yaew;destruct(N.eqb_spec k 0)as[->|_].
- rewrite(proj1 WORD_ADD_0);exact P.
- cbn[eval extra.OPT_MMAP];rewrite P;change(Some(ValWord(p+(n2w k+n2w 0))%w)=Some(ValWord(p+n2w k)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition YRd {F} (s t:state 64 F)base size:=globals t=globals s/\ Yeh s t base size.
Lemma Yaey {F} (s t:state 64 F)key off p dst value tail ret base size:dst=Yaew key off ->Ya s key p ->w2n p+off<dimword 64 ->base<=w2n p+off<base+size -> (forall u:state 64 F,Ya u key p ->evaluate(tail,u)=(Some(panSem.Return ret),t) ->YRd u t base size) ->evaluate(Seq(StoreByte dst value)tail,s)=(Some(panSem.Return ret),t) ->YRd s t base size.
Proof.
intros ->P Fit In IH E.
destruct(YdO _ _ _ _ _(fun a b v R=>Y40(StoreByte(Yaew key off)value)eq_refl a b _ R)E)as(u&Write&End).
assert(R:base<=w2n(p+n2w off)%w<base+size)by(rewrite Yq by lia;exact In).
destruct(YG3 _ _ s u _ _ _(Yaex _ _ _ _ P)R Write)as(L&G&Outside).
assert(Pu:Ya u key p)by(unfold Ya;rewrite L;exact P).
destruct(IH u Pu End)as(Gt&Ot);split;[congruence|intros a A;rewrite Ot by exact A;exact(Outside a A)].
Qed.
Lemma Yaez {F} (s t:state 64 F)e ret base size:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->YRd s t base size.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);try discriminate;destruct(_<=?_);try discriminate.
intros[= <- <-];split;[reflexivity|intros a A;reflexivity].
Qed.
Lemma st_be32_writes {F} (s t:state 64 F)p ret base size:Ya s(strlit "p")p ->w2n p+4<=dimword 64 ->base<=w2n p ->w2n p+4<=base+size ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->YRd s t base size.
Proof.
intros P Fit Lo Hi;unfold Yh;cbn[guestFn_st_be32 body].
eapply(Yaey _ _ _ 0 _ _ _ _ _ _ _ eq_refl P);[lia|lia|intros u P1].
eapply(Yaey _ _ _ 1 _ _ _ _ _ _ _ eq_refl P1);[lia|lia|intros v P2].
eapply(Yaey _ _ _ 2 _ _ _ _ _ _ _ eq_refl P2);[lia|lia|intros w P3].
eapply(Yaey _ _ _ 3 _ _ _ _ _ _ _ eq_refl P3);[lia|lia|intros z P4].
apply Yaez.
Qed.
Import Qab QsX QgI QcL.
Lemma Yaf0 {F}:@YaXc F(Yh guestFn_bswap64).
Proof.
assert(Env:@Ya8e F _(fun s=>s) (fun _=>false))by(intros f Bad;discriminate Bad).
exact(@YCM F _(fun s=>s) (fun _=>false)Env(Yh guestFn_bswap64)eq_refl).
Qed.
Lemma Yaf1 {F} (s t:state 64 F)ret:evaluate(Yh guestFn_bswap64,s)=(Some(panSem.Return ret),t) ->exists w,ret=ValWord w.
Proof.
intro Run;do 2(lazymatch type of Run with evaluate(?p,_) =_=>let E:=fresh in pose proof Run as E;cbv[Yh guestFn_bswap64 body]in E;lazymatch type of E with evaluate(Seq ?a _,_)=_=>destruct(YdO _ _ _ _ _(fun st en v H=>YiM a eq_refl st en _ H)E)as(? &_&Run');clear E Run;rename Run' into Run end end).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)as[v|]eqn:V;try discriminate Run.
destruct(_<=?_);try discriminate Run;injection Run as<- _;exact(Yyk _ _ _ _ V).
Qed.
Lemma Yaf2 {F} f body(s t:state 64 F)dst value tail ret p base size:FLOOKUP Yi f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->code s=Yi ->eval s dst=Some(ValWord p) -> (forall(u z:state 64 F)rv,code u=Yi ->Ya u(strlit "p")p ->evaluate(body,u)=(Some(panSem.Return rv),z) ->YRd u z base size) ->evaluate(Seq(Call(Some(None,None))f[dst;value])tail,s)=(Some(panSem.Return ret),t) ->exists u,locals u=locals s/\ code u=Yi/\ YRd s u base size/\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Fn Code D Price E.
destruct(YrT _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&Args&L&Call&Run).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value);try discriminate Args;injection Args as<-.
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Price entry z rv Code eq_refl Call)as Effect end.
exists(set_locals(locals s)z);split;[reflexivity|split;[|split;[exact Effect|exact Run]]].
change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code.
Qed.
Lemma Yaf3 {F} (s u t:state 64 F)base size:YRd s u base size ->YRd u t base size ->YRd s t base size.
Proof. intros(G&U) (G' &T);split;[congruence|intros a R;rewrite T by exact R;exact(U a R)]. Qed.
Lemma Yaf4:FLOOKUP Yi(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Yaf5:prog 64:=DecCall(strlit "w")One(strlit "bswap64") [Var Local(strlit "v")] (Seq(Store(Var Local(strlit "p")) (Var Local(strlit "w"))) (panLang.Return(Const(n2w 0)))).
Lemma Yaf6 {F} (s t:state 64 F)p ret base size:code s=Yi ->Ya s(strlit "p")p ->base<=w2n p ->w2n p+8<=base+size ->evaluate(Yaf5,s)=(Some(panSem.Return ret),t) ->YRd s t base size.
Proof.
intros Code P Lo Hi E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&sh&rv&z&u&_&L&Call&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "bswap64")=Some([(strlit "x",One)],(Yh guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(Yaf1 _ _ _ Call)as(w& ->).
pose proof(Yaf0(set_locals ls(dec_clock s))_ _ Code Call)as Frame.
destruct(Yc4 _ _ _ _ _ _ Run)as(v&Write&End).
lazymatch type of Write with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(Base:Ya st0(strlit "p")p)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
assert(Val:Ya st0(strlit "w")w)by apply YaS.
destruct(YbT st0 v(Var Local(strlit "p")) (Var Local(strlit "w"))p w Base Val Write)as(_&_&Other).
destruct(Ybr _ _ _ _ Write)as(_&G).
destruct(Yaez _ _ _ _ base size End)as(Gu&Ou).
assert(Gz:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Mz:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
split;[change(globals u=globals s);change(globals v=globals z)in G;congruence|].
intros a A;change(memory u a=memory s a);rewrite Ou by exact A;rewrite Other by(intro Eq;subst a;lia).
change(memory z a=memory s a);rewrite Mz;reflexivity.
Qed.
Lemma Yaf7 {F} key sh f es a b v(s t:state 64 F):evaluate(DecCall key sh f es(Seq(Store a b) (panLang.Return v)),s)<>(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _);try discriminate;destruct(lookup_code _ _ _)as[[pc[ls rt]]|];try discriminate;destruct(clock s=?0);try discriminate.
rewrite fix_clock_evaluate;destruct(evaluate(pc,_))as[[r|]z];[destruct r|];try discriminate.
destruct(_&&_)%bool;try discriminate;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Store a b,_))as[[r|]z'];try discriminate.
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body];destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
Qed.
Lemma st_be64_writes {F} (s t:state 64 F)p ret base size:code s=Yi ->Ya s(strlit "p")p ->w2n p+8<=dimword 64 ->base<=w2n p ->w2n p+8<=base+size ->evaluate(Yh guestFn_st_be64,s)=(Some(panSem.Return ret),t) ->YRd s t base size.
Proof.
intros Code P Fit Lo Hi Run.
cbv[Yh guestFn_st_be64 body]in Run;fold Yaf5 in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>destruct(eval s g)as[[[v]| | ]|]in Run end;try discriminate Run.
destruct(negb _)in Run.
- destruct(evaluate(Yaf5,s))as[[r|]z]eqn:Aligned in Run.
+injection Run as -> ->;exact(Yaf6 _ _ _ _ _ _ Code P Lo Hi Aligned).
+exfalso;exact(Yaf7 _ _ _ _ _ _ _ _ _ Aligned).
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
destruct(Yaf2 _ _ s t(Var Local(strlit "p"))_ _ _ p base size Yaf4 Code P(fun u z rv _ Pu B=>st_be32_writes u z p rv base size Pu ltac:(lia)Lo ltac:(lia)B)Run)as(u&Lu&Cu&W&Tail).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite Lu;exact P).
pose proof(Yaex u(strlit "p")4 p Pu)as A.
assert(Off:w2n(p+n2w 4)%w=w2n p+4)by(apply Yq;lia).
destruct(Yaf2 _ _ _ _ _ _ _ _(p+n2w 4)%w base size Yaf4 Cu A(fun v z rv _ Pv B=>st_be32_writes v z _ rv base size Pv ltac:(lia)ltac:(lia)ltac:(lia)B)Tail)as(v' &_&_&V&End).
exact(Yaf3 _ _ _ _ _ W(Yaf3 _ _ _ _ _ V(Yaez _ _ _ _ _ _ End))).
Qed.
End Qhm.
Module Qon.
Import Base Classical.
Import finite_map.
Import panLang.
Import panSem.
Import QN QQ.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yzo {F} (s cont:state 64 F)key f es:=exists vs b ls sh val z,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,sh)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ cont=set_var key val(set_locals(locals s)z).
Lemma YVk {F} (s cont:state 64 F)key f es:mapped s ->Yzo s cont key f es ->mapped cont.
Proof.
intros M(vs&b&ls&sh&val&z&Args&Lookup&Call& ->).
exact(YI _(set_locals ls(dec_clock s))_ _ Call M).
Qed.
End Qon.
Module Qkr.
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
Import QT QN QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH QaP Qa1 Qax QaK Qab Qam QsX QeQ QbM Qr7 Qap Qbe QgI Qa7.
Lemma YKq {F} (s t:state 64 F)ev ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ forall a,a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory t a=memory s a.
Proof.
intros Ev E;destruct(returned_decl _ _ _ _ _ _ _ E)as(gl&fin&_&Run& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YPm _ _ _ _ _ _ _ Run)as(_&Stores).
destruct(Yc4 _ _ _ _ _ _ Stores)as(x&Put&Tail).
destruct(Yvb _ _ _ _ Put)as(val&Diff);destruct(Yyk _ _ _ _ Diff)as(v& ->).
destruct(YbT _ _ _ _ _ _(YdQ entry _ ev 64 Ev)Diff Put)as(_&_&Other1).
pose proof(proj2(Ybr _ _ _ _ Put))as G1.
destruct(Yc4 _ _ _ _ _ _ Tail)as(y&Put2&End).
destruct(Yvb _ _ _ _ Put2)as(val&Sum);destruct(Yyk _ _ _ _ Sum)as(v2& ->).
assert(Ex:FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YbT _ _ _ _ _ _(YdQ x _ ev 184 Ex)Sum Put2)as(_&_&Other2).
pose proof(proj2(Ybr _ _ _ _ Put2))as G2.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-.
split;[change(globals y=globals entry);congruence|intros a D1 D2;change(memory y a=memory entry a);rewrite Other2,Other1 by assumption;reflexivity].
Qed.
Lemma Yaf8 {F} (s t:state 64 F)v:evaluate(Yh guestFn_access_gas_cost,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 100) \/v=ValWord(n2w 3000).
Proof.
intro E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&sh&rv&z&fin&_&_&_&Run&_).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval ?st ?g]=>destruct(eval st g)as[[[w]| | ]|]in Run end;try discriminate Run;destruct(negb _)in Run.
- rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;try discriminate Run;injection Run as<- _;auto.
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;try discriminate Run;injection Run as<- _;auto.
Qed.
Lemma Yaf9 {F} f params d sh:FLOOKUP Yi f=Some(params,(Yh d,sh)) -> @YaXc F(Yh d) -> @Ya8d F _(fun s=>s)f.
Proof.
intros Fn Pure vs b ls rt L;unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L];exact Pure.
Qed.
End Qkr.
Module Qa3F.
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
Import QdH QOC QaP QaL Qab Qjj Qt2 Qa2w QeQ QbM QBQ Qy1 Qr7 Qap Qbe QgI Qa7 Qa2y.
Definition YafA:=DecCall(strlit "eq")One(strlit "memeq") [Yps;Var Local(strlit "key");Var Local(strlit "klen")] (panLang.Return(Var Local(strlit "eq"))).
Definition YafB:=Dec(strlit "klen")One(Ye9 0) (Dec(strlit "stride")One(Ye9 8) (Dec(strlit "keys")One(Ye9 32)YafA)).
Definition YafC:=Seq(If no_leaf(panLang.Return(Const(n2w 0)))panLang.Skip)YafB.
Lemma YafD:Yh guestFn_htab_has=DecCall(strlit "leaf")One(strlit "htab_find_leaf") [Var Local(strlit "t");Var Local(strlit "key")]YafC.
Proof. reflexivity. Qed.
Lemma YafE {F} (s t:state 64 F)tab size ret k price:mapped s ->Ya s(strlit "t")tab ->Yan s tab 0(n2w size) ->size+32<dimword 64 ->YYB size=Some price ->evaluate(YafB,s)=(Some(panSem.Return ret),t) ->source_work YA YafB s=Some k ->k<=25+price.
Proof.
intros M T(D&Len)Fit P E W.
destruct(YXL _ _ _ _ _ _ _ _ E W)as(v&a&j&Read&Run&J& ->).
rewrite(YdB _ _ _ _ T D Len)in Read;injection Read as<-.
destruct(YXL _ _ _ _ _ _ _ _ Run J)as(stride&b&h&_&Body&H& ->).
destruct(YXL _ _ _ _ _ _ _ _ Body H)as(keys&c&g&_&End&G& ->).
lazymatch type of End with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Size:eval pre(Var Local(strlit "klen"))=Some(ValWord(n2w size)))by(unfold pre;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YaZ8 _ _ _ _ _ _ _ _ _ End G)as(vs&fn&ls&sh&rv&z&fin&n&m&Args&L&Call&Cost&Last&LastCost& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Size in Args;destruct(eval pre Yps),(eval pre(Var Local(strlit "key")));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code pre)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YaZg st size price n P eq_refl Fit Cost)end.
rewrite YaO in LastCost;injection LastCost as<-;change(5+(5+(5+(8+(n+2))))<=25+price);lia.
Qed.
Lemma YafF {F} (s t:state 64 F)tab size ret k price:mapped s ->Ya s(strlit "t")tab ->Yan s tab 0(n2w size) ->size+32<dimword 64 ->YYB size=Some price ->evaluate(YafC,s)=(Some(panSem.Return ret),t) ->source_work YA YafC s=Some k ->k<=31+price.
Proof.
intros M T L Fit P E W;unfold YafC in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W;rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s no_leaf)as[[[w]| | ]|]in E,W;try discriminate E;destruct(negb _)in E,W.
- rewrite(evaluate_eqn(panLang.Return _))in W;cbn[evaluate_body eval]in W;destruct(_<=?_)in W;injection W as<-;change(7<=31+price);lia.
- rewrite(evaluate_eqn panLang.Skip)in E,W;cbn[evaluate_body]in E,W;rewrite<-YaO in W.
destruct(Yaz YA YafB s)as(j&J);rewrite J in W;injection W as<-.
pose proof(YafE s t tab size ret j price M T L Fit P E J);change(1+(5+j)<=31+price);lia.
Qed.
Definition YafG size root:=option_map(fun p=>3+YMj root(size*8)+(31+p)) (YYB size).
End Qa3F.
Module Qum.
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
Import QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import GasLimit.
  Inductive access_debits(rate:N):N ->N ->N ->N ->Prop:= |access_end available:access_debits rate available available 0 0|access_paid available before after remaining work rest cold cost:before<=available -> (cost=100 \/cost=3000) ->after+cost=before ->work<=rate*cost ->access_debits rate after remaining rest cold ->access_debits rate available remaining(work+rest) ((if cost=?3000 then 1 else 0)+cold) |access_burn available remaining:remaining<=available ->access_debits rate available remaining 0 0|access_split a b x y m n p q:access_debits rate a x m p ->access_debits rate b y n q ->access_debits rate(a+b) (x+y) (m+n) (p+q).
End Qum.
Module Qfh.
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
Import QT QU QN QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH QaP Qa1 Qbg QaK Qab Qam QZ QeQ QbM Qr7 Qap Qbe QgI Qa7 Qum.
Import Parameters SourceSemantics.
Lemma YGT {F} (s t:state 64 F)ev sp ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(Ybc(strlit "ev")16)=Some(ValWord sp) ->evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ Yl t ev 16=panSem.Word(sp-n2w 1)%w/\ forall x,x<>(ev+n2w 16)%w ->memory t x=memory s x.
Proof.
intros Ev Stack E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Read&Body& ->).
change(eval s(Ybc(strlit "ev")16)=Some v)in Read;rewrite Stack in Read;injection Read as<-.
set(entry:=set_var(strlit "sp")(ValWord sp)s)in*.
destruct(YPm _ _ _ _ _ _ _ Body)as(_&Run).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Sp:Ya entry(strlit "sp")sp)by apply YaS.
assert(Sub:eval entry(Op Sub[Var Local(strlit "sp");Const(n2w 1)])=Some(ValWord(sp-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sp;reflexivity).
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Sub in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Write&End).
pose proof(Ybr _ _ _ _ Write)as(_&Gl).
lazymatch type of Write with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Nsp:eval mid(Var Local(strlit "sp"))=Some(ValWord(sp-n2w 1)%w))by apply YaS.
destruct(YbT _ _ _ _ _ _(YdQ mid _ ev 16 Ev)Nsp Write)as(_&Slot&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
destruct(eval u _)as[r|];try discriminate End;destruct(_<=?_);try discriminate End;injection End as<- <-.
split;[exact Gl|split;[exact Slot|exact Other]].
Qed.
End Qfh.
Module Qyt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qum QdH QT.
Open Scope N_scope.
Local Opaque evaluate.
Definition balance_tail:=site[nested;nested;nested;right_seq;right_seq] (Yh guestFn_op_balance).
End Qyt.
Module Qa3G.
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
Import Ast.
Import string.
Import panProps.
Import QT QN Qva.
Import QCH.
Local Opaque Yi guestAst.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YpZ Ya1X.
Import Qew Qao QaP.
Import Qa07.
Import Q7p QdH.
Import QvH QKp.
Definition YafH {F} cursor parent old(s:state 64 F)r t:=clock t=clock s/\ (Ykh r=true ->exists addr,memaddrs s addr/\ t=YOw cursor parent(ValWord old) (panSem.Val(memory s addr))s).
Lemma YafI {F} cursor parent g l h(s:state 64 F)r t old:Ya s cursor old ->evaluate(Seq(Assign Local parent(Var Local cursor)) (If g(Assign Local cursor(panLang.Load One l)) (Assign Local cursor(panLang.Load One h))),s)=(r,t) ->YafH cursor parent old s r t.
Proof.
intro W. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Assign _ _ _));cbn[evaluate_body eval];rewrite W.
destruct(is_valid_value _ _ _ _); [|intro E;injection E as<- <-;split; [reflexivity|discriminate]].
intro E. exact(YaY6 _ _ _ _ _ _ _ E).
Qed.
Lemma YafJ {F} (s:state 64 F)r t old:Ya s(strlit "n")old ->evaluate(YLc,s)=(r,t) ->YafH(strlit "n") (strlit "p")old s r t.
Proof.
intro W. let literal:=eval cbv[YLc YsN Ya6H site Yh guestFn_htab_set panLang.body]in YLc in change YLc with literal.
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with|- context[match eval s ?e with _=>_ end] =>destruct(eval s e)as[v|]end; [|intros E;injection E as<- <-;split; [reflexivity|discriminate]].
destruct(bool_decide _); [|intros E;injection E as<- <-;split; [reflexivity|discriminate]].
match goal with|- context[evaluate(Seq ?first ?second,?st)] =>set(inner:=st);destruct(evaluate(Seq first second,inner))as[o u]eqn:S end.
intros E;injection E as<- <-. rewrite evaluate_eqn in S;cbn[evaluate_body]in S;rewrite fix_clock_evaluate in S.
match type of S with context[evaluate(If ?g panLang.Break panLang.Skip,inner)] =>rewrite(evaluate_eqn(If g panLang.Break panLang.Skip))in S;cbn[evaluate_body]in S;destruct(eval inner g)as[[[w]|xs|nm xs]|]end;try solve[injection S as<- <-;split; [reflexivity|discriminate]].
destruct(negb _).
- rewrite evaluate_eqn in S;cbn[evaluate_body]in S;injection S as<- <-;split; [reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip)in S;cbn[evaluate_body]in S.
assert(I:Ya inner(strlit "n")old).
{ unfold Ya,inner;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;exact W. }
apply(YafI _ _ _ _ _ _ _ _ old I)in S. destruct S as[C U];split; [exact C|].
intro repeat;destruct(U repeat)as(addr&D& ->). exists addr;split;[exact D|apply Ya6J;discriminate].
Qed.
Lemma YafK {F} (s:state 64 F)r t:evaluate(YsN,s)=(r,t) ->clock s<=1+clock t \/exists old addr,Ya s(strlit "n")old/\ memaddrs s addr/\ 0<clock s/\ evaluate(YsN,YOw(strlit "n") (strlit "p") (ValWord old) (panSem.Val(memory s addr)) (dec_clock s))=(r,t).
Proof.
rewrite insert_shape;intro Run.
destruct(FLOOKUP(locals s) (strlit "n"))as[[[old]|fs|nm fs]|]eqn:W.
2-4:rewrite Ya5m in Run;[injection Run as<- <-;left;lia|intros w H;unfold ValWord in H;congruence].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s(YDR(strlit "n")))as[[[v]|fs|nm fs]|]eqn:G;try(injection Run as<- <-;left;lia).
destruct(negb _)in Run;[|injection Run as<- <-;left;lia].
destruct(clock s=?0)eqn:C in Run;[apply N.eqb_eq in C;left;lia|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in Run;destruct(evaluate(YLc,dec_clock s))as[o u]eqn:B in Run.
destruct(YafJ(dec_clock s)o u old W B)as(Cl&Next);cbn[clock dec_clock set_clock]in Cl.
destruct(Ykh o)eqn:A.
- destruct(Next eq_refl)as(addr&Dom& ->);right;exists old,addr;split;[exact W|split;[exact Dom|split;[lia|]]].
destruct o as[exit|];[destruct exit|];try discriminate A;exact Run.
- destruct o as[exit|];[destruct exit|];try discriminate A;injection Run as<- <-;left;lia.
Qed.
Definition YafL:=1+YDu.
Definition YafM {F} (s:state 64 F)i:=if i=?0 then match FLOOKUP(locals s) (strlit "n")with Some v=>v|None=>ValWord(n2w 0)end else panSem.Val(memory s(YaY9(i-1))).
Definition YafN {F} (s:state 64 F)i:=if i=?0 then s else YOw(strlit "n") (strlit "p") (YafM s(i/YafL)) (YafM s(i mod YafL))s.
Lemma YafO {F} (s:state 64 F)i old:Ya(YafN s i) (strlit "n")old ->YafM s(i mod YafL)=ValWord old.
Proof.
unfold YafN;destruct(N.eqb_spec i 0)as[->|NZ].
- intro W;change(match FLOOKUP(locals s) (strlit "n")with Some v=>v|None=>ValWord(n2w 0)end=ValWord old);rewrite W;reflexivity.
- unfold YOw,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;intros[=Eq];exact Eq.
Qed.
Definition YafP p n:=n+p*YafL.
Lemma YafQ {F} (s:state 64 F)p j:j<YDu ->YafN s(YafP p(1+j))=YOw(strlit "n") (strlit "p") (YafM s p) (panSem.Val(memory s(YaY9 j)))s.
Proof.
intro Small;unfold YafN,YafP;assert(NZ:YafL<>0)by discriminate.
replace(1+j+p*YafL=?0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite N.div_add,N.Div0.mod_add by exact NZ;rewrite N.div_small,N.mod_small by(unfold YafL;lia).
rewrite N.add_0_l;unfold YafM at 2;replace(1+j=?0)with false by(symmetry;apply N.eqb_neq;lia).
replace(1+j-1)with j by lia;reflexivity.
Qed.
Definition YafR:=1+YafL*YafL.
Theorem YafS {F}:@YuA F YsN YafR.
Proof.
intros s r t M Run Good.
assert(adv:forall i k o u,i<YafL*YafL ->evaluate(YsN,set_clock k(YafN s i))=(o,u) ->o<>Some TimeOut ->k<=1+clock u \/exists j,j<YafL*YafL/\ 0<k/\ evaluate(YsN,set_clock(k-1) (YafN s j))=(o,u)).
{ intros i k o u _ E _;destruct(YafK _ _ _ E)as[Stop|(old&addr&Old&Dom&Pos&Next)];[left;exact Stop|].
pose proof(YafO s i old Old)as Decode.
assert(D:ordinaryDomain addr).
{ change(memaddrs(YafN s i)addr)in Dom;unfold YafN in Dom;destruct(i=?0);change(memaddrs s addr)in Dom;rewrite(proj2 M)in Dom;exact Dom. }
destruct(YaYA _ D)as(j&Fit& ->).
right;exists(YafP(i mod YafL) (1+j));split.
- pose proof(N.mod_lt i YafL ltac:(discriminate)).
assert(1+j<YafL)by(unfold YafL;lia);unfold YafP;nia.
- split;[exact Pos|];rewrite YafQ by exact Fit;rewrite Decode.
unfold YafN in Next;destruct(i=?0);[exact Next|].
rewrite Ya6P in Next;exact Next. }
eapply(Ya4o YsN(YafN s) (YafL*YafL)adv(clock s)0); [unfold YafL,YDu;lia| |exact Good].
change(evaluate(YsN,set_clock(clock s)s)=(r,t));replace(set_clock(clock s)s)with s by(destruct s;reflexivity);exact Run.
Qed.
Import Qa8 Qbn Qay.
Definition YafT(_:exp 64) (_:prog 64):=Some(46*YafR).
Lemma YafU {F}:@loop_obligations YafT F(Yh guestFn_htab_set).
Proof.
cbn[Yh guestFn_htab_set body loop_obligations];repeat split;intros extra H;injection H as<-.
change(@Yb1 F YA YsN(4+46*YafR)).
intros s r t k M E good W.
destruct(Ya4f YA(YDR(strlit "n"))YLc 42(proj2 insert_prices)s)as(j&Loop&Bound).
pose proof(YaDO _ _ _ _ _ Loop)as Work.
change(source_work YA YsN s=Some j)in Work;rewrite W in Work;injection Work as<-.
rewrite<- insert_shape in Bound;rewrite(proj1 insert_prices),E in Bound;cbn[snd]in Bound;pose proof(YafS s r t M E good);lia.
Qed.
End Qa3G.
Module Qa3H.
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
Import QT QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qbx Qa7.
Local Opaque evaluate.
Import Qa2O QSF.
Definition YafV:=List.map strlit["generic_call";"generic_create";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_create";"op_create2"].
Local Opaque Y3p YaI.
  End Qa3H.
Module Qsy.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QT QN QQ Qbn.
Open Scope N_scope.
Import Qar QbT Qa8.
Import Ast.
Import QnS Qbq Qk7 Qbx.
Definition lookup_effects:=fold_left YrI(List.map strlit["memeq";"htab_find_leaf";"htab_get";"nodedb_lookup";"mpt_fail"]) (fun _=>false).
Lemma YafW {F} : @YRi F lookup_effects.
Proof. apply YaD6;intros f H;discriminate H. Qed.
Definition Y3M {F} p n:=forall s:state 64 F,mapped s ->YZ s ->Ybq s p n.
Definition YafX {F} name n:=forall args p sh,FLOOKUP Yi name=Some(args,(p,sh)) -> @Y3M F p n.
Lemma YafY {F} p n: @Yb1 F YA p n -> @Y3M F p n.
Proof. intros paid s M A r t k;exact(paid s r t k M). Qed.
Lemma YafZ {F} p q a b: @Y3M F p a -> @YaCz F p -> @Y3M F q b -> @Y3M F(Seq p q) (1+(a+b)).
Proof.
intros left keep right s M A r t k E good W.
rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(left s M A _ _ _ L good J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(Yaz YA q u)as[h H];rewrite H in W.
pose proof(left s M A _ _ _ L ltac:(discriminate)J).
pose proof(right u(YI _ _ _ _ L M) (keep s u None M A L I)_ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma Yafa {F} f key sh args q a b: @YafX F f a -> (forall params body ret,FLOOKUP Yi f=Some(params,(body,ret)) -> @YaCz F body) -> @Y3M F q b -> @Y3M F(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros paid keep tail s M A;apply(YaKk _ _ _ _ _ a b s(@YZ F));[exact M| |].
- intros ps p ret ls L;split;[exact(paid _ _ _ L(set_locals ls(dec_clock s))M A)|].
intros v u R;exact(keep _ _ _ L(set_locals ls(dec_clock s))u _ M A R I).
- intros u ls Mu Au;exact(tail(set_locals ls u)Mu Au).
Qed.
Lemma Yafb {F} f key sh args q a b: @YafX F f a -> @Yb1 F YA q b -> @Y3M F(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros paid tail s M A;apply(YaKk _ _ _ _ _ a b s(fun _=>True));[exact M| |].
- intros ps p ret ls L;split;[exact(paid _ _ _ L(set_locals ls(dec_clock s))M A)|auto].
- intros u ls Mu _ r t k;exact(tail(set_locals ls u)r t k Mu).
Qed.
Lemma Yafc {F} : @YafX F(strlit "_decode_witness_node")YaKl.
Proof.
intros ps p sh L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;intros s M A;exact(YaKm s M A).
Qed.
Local Opaque Yi.
Definition Yafd allow f:=match FLOOKUP Yi f return bool with|Some(_,(p,_))=>arena_check allow p|None=>false end.
Lemma Yafe {F} allow: @YRi F allow ->forall f,Yafd allow f=true ->forall ps p sh,FLOOKUP Yi f=Some(ps,(p,sh)) -> @YaCz F p.
Proof. intros env f K ps p sh L;unfold Yafd in K;rewrite L in K;exact(YwS _ env p K). Qed.
Inductive order_plan:=Plain|Sequence(l r:order_plan) |Bind(tail:order_plan) |LastBind.
Section Checker.
Variable ordinary conditional:mlstring->option N.
Variable allow:mlstring->bool.
Fixpoint ordered_quote(plan:order_plan) (p:prog 64) :option N:=match plan,p with|Plain,_=>Yda ordinary p|Sequence l r,Seq x y=>if arena_check allow x then Yix 1(Yn4(ordered_quote l x) (ordered_quote r y))else None|Bind rest,DecCall _ _ f _ q=>if Yafd allow f then Yix(YA p) (Yn4(conditional f) (ordered_quote rest q))else None|LastBind,DecCall _ _ f _ q=>Yix(YA p) (Yn4(conditional f) (Yda ordinary q)) |_,_=>None end.
Local Opaque Yafd arena_check Yda.
Lemma Yaff {F} : @Ydq F ordinary -> (forall f n,conditional f=Some n -> @YafX F f n) -> @YRi F allow ->forall plan p n,ordered_quote plan p=Some n -> @Y3M F p n.
Proof.
intros env calls effects plan;induction plan as[|l IHl r IHr|tail IH|];intros p n Q.
- exact(YafY _ _(YdY _ env p n Q)).
- destruct p;cbn[ordered_quote]in Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
destruct(arena_check allow p1)eqn:K;[|discriminate Q].
destruct(ordered_quote l p1)eqn:L,(ordered_quote r p2)eqn:R;try discriminate Q.
injection Q as<-;apply YafZ;[apply IHl,L|exact(YwS _ effects _ K)|apply IHr,R].
- destruct p;cbn[ordered_quote]in Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
destruct(Yafd allow m0)eqn:K;[|discriminate Q].
destruct(conditional m0)eqn:C,(ordered_quote tail p)eqn:T;try discriminate Q.
injection Q as<-;apply Yafa;[apply calls,C|exact(Yafe _ effects _ K)|apply IH,T].
- destruct p;cbn[ordered_quote]in Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
destruct(conditional m0)eqn:C,(Yda ordinary p)eqn:T;try discriminate Q.
injection Q as<-;apply Yafb;[apply calls,C|exact(YdY _ env _ _ T)].
Qed.
End Checker.
Local Opaque YaKl.
Definition Yafg ordinary f:=if decide(f=strlit "_decode_witness_node")then Some YaKl else ordinary f.
Lemma Yafh {F} ordinary: @Ydq F ordinary ->forall f n,Yafg ordinary f=Some n -> @YafX F f n.
Proof.
intros env f n;unfold Yafg;destruct(decide _)as[->|diff].
- intros eq.
pose proof(f_equal(fun x:option N=>match x with Some v=>v|None=>0 end)eq)as same.
change(YaKl=n)in same.
subst n.
exact(@Yafc F).
- intros cost ps p sh L;apply YafY;exact(env _ _ _ _ _ L cost).
Qed.
Definition Yafi:=let ordinary:=YaI(affine_prices 2)in ordered_quote ordinary(Yafg ordinary)lookup_effects(Bind(Sequence Plain(Bind(Sequence Plain LastBind)))) (Yh guestFn_decode_witness_to_mpt).
Definition Yafj:=match Yafi with Some n=>n|None=>0 end.
Example public_decoder_priced:Yafi=Some Yafj.
Proof. vm_compute;reflexivity. Qed.
Local Opaque affine_prices Yafj.
Theorem Yafk {F} : @Y3M F(Yh guestFn_decode_witness_to_mpt)Yafj.
Proof.
exact(Yaff _ _ _(YSt 2) (Yafh _(YSt 2))YafW(Bind(Sequence Plain(Bind(Sequence Plain LastBind))))_ _ public_decoder_priced).
Qed.
End Qsy.
Module Qa3I.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM QT QN.
Open Scope N_scope.
Import QbT Qa8.
Import Ast.
Import Qk7 Qbx Qsy Qa0X Qlw.
Local Opaque Yi.
Lemma Yafl {F} p n: @Y3M F(drop_declarations p)n -> @Y3M F p(declaration_work p n).
Proof.
revert p;fix IH 1;intros p paid s M A;destruct p;try exact(paid s M A).
cbn[declaration_work];intros r t k E ok W.
eapply Ypt;[|exact E|exact ok|exact W].
intros v V u o h;match goal with|- evaluate(_,?entry)=_ ->_=>exact(IH p paid entry M A o u h)end.
Qed.
Definition Yafm(ordinary:mlstring->option N)f n name:=if decide(name=f)then Some n else ordinary name.
Lemma Yafn {F} ordinary f n: @Ydq F ordinary -> @YafX F f n ->forall name k,Yafm ordinary f n name=Some k -> @YafX F name k.
Proof.
intros env paid name k;unfold Yafm;destruct(decide _)as[->|diff].
- intros eq;injection eq as<-;exact paid.
- intros cost ps p sh L;apply YafY;exact(env _ _ _ _ _ L cost).
Qed.
Definition storage_body:=Yh guestFn_ws_storage_trie.
Definition storage_quote:=let ordinary:=YaI(affine_prices 2)in ordered_quote ordinary(Yafm ordinary(strlit "decode_witness_to_mpt")Yafj)lookup_effects(Bind(Sequence Plain LastBind)) (drop_declarations storage_body).
Definition Yafo:=match storage_quote with Some n=>n|None=>0 end.
Definition Yafp:=declaration_work storage_body Yafo.
Local Opaque affine_prices Yafj Yafo.
End Qa3I.
Module Qex.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT Qar.
Open Scope N_scope.
Definition Yt2(w:word 64) :=sourceBase<=w2n w/\ w2n w<=scratchStart/\ aligned 3 w.
Lemma YPK:FLOOKUP Yi(strlit "heap_mark") =Some([],(Yh guestFn_heap_mark,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yafq:FLOOKUP Yi(strlit "heap_release") =Some([(strlit "m",One)],(Yh guestFn_heap_release,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma Yafr {F} pc ls sh(s t:state 64 F)value:lookup_code Yi(strlit "heap_mark") []=Some(pc,(ls,sh)) ->YZ s ->evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->YZ t/\ exists w,value=ValWord w/\ Yt2 w.
Proof.
intros L(hp&fp&sp&P&O)E;unfold lookup_code in L;rewrite YPK in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
unfold Yh in E;cbn[guestFn_heap_mark body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval lookup_kvar set_locals globals]in E;rewrite(proj1 P)in E;destruct(_<=?_);[injection E as<- <-|discriminate].
split;[exists hp,fp,sp;auto|exists hp;split;[reflexivity|]].
unfold Yt2,YbD in*;tauto.
Qed.
Lemma Yafs {F} pc ls sh(s t:state 64 F)w value:lookup_code Yi(strlit "heap_release") [ValWord w]=Some(pc,(ls,sh)) ->Yt2 w ->YZ s ->evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->YZ t.
Proof.
intros L W(hp&fp&sp&P&O)E;unfold lookup_code in L;rewrite Yafq in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
unfold Yh in E;cbn[guestFn_heap_release body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval lookup_kvar]in E.
match type of E with context[match ?x with None=>_|Some _=>_ end] =>assert(Arg:x=Some(ValWord w))by(change(FLOOKUP(FEMPTY|+ (strlit "m",ValWord w)) (strlit "m")=Some(ValWord w));rewrite FLOOKUP_UPDATE;reflexivity);rewrite Arg in E end.
destruct(is_valid_value _ _ _ _);[|discriminate].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_);[injection E as _<-|discriminate].
exists w,fp,sp;split.
- unfold YaH;cbn[empty_locals set_locals set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;apply P||reflexivity.
- unfold Yt2,YbD in*;tauto.
Qed.
End Qex.
Module Qa3J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qex QN QQ Qar QU Qg2.
Local Opaque Yi evaluate.
Open Scope N_scope.
Definition saved_marks {F} (keys:list mlstring) (s:state 64 F) :=forall key,In key keys ->exists w,Ya s key w/\ Yt2 w.
Definition Yaft {F} keys p:=forall(s t:state 64 F)r,mapped s ->YZ s ->saved_marks keys s ->evaluate(p,s)=(r,t) ->successful r ->YZ t.
Lemma Yafu {F} keys key:In key keys -> @Yaft F keys(panLang.Call(Some(None,None)) (strlit "heap_release") [Var Local key]).
Proof.
intros member s t r M A Saved E Ok;destruct(Saved key member)as(w&W&Valid).
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite W in E;cbn[option.OPTION_BIND]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock s=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
pose proof(Yafs _ _ _(dec_clock s)_ _ _ L Valid A B)as Post.
destruct(negb _);injection E as<- <-;exact Post.
Qed.
Lemma Yafv {F} keys key w(s u:state 64 F) :saved_marks keys s ->Yt2 w ->saved_marks(key::keys) (set_var key(ValWord w) (set_locals(locals s)u)).
Proof.
intros Saved V name Member;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Neq];[exists w;auto|];destruct Member as[Eq|I];[congruence|exact(Saved name I)].
Qed.
Lemma Yafw {F} keys key shape tail: @Yaft F(key::keys)tail -> @Yaft F keys(DecCall key shape(strlit "heap_mark") []tail).
Proof.
intros P s t r M A Saved E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock s=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction].
destruct(evaluate(tail,_))as[ret z]eqn:T;injection E as<- <-.
destruct(Yafr _ _ _(dec_clock s)_ _ L A B)as(Au&w& -> &V).
match type of T with evaluate(_,?start)=_=>exact(P start _ _(YI _ _ _ _ B M)Au(Yafv _ _ _ s u Saved V)T Ok)end.
Qed.
End Qa3J.
Module QJD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qa3J QN QQ QU Qbq QaN Qg2.
Local Opaque Yi evaluate.
Open Scope N_scope.
Definition unshadowed key keys:=filter(fun k:mlstring=>bool_decide(k<>key))keys.
Lemma Yafx {F} keys key value(s u:state 64 F) :saved_marks keys s ->saved_marks(unshadowed key keys) (set_var key value(set_locals(locals s)u)).
Proof.
intros S k H;apply filter_In in H as[I D];apply bool_decide_spec in D;destruct(S k I)as(w&At&V);exists w;split;[|exact V];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Fixpoint checkpoint_slot key(p:prog 64) :=match p with|StoreByte _ _|Store32 _ _=>true|Seq a b=>checkpoint_slot key a&&checkpoint_slot key b|Dec _ _ _ b|While _ b=>checkpoint_slot key b|_=>QaN.framed key p end.
Lemma Yafy {F} key p:checkpoint_slot key p=true -> @Ya7Q F key p.
Proof.
induction p;cbn[checkpoint_slot];try apply Ybg;try(intro C;apply Ya7R,IHp,C).
all:intros C st t r E R;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- destruct(eval st e)as[val|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
eapply(Ya7S key m st u);[exact(IHp C _ _ _ B R)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?v with _=>_ end]=>destruct v end].
- repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?v with _=>_ end]=>destruct v end].
- rewrite fix_clock_evaluate in E;apply Bool.andb_true_iff in C as[Ca Cb];destruct(evaluate(p1,st))as[[res|]u]eqn:B.
+injection E as<- <-;exact(IHp1 Ca st _ _ B R).
+rewrite(IHp2 Cb u _ _ E R);exact(IHp1 Ca st _ _ B I).
Qed.
Definition surviving_marks keys p:=filter(fun k=>checkpoint_slot k p)keys.
Lemma Yafz {F} keys p(s u:state 64 F) :saved_marks keys s ->evaluate(p,s)=(None,u) ->saved_marks(surviving_marks keys p)u.
Proof.
intros S E k H;apply filter_In in H as[I K];destruct(S k I)as(w&At&V);exists w;split;[unfold Ya;rewrite(Yafy k p K s u None E Logic.I);exact At|exact V].
Qed.
Definition Yag0 keys(p:prog 64) :=match p with panLang.Call(Some(None,None))f[Var Local key] =>bool_decide(f=strlit "heap_release") &&existsb(fun k=>bool_decide(k=key))keys|_=>false end.
Lemma Yag1 {F} keys p:Yag0 keys p=true -> @Yaft F keys p.
Proof.
destruct p;try discriminate;destruct o as[[[[kind slot]|][handler|]]|];try discriminate;destruct l as[|e[|e2 rest]];try discriminate;destruct e;try discriminate;destruct v;try discriminate;cbn[Yag0];intros C;apply Bool.andb_true_iff in C as[Name Member];apply bool_decide_spec in Name;subst;apply Yafu;apply existsb_exists in Member as[k[I Eq]];apply bool_decide_spec in Eq;subst;exact I.
Qed.
Definition Yag2(f:mlstring) (args:list(exp 64)) :=match args with[]=>bool_decide(f=strlit "heap_mark") |_=>false end.
Lemma Yag3 f args:Yag2 f args=true ->f=strlit "heap_mark" /\ args=[].
Proof. destruct args;[cbn[Yag2];intros C;apply bool_decide_spec in C;auto|discriminate]. Qed.
Fixpoint marked_check allow keys(p:prog 64) :=match p with|Seq a b=>marked_check allow keys a&&marked_check allow(surviving_marks keys a)b|If _ a b=>marked_check allow keys a&&marked_check allow keys b|Dec key _ _ tail=>marked_check allow(unshadowed key keys)tail|DecCall key _ f args tail=>if Yag2 f args then marked_check allow(key::keys)tail else allow f&&marked_check allow(unshadowed key keys)tail|_=>arena_check allow p||Yag0 keys p end.
Lemma Yag4 {F} allow: @YRi F allow ->forall p keys,marked_check allow keys p=true -> @Yaft F keys p.
Proof.
intros Env p;induction p;intros keys;cbn[marked_check];try solve[intros C;apply Bool.orb_true_iff in C as[C|C]; [intros st0 t r M A _;apply(YwS allow Env _ C st0 t r M A)|apply Yag1,C]].
- intros C st0 t r M A S E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval st0 e);[|injection E as<- <-;exact A];destruct(bool_decide _);[|injection E as<- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
match type of B with evaluate(_,?st)=_=>exact(IHp _ C st _ _ M A(Yafx _ _ _ st0 st0 S)B Ok)end.
- intros C st0 t r M A S E Ok;apply Bool.andb_true_iff in C as[Ca Cb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,st0))as[[res|]u]eqn:B;[injection E as<- <-;exact(IHp1 _ Ca _ _ _ M A S B Ok)|].
exact(IHp2 _ Cb _ _ _(YI _ _ _ _ B M) (IHp1 _ Ca _ _ _ M A S B I) (Yafz _ _ _ _ S B)E Ok).
- intros C st0 t r M A S E Ok;apply Bool.andb_true_iff in C as[Ca Cb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st0 e)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(negb _);[exact(IHp1 _ Ca _ _ _ M A S E Ok)|exact(IHp2 _ Cb _ _ _ M A S E Ok)].
- destruct(Yag2 _ _)eqn:IsMark;[apply Yag3 in IsMark as[-> ->];intros C;apply Yafw,IHp,C|].
intros C st0 t r M A S E Ok;apply Bool.andb_true_iff in C as[Call Tail];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A];rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st0=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:T;injection E as<- <-.
match type of T with evaluate(_,?st)=_=>exact(IHp _ Tail st _ _(YI _ _ _ _ B M) (Env _ Call _ _ _ _ L(dec_clock st0)_ _ M A B) (Yafx _ _ _ st0 u S)T Ok)end.
Qed.
Definition Yag5(allow:mlstring->bool)f:=match FLOOKUP Yi f with|Some(_,(p,_))=>if marked_check allow[]p then fun name=>if decide(name=f)then true else allow name else allow|None=>allow end.
Lemma Yag6 {F} allow f: @YRi F allow -> @YRi F(Yag5 allow f).
Proof.
intros Env;unfold Yag5;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:D;[|exact Env].
destruct(marked_check allow[]body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>exact(Yag4 allow Env body[]Check st t _ M A(fun k I=>False_rect _ I)E I)end.
Qed.
Definition Yag7 {F} :=Yp4 Yag5(@YRi F) (@Yag6 F).
End QJD.
Module Q7G.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qqb QT Qbq Qad Qiw Qax QtU.
Open Scope N_scope.
Lemma Yag8 {F} : @YaD0 F(strlit "alloc").
Proof.
intros vs p ls sh L s t v M(hp&fp&sp&Ptr&Ord)E.
pose proof L as K;unfold lookup_code in K;rewrite Yey in K.
destruct(_&&_)%bool eqn:B;[|discriminate K].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? a ? rest A R1];subst;clear R;inversion R1;subst;clear R1.
destruct a as[[size]| | ];try discriminate A.
destruct(YAE size _ _ _ s t hp fp sp v(proj1 M)Ptr Ord L E)as(_&_&P&O&_);exists(Yac hp size),fp,sp;split;assumption.
Qed.
Lemma Yag9 {F} f: @frame_call F f -> @YaD0 F f.
Proof.
intros Fr vs p ls sh L s t v M(hp&fp&sp&P&O)E.
assert(Start:framed s(set_locals ls s)hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
destruct(Fr _ _ _ _ L s _ _ _ _ _ _ Start E)as(_&Ot&Pt&_);exists hp,fp,sp;auto.
Qed.
Definition YagA(f:mlstring) :=bool_decide(f=strlit "alloc" \/f=strlit "rlp_item" \/f=strlit "rlp_validate_items" \/f=strlit "trap_with").
Lemma YagB {F} : @YRi F YagA.
Proof.
intros f H;apply bool_decide_spec in H;destruct H as[->|[->|[->| ->]]].
- apply Yag8.
- apply Yag9,Y0d.
- apply Yag9,YaEz.
- intros args pc ls rt L s t v M A E;unfold lookup_code in L;rewrite YPi in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
exfalso;exact(YRb _ _ _ E).
Qed.
Definition YagC:=fold_left YrI(map strlit["hdr_bytes_field";"hdr_raw_field";"hdr_uint_field";"bswap64";"u256_from_be";"hdr_u256_field";"hdr_word_field";"rlp_fail";"rlp_decode_fully";"rlp_read_length";"rlp_item_total_unchecked";"rlp_item_header";"rlp_item_total";"rlp_list_count";"rlp_list_to_slices";"decode_header";"keccak_f1600";"keccak_absorb_block";"memcpy";"memzero";"keccak256";"memeq";"validate_headers";"htab_new";"htab_find_leaf";"htab_first_diff";"htab_grow";"htab_new_node";"htab_new_internal";"htab_new_leaf";"htab_set";"nodedb_build";"trap_with";"udivmod";"udiv";"check_gas_limit"])YagA.
Lemma YagD {F} : @YRi F YagC.
Proof. exact(@YaD6 F _ _(@YagB F)). Qed.
Lemma YagE {F} : @YaD0 F(strlit "validate_headers").
Proof. apply YagD;vm_compute;reflexivity. Qed.
Lemma YagF {F} : @YaD0 F(strlit "nodedb_build").
Proof. apply YagD;vm_compute;reflexivity. Qed.
Lemma YagG {F} : @YaD0 F(strlit "check_gas_limit").
Proof. apply YagD;vm_compute;reflexivity. Qed.
End Q7G.
Module QAE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qar Qg2 Qa1.
Open Scope N_scope.
Import Q53.
Local Opaque Yi evaluate.
Import QtU Qa0Z QZH.
Import Qa0x Qsg Qbq QJD Q7G Qa1 Qsy Qa0X.
Definition YagH:=fold_left Yag5(List.map strlit["mpt_fail";"key_to_nibbles";"trie_walk";"trie_lookup";"ws_account_leaf"])YagC.
Lemma YagI {F} : @YRi F YagH.
Proof. exact(@Yag7 F _ _(@YagD F)). Qed.
Definition account_tail:=match drop_declarations(Yh guestFn_decode_account_from_leaf)with|Seq _ tail=>tail|_=>panLang.Skip end.
Lemma YagJ {F} : @YaCz F account_tail.
Proof. apply(YwS _ YagI);vm_compute;reflexivity. Qed.
Definition YagK cost dst f args:=Call(Some(Some(Local,dst),Some(strlit "RlpErr",(strlit "e",Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w cost)]))))f args:prog 64.
Lemma YagL {F} cost dst f args tail(s t:state 64 F)out:code s=Yi ->evaluate(Seq(YagK cost dst f args)tail,s)=(Some(panSem.Return out),t) ->exists vs pc ls rt v z,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code Yi f vs=Some(pc,(ls,rt)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
unfold YagK in E;rewrite(evaluate_eqn(Call _ _ _))in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
rewrite C in E;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate E.
- destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E].
match type of E with context[evaluate(Call _ _ _,?entry)]=>set(handler:=entry)in*end.
destruct(evaluate(Call _ _ _,handler))as[[r|]u]eqn:H;[injection E as -> ->|].
all:exfalso;exact(Y5S handler _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)H I).
Qed.
Lemma YagM {F} : @YaD0 F(strlit "decode_account_from_leaf").
Proof.
intros vs p ls sh L s t v M A E.
assert(D:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
destruct(returned_decl _ _ _ _ _ _ _ E)as(it&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(err&z&_&T& ->).
match type of T with evaluate(_,?entry)=_=>destruct(YagL 20(strlit "it") (strlit "rlp_decode_fully")_ account_tail entry z v(proj1 M)T)as(args&pc&locals&rt&item&out&_&found&call&tail);assert(kept:YZ out)by(exact(YagI(strlit "rlp_decode_fully")ltac:(vm_compute;reflexivity)args pc locals rt found(dec_clock entry)out item M A call))end.
match type of tail with evaluate(_,?entry)=_=>exact(YagJ entry z _(YI _ _ _ _ call M)kept tail I)end.
Qed.
Definition YagN name:=if decide(name=strlit "decode_account_from_leaf")then true else YagH name.
Lemma YagO {F} : @YRi F YagN.
Proof.
intros f;unfold YagN;destruct(decide _)as[->|diff];[intros _;exact YagM|apply YagI].
Qed.
Definition YagP:=YrI YagN(strlit "ws_get_account_optional").
Lemma YagQ {F} : @YRi F YagP.
Proof. apply YaD5,YagO. Qed.
End QAE.
Module Qa3K.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM QT QN.
Open Scope N_scope.
Import Ast.
Import Qk7 Qbx Qsy.
Local Opaque Yi.
Import Qa3I QAE.
Definition YagR:=let ordinary:=YaI(affine_prices 2)in ordered_quote ordinary(Yafm ordinary(strlit "ws_storage_trie")Yafp)YagP(Bind(Bind(Sequence Plain LastBind))) (Yh guestFn_ws_get_storage).
Definition YagS:=match YagR with Some n=>n|None=>0 end.
Local Opaque affine_prices YagS Yafp.
End Qa3K.
Module QBJ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM Qao QbA QT QN.
Open Scope N_scope.
Import Qa8.
Import Ast.
Import Qbq Qk7 Qbx Qsy Qlw.
Local Opaque Yi.
Import QAE Qa3K.
Section PathPrice.
Variable ordinary prefixes:mlstring->option N.
Variable allow:mlstring->bool.
Variable target:mlstring.
Variable target_price:N.
Fixpoint priced_path(p:prog 64) :option N:=match p with|Dec _ _ _ q=>Yix(YA p) (priced_path q) |Seq x y=>if arena_check allow x then Yix 1(Yn4(Yda ordinary x) (priced_path y))else None|DecCall _ _ f _ q=>if decide(f=target)then Yix(YA p) (Yn4(Some target_price) (Yda ordinary q))else if Yafd allow f then Yix(YA p) (Yn4(prefixes f) (priced_path q))else None|_=>None end.
Local Opaque Yda Yafd arena_check.
Lemma YagT {F} : @Ydq F ordinary -> (forall f n,prefixes f=Some n -> @YafX F f n) -> @YRi F allow -> @YafX F target target_price ->forall p n,priced_path p=Some n -> @Y3M F p n.
Proof.
intros env YagU effects call;fix IH 1;intros p n;destruct p;cbn[priced_path];intros Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
- destruct(priced_path p)as[b|]eqn:B;[|discriminate Q];injection Q as<-.
intros st M A r t k E ok W;eapply Ypt;[|exact E|exact ok|exact W].
intros v V u o h;match goal with|- evaluate(_,?entry)=_ ->_=>exact(IH p b B entry M A o u h)end.
- destruct(arena_check allow p1)eqn:K;[|discriminate Q].
destruct(Yda ordinary p1)eqn:L,(priced_path p2)eqn:R;try discriminate Q.
injection Q as<-;apply YafZ;[apply YafY;exact(YdY _ env _ _ L)|exact(YwS _ effects _ K)|exact(IH _ _ R)].
- destruct(decide _)as[->|diff].
+destruct(Yda ordinary p)eqn:T;[|discriminate Q];injection Q as<-;apply Yafb;[exact call|exact(YdY _ env _ _ T)].
+destruct(Yafd allow m0)eqn:K;[|discriminate Q].
destruct(prefixes m0)eqn:C,(priced_path p)eqn:T;try discriminate Q.
injection Q as<-;apply Yafa;[|exact(Yafe _ effects _ K)|exact(IH _ _ T)].
exact(YagU _ _ C).
Qed.
End PathPrice.
Definition YagV ordinary:=priced_path ordinary ordinary.
Lemma YagW {F} ordinary allow target price: @Ydq F ordinary -> @YRi F allow -> @YafX F target price ->forall p n,YagV ordinary allow target price p=Some n -> @Y3M F p n.
Proof.
intros env;apply YagT;[exact env|].
intros f n C ps body ret L;apply YafY;exact(env _ _ _ _ _ L C).
Qed.
Definition YagX:=fold_left YrI(List.map strlit["htab_get";"htab_has";"sk_make";"stor_lookup";"record_pre_state_read";"stack_pop";"st_be32";"st_be64";"u256_to_be32";"is_warm_storage_key";"charge_gas";"warm_storage_key"])YagP.
Lemma YagY {F} : @YRi F YagX.
Proof. exact(@YaD6 F _ _(@YagQ F)). Qed.
Definition YagZ target price body:=YagV(YaI(affine_prices 2))YagX(strlit target)price(Yh body).
Lemma Yaga {F} target price decl n: @YafX F(strlit target)price ->YagZ target price decl=Some n -> @Y3M F(Yh decl)n.
Proof. exact(fun call=>YagW _ _ _ _(YSt 2)YagY call _ _). Qed.
Lemma Yagb ordinary allow target:forall p n,YagV ordinary allow target 0 p=Some n ->forall base,YagV ordinary allow target base p=Some(n+base).
Proof.
fix IH 1;intros p n;destruct p;cbn[YagV priced_path];fold(YagV ordinary allow target 0)in*;intros Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
- destruct(YagV ordinary allow target 0 p)as[b|]eqn:B;[|discriminate Q];injection Q as<-.
intros base;rewrite(IH _ _ B base);unfold Yix;cbn[option_map];f_equal;lia.
- destruct(arena_check allow p1);[|discriminate Q].
destruct(Yda ordinary p1)as[x|]eqn:L,(YagV ordinary allow target 0 p2)as[y|]eqn:R;try discriminate Q.
injection Q as<-;intros base;rewrite(IH _ _ R base);change(Some(1+(x+(y+base)))=Some((1+(x+y))+base));f_equal;lia.
- destruct(decide _).
+destruct(Yda ordinary p);[|discriminate Q];injection Q as<-;intros base;unfold Yix,Yn4,YyZ;cbn[option_map];f_equal;lia.
+destruct(Yafd allow m0);[|discriminate Q].
destruct(ordinary m0)eqn:L,(YagV ordinary allow target 0 p)eqn:R;try discriminate Q.
injection Q as<-;intros base;rewrite(IH _ _ R base);unfold Yix,Yn4,YyZ;cbn[option_map];f_equal;lia.
Qed.
Definition Yagc:=39813036929749800237961529346879295332800.
Definition Yagd:=19906518464874900119773974669884461661472.
Definition Yage:=19906518464874900118187554688472563149195.
Local Opaque YagV affine_prices YagS.
Lemma Yagf {F} target price decl n: @YafX F(strlit target)price ->YagZ target 0 decl=Some n -> @Y3M F(Yh decl) (n+price).
Proof.
intros call P;apply(Yaga _ _ _ _ call);exact(Yagb _ _ _ _ _ P price).
Qed.
Definition Yagg:=Yagc+YagS.
Definition Yagh:=Yage+Yagg.
End QBJ.
Module Qa3L.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM QT QN.
Open Scope N_scope.
Import Ast.
Import Qbq Qsy.
Local Opaque Yi.
Import QBJ Qlg QJD.
Definition Yagi name:=if decide(name=strlit "_decode_witness_node")then true else YagX name.
Lemma Yagj {F} : @YRi F Yagi.
Proof.
intros f;unfold Yagi;destruct(decide _)as[->|diff];[intros _|apply YagY].
intros vs p ls sh L s t v M(hp&fp&sp&P&O)Run.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct(YaeA entry t hp fp sp v M P O Run)as(next&Pt&Ot);exists next,fp,sp;auto end.
Qed.
Definition Yagk:=fold_left Yag5(List.map strlit["max";"check_gas";"require_not_static";"nodedb_lookup";"decode_witness_to_mpt";
"ws_storage_root_of";"ws_storage_trie";"ws_get_storage";"get_storage_original"])Yagi.
Lemma Yagl {F} : @YRi F Yagk.
Proof. exact(@Yag7 F _ _(@Yagj F)). Qed.
End Qa3L.
Module Qa3M.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.
Import QT.
Import Qbx.
Definition Yagm:list nat:= [84;85;240;241;242;244;245;250]%nat.
Definition Yagn(op:N) :=if List.existsb(Nat.eqb(N.to_nat op))YaK5 then 25591743792530026171549954532815583050611813178151722666355822 else YaK7 op.
Definition access_check m b:=match YaK4 m(N.of_nat b)with|Some n=>n<=?Yagn(N.of_nat b)|None=>List.existsb(Nat.eqb b)Yagm end.
End Qa3M.
Module Qa3N.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM QT QN.
Open Scope N_scope.
Import Ast.
Import Qsy.
Local Opaque Yi.
Import QBJ.
Definition Yago:=117+(1+(1+Yagh)+2).
Import Qa3M.
Definition storage_pending:= [85;240;241;242;244;245;250]%nat.
Definition Yagp op:=if N.eqb op 84 then Yago else Yagn op.
End Qa3N.
Module Qa3O.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM QT QN.
Open Scope N_scope.
Import Ast.
Import Qk7 Qbx Qsy.
Local Opaque Yi.
Import Qa3I Qa3K QBJ Qa3L Qa3N.
Definition Yagq:=Yagd+YagS.
Definition write_path orig current:=let ord:=YaI(affine_prices 2)in priced_path ord(Yafm ord(strlit "get_storage_original")orig)Yagk(strlit "get_storage")current(Yh guestFn_op_sstore).
Definition Yagr:=4971464577897956904444706464591755261814671496012380777873193+Yagq+Yagg.
Local Opaque affine_prices Yagq Yagg Yagr.
Definition Yags:=123+(1+(1+Yagr)+2).
Definition Yagt:= [240;241;242;244;245;250]%nat.
Definition Yagu op:=if N.eqb op 85 then Yags else Yagp op.
End Qa3O.
Module Qa3P.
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
Import QT QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qk7 Qbx Qa7.
Local Opaque evaluate.
Import Qa2O QSF Qa3H Qbc Qa3O.
Definition Yagv:=List.map strlit["frame_new";"frame_open";"frame_exception";"frame_prologue";"frame_start";"start_child"].
Definition Yagw j p:=Y3p|+ (strlit "compute_jumpdests",j) |+ (strlit "run_precompile",p).
Definition Yagx j p:=List.fold_left YvT(Yagv++YafV) (Yagw j p).
Local Opaque Y3p YaI.
Definition Yagy table op:=if List.existsb(Nat.eqb(N.to_nat op))Yagt then YaK4 table op else Some(Yagu op).
Definition Yagz j p:=let table:=Yagx j p in List.map(fun op=>Yagy table(N.of_nat op))YBU.
Fixpoint maximum_price(qs:list(option N)) :option N:=match qs with| []=>Some 0|Some q::tail=>option_map(N.max q) (maximum_price tail) |None::_=>None end.
Definition Yah0 j p:=maximum_price(Yagz j p).
End Qa3P.
Module Qa3Q.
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
Import QT QU QaZ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7.
Local Opaque evaluate.
Import QbC QaC Qa7 Qa2O.
Definition Yah1:=match Yh guestFn_compute_jumpdests with|DecCall _ _ _ _(Seq _(Dec _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition YUn:=match Yah1 with While _ p=>p|_=>panLang.Skip end.
Definition Yah2:=match YUn with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Definition Yah3:=match Yah2 with If _ _(If g _ _)=>g|_=>panLang.Const(n2w 0)end.
Definition Yah4:=match Yah2 with If _ _(If _(Assign _ _ e)_)=>e|_=>panLang.Const(n2w 0)end.
Definition Yah5:=strlit "adv".
Definition adv_ok {F} (s:state 64 F) :=exists w,Ya s Yah5 w/\ 1<=w2n w<=33.
Definition Yah6 {F} p:=forall(s t:state 64 F),adv_ok s ->evaluate(p,s)=(None,t) ->adv_ok t.
Lemma Yah7 {F} p:counter_effect Yah5 p=Some 0 -> @Yah6 F p.
Proof.
intros delta s t(w&V&B)E;pose proof(YqD _ _ _ delta s w V)as Stay;rewrite E,(proj1 WORD_ADD_0)in Stay;exists w;auto.
Qed.
Lemma Yah8 {F} (w:word 64) :1<=w2n w<=33 -> @Yah6 F(Assign Local Yah5(panLang.Const w)).
Proof.
intros bound s t _ E;destruct(Yc5 _ _ _ _ E)as(v& [= <-] & ->).
exists w;split;[unfold Yah5;msg_locals|exact bound].
Qed.
Lemma Yah9 {F} p q: @Yah6 F p -> @Yah6 F q -> @Yah6 F(Seq p q).
Proof. intros P Q s t A E;destruct(Ya5 _ _ _ _ E)as(u&L&R);exact(Q u t(P s u A L)R). Qed.
Lemma YahA {F} g p q: @Yah6 F p -> @Yah6 F q -> @Yah6 F(If g p q).
Proof.
intros P Q s t A E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(P s t A E)|exact(Q s t A E)].
Qed.
Lemma YahB {F} key sh e p:key<>Yah5 -> @Yah6 F p -> @Yah6 F(Dec key sh e p).
Proof.
intros diff P s t(w&V&B)E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&_&Body& ->).
assert(A:adv_ok(set_var key v s))by(exists w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B]).
destruct(P _ _ A Body)as(w' &W&Bound);exists w';split;[eapply YcJ;eassumption|exact Bound].
Qed.
Ltac jd_constants:=first[apply Yah7;reflexivity|apply Yah8;vm_compute;split;discriminate|apply YahA;jd_constants|apply Yah9;jd_constants|apply YahB;[discriminate|jd_constants]].
Definition YahC:=match Yah2 with If _ _(If _ _ p)=>p|_=>panLang.Skip end.
Lemma YahD {F} : @Yah6 F YahC.
Proof. unfold YahC,Yah2,YUn,Yah1;cbn[Yh guestFn_compute_jumpdests body];jd_constants. Qed.
Lemma YahE {F} (s:state 64 F)op flag:Ya s(strlit "op")op ->eval s Yah3=Some(ValWord flag) ->flag<>n2w 0 ->exists w,eval s Yah4=Some(ValWord w) /\ 1<=w2n w<=33.
Proof.
intros Op G NZ;cbn[Yah3 Yah2 YUn Yah1 Yh guestFn_compute_jumpdests body eval extra.OPT_MMAP]in G;rewrite !Op in G;cbn[ValWord]in G.
destruct(word_cmp NotLower op(n2w 96))eqn:L,(word_cmp NotLower(n2w 127)op)eqn:H;change(Some(ValWord(n2w 0))=Some(ValWord flag))in G||change(Some(ValWord(n2w 1))=Some(ValWord flag))in G;injection G as<-;try solve[exfalso;apply NZ;reflexivity].
change(negb(word_lo op(n2w 96))=true)in L;change(negb(word_lo(n2w 127)op)=true)in H.
rewrite word_lo_w2n in L,H;change(w2n(n2w 96:word 64))with 96 in L;change(w2n(n2w 127:word 64))with 127 in H.
apply Bool.negb_true_iff,N.ltb_ge in L;apply Bool.negb_true_iff,N.ltb_ge in H.
exists((op-n2w 96)+n2w 2)%w;split.
- cbn[Yah4 Yah2 YUn Yah1 Yh guestFn_compute_jumpdests body eval extra.OPT_MMAP];rewrite Op.
change(Some(ValWord((op-n2w 96)+(n2w 2+n2w 0))%w)=Some(ValWord((op-n2w 96)+n2w 2)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- unfold word_add;rewrite w2n_n2w,word_sub_w2n by(apply WORD_LS;exact L).
change(1<=(w2n op-96+2)mod 18446744073709551616<=33);rewrite N.mod_small by lia;lia.
Qed.
Lemma YahF {F} (s t:state 64 F)op:Ya s(strlit "op")op ->adv_ok s ->evaluate(Yah2,s)=(None,t) ->adv_ok t.
Proof.
intros O A E;set(first:=match Yah2 with If g _ _=>g|_=>panLang.Const(n2w 0)end).
set(mark:=match Yah2 with If _ p _=>p|_=>panLang.Skip end).
change(evaluate(If first mark(If Yah3(Assign Local Yah5 Yah4)YahC),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s first)as[[[v]| | ]|];try discriminate E.
destruct(negb _);[exact(Yah7 mark eq_refl s t A E)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s Yah3)as[[[flag]| | ]|]eqn:G;try discriminate E.
destruct(bool_decide(flag=n2w 0))eqn:Z;[exact(YahD s t A E)|].
assert(NZ:flag<>n2w 0)by(intro eq;apply(proj2(bool_decide_spec _))in eq;congruence).
destruct(YahE s op flag O G NZ)as(w&W&Bound).
destruct(Yc5 _ _ _ _ E)as(val&V& ->);rewrite W in V;injection V as<-.
exists w;split;[unfold Yah5;msg_locals|exact Bound].
Qed.
End Qa3Q.
Module Qa3R.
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
Import QT QU QQ QaZ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qbn Qbx Qao Qa8 QeL Qa7.
Local Opaque evaluate.
Import QbC QaC QhC Qa7 Qa2O Qa3Q QmZ Qlv.
Definition YahG:exp 64:=Op Add[Var Local(strlit "code");Var Local(strlit "pc")].
Definition YahH {F} (s:state 64 F) :=match eval s YahG with|Some(Val(Word w))=>heapEnd-N.max sourceBase(w2n w)|_=>0 end.
Lemma YahI {F} (s t:state 64 F) :mapped s ->evaluate(YUn,s)=(None,t) ->YahH t<YahH s.
Proof.
intros M E;destruct(Yd3 _ _ _ _ _ _ E)as(byte&u&Read&Inner& ->).
change(eval s(LoadByte YahG)=Some byte)in Read.
destruct(Ya7I true YahG s byte(proj2 M)Read)as(addr&Addr& [Low High]).
destruct(YB5 _ _ _ _ Addr)as(base&idx&Base&Idx&Eq);injection Eq as ->.
cbn[eval]in Read;rewrite Addr in Read;cbn[ValWord]in Read;destruct(mem_load_byte _ _ _ _);try discriminate Read;injection Read as<-.
match type of Inner with evaluate(_,?u0)=_=>set(opst:=u0)in*end.
destruct(Yd3 _ _ _ _ _ _ Inner)as(init&final& [= <-] &Run& ->).
match type of Run with evaluate(_,?u0)=_=>set(entry:=u0)in*end.
destruct(Ya5 _ _ _ _ Run)as(mid&Choice&Inc).
change(evaluate(Yah2,entry)=(None,mid))in Choice.
assert(O:exists op,Ya entry(strlit "op")op)by(unfold entry,opst,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;eexists;reflexivity).
destruct O as[op O].
assert(A:adv_ok entry)by(exists(n2w 1);split;[unfold entry,opst,Yah5;msg_locals|change(1<=1<=33);lia]).
destruct(YahF entry mid op O A Choice)as(d&D&Small).
change(Ya s(strlit "pc")idx)in Idx;change(Ya s(strlit "code")base)in Base.
assert(I:Ya entry(strlit "pc")idx)by(unfold entry,opst;msg_locals).
pose proof(YqD(strlit "pc")Yah2 0 eq_refl entry idx I)as Same;rewrite Choice,(proj1 WORD_ADD_0)in Same.
destruct(Yc5 _ _ _ _ Inc)as(next&Val& ->).
pose proof(YaKz mid(Var Local(strlit "pc")) (Var Local Yah5)idx d Same D)as Sum.
unfold Yah5 in Sum;rewrite Sum in Val;injection Val as<-.
set(endst:=set_var(strlit "pc") (ValWord(idx+d)%w)mid).
assert(Pc:Ya(YcX s(YcX opst endst(strlit "adv")) (strlit "op")) (strlit "pc") (idx+d)%w).
{ apply YcJ;[discriminate|apply YcJ;[discriminate|unfold endst;msg_locals]]. }
pose proof(YqD(strlit "code")YUn 0 eq_refl s base Base)as Stay.
rewrite E,(proj1 WORD_ADD_0)in Stay;fold endst in Stay.
unfold YahH;rewrite Addr;unfold YahG;rewrite(YaKz _(Var Local(strlit "code")) (Var Local(strlit "pc"))base(idx+d)%w Stay Pc).
cbn[ValWord];rewrite WORD_ADD_ASSOC;unfold word_add at 1;rewrite w2n_n2w.
rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;change heapEnd with 33806089704 in High;lia).
rewrite !N.max_r by lia;lia.
Qed.
Definition YahJ:=1+(heapEnd-sourceBase).
Definition YahK callee(g:exp 64) (p:prog 64) :=option_map(fun cost=>(YA(While g p)+cost)*YahJ) (Yda callee p).
Definition YahL:=Cmp Lower(Var Local(strlit "pc")) (Var Local(strlit "n")) :exp 64.
Lemma YahM {F} price: @Yb1 F YA YUn price ->let d:=YA Yah1 in @Yb1 F YA Yah1(d+(d+price)*YahJ).
Proof.
intros paid d s r t k M E ok W.
eapply N.le_trans with(m:=d+(d+price)*(1+YahH s)).
- eapply(Yos YA YahL YUn(fun st n=>mapped st/\ n=1+YahH st)price); [|exact(conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u[Map ->]_ _ _ Run Good;split;[intros h;exact(paid(dec_clock st)res u h Map Run Good)|].
destruct res as[exit|];[destruct exit|];try lia.
+exfalso;exact(YD6 YUn eq_refl _ _ Run).
+exists(1+YahH u);split;[|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
pose proof(YahI(dec_clock st)u Map Run)as Lt;change(YahH(dec_clock st))with(YahH st)in Lt;lia.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold YahH.
destruct(eval s YahG)as[[[w]| | ]|];try apply N.le_0_l;apply N.sub_le_mono_l,N.le_max_l.
Qed.
Lemma YahN {F} c: @Ydq F c -> @loop_obligations(YahK c)F(Yh guestFn_compute_jumpdests).
Proof.
intros env;cbn[Yh guestFn_compute_jumpdests body loop_obligations];repeat split.
intros n Q;change(YahK c YahL YUn=Some n)in Q;unfold YahK in Q.
destruct(Yda c YUn)as[price|]eqn:P;[|discriminate Q];injection Q as<-.
exact(YahM price(@YdY F c env YUn price P)).
Qed.
Import QSF.
Definition YaEH:=normal_quote_using(YahK(YaI Y3p)) (YaI Y3p) (Yh guestFn_compute_jumpdests).
Lemma YahO {F} n:YaEH=Some n -> @Yb1 F YA(Yh guestFn_compute_jumpdests)n.
Proof. exact(@YCj F(YahK(YaI Y3p)) (YaI Y3p)YaOQ _ n(YahN _ YaOQ)). Qed.
Definition YahP:=5856480360445.
Example checked_jumpdest_quote:YaEH=Some YahP.
Proof. vm_compute;reflexivity. Qed.
Theorem YahQ {F} : @Yb1 F YA(Yh guestFn_compute_jumpdests)YahP.
Proof. exact(@YahO F YahP checked_jumpdest_quote). Qed.
End Qa3R.
Module Qa3S.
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
Import QT QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7.
Local Opaque evaluate.
Import Qa2O QSF Qa3P Qa3R.
Definition dispatch_quote p:=Yah0 YahP p.
End Qa3S.
Module Q7i.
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
Import Qtn QbA Qa8 Qbx Qpk QT QN QSF Qa3R Qbq.
Open Scope N_scope.
Definition YahR(table:YoP) (f:mlstring):YoP:=match FLOOKUP Yi f with|Some(_, (body,_))=>match scan_site_quote(YaI table)body with|Some q=>match YaI table f with|Some old=>if q<? old then table|+ (f,q)else table|None=>table|+ (f,q)end|None=>table end|None=>table end.
Local Opaque Yi YaI.
Lemma YahS {F} table f: @Ydq F(YaI table) -> @Ydq F(YaI(YahR table f)).
Proof.
intro Env;unfold YahR;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:Fn;[|exact Env].
destruct(scan_site_quote _ _)as[q|]eqn:Q;[|exact Env].
pose proof(YlX table f ps p sh q Env Fn(YaXC _ Env p q Q))as New.
destruct(YaI table f)as[old|];[destruct(q<? old)|];assumption.
Qed.
  Definition YahT:=Y3p|+ (strlit "compute_jumpdests",YahP).
Definition YahU:=List.fold_left YahR[strlit "frame_new";strlit "frame_open"]YahT.
Lemma YahV {F}:@Ydq F(YaI YahU).
Proof.
assert(JD:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
exact(Yp4 YahR(fun t=>@Ydq F(YaI t)) (@YahS F) [strlit "frame_new";strlit "frame_open"]YahT(@YlX F _ _ _ _ _ _ YaOQ JD YahQ)).
Qed.
Example checked_constructor_prices: (YaI YahU(strlit "frame_new"),YaI YahU(strlit "frame_open"))=(Some 5856480363841,Some 5856480364847).
Proof. vm_compute;reflexivity. Qed.
End Q7i.
