From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0001 ProofBatch0002 ProofBatch0005 ProofBatch0003.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend Require backend_common.

Module Qa1M.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QfG QbW QQ QaE.
Open Scope N_scope.

 
Theorem YaIj {F} charge g body price ticks:
@Ycm F charge body price -> @YsN F(While g body)ticks ->
@Ycm F charge(While g body)
(charge(While g body)+(charge(While g body)+price)*ticks).
Proof.
intros cost time s r t k M E ok W.
pose proof(time _ _ _ M E ok)as elapsed.
eapply N.le_trans with(m:=charge(While g body)+(charge(While g body)+price)*(clock s-clock t));[|nia].
eapply(Ynt charge g body
(fun st j=>mapped st/\ evaluate(While g body,st)=(r,t) /\ j=clock st-clock t)price);
[|exact(conj M(conj E eq_refl))|exact E|exact ok|exact W].
intros st j v res u[S[loop ->]]guard nz fuel run good;split.
- intros h H;exact(cost(dec_clock st)res u h S run good H).
- rewrite evaluate_eqn in loop;cbn[evaluate_body]in loop;rewrite fix_clock_evaluate,guard in loop.
assert(nonzero:bool_decide(v=n2w 0)=false)by(destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]).
assert(positive:(clock st=?0)=false)by(apply N.eqb_neq;lia).
cbn[ValWord]in loop. rewrite nonzero,positive,run in loop.
pose proof(evaluate_clock _ _ _ _ run)as decrease;cbn[clock dec_clock set_clock]in decrease.
destruct res as[res|];[destruct res|];try solve[injection loop as _<-;lia].
all:pose proof(evaluate_clock _ _ _ _ loop);
exists(clock u-clock t);split;[lia|split;[exact(YQ _ _ _ _ run S)|auto]].
Qed.
End Qa1M.

Module Qa1N.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD QbL Qa0I.
Lemma YaIk {F} key a e:
@YsN F(While(positive_guard key) (Seq(Store a e) (YwU key))) (dimword 64-1).
Proof.
set(p:=Seq(Store a e) (YwU key)).
assert(delta:@acts F key p(fun w=>(w-n2w 1)%w)).
{ unfold p;apply(Ya5D _ _ _(fun w=>w) (fun w=>(w-n2w 1)%w));[apply Ya5B;reflexivity|].
intros s w W;pose proof(Ya7d key s w W)as D;destruct(evaluate(YwU key,s))as[[res|]t];[destruct res|];easy. }
intros s r t M E nt.
assert(B:clock s<=1*Yuv w2n s key+clock t).
{ eapply(Ya5U _ _(fun st k=>k=Yuv w2n st key)1);[|reflexivity|exact E|exact nt].
intros st k val res u ->G nz clk R good;destruct(Ya7Z _ _ _ G nz)as(w&W&pos).
pose proof(YDQ p 0 eq_refl(dec_clock st))as spent;rewrite R in spent.
split;[cbn[snd clock set_clock dec_clock]in spent;lia|];rewrite(Yv9 _ _ _ _ W).
pose proof(delta(dec_clock st)w W)as D;rewrite R in D;destruct res as[res|];[destruct res|];try solve[exact pos|contradiction].
exists(Yuv w2n u key);split;[|reflexivity];rewrite(Yv9 _ _ _ _ D),word_sub_w2n;
[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n w);lia]. }
unfold Yuv in B;destruct(FLOOKUP _ _)as[[[w]|fs|nm fs]|];try lia;pose proof(w2n_lt w);lia.
Qed.
Lemma YaIl {F} : @YsN F YaA8(dimword 64).
Proof.
intros s r t M E nt;pose proof(YaA9 s t r M E nt)as B;unfold YaA3,Yuv in B.
destruct(bool_decide(FLOOKUP(locals s)aga=Some(ValWord(n2w 1))));[|lia].
change(dimword 64)with 18446744073709551616 in*;destruct(FLOOKUP(locals s)qhat)as[[[w]|fs|nm fs]|];try lia;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Definition division_prices:=Ya7j|+ (strlit "nlz32",0).
Lemma YaIm {F}: @YLT F division_prices.
Proof.
apply Ya4u;[apply Ya7k|].
apply(Ya4e(strlit "nlz32") [(strlit "x",One)] (Yh guestFn_nlz32)One);
[vm_compute;reflexivity|apply(Ya4r Ya7j Ya7k);reflexivity].
Qed.

Ltac divide_quote:=
lazymatch goal with|- @YsN ?F ?p _=>
let ans:=eval vm_compute in(nested_quote division_prices p)in
lazymatch ans with
|Some ?n=>exact(@Ya7N F division_prices YaIm p n eq_refl)
|None=>lazymatch p with
|Seq _ _=>eapply Ya4c;divide_quote
|If _ _ _=>eapply Ya4q;divide_quote
|Dec _ _ _ _=>apply Ya4d;divide_quote
|DecCall _ _ ?f _ _=>eapply Ya4f;[apply(YaIm f);reflexivity|divide_quote]
|While(Cmp Equal _ _)_=>exact(@YaIl F)
|While(Cmp Lower(Const _) (Var Local ?k)) (Seq(Store _ _)_) =>apply YaIk
|While(Cmp Lower(Const _) (Var Local ?k)) (Seq _ ?rest) =>eapply(Ya7g k rest);[reflexivity|divide_quote]
end end end.
Definition YaIn: { n:N|forall F,@YsN F(Yh guestFn_divmnu)n }.
Proof.
eexists;intro F;cbv[Yh guestFn_divmnu body] ;divide_quote.
Defined.

Definition YaIo:=proj1_sig YaIn.
End Qa1N.

Module Qa1O.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QnN Qdl QU QN QBt QA7 Qa1M QbS Qc2 QbW Qat QT QQ QfG Qnn QaE.
Open Scope N_scope.

Definition YaIp:=match loop_prices YI(Yh guestFn_div64by32)with
|Some(base,rate)=>Some(base+rate*32)|None=>None end.
Definition YaIq f:=if bool_decide(f=strlit "div64by32")then YaIp else None.
Local Opaque Yi.
Lemma YaIr {F} : @Yds F YaIq.
Proof.
intros f args p ret n L Q;unfold YaIq in Q;destruct(bool_decide _)eqn:A in Q;[|discriminate].
apply bool_decide_spec in A;subst.
assert(D:FLOOKUP Yi(strlit "div64by32")=Some([(strlit "hi",One);(strlit "lo",One);(strlit "d",One)],(Yh guestFn_div64by32,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _. assert(P:loop_prices YI(Yh guestFn_div64by32)=Some(15,35))by(vm_compute;reflexivity).
unfold YaIp in Q;rewrite P in Q;injection Q as<-. intros s r t k M E ok W.
change(evaluate(Yh guestFn_div64by32,s)=(r,t))in E.
pose proof(YaEC YI(Yh guestFn_div64by32)15 35 s k P W)as H.
pose proof(Ya7V s(proj1 M))as T;change(clock s<=32+clock(snd(evaluate(Yh guestFn_div64by32,s))))in T.
rewrite E in H,T;cbn[snd]in H,T;nia.
Qed.
End Qa1O.

Module Qa1P.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QnN Qdl QU QN QBt QA7 Qa1M QbS Qc2 QbW Qat QT QQ QfG Qnn QaE.
Open Scope N_scope.

Import asm.
Import Qx3 Qa1N Qa1O QaP Qa0I QbL.
Definition YaIs f:=
if bool_decide(f=strlit "nlz32")then YdJ YaIq(Yh guestFn_nlz32)
else YaIq f.
Lemma YaIt {F} : @Yds F YaIs.
Proof.
intros f args p ret n D P;unfold YaIs in P;destruct(bool_decide _)eqn:A in P;
[|exact(YaIr _ _ _ _ _ D P)].
apply bool_decide_spec in A;subst f.
assert(L:FLOOKUP Yi(strlit "nlz32")=Some([(strlit "x",One)],(Yh guestFn_nlz32,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _. exact(Ye6 _ YaIr _ _ P).
Qed.

Definition YaIu:=dimword 64.
Fixpoint division_loop_extra(depth:nat) (g:exp 64) (p:prog 64) :option N:=
match depth with O=>None|S d=>
option_map(fun b=>(YI(While g p)+b)*YaIu)
(normal_quote_using(division_loop_extra d)YaIs p)end.
Definition YaIv:=
normal_quote_using(division_loop_extra 2)YaIs(Yh guestFn_divmnu).

Lemma YaIw {F} key rest price:framed key rest=true ->
@Ycm F YI(Seq(YwU key)rest)price ->
let p:=While(positive_guard key) (Seq(YwU key)rest)in
@Ycm F YI p(YI p+(YI p+price)*YaIu).
Proof.
intros frame body p s r t k M E ok W.
assert(cap:Yuv w2n s key<=YaIu).
{ unfold Yuv,YaIu;destruct(FLOOKUP _ _)as[[[w]|fs|nm fs]|];try lia;pose proof(w2n_lt w);lia. }
eapply N.le_trans;[|apply N.add_le_mono_l;apply N.mul_le_mono_l;exact cap].
eapply(Ynt YI _ _(fun st j=>mapped st/\ j=Yuv w2n st key)price);
[|exact(conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u[S ->]G nz fuel run good;split.
- intros h H;exact(body(dec_clock st)res u h S run good H).
- destruct(Ya7Z _ _ _ G nz)as(w&input&pos).
rewrite(Yv9 _ _ _ _ input). destruct res as[res|];[destruct res|];try exact pos.
all:pose proof(Ya7e key rest(dec_clock st)u w _ frame input run ltac:(auto))as after;
exists(Yuv w2n u key);split;
[rewrite(Yv9 _ _ _ _ after),word_sub_w2n;
[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n w);lia]
|split;[exact(YQ _ _ _ _ run S)|reflexivity]].
Qed.

Lemma YaIx {F} d g p:
@loop_obligations(division_loop_extra d)F p ->
(forall price,@Ycm F YI p price ->
@Ycm F YI(While g p)
(YI(While g p)+(YI(While g p)+price)*YaIu)) ->
forall extra,division_loop_extra(S d)g p=Some extra ->
@Ycm F YI(While g p) (YI(While g p)+extra).
Proof.
intros loops count extra Q;cbn[division_loop_extra]in Q.
destruct(normal_quote_using _ _ _)as[b|]eqn:B in Q;[|discriminate].
injection Q as<-;apply count;exact(YBe _ _ YaIt _ _ loops B).
Qed.
Lemma YaIy {F} g p b: @YsN F(While g p)b ->
b<=YaIu -> @YsN F(While g p)YaIu.
Proof. intros bound cap s r t M E ok;pose proof(bound s r t M E ok);lia. Qed.
Ltac division_iterations:=
lazymatch goal with|- forall _,_=>intros price cost end;
first[apply YaIw;[reflexivity|assumption]|
eapply YaIj;[assumption|
eapply YaIy;[divide_quote|vm_compute;discriminate||reflexivity]]].
Ltac division_obligations:=
cbn[loop_obligations];repeat split;
match goal with
| |- forall _,division_loop_extra(S _)_ _=_ ->_=>
apply YaIx;[division_obligations|division_iterations]
| |- True=>exact Logic.I
end.
Lemma YaIz {F} :
@loop_obligations(division_loop_extra 2)F(Yh guestFn_divmnu).
Proof. cbv[Yh guestFn_divmnu body];division_obligations. Qed.
Theorem YaJ0 {F} n:YaIv=Some n ->
@Ycm F YI(Yh guestFn_divmnu)n.
Proof. apply YBe;[apply YaIt|apply YaIz]. Qed.
End Qa1P.

Module Qa1Q.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QnN Qdl QU QN QBt QA7 Qa1M QbS Qc2 QbW Qat QT QQ QfG Qnn QaE.
Open Scope N_scope.

Import Qx3 Qg1 Qk2 Qmg Qp8 Qzn Qa1 Qyi Qa0u QD1 Qc7.
Import panProps.

Definition scalar_tail:=match Ya2P with Seq _ p=>p|_=>panLang.Skip end.
Lemma YaJ1 {F} : @YQn F scalar_tail 64.
Proof.
set(i:=strlit "i").
change scalar_tail with(Seq Ya2S
(Dec(strlit "q")One(Const(n2w 0)) (Dec(strlit "r")One(Const(n2w 0))
(Dec i One(Const(n2w 64)) (Seq(While(Ya2N i)
(Seq(YwU i)Ya2T))Ya2U))))).
change 64 with(0+64);apply Ya1h;[exact(Ya1W 32 Ya2S 0 eq_refl)|].
apply Ya1i,Ya1i. intros s C. apply Ya19 with(w:=n2w 64); [reflexivity|].
cbv zeta. set(entry:=set_locals _ s). apply(YPM _ _ entry 64 0).
- exact(Ya2O i Ya2T 0 eq_refl eq_refl entry(n2w 64)
ltac:(unfold Ya,entry;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)).
- intros t _;exact(YDQ Ya2U 0 eq_refl t).
Qed.

Definition YaJ2:=
match YdJ(YaEd(guest_prices 3))Ya2R,loop_prices YI scalar_tail with
|Some a,Some(b,rate)=>Some(1+a+b+rate*64)|_,_=>None end.
Lemma YaJ3 {F} n:YaJ2=Some n -> @Ycm F YI Ya2P n.
Proof.
unfold YaJ2.
destruct(YdJ _ Ya2R)as[a|]eqn:A;[|discriminate].
destruct(loop_prices _ scalar_tail)as[[b rate]|]eqn:B;[|discriminate].
intros[= <-]s r t k M E ok W. change Ya2P with(Seq Ya2R scalar_tail)in E,W.
rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(YaN YI Ya2R s)as[j J].
rewrite<-Ybb,J in W.
assert(env:@Yds F(YaEd(guest_prices 3)))by
(intros f args p sh x L Q st out u h Map Run good Work;exact(YaEj 3 _ _ _ _ _ L Q st h Map Work)).
destruct(evaluate(Ya2R,s))as[[res|]u]eqn:R.
- injection E as<- <-;pose proof(Ye6 _ env _ _ A s _ _ _ M R ok J).
injection W as<-;change(1+j<=1+a+b+rate*64);lia.
- pose proof(Ye6 _ env _ _ A s _ _ _ M R ltac:(discriminate)J).
destruct(YaN YI scalar_tail u)as[h Htail];rewrite<-Ybb,Htail in W.
pose proof(YaEC YI scalar_tail b rate u h B Htail)as bound.
pose proof(YaJ1 u(proj1(YQ _ _ _ _ R M)))as fuel.
change(clock u<=64+clock(snd(evaluate(scalar_tail,u))))in fuel;rewrite E in bound,fuel;cbn[snd]in bound,fuel.
injection W as<-;change(1+(j+h)<=1+a+b+rate*64);nia.
Qed.
Example scalar_work_checked:YaJ2=Some 2297.
Proof. vm_compute;reflexivity. Qed.
End Qa1Q.

Module Qa1R.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import Qa0V Qa1N QA7 Qqb QfG QpB.
Open Scope N_scope.
Definition YaJ4:=Ya9e|+ (strlit "divmnu",YaIo) |+ (strlit "digits_len",dimword 64-1).
Definition YaJ5:=List.map strlit["u256_from_word";"mul64x64";"u256_mul";"u256_is_zero";"u256_add";"u256_mul_full";"trap_with";"u256_lt";"udivmod";"u256_to_digits";"digits_to_u256";"digits_divmod";"u256_divmod";"u256_div"].
Definition YaJ6:=fold_left Ya7O YaJ5 YaJ4.



Import Ast.
Import QT Qeg Qc2.
Import panLang.
Definition YaJ7:=Yh guestFn_taylor_exponential.
Definition YaJ8:=match first_loop YaJ7 with Some(_,p)=>p|None=>panLang.Skip end.
End Qa1R.

Module Qa1S.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa1R.
Definition YaJ9(w:word 64) :=if w2n w=? 0 then 1 else 1+(dimword 64-w2n w).
Lemma YaJA w:0<YaJ9 w.
Proof. unfold YaJ9;destruct(_=?_);lia. Qed.
Lemma YaJB w:w2n w<>0 ->YaJ9(w+n2w 1)%w<YaJ9 w.
Proof.
unfold YaJ9;intros nz;destruct(N.eqb_spec(w2n w)0);[contradiction|].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1.
pose proof(w2n_lt w);destruct(N.eq_dec(w2n w+1) (dimword 64))as[->|diff].
- rewrite N.mod_same by discriminate;cbn[N.eqb];lia.
- rewrite N.mod_small by lia;destruct(N.eqb_spec(w2n w+1)0);lia.
Qed.

 


Definition YaJC:=Cmp Equal(Var Local(strlit "nz")) (Const(n2w 0)):exp 64.
End Qa1S.

Module Q15.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa1R Qa1S.
Definition zw:panSem.v 64:=ValWord(n2w 0).
Definition zero256:panSem.v 64:=panSem.RStruct[zw;zw;zw;zw].
Definition zero512:panSem.v 64:=panSem.RStruct[zw;zw;zw;zw;zw;zw;zw;zw].
Lemma YaJD {F} e(s t:state 64 F)v:
evaluate(panLang.Return e,s)=(Some(panSem.Return v),t) ->eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(_<=?_);[intros[= ->];reflexivity|discriminate]. Qed.
Lemma YaJE {F} g e p(s t:state 64 F)v:
eval s g=Some(ValWord(n2w 1)) ->
evaluate(Seq(If g(panLang.Return e)panLang.Skip)p,s)=(Some(panSem.Return v),t) ->
eval s e=Some v.
Proof.
intros G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true.
rewrite(evaluate_eqn(panLang.Return e));cbn[evaluate_body];destruct(eval s e);[|discriminate].
destruct(_<=?_);[intros[= ->_];reflexivity|discriminate].
Qed.
Lemma YaJF {F} (s t:state 64 F)v:Ya s(strlit "w") (n2w 0) ->
evaluate(Yh guestFn_u256_from_word,s)=(Some(panSem.Return v),t) ->v=zero256.
Proof.
intros W E;apply YaJD in E;cbn[eval extra.OPT_MMAP]in E;rewrite W in E;injection E as<-;reflexivity.
Qed.
Lemma YaJG {F} (s t:state 64 F)v:FLOOKUP(locals s) (strlit "a")=Some zero256 ->
evaluate(Yh guestFn_u256_is_zero,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 1).
Proof.
intros W E;eapply YaJE in E;[injection E as<-;reflexivity|cbn[eval extra.OPT_MMAP];rewrite W;reflexivity].
Qed.
Lemma YaJH {F} (s t:state 64 F)v:FLOOKUP(locals s) (strlit "b")=Some zero256 ->
evaluate(Yh guestFn_u256_divmod,s)=(Some(panSem.Return v),t) ->v=zero512.
Proof.
intros W E;eapply YaJE in E;[injection E as<-;reflexivity|cbn[eval extra.OPT_MMAP];rewrite W;reflexivity].
Qed.

Lemma YaJI {F} name sh f es p(s t:state 64 F)out:
evaluate(DecCall name sh f es p,s)=(Some(panSem.Return out),t) ->
exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs/\
lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val(set_locals(locals s)z))=(Some(panSem.Return out),u).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:U.
intros[= ->_];exists vs,b,ls,rt,v,z,u;repeat split;assumption||reflexivity.
Qed.
Lemma YaJJ:FLOOKUP Yi(strlit "u256_divmod")=
Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],
(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Lemma YaJK {F} (s t:state 64 F)v:code s=Yi ->
FLOOKUP(locals s) (strlit "b")=Some zero256 ->
evaluate(Yh guestFn_u256_div,s)=(Some(panSem.Return v),t) ->v=zero256.
Proof.
intros C W E;destruct(YaJI _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&args&L&calc&ret).
cbn[extra.OPT_MMAP eval]in args;rewrite W in args.
destruct(FLOOKUP(locals s) (strlit "a"))as[a|];[|discriminate];injection args as<-.
unfold lookup_code in L;rewrite C,YaJJ in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
apply YaJH in calc;[subst val|change(FLOOKUP(FEMPTY|+ (strlit "a",a) |+ (strlit "b",zero256)) (strlit "b")=Some zero256);rewrite FLOOKUP_UPDATE;reflexivity].
apply YaJD in ret;cbn[eval extra.OPT_MMAP set_var set_locals locals]in ret;rewrite FLOOKUP_UPDATE in ret;injection ret as<-;reflexivity.
Qed.
End Q15.

Module Qa1T.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ.
Definition zero128:panSem.v 64:=panSem.RStruct[zw;zw].
Lemma YaJL {F} dst op es p(s t:state 64 F)out:
evaluate(Seq(Primitive dst op es)p,s)=(Some(panSem.Return out),t) ->
exists vs v,extra.OPT_MMAP(eval s)es=Some vs/\ pan_primop op vs=Some v/\ evaluate(p,set_var dst v s)=(Some(panSem.Return out),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Primitive _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate];destruct(pan_primop _ _)as[v|]eqn:P;[|discriminate].
destruct(is_valid_value _ _ _ _);[intro E;exists vs,v;repeat split;assumption||reflexivity|discriminate].
Qed.
Lemma YaJM(w:word 64) : (n2w 0*w)%w=n2w 0.
Proof. exact(proj1(WORD_MULT_CLAUSES w w)). Qed.
Lemma YaJN {F} (s t:state 64 F)b v:
Ya s(strlit "a") (n2w 0) ->Ya s(strlit "b")b ->
evaluate(Yh guestFn_mul64x64,s)=(Some(panSem.Return v),t) ->v=zero128.
Proof.
intros A B E;unfold Yh in E;cbn[guestFn_mul64x64 body]in E;unfold Ya in A,B.
Ltac YaJO H A B:=
cbn[eval extra.OPT_MMAP set_var set_locals locals]in H;
repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context[if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y)in first[change q with x in H|change q with y in H]end;
rewrite ?A,?B in H.
repeat lazymatch type of E with
|evaluate(Dec _ _ _ _,_)=_=>
let D:=fresh "D" in let v':=fresh "v" in let u:=fresh "u" in
destruct(returned_decl _ _ _ _ _ _ _ E)as(v' &u&D&E' &_);clear E;rename E' into E;
YaJO D A B;injection D as<-
|evaluate(Seq(Primitive _ _ _)_,_)=_=>
let D:=fresh "D" in let vs:=fresh "vs" in let v':=fresh "v" in
destruct(YaJL _ _ _ _ _ _ _ E)as(vs&v' &D&P&E');clear E;rename E' into E;
YaJO D A B;injection D as<-;injection P as<-
end.
apply YaJD in E;YaJO E A B;injection E as<-.
change((n2w 0:word 64) >>> (32 mod dimword 64))%w with(n2w 0:word 64).
repeat rewrite YaJM;reflexivity.
Qed.

Definition word256(w:word 64) :panSem.v 64:=panSem.RStruct[ValWord w;zw;zw;zw].
Lemma YaJP:FLOOKUP Yi(strlit "mul64x64")=
Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_mul64x64,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
End Qa1T.

Module Qa1U.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 Qa1T QaZ.
Local Opaque Yi.
Lemma YaJQ {F} (s t:state 64 F)v:
evaluate(Yh guestFn_mul64x64,s)=(Some(panSem.Return v),t) ->exists w,Ya s(strlit "b")w.
Proof.
intros E;unfold Yh in E;cbn[guestFn_mul64x64 body]in E.
do 2(destruct(returned_decl _ _ _ _ _ _ _ E)as(? & ? &L&E' &_);clear E;rename E' into E;try clear L).
destruct(returned_decl _ _ _ _ _ _ _ E)as(z&u&D&_).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in D;rewrite !FLOOKUP_UPDATE in D.
destruct(FLOOKUP(locals s) (strlit "b"))as[[[w]|fs|nm fs]|]eqn:W;try discriminate;exists w;exact W.
Qed.
Lemma YaJR {F} (s t:state 64 F)pc ls sh b v:
lookup_code Yi(strlit "mul64x64") [zw;b]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->v=zero128.
Proof.
intros L E;unfold lookup_code in L;rewrite YaJP in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
destruct(YaJQ _ _ _ E)as[w W];eapply YaJN;[|exact W|exact E].
unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "a",zw) |+ (strlit "b",b)) (strlit "a")=Some zw);
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma YaJS {F} dst sh a b p(s t:state 64 F)out:
code s=Yi ->eval s a=Some zw ->
evaluate(DecCall dst sh(strlit "mul64x64") [a;b]p,s)=(Some(panSem.Return out),t) ->
exists z u:state 64 F,code z=Yi/\ evaluate(p,set_var dst zero128(set_locals(locals s)z))=(Some(panSem.Return out),u).
Proof.
intros C A E;destruct(YaJI _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&u&args&L&calc&R).
cbn[extra.OPT_MMAP]in args;rewrite A in args;destruct(eval s b);[injection args as<-|discriminate].
rewrite C in L;pose proof(YaJR(dec_clock s)z _ _ _ _ _ L calc)as ->.
exists z,u;split;[rewrite(evaluate_code_invariant _ _ _ _ calc);exact C|exact R].
Qed.
Lemma YaJT {F} dst e p(s t:state 64 F)out:
evaluate(Seq(Assign Local dst e)p,s)=(Some(panSem.Return out),t) ->
exists v,eval s e=Some v/\ evaluate(p,set_var dst v s)=(Some(panSem.Return out),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Assign _ _ _));cbn[evaluate_body];destruct(eval s e);[|discriminate].
destruct(is_valid_value _ _ _ _);[eauto|discriminate].
Qed.
Definition YaJU:=match Yh guestFn_u256_mul with
|Seq(If _ fast _)slow=>(fast,slow)|_=>(panLang.Skip,panLang.Skip)end.
Definition YaJV {F} (s:state 64 F)e:=forall v,eval s e=Some v ->v=zw.
Lemma YaJW {F} (s:state 64 F)a b:eval s a=Some zw ->YaJV s(Panop Mul[a;b]).
Proof. unfold YaJV;intros A v;cbn[eval extra.OPT_MMAP];rewrite A;destruct(eval s b)as[[[w]|fs|nm fs]|];try discriminate.
change(Some(ValWord(n2w 0*w)%w)=Some v ->v=zw);rewrite YaJM;intros[= <-];reflexivity.
Qed.
Lemma YaJX {F} (s:state 64 F)a b c d e f g h:
YaJV s a ->YaJV s b ->YaJV s c ->YaJV s d ->YaJV s e ->YaJV s f ->YaJV s g ->YaJV s h ->YaJV s(Op Add[a;b;c;d;e;f;g;h]).
Proof.
intros A B C D E Fz G H v;cbn[eval extra.OPT_MMAP].
destruct(eval s a)as[x|]eqn:L;[pose proof(A x L)as ->;clear L|discriminate].
destruct(eval s b)as[x|]eqn:L;[pose proof(B x L)as ->;clear L|discriminate].
destruct(eval s c)as[x|]eqn:L;[pose proof(C x L)as ->;clear L|discriminate].
destruct(eval s d)as[x|]eqn:L;[pose proof(D x L)as ->;clear L|discriminate].
destruct(eval s e)as[x|]eqn:L;[pose proof(E x L)as ->;clear L|discriminate].
destruct(eval s f)as[x|]eqn:L;[pose proof(Fz x L)as ->;clear L|discriminate].
destruct(eval s g)as[x|]eqn:L;[pose proof(G x L)as ->;clear L|discriminate].
destruct(eval s h)as[x|]eqn:L;[pose proof(H x L)as ->;clear L|discriminate].
intros[= <-];reflexivity.
Qed.
Lemma YaJY {F} (s t:state 64 F)v(fast:bool) :
code s=Yi ->FLOOKUP(locals s) (strlit "a")=Some zero256 ->
evaluate((if fast then fst YaJU else snd YaJU),s)=(Some(panSem.Return v),t) ->v=zero256.
Proof.
intros C A E;destruct fast;cbn[YaJU Yh guestFn_u256_mul body fst snd]in E.
Ltac local_rhs H:=
cbn[eval extra.OPT_MMAP set_var set_locals locals]in H;
repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context[if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y)in first[change q with x in H|change q with y in H]end.
Ltac known_zero A:=
cbn[eval set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;
repeat match goal with|- context[if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y)in first[change q with x|change q with y]end;rewrite A;reflexivity.
all:repeat lazymatch type of E with
|evaluate(DecCall _ _ _[?a;_]_,?st)=_=>
let AZ:=fresh "AZ" in assert(AZ:eval st a=Some zw)by(known_zero A);
let z:=fresh "z" in let u:=fresh "u" in let Cz:=fresh "Cz" in
destruct(YaJS _ _ _ _ _ st _ _ ltac:(cbn[set_var set_locals code];assumption)AZ E)as(z&u&Cz&E');clear E AZ;rename E' into E
|evaluate(Dec _ _(Op Add[_;_;_;_;_;_;_;_])_,?st)=_=>
destruct(returned_decl _ _ _ _ _ _ _ E)as(v' & ? &D&E' &_);clear E;rename E' into E;
assert(Z:v'=zw)by(eapply YaJX;[| | | | | | | |exact D];
first[apply YaJW;known_zero A|intros value H;local_rhs H;injection H as<-;reflexivity]);subst v'
|evaluate(Dec _ _ _ _,_)=_=>
destruct(returned_decl _ _ _ _ _ _ _ E)as(? & ? &D&E' &_);clear E;rename E' into E;local_rhs D;try(change(Some zw=Some _)in D);injection D as<-
|evaluate(Seq(Assign _ _ _)_,_)=_=>
destruct(YaJT _ _ _ _ _ _ E)as(? &D&E');clear E;rename E' into E;local_rhs D;injection D as<-
|evaluate(Seq(Primitive _ _ _)_,_)=_=>
destruct(YaJL _ _ _ _ _ _ _ E)as(? & ? &D&P&E');clear E;rename E' into E;local_rhs D;injection D as<-;try(change(Some zero128=Some _)in P);injection P as<-
end.
all:apply YaJD in E;local_rhs E;injection E as<-;reflexivity.
Qed.

Lemma YaJZ {F} g a b(s t:state 64 F)v:
(forall u,evaluate(a,s)<>(None,u)) ->
evaluate(Seq(If g a panLang.Skip)b,s)=(Some(panSem.Return v),t) ->
evaluate(a,s)=(Some(panSem.Return v),t) \/evaluate(b,s)=(Some(panSem.Return v),t).
Proof.
intros nofall;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body].
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate;destruct(negb _).
- destruct(evaluate(a,s))as[[r|]u]eqn:R;[intros[= -> ->];auto|exfalso;exact(nofall _ eq_refl)].
- rewrite(evaluate_eqn panLang.Skip);auto.
Qed.
Lemma YaJa {F} (s t:state 64 F)v:
code s=Yi ->FLOOKUP(locals s) (strlit "a")=Some zero256 ->
evaluate(Yh guestFn_u256_mul,s)=(Some(panSem.Return v),t) ->v=zero256.
Proof.
intros C A E;eapply YaJZ in E;[destruct E as[U|U];[exact(YaJY s t v true C A U)|exact(YaJY s t v false C A U)]|].
intros u U;destruct(Yhk _ _ _ _ _ _ _ U)as(vs&pc&ls&sh&value&z&q&args&L&calc&R&_).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;match type of R with context[eval ?st ?expr]=>destruct(eval st expr)end;[match type of R with context[if ?c then _ else _]=>destruct c end|];discriminate.
Qed.
End Qa1U.

Module Qfu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa1T Q15 Qa1S Qa1R Qa1U.
Definition YaJb {F} name args value:=forall pc ls sh(s t:state 64 F)v,
code s=Yi ->lookup_code Yi name args=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->v=value.
Lemma YaJc:FLOOKUP Yi(strlit "u256_from_word")=
Some([(strlit "w",One)],(Yh guestFn_u256_from_word,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YaJd:FLOOKUP Yi(strlit "u256_is_zero")=
Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YaJe:= [(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])].
Lemma YaJf:FLOOKUP Yi(strlit "u256_mul")=Some(YaJe,(Yh guestFn_u256_mul,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YaJg:FLOOKUP Yi(strlit "u256_div")=Some(YaJe,(Yh guestFn_u256_div,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Ltac guest_entry L tab:=
unfold lookup_code in L;rewrite tab in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
Lemma YaJh {F} : @YaJb F(strlit "u256_from_word") [zw]zero256.
Proof.
intros pc ls sh s t v C L E;guest_entry L YaJc;eapply YaJF;[|exact E]. unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "w",zw)) (strlit "w")=Some zw);rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YaJi {F} : @YaJb F(strlit "u256_is_zero") [zero256] (ValWord(n2w 1)).
Proof.
intros pc ls sh s t v C L E;guest_entry L YaJd;eapply YaJG;[|exact E].
change(FLOOKUP(FEMPTY|+ (strlit "a",zero256)) (strlit "a")=Some zero256);rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YaJj {F} b: @YaJb F(strlit "u256_mul") [zero256;b]zero256.
Proof.
intros pc ls sh s t v C L E;guest_entry L YaJf;eapply YaJa;[| |exact E];[exact C|].
change(FLOOKUP(FEMPTY|+ (strlit "a",zero256) |+ (strlit "b",b)) (strlit "a")=Some zero256);rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YaJk {F} a: @YaJb F(strlit "u256_div") [a;zero256]zero256.
Proof.
intros pc ls sh s t v C L E;guest_entry L YaJg;eapply YaJK;[| |exact E];[exact C|].
change(FLOOKUP(FEMPTY|+ (strlit "a",a) |+ (strlit "b",zero256)) (strlit "b")=Some zero256);rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yq6 {F} dst f args(s t:state 64 F) :
evaluate(Call(Some(Some(Local,dst),None))f args,s)=(None,t) ->
exists vs pc ls sh val u,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(pc,(ls,sh)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) /\ t=set_var dst val(set_locals(locals s)u).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(pc,_))as[[res|]u]eqn:U;[destruct res|];try discriminate.
destruct(negb _);[discriminate|];destruct(is_valid_value _ _ _ _);[intros[= <-];exists vs,pc,ls,sh,v,u;repeat split;assumption||reflexivity|discriminate].
Qed.
End Qfu.

Module Qa1V.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qfu Q15 Qa1T Qa1U Qa1S Qa1R.
Local Opaque Yi.
Ltac clean_slots H:=
cbn[extra.OPT_MMAP eval set_var set_locals locals YcQ]in H;
repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context[if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y)in first[change q with x in H|change q with y in H]end.
Lemma YaJl {F} p(s t:state 64 F)key:evaluate(p,s)=(None,t) ->framed key p=true ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof. intros E H;exact(Ybk _ _ H s t None E Logic.I). Qed.
Lemma YaJm {F} (s t:state 64 F) :mapped s ->Ya s(strlit "i") (n2w 0) ->
evaluate(YaJ8,s)=(None,t) ->eval t YaJC=Some zw.
Proof.
intros M I E;cbv[YaJ8 YaJ7 first_loop Yh guestFn_taylor_exponential body]in E.
destruct(Ya4 _ _ _ _ E)as(s1&call_out&tail).
assert(I1:Ya s1(strlit "i") (n2w 0))by
(unfold Ya;rewrite(YaJl _ s s1(strlit "i")call_out eq_refl);exact I).
destruct(Yhk _ _ _ _ _ _ _ tail)as(vs&pc&ls&sh&val&z&u&args&L&calc&R& ->).
set(prod:=set_var _ _ _)in R.
assert(Ip:Ya prod(strlit "i") (n2w 0))by
(unfold Ya,prod;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I1).
assert(Cp:code prod=Yi)by(unfold prod;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ calc);cbn[dec_clock set_locals set_clock code];rewrite(evaluate_code_invariant _ _ _ _ call_out);exact(proj1 M)).
destruct(Ya4 _ _ _ _ R)as(s2&guard&rest).
assert(I2:Ya s2(strlit "i") (n2w 0))by(unfold Ya;rewrite(YaJl _ prod s2(strlit "i")guard eq_refl);exact Ip).
assert(C2:code s2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ guard);exact Cp).
destruct(YdU _ _ _ _ _ _ rest)as(pv&u2&P&D& ->).
set(st:=set_var _ _ _)in D.
destruct(Yhk _ _ _ _ _ _ _ D)as(va&pc2&ls2&sh2&di&z2&u3&vaeq&L2&calc2&tail2& ->).
unfold st in vaeq;clean_slots vaeq;rewrite I2 in vaeq;injection vaeq as<-.
assert(Cst:code st=Yi)by exact C2;rewrite Cst in L2.
pose proof(@YaJh F _ _ _(dec_clock st)z2 di Cst L2 calc2)as ->.
set(d:=set_var _ _ _)in tail2.
assert(Dcode:code d=Yi)by(unfold d;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ calc2);exact Cst).
destruct(Ya4 _ _ _ _ tail2)as(s3&mul&tail3).
destruct(Yq6 _ _ _ _ _ mul)as(xs&pc3&ls3&sh3&vd&z3&xsE&L3&calc3& ->).
unfold d in xsE;clean_slots xsE;destruct(FLOOKUP(locals st) (strlit "den"));[injection xsE as<-|discriminate].
rewrite Dcode in L3;pose proof(@YaJj F _ _ _ _(dec_clock d)z3 _ Dcode L3 calc3)as ->.
set(den:=set_var _ _ _)in tail3.
assert(Cden:code den=Yi)by(unfold den;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ calc3);exact Dcode).
destruct(Ya4 _ _ _ _ tail3)as(s4&div&tail4).
destruct(Yq6 _ _ _ _ _ div)as(ys&pc4&ls4&sh4&acc&z4&ysE&L4&calc4& ->).
unfold den in ysE;clean_slots ysE;destruct(FLOOKUP(locals d) (strlit "p"));[injection ysE as<-|discriminate].
rewrite Cden in L4;pose proof(@YaJk F _ _ _ _(dec_clock den)z4 _ Cden L4 calc4)as ->.
set(ac:=set_var _ _ _)in tail4.
assert(Cac:code ac=Yi)by(unfold ac;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ calc4);exact Cden).
destruct(Ya4 _ _ _ _ tail4)as(s5&incremented&test).
assert(Acc:FLOOKUP(locals s5) (strlit "acc")=Some zero256).
{ rewrite(YaJl _ ac s5(strlit "acc")incremented eq_refl);unfold ac;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(C5:code s5=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ incremented);exact Cac).
destruct(Yq6 _ _ _ _ _ test)as(zs&pc5&ls5&sh5&nz&z5&zsE&L5&calc5& ->).
clean_slots zsE;rewrite Acc in zsE;injection zsE as<-;rewrite C5 in L5;pose proof(@YaJi F _ _ _(dec_clock s5)z5 _ C5 L5 calc5)as ->.
cbn[YaJC YcQ eval set_var set_locals locals];repeat rewrite FLOOKUP_pan_res_var_thm;rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa1V.

Module Qa1W.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qfu Q15 Qa1T Qa1U Qa1S Qa1R.

Import Qi0 Qa1V QbL QbW QaE Qat QbS.
Local Opaque Yi.
Lemma YaJn {F} (s t:state 64 F) :
evaluate(YaJ8,s)=(None,t) ->exists w,Ya t(strlit "i")w.
Proof.
intro E;cbv[YaJ8 YaJ7 first_loop Yh guestFn_taylor_exponential body]in E.
destruct(Ya4 _ _ _ _ E)as(s1&first&tail).
destruct(Yhk _ _ _ _ _ _ _ tail)as(vs&pc&ls&sh&val&z&u&args&L&calc&R& ->).
destruct(Ya4 _ _ _ _ R)as(s2&guard&rest).
destruct(YdU _ _ _ _ _ _ rest)as(pv&u2&P&D& ->).
destruct(Yhk _ _ _ _ _ _ _ D)as(va&pc2&ls2&sh2&di&z2&u3&vaeq&L2&calc2&tail2& ->).
destruct(Ya4 _ _ _ _ tail2)as(s3&mul&tail3).
destruct(Ya4 _ _ _ _ tail3)as(s4&div&tail4).
destruct(Ya4 _ _ _ _ tail4)as(s5&inc&test).
destruct(YcX _ _ _ _ inc)as(v&valof& ->).
cbn[eval extra.OPT_MMAP]in valof.
destruct(FLOOKUP(locals s4) (strlit "i"))as[[[w]|fs|nm fs]|]eqn:I;try discriminate valof.
injection valof as<-.
unfold Ya;cbn[YcQ locals set_var set_locals];repeat rewrite FLOOKUP_pan_res_var_thm.
rewrite(YaJl _ _ _(strlit "i")test eq_refl);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.

Lemma YaJo w:YaJ9 w<=dimword 64.
Proof. unfold YaJ9;destruct(N.eqb_spec(w2n w)0);change(dimword 64)with 18446744073709551616;lia. Qed.

Definition YaJp callee(_:exp 64) (_:prog 64) :=
option_map(fun n=>(YI(While YaJC YaJ8)+n)*(1+dimword 64))
(YdJ callee YaJ8).
Lemma YaJq {F} price: @Ycm F YI YaJ8 price ->
let p:=While YaJC YaJ8 in
@Ycm F YI p(YI p+(YI p+price)*(1+dimword 64)).
Proof.
intros paid p s r t k M E ok W.
set(inv:=fun(st:state 64 F)j=>mapped st/\
(j=1+dimword 64 \/ (j=0/\ eval st YaJC=Some(ValWord(n2w 0))) \/
exists w,Ya st(strlit "i")w/\ j=YaJ9 w)).
eapply(Ynt YI YaJC YaJ8 inv price);
[|exact(conj M(or_introl eq_refl))|exact E|exact ok|exact W].
intros st j v res u[Map rank]G nz fuel run good;split.
- intros h H;exact(paid(dec_clock st)res u h Map run good H).
- destruct rank as[->|[[->off]|[x[X ->]]]].
+destruct res as[res|];[destruct res|];try solve[change(0<1+dimword 64);lia].
*exfalso;exact(YEd YaJ8 eq_refl _ _ run).
*destruct(YaJn _ _ run)as(w&V);exists(YaJ9 w);split;
[pose proof(YaJo w);lia|split;[exact(YQ _ _ _ _ run Map)|right;right;eauto]].
+rewrite off in G;injection G as<-;contradiction.
+pose proof(YhS(strlit "i")YaJ8 1 eq_refl(dec_clock st)x X)as step;rewrite run in step.
destruct res as[res|];[destruct res|];try solve[apply YaJA|contradiction].
destruct(N.eqb_spec(w2n x)0)as[z|pos].
*assert(x=n2w 0)by(apply word_eq_w2n;exact z);subst x.
exists 0;split;[apply YaJA|split;[exact(YQ _ _ _ _ run Map)|right;left;split;[reflexivity|exact(YaJm(dec_clock st)u Map X run)]]].
*exists(YaJ9(x+n2w 1)%w);split;[apply YaJB,pos|split;[exact(YQ _ _ _ _ run Map)|right;right;eauto]].
Qed.
Lemma YaJr {F} callee: @Yds F callee ->
@loop_obligations(YaJp callee)F YaJ7.
Proof.
intros env;cbn[YaJ7 Yh guestFn_taylor_exponential body loop_obligations];repeat split.
intros extra P;unfold YaJp in P;destruct(YdJ callee YaJ8)as[price|]eqn:Q in P;[|discriminate].
injection P as<-;exact(YaJq price(Ye6 _ env _ _ Q)).
Qed.
End Qa1W.

Module Qa1X.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qa1 QFQ Qit Qa0 QbW QaE Qat QQ QbS Qa0u.
Open Scope N_scope.

Definition YaJs:=4754648284998636942772.
Example hash_iteration_checked:
YdJ(YaEd(guest_prices 3))hash_step=Some YaJs.
Proof. vm_compute;reflexivity. Qed.

Lemma YaJt {F} : @Ycm F YI hash_step YaJs.
Proof.
eapply Ye6;[|exact hash_iteration_checked].
intros f args p sh n L Q s r t k M E ok W.
exact(YaEj 3 _ _ _ _ _ L Q s k M W).
Qed.

Definition YaJu(_:exp 64) (_:prog 64) :=
Some((YI YY7+YaJs)*Yjo 136).
Lemma YaJv {F} :
@Ycm F YI YY7
(YI YY7+(YI YY7+YaJs)*Yjo 136).
Proof.
intros s r t k M E ok W.
assert(cap:1+Ya61 s<=Yjo 136).
{ unfold Yjo;apply N.add_le_mono_l. unfold Ya61.
destruct(eval s YFh)as[[[w]|fs|nm fs]|];try lia;unfold Ywk;apply N.Div0.div_le_mono;lia. }
eapply N.le_trans;[|apply N.add_le_mono_l;apply N.mul_le_mono_l;exact cap].
unfold YY7;fold hash_step.
eapply(Ynt YI _ hash_step(fun st j=>mapped st/\ j=1+Ya61 st)YaJs);
[|exact(conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u[S ->]G NZ Pos run good;split.
- intros h H. exact(YaJt(dec_clock st)res u h S run good H).
- destruct res as[res|];[destruct res|];try lia.
+exfalso;exact(Ya3x hash_step eq_refl _ _ run).
+exists(1+Ya61 u);split.
*pose proof(Ya63(dec_clock st)u S run)as P.
change(Ya61(dec_clock st))with(Ya61 st)in P;lia.
*split;[exact(YQ _ _ _ _ run S)|reflexivity].
Qed.
Lemma YaJw {F} : @loop_obligations YaJu F Yur.
Proof.
cbn[Yur Yh guestFn_keccak256 body loop_obligations];repeat split;
intros extra H;injection H as<-;exact YaJv.
Qed.
End Qa1X.

Module QcV.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qbm Qy7 QD1 Qat QaE Qc2 QN QQ QU.
Open Scope N_scope.
Import QZP QT QbS Qnn Q4g Q2U QfG QbW Qa0u.

Definition YaJx p ticks:=match loop_prices YI p with
|Some(base,rate)=>Some(base+rate*ticks) |None=>None end.
Lemma YaJy {F} p ticks n:YaJx p ticks=Some n ->
@YsN F p ticks -> @Ycm F YI p n.
Proof.
unfold YaJx;destruct(loop_prices _ p)as[[base rate]|]eqn:P;[|discriminate].
intros[= <-]bound s r t k M E ok W.
pose proof(YaEC _ _ _ _ s k P W)as K;rewrite E in K;cbn[snd]in K.
pose proof(bound _ _ _ M E ok);nia.
Qed.

Definition YaJz f:=
if bool_decide(f=strlit "htab_find_leaf")then YaJx(Yh guestFn_htab_find_leaf)Ya5k else
if bool_decide(f=strlit "htab_first_diff")then YaJx(Yh guestFn_htab_first_diff)Ya5P else
if bool_decide(f=strlit "memeq")then YaJx memeq 39853227350 else YaEa f.
Local Opaque Yi guest_prices.
Lemma YaK0 {F} : @Yds F YaJz.
Proof.
intros name args p ret n L Q;unfold YaJz in Q. destruct(bool_decide _)eqn:A in Q.
- apply bool_decide_spec in A;subst.
assert(decl:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))
by(vm_compute;reflexivity).
rewrite decl in L;injection L as _<- _. exact(YaJy _ _ _ Q leaf_budget).
- destruct(bool_decide _)eqn:A' in Q.
+apply bool_decide_spec in A';subst.
assert(decl:FLOOKUP Yi(strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(Yh guestFn_htab_first_diff,One)))
by(vm_compute;reflexivity).
rewrite decl in L;injection L as _<- _. apply(YaJy _ _ _ Q),Ya4P,Ya5R.
+destruct(bool_decide _)eqn:Eq in Q.
*apply bool_decide_spec in Eq;subst;rewrite Ya58 in L;injection L as _<- _.
apply(YaJy _ _ _ Q),Ya4P;exact(Ya56 _ _ memeq_checks Ya57).
*intros s r t k M _ _ W;exact(YaEb _ _ _ _ _ L Q s k M W).
Qed.

Import Qa1P Qa1Q Qx3 QA7.
Definition YaK1 f:=
if bool_decide(f=strlit "udivmod")then Some 2297 else
if bool_decide(f=strlit "divmnu")then YaIv else
if bool_decide(f=strlit "digits_len")then YaJx(Yh guestFn_digits_len) (dimword 64-1)
else YaJz f.
Lemma YaK2 {F} : @Yds F YaK1.
Proof.
intros f args p ret n D Q;unfold YaK1 in Q.
destruct(bool_decide(f=strlit "udivmod"))eqn:U in Q.
{ apply bool_decide_spec in U;subst f;rewrite Ya2W in D;injection D as _<- _;injection Q as<-.
exact(YaJ3 _ scalar_work_checked). }
destruct(bool_decide(f=strlit "divmnu"))eqn:A in Q.
- apply bool_decide_spec in A;subst f.
assert(L:FLOOKUP Yi(strlit "divmnu")=Some
([(strlit "q",One);(strlit "r",One);(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One)],(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _. exact(YaJ0 _ Q).
- destruct(bool_decide(f=strlit "digits_len"))eqn:B in Q;[|exact(YaK0 _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f.
assert(L:FLOOKUP Yi(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_digits_len,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _. apply(YaJy _ _ _ Q).
eapply(Ya7c[ValWord(n2w 0);ValWord(n2w 0)]).
unfold lookup_code;rewrite L.
match goal with|- context[bool_decide ?P] =>assert(B0:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B0 end.
reflexivity.
Qed.

Definition YaX(m:Yox)f:=
match FLOOKUP m f with Some n=>Some n|None=>YaK1 f end.
Import QA6 Qa0B.
Definition YaK3(_:exp 64) (_:prog 64) :=Some(46*Ya6N).
Lemma YaK4 {F} : @loop_obligations YaK3 F(Yh guestFn_htab_set).
Proof.
cbn[Yh guestFn_htab_set body loop_obligations];repeat split;intros extra H;injection H as<-.
change(@Ycm F YI Yr2(4+46*Ya6N)).
intros s r t k M E ok W.
destruct(Ya6P s r t M E ok)as(j&run&bound).
pose proof(YaDS _ _ _ _ _ run)as exact_work.
change(source_work YI Yr2 s=Some j)in exact_work;congruence|| (assert(k=j)by congruence;lia).
Qed.
Import Qa1W Qa1R Qa1X QFQ Qa1.
Definition named_quote f callee p:=
if bool_decide(f=strlit "taylor_exponential")then normal_quote_using(YaJp callee)callee p else
if bool_decide(f=strlit "htab_set")then normal_quote_using YaK3 callee p else
if bool_decide(f=strlit "keccak256")then normal_quote_using YaJu callee p else YdJ callee p.
Lemma YaK5 {F} f args p ret callee n: @Yds F callee ->
FLOOKUP Yi f=Some(args,(p,ret)) ->named_quote f callee p=Some n ->
@Ycm F YI p n.
Proof.
intros S L;unfold named_quote;destruct(bool_decide(f=strlit "taylor_exponential"))eqn:T.
{ apply bool_decide_spec in T;subst f.
assert(D:FLOOKUP Yi(strlit "taylor_exponential")=Some([(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)],(YaJ7,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _. apply YBe;[exact S|apply YaJr,S]. }
destruct(bool_decide(f=strlit "htab_set"))eqn:C.
2: { destruct(bool_decide(f=strlit "keccak256"))eqn:H;[|apply Ye6,S].
apply bool_decide_spec in H;subst;rewrite Ya67 in L;injection L as _<- _.
apply YBe;[exact S|apply YaJw]. }
apply bool_decide_spec in C;subst;rewrite(proj1(proj2 database_declarations))in L;injection L as _<- _.
apply YBe;[exact S|apply YaK4].
Qed.
Definition YaK6 m f:=
match YaX m f with Some _=>m|None=>
match FLOOKUP Yi f with Some(_, (p,_))=>
match named_quote f(YaX m)p with Some n=>m|+ (f,n)|None=>m end
|None=>m end end.
Definition YaK7 m(ds:list(decl 64)) :=List.fold_left(fun a d=>match d with
|Function f=>YaK6 a(name f)|_=>a end)ds m.
Fixpoint normal_prices(n:nat) :=match n with O=>guest_prices 3|S d=>YaK7(normal_prices d)guestAst end.
Lemma YaK8 {F} m f:
@Yds F(YaX m) -> @Yds F(YaX(YaK6 m f)).
Proof.
intro S. unfold YaK6;destruct(YaX m f);[exact S|].
destruct(FLOOKUP Yi f)as[[args[p ret]]|]eqn:L;[|exact S].
destruct(named_quote f(YaX m)p)as[n|]eqn:Q;[|exact S].
intros name params q sh price found P;unfold YaX in P;rewrite FLOOKUP_UPDATE in P.
destruct(decide _)as[same|diff];[subst name;rewrite L in found;injection found as _<- _;injection P as<-;exact(YaK5 _ _ _ _ _ _ S L Q)|exact(S _ _ _ _ _ found P)].
Qed.
Lemma YaK9 {F} d: @Yds F(YaX(normal_prices d)).
Proof.
induction d.
- intros name args p ret n L Q;unfold YaX in Q;cbn[normal_prices]in Q.
destruct(FLOOKUP(guest_prices 3)name)as[price|]eqn:A in Q;[|exact(YaK2 _ _ _ _ _ L Q)].
injection Q as<-. intros s r t k M _ _ W.
apply(YaEj 3 _ _ _ _ _ L)with(s:=s);[unfold YaEd;rewrite A;reflexivity|exact M|exact W].
-
assert(pass:forall ds m,@Yds F(YaX m)->@Yds F(YaX(YaK7 m ds))).
{ induction ds as[|decl ds IH];intros m S;[exact S|apply IH;destruct decl;try exact S;apply YaK8,S]. }
apply pass,IHd.
Qed.

Definition YaKA m op:=
match Ygc(n2w op)dispatcher with Some(j,Some p)=>YjB j(YdJ(YaX m)p)|_=>None end.





Definition YaKB:list nat:=
[49;59;60;63;71;84;85;240;241;242;244;245;250;255]%nat.
Definition YaKC:=130668428897640370113433071407011505053101.
Definition YaKD(op:N) :=
if op=?74 then 803469022129495138740445509528334983873955396634265171994966 else YaKC.
End QcV.

Module QoW.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QO8 Qat QkJ Qa1L QcV Qa0u Qc2 QN QbS QbW QfG QpB Qa0W Qay Qa0F QpD Qa0J QoZ Qa0C.
Import string.
Open Scope N_scope.

Fixpoint shape_argument(sh:shape) :panSem.v 64:=
match sh with One=>ValWord(n2w 0) |Comb fields=>panSem.RStruct(List.map shape_argument fields)
|Named name=>panSem.NStruct name[]end.


Lemma YaKE sh:shape_of(shape_argument sh)=sh.
Proof.
revert sh;fix IH 1;intros[|fields|name];try reflexivity.
cbn[shape_of shape_argument];f_equal;induction fields as[|h tl tail];[reflexivity|].
cbn[List.map MAP];rewrite IH,tail;reflexivity.
Qed.
Definition YaKF:Yox:=
FEMPTY|+ (strlit "key_to_nibbles",Ya9j) |+ (strlit "rlp_be_len",8)
|+ (strlit "rlp_put_be",dimword 64-1)
|+ (strlit "nibble_list_to_compact",YaDk).
Lemma YaKG {F} : @YLT F YaKF.
Proof.
unfold YaKF;repeat apply Ya4u.
- intros f n L;discriminate L.
- apply Ya9k.
- apply(@Ya6r F(strlit "rlp_be_len")8);reflexivity.
- apply(@Ya6r F(strlit "rlp_put_be") (dimword 64-1));reflexivity.
- apply YaDl.
Qed.
Local Opaque YaIh Yi YaKF.
Definition YaKH f(args:list(mlstring*shape))callee p:=
match FLOOKUP YaKF f with Some ticks=>
if ALL_DISTINCT(List.map fst args)then YaIh callee p ticks else None|None=>None end.
Lemma YaKI {F} f args p ret callee n:
@Yds F callee ->FLOOKUP Yi f=Some(args,(p,ret)) ->
YaKH f args callee p=Some n -> @Ycm F YI p n.
Proof.
intros env D;unfold YaKH.
destruct(FLOOKUP YaKF f)as[ticks|]eqn:T;[|discriminate].
destruct(ALL_DISTINCT _)eqn:distinct;[|discriminate].
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code Yi f vs=Some(p,(FEMPTY|++ZIP(List.map fst args,vs),ret))).
{ unfold lookup_code;rewrite D,distinct.
match goal with|- context[bool_decide ?P]=>assert(ok:bool_decide P=true)by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply YaKE);rewrite ok end;reflexivity. }
intros Q;exact(YaIi callee p ticks n env(@YaKG F f ticks T vs _ _ _ L)Q).
Qed.
Definition traversal_quote f args callee p:=
if bool_decide(f=strlit "trie_walk")then option_map YaIV(YdJ callee YBQ)else
if bool_decide(f=strlit "_rlp_validate_items_body")then option_map YaID(YdJ callee(snd Yul))else
if bool_decide(f=strlit "rlp_list_count")then normal_quote_using(count_extra callee)callee p else
match Ymv callee 2 p with Some n=>Some n|None=>YaKH f args callee p end.
Lemma YaKJ {F} f args p ret callee n:
@Yds F callee ->FLOOKUP Yi f=Some(args,(p,ret)) ->
traversal_quote f args callee p=Some n -> @Ycm F YI p n.
Proof.
intros env D;unfold traversal_quote;destruct(bool_decide(f=strlit "trie_walk"))eqn:Tr.
{ apply bool_decide_spec in Tr;subst f.
assert(L:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(QT.Yh guestFn_trie_walk,Comb[One;One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _. destruct(YdJ callee YBQ)as[b|]eqn:B;[|discriminate].
intros[= <-];apply YaIY;exact(Ye6 _ env _ _ B). }
destruct(bool_decide(f=strlit "_rlp_validate_items_body"))eqn:A.
- apply bool_decide_spec in A;subst f;rewrite validate_lookup in D;injection D as _<- _.
destruct(YdJ callee(snd Yul))as[b|]eqn:B;[|discriminate].
intros[= <-];apply YaIE;exact(Ye6 _ env _ _ B).
- destruct(bool_decide(f=strlit "rlp_list_count"))eqn:C.
2:{ destruct(Ymv callee 2 p)as[price|]eqn:R;[intros[= <-];exact(YaIb _ _ env p price R)|apply(YaKI _ _ _ _ _ _ env D)]. }
apply bool_decide_spec in C;subst f.
assert(L:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(QT.Yh guestFn_rlp_list_count,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _. apply YBe;[exact env|apply YaIB,env].
Qed.
Local Opaque YaX named_quote traversal_quote.
Definition Yua(m:Yox) (f:mlstring) :Yox:=
match YaX m f return Yox with Some _=>m|None=>
match FLOOKUP Yi f return Yox with Some(args,(p,_))=>
match named_quote f(YaX m)p return Yox with Some price=>m|+ (f,price)
|None=>match traversal_quote f args(YaX m)p return Yox with Some price=>m|+ (f,price)|None=>m end end
|None=>m end end.
Local Transparent YaX.
Lemma YI6 {F} m f: @Yds F(YaX m) -> @Yds F(YaX(Yua m f)).
Proof.
intros S;unfold Yua;destruct(YaX m f);[exact S|].
destruct(FLOOKUP Yi f)as[[args[p ret]]|]eqn:D;[|exact S].
assert(put:forall n,@Ycm F YI p n -> @Yds F(YaX(m|+ (f,n)))).
{ intros n cost name params q sh price found P;unfold YaX in P;rewrite FLOOKUP_UPDATE in P.
destruct(decide _)as[same|diff];[subst name;rewrite D in found;injection found as _<- _;injection P as<-;exact cost|exact(S _ _ _ _ _ found P)]. }
destruct(named_quote f(YaX m)p)as[n|]eqn:Q;[apply put;exact(YaK5 _ _ _ _ _ _ S D Q)|].
destruct(traversal_quote f args(YaX m)p)as[n|]eqn:A;[apply put;exact(YaKJ _ _ _ _ _ _ S D A)|exact S].
Qed.

Definition YaKK m(ds:list(decl 64)) :=List.fold_left(fun a d=>match d with Function f=>Yua a(name f)|_=>a end)ds m.
Fixpoint affine_prices d:=match d with O=>normal_prices 2|S k=>YaKK(affine_prices k)guestAst end.
Lemma Y8S {F} d: @Yds F(YaX(affine_prices d)).
Proof.
induction d;[exact(@YaK9 F 2)|].
assert(pass:forall ds m,@Yds F(YaX m)->@Yds F(YaX(YaKK m ds))).
{ induction ds as[|decl ds IH];intros m S;[exact S|apply IH;destruct decl;try exact S;apply YI6,S]. }
apply pass,IHd.
Qed.


 
End QoW.

Module QGc.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qc2 QU Qdl QdY QtG Qa0I Qa0t QbW QQ QbS QaE Qat Qnn.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qx3 QoW QcV QN QT.
Import Ast.
Open Scope N_scope.
Import QaP.
Definition positive_guard key:=Cmp Lower(panLang.Const(n2w 0)) (Var Local key) :exp 64.
Lemma YaKL {F} key(s:state 64 F)v:
eval s(positive_guard key)=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ 0<w2n w.
Proof.
unfold positive_guard;cbn[eval];destruct(FLOOKUP(locals s)key)as[[[w]| | ]|]eqn:W;try discriminate.
cbn[ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64))with 0.
destruct(N.ltb_spec 0(w2n w));intros[= <-]NZ;[exists w;auto|contradiction].
Qed.
Lemma YaKM {F} key rest(s t:state 64 F)w r:
Ya s key w ->framed key rest=true ->
evaluate(Seq(YwU key)rest,s)=(r,t) ->resumes r ->Ya t key(w-n2w 1)%w.
Proof.
intros V keep E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(YwU key))in E;cbn[YwU evaluate_body]in E.
assert(A:eval s(Op Sub[Var Local key;panLang.Const(n2w 1)])=Some(ValWord(w-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite V;reflexivity).
rewrite A in E;destruct(is_valid_value _ _ _ _);[|injection E as<- _;contradiction].
change(FLOOKUP(locals t)key=Some(ValWord(w-n2w 1)%w)).
rewrite(Ybk _ _ keep _ _ _ E ok);cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YaKN {F} key rest b:framed key rest=true ->
let body:=Seq(YwU key)rest in @Ycm F YI body b ->
let p:=While(positive_guard key)body in forall(s:state 64 F)r t k,mapped s ->
evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->
k<=YI p+(YI p+b)*Yuv w2n s key.
Proof.
intros keep body paid p s r t k M E good W.
eapply(Ynt YI _ _(fun st j=>mapped st/\ j=Yuv w2n st key)b);
[|exact(conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u[Map ->]G nz _ run ok;split.
- intros h H;exact(paid(dec_clock st)res u h Map run ok H).
- destruct(YaKL _ _ _ G nz)as(w&local&pos).
rewrite(Yv9 _ _ _ _ local).
assert(pred:w2n(w-n2w 1)%w=w2n w-1)by(rewrite word_sub_w2n;[reflexivity|rewrite word_ls_w2n;change((1<=?w2n w)=true);apply N.leb_le;lia]).
destruct res as[exit|];[destruct exit|];try exact pos.
all:pose proof(YaKM key rest(dec_clock st)u w _ local keep run I)as step;
exists(w2n w-1);split;[lia|split;[exact(YQ _ _ _ _ run Map)|rewrite(Yv9 _ _ _ _ step);lia]].
Qed.

Definition YaKO(g:exp 64) :=
match g with Cmp Lower(panLang.Const w) (Var Local k)=>if decide(w=n2w 0)then Some k else None|_=>None end.
Definition YaKP(key:mlstring) (p:prog 64) :=
match p with Assign Local dst(Op Sub[Var Local src;panLang.Const w])=>
bool_decide(dst=key/\ src=key/\ w=n2w 1) |_=>false end.
Lemma YaKQ g k:YaKO g=Some k ->g=positive_guard k.
Proof.
unfold YaKO;repeat match goal with|- context[match ?x with _=>_ end] =>destruct x;try discriminate end;intros[= <-];subst;reflexivity.
Qed.
Lemma YaKR k p:YaKP k p=true ->p=YwU k.
Proof.
unfold YaKP;repeat match goal with|- context[match ?x with _=>_ end] =>destruct x;try discriminate end.
intros H;apply bool_decide_spec in H as[-> [-> ->]];reflexivity.
Qed.
Definition YaKS callee(g:exp 64) (p:prog 64) :option N:=
match YaKO g,p with
|Some k,Seq head rest=>if YaKP k head then
if framed k rest then option_map(fun b=>(YI(While g p)+b)*(dimword 64-1)) (YdJ callee p)else None else None
|_,_=>None end.
Local Opaque framed YdJ YaKO YaKP.
Lemma YaKT {F} callee: @Yds F callee ->forall g p n,
YaKS callee g p=Some n -> @Ycm F YI(While g p) (YI(While g p)+n).
Proof.
intros env g p n;unfold YaKS;destruct(YaKO g)as[k|]eqn:G;[|discriminate].
destruct p;try discriminate;destruct(YaKP k p1)eqn:D;[|discriminate].
destruct(framed k p2)eqn:C;[|discriminate].
apply YaKQ in G;apply YaKR in D;subst.
destruct(YdJ _ _)as[b|]eqn:B;[|discriminate].
intros[= <-]s r t j M E good W.
pose proof(YaKN k p2 b C(Ye6 _ env _ _ B)s r t j M E good W)as Pay.
apply(N.le_trans _ _ _ Pay);apply N.add_le_mono_l,N.mul_le_mono_l;unfold Yuv.
destruct(FLOOKUP _ _)as[[[w]| | ]|];try apply N.le_0_l;pose proof(w2n_lt w)as LT;change(w2n w<18446744073709551616)in LT;lia.
Qed.
Definition YaKU callee:=normal_quote_using(YaKS callee)callee.
Lemma YaKV {F} callee: @Yds F callee ->forall p n,YaKU callee p=Some n -> @Ycm F YI p n.
Proof.
intros env p n;apply YBe;[exact env|].
revert p;fix IH 1;intros p;destruct p;cbn[loop_obligations];try exact I;try solve[split;apply IH|apply IH].
- apply YaKT,env.
- destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.

Definition YaKW:=List.map strlit["fp_pow";"bls_fp_pow";"fp2_pow";"fp12_pow_absx";"g1_mul";"g2_mul";"pair_miller_loop";"fq_mul_small"].
Definition YaKX table name:=match FLOOKUP Yi name with Some(_,(p,_))=>YaKU(YaX table)p|None=>None end.





Definition YaKY table name:=match YaKX table name return Yox with
|Some n=>table|+ (name,n)|None=>table end.
Local Opaque Yi YaKU.
Lemma YaKZ {F} m name: @Yds F(YaX m) -> @Yds F(YaX(YaKY m name)).
Proof.
intros env;unfold YaKY,YaKX;destruct(FLOOKUP Yi name)as[[args[p sh]]|]eqn:L;[|exact env].
destruct(YaKU(YaX m)p)as[n|]eqn:Q;[|exact env].
intros f ps body ret price D C;unfold YaX in C;rewrite FLOOKUP_UPDATE in C;destruct(decide _)as[->|diff].
- rewrite L in D;injection D as _<- _;injection C as<-;exact(YaKV _ env _ _ Q).
- exact(env _ _ _ _ _ D C).
Qed.
Import QbK.
Local Opaque affine_prices YaKY.
Definition YaKa:=List.fold_left YaKY YaKW(affine_prices 2).
Lemma YaKb {F} : @Yds F(YaX YaKa).
Proof.
exact(Yoz YaKY(fun m=>@Yds F(YaX m)) (@YaKZ F)YaKW(affine_prices 2) (Y8S 2)).
Qed.
End QGc.

Module Qa1Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV.
Definition YaKc:=YdJ(YaX(affine_prices 2)) (snd Ylq).
Definition YaKd:=match YaKc with Some n=>n|None=>0 end.
Example witness_body_priced:YaKc=Some YaKd.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YaKd affine_prices YdJ.
Lemma YaKe {F} : @Ycm F YI(snd Ylq)YaKd.
Proof. exact(Ye6(YaX(affine_prices 2)) (Y8S 2) (snd Ylq)YaKd witness_body_priced). Qed.
Local Opaque YaKd.
Definition YaKf n:=YI witness_scan+ (YI witness_scan+YaKd)*n.

Theorem YaKg {F} (s:state 64 F)rank:
Y4l s rank ->forall r t k,evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->
source_work YI witness_scan s=Some k ->k<=YaKf rank.
Proof.
intros Start r t k E Nt W. refine(Ynt YI _ _ Y4l YaKd _ rank s r t Start E Nt k W).
intros z n v res u I Guard NZ Clock Body Good.
destruct I as[(-> &Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- split.
+intros j J. exact(YaKe(dec_clock z)res u j(proj1 Config)Body Good J).
+destruct res as[exit|].
*destruct exit;try(unfold Yon;lia);exfalso;exact(YaHw _ _ Body).
*exact(YaHz(dec_clock z)u hp fp sp root frames mode Config Body).
Qed.
Theorem YaKh {F} (s:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
after_declarations s(Yh guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) ->r<>Some TimeOut ->source_work YI witness_scan u=Some k ->k<=YaKf(scratchEnd-scratchStart+2)).
Proof.
intros M P O;cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y4l entry(Yon(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yzl;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbJ(n2w 0) /\ Ya entry Ygv(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W;pose proof(YaKg entry _ Rank r t k E Nt W)as Price.
assert(Bound:Yon(w2n sp-w2n fp) []1<=scratchEnd-scratchStart+2).
{ unfold Yon;cbn[chain_work];destruct O as(_&_&Low&Ord&High&_);lia. }
eapply N.le_trans;[exact Price|];unfold YaKf;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.
End Qa1Y.

Module Qc9.
Import Base.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import Ast.
Import Parameters.
Import QT QQ Qav Qa0Y Qa1Y Qat QaE QpD QO8.
Open Scope N_scope.

Definition YbL {F} (s:state 64 F)p n:=forall r t k,
evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k<=n.

Fixpoint declaration_work(p:prog 64)n:=
match p with Dec _ _ e q=>(1+operand_steps e)+declaration_work q n|_=>n end.

Lemma YVP {F} p(s:state 64 F)n:
after_declarations s p(fun u=>YbL u(drop_declarations p)n) ->
YbL s p(declaration_work p n).
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations declaration_work];intros H r t k E ok W.
eapply YqP;[|exact E|exact ok|exact W].
intros v V u o h;exact(IH p _(H v V)o u h).
Qed.

Definition YaKi:=declaration_work(Yh guestFn__decode_witness_node_body)
(1+YaKf(scratchEnd-scratchStart+2)+(1+operand_steps(Var Local(strlit "result")))).
Theorem YaKj {F} (s:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
YbL s(Yh guestFn__decode_witness_node_body)YaKi.
Proof.
intros M P O. apply YVP.
eapply Ya9t;[|exact(YaKh s hp fp sp M P O)].
intros u bound r t k;exact(YaIX witness_scan(Var Local(strlit "result"))u t r k _ bound).
Qed.
End Qc9.

Module QBr.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS.
Lemma YaKk {F} dst tag key h f args price handler(s:state 64 F) :
mapped s ->
(forall params p ret ls,FLOOKUP Yi f=Some(params,(p,ret)) ->
YbL(set_locals ls(dec_clock s))p price) ->
@Ycm F YI h handler ->
YbL s(panLang.Call(Some(dst,Some(tag,(key,h))))f args)
(YI(panLang.Call(Some(dst,Some(tag,(key,h))))f args)+(price+handler)).
Proof.
intros M paid catch r t k E good W;rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia].
unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia];destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI callee_body entry)as[j J];rewrite J in W;
pose proof(paid ps body ret _ eq_refl res u j R ok J)as body_bound;
pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(bool_decide(m=tag));[destruct(FLOOKUP(eshapes s)m)as[sh|];[destruct(bool_decide(shape_of v=sh) &&is_valid_value s Local key v)|]|];try solve[injection W as<-;lia].
match type of W with context[source_work _ h ?entry] =>
destruct(YaN YI h entry)as[z H];rewrite H in W;
pose proof(catch entry _ _ _ mid E good H)end. injection W as<-;lia.
Qed.

Import Ast.
Import QO8 QpD QcV.
Definition YaKl(err:mlstring) :prog 64:=
Seq(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")])
(Raise err(Var Local(strlit "e"))).
Definition YaKm:=YaK6 FEMPTY(strlit "scratch_release").
Lemma YaKn {F} : @Yds F(YaX YaKm).
Proof. apply YaK8;exact YaK2. Qed.
Definition YaKo:=10.
Lemma YaKp:YdJ(YaX YaKm) (YaKl(strlit "MptErr"))=Some YaKo.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YdJ YaKo YaKi.
Definition YaKq:=2+(2+(1+(4+(YaKi+YaKo))+2)).
Lemma YaKr {F} (s:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
YbL s(Yh guestFn__decode_witness_node_mpt)YaKq.
Proof.
intros M P O r t k E ok W;unfold YaKq.
refine(YqP _ _ _ _ _ _ _ _ _ _ E ok W);intros e V u o h U G H.
refine(YqP _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z res j Z G' J.
refine(YaIX _ _ _ _ _ _ _ _ Z G' J).
intros res' z' j';apply YaKk.
- exact M.
- intros ps p sh ls L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _. match goal with|- YbL ?entry _ _=>exact(YaKj entry hp fp sp M P O)end.
- exact(Ye6(YaX YaKm)YaKn(YaKl(strlit "MptErr"))YaKo YaKp).
Qed.
End QBr.

Module QxH.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr.
Lemma YGU {F} p q a b(s:state 64 F) :
mapped s ->YbL s p a -> @Ycm F YI q b ->
YbL s(Seq p q) (1+(a+b)).
Proof.
intros M left right r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(left _ _ _ L good J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(YaN YI q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J).
pose proof(right u _ _ _(YQ _ _ _ _ L M)E good H).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.

Lemma YaKs {F} key sh f args tail a b(s:state 64 F) (post:state 64 F ->Prop) :
mapped s ->
(forall params body ret ls,FLOOKUP Yi f=Some(params,(body,ret)) ->
let entry:=set_locals ls(dec_clock s)in YbL entry body a/\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) ->post u) ->
(forall(u:state 64 F)ls,mapped u ->post u ->YbL(set_locals ls u)tail b) ->
YbL s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia].
unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia];destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI callee_body entry)as[j J];rewrite J in W;
lazymatch entry with set_locals ?ls _=>destruct(call ps body ret ls eq_refl)as[paid returns]end;
pose proof(paid res u j R ok J)as body_bound;
pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>
destruct(YaN YI tail entry)as[z H];rewrite H in W;
destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;
pose proof(cont u _ mid(returns _ _ R)o final z T good H)end.
injection W as<-;lia.
Qed.

Import Ast.
Import QcV QpD.
Definition release_return:prog 64:=
Seq(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")])
(panLang.Return(Var Local(strlit "nd"))).
Definition YaKt:=1+(2+(2+(2+(1+((5+(YaKq+10))+10))))).
Local Opaque YaKi YaKq.
Lemma YaKu {F} (s:state 64 F) :mapped s ->Y8 s ->
YbL s(Yh guestFn__decode_witness_node)YaKt.
Proof.
intros M A. unfold YaKt.
cbn[Yh guestFn__decode_witness_node body].
match goal with|- YbL _(DecCall ?key ?sh ?f ?args ?q)_=>refine(YaKs key sh f args q 2(2+(2+(1+((5+(YaKq+10))+10))))s(@Y8 F)_ _ _)end;[exact M| |].
- intros ps p ret ls L.
assert(D:FLOOKUP Yi(strlit "scratch_mark")=Some([], (Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;cbn zeta;split.
+intros r t k;exact(Ye6(YaX YaKm)YaKn(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
+intros v u E;rewrite evaluate_eqn in E;cbn[Yh guestFn_scratch_mark body evaluate_body]in E.
destruct(eval _ _);[destruct(_<=?_)|];injection E as _<-;exact A.
- intros u ls Mu(hp&fp&sp&P&O)r t k E ok W.
refine(YqP _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
refine(YqP _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z' o' j Z G' J.
lazymatch type of Z with evaluate(Seq ?p ?q,?entry)=_=>eapply(YGU p q(5+(YaKq+10))10 entry)end;[exact Mu| | |exact Z|exact G'|exact J].
+apply YaKk;[exact Mu| |].
*intros ps p sh ls' L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _. match goal with|- YbL ?entry _ _=>exact(YaKr entry hp fp sp Mu P O)end.
*apply(Ye6(YaX YaKm)YaKn(YaKl(strlit "RlpErr"))10);vm_compute;reflexivity.
+apply(Ye6(YaX YaKm)YaKn release_return 10);vm_compute;reflexivity.
Qed.
End QxH.

Module Qa1Z.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qc2 QU Qdl QdY QtG Qa0I Qa0t QbW QQ QbS QaE Qat Qnn.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qx3 QoW QcV QN QT.
Import Ast.
Open Scope N_scope.
Import QGc QpD QxH QaP.
Lemma YaKv {F} key sh w rest tail b c:
framed key rest=true ->
let body:=Seq(YwU key)rest in let loop:=While(positive_guard key)body in
@Ycm F YI body b -> @Ycm F YI tail c ->
@Ycm F YI(Dec key sh(panLang.Const w) (Seq loop tail)) (2+(1+((4+(4+b)*w2n w)+c))).
Proof.
intros frame body loop paid after s r t k M E good W.
refine(YqP key sh(panLang.Const w) (Seq loop tail)s t r k(1+((4+(4+b)*w2n w)+c))_ E good W);intros v[= <-]u o h.
set(entry:=set_var key(ValWord w)s).
apply(YGU loop tail(4+(4+b)*w2n w)c entry M);[|exact after].
intros result final j R nt J.
pose proof(YaKN key rest b frame paid entry result final j M R nt J)as Cost.
assert(local:Ya entry key w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
rewrite(Yv9 _ _ _ _ local)in Cost;exact Cost.
Qed.
Definition YaKw:=match Yh guestFn_fp_pow with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_)))=>b|_=>panLang.Skip end.
Lemma YaKx:YdJ(YaX(affine_prices 2))YaKw=Some 4189.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YdJ affine_prices.
Theorem YaKy {F} : @Ycm F YI(Yh guestFn_fp_pow)1073425.
Proof.
intros s r t k M E good W.
change 1073425 with(6+(2+(2+(1+((4+(4+4189)*256)+2))))).
refine(YqP _ _ _ _ _ _ _ _ _ _ E good W);intros acc Init u o h U ok H.
refine(YqP _ _ _ _ _ _ _ _ _ _ U ok H);intros start Start z res j Run good' J.
match type of Run with evaluate(Dec ?key ?sh(panLang.Const ?w) (Seq(While _(Seq _ ?rest)) ?tail),?entry)=_=>
refine(YaKv key sh w rest tail 4189 2 _ _ _ entry res z j M Run good' J)end.
- vm_compute;reflexivity.
- exact(Ye6(YaX(affine_prices 2)) (Y8S 2)YaKw 4189 YaKx).
- apply(Ye6(YaX(affine_prices 2)) (Y8S 2));vm_compute;reflexivity.
Qed.
End Qa1Z.

Module Qqt.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qc2 QU Qdl QdY QtG Qa0I Qa0t QbW QQ QbS QaE Qat Qnn.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qx3 QoW QcV QN QT.
Import Ast.
Open Scope N_scope.
Import QGc QpD QxH QaP Qa1Z Qa1O QbK.
Local Opaque Yi.
Lemma YmM {F} table f args p sh n:
@Yds F(YaX table) ->FLOOKUP Yi f=Some(args,(p,sh)) -> @Ycm F YI p n ->
@Yds F(YaX(table|+ (f,n))).
Proof.
intros env found paid g params body ret k D C;unfold YaX in C;rewrite FLOOKUP_UPDATE in C.
destruct(decide _)as[->|diff];[rewrite found in D;injection D as _<- _;injection C as<-;exact paid|exact(env _ _ _ _ _ D C)].
Qed.
Definition YaKz:=YaKa|+ (strlit "div64by32",1135) |+ (strlit "fp_pow",1073425).
Lemma YaL0 {F} : @Yds F(YaX YaKz).
Proof.
unfold YaKz;apply(YmM _ _[(strlit "a",Comb[One;One;One;One]);(strlit "e",Comb[One;One;One;One])] (Yh guestFn_fp_pow) (Comb[One;One;One;One])_).
- apply(YmM _ _[(strlit "hi",One);(strlit "lo",One);(strlit "d",One)] (Yh guestFn_div64by32) (Comb[One;One])_);[exact YaKb|vm_compute;reflexivity|].
apply(YaIr(strlit "div64by32") [(strlit "hi",One);(strlit "lo",One);(strlit "d",One)]_(Comb[One;One])1135);vm_compute;reflexivity.
- vm_compute;reflexivity.
- exact YaKy.
Qed.
Definition YaL1:=List.map strlit["fp_sqrt";"secp256k1_decompress_r";"fp12_exp_x";"g1_subgroup_check";"g2_subgroup_check"].
Definition YaL2:=List.fold_left Yua YaL1 YaKz.
Lemma YaL3 {F} : @Yds F(YaX YaL2).
Proof.
exact(Yoz Yua(fun t=>@Yds F(YaX t)) (@YI6 F)YaL1 YaKz YaL0).
Qed.
End Qqt.

Module QdU.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG.
Local Opaque evaluate Yi.
Lemma YtR {F} (s t:state 64 F)e v:
evaluate(panLang.Return e,s)=(Some(panSem.Return v),t) ->eval s e=Some v.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[destruct(_<=?_)|];intro E;try discriminate E;injection E as ->_;reflexivity.
Qed.
Lemma guard_return {F} (s t:state 64 F)g e p w v:
eval s g=Some(ValWord w) ->evaluate(Seq(If g(panLang.Return e)panLang.Skip)p,s)=(Some(panSem.Return v),t) ->
if bool_decide(w=n2w 0)then evaluate(p,s)=(Some(panSem.Return v),t)else eval s e=Some v.
Proof.
intros G E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord]in E.
destruct(bool_decide _);[rewrite(evaluate_eqn panLang.Skip)in E;exact E|].
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as ->_;reflexivity.
Qed.
Lemma YaL4 {F} (s t:state 64 F)x out:Ya s(strlit "a")x ->
evaluate(Yh guestFn_add_sat,s)=(Some(panSem.Return out),t) ->
exists z,out=ValWord z/\ w2n x<=w2n z.
Proof.
intros X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(sum&u&Val&Run&_).
destruct(YAX _ _ _ _ Val)as(a&b&V&_& ->).
change(FLOOKUP(locals s) (strlit "a")=Some(ValWord a))in V;rewrite X in V;injection V as<-.
set(st:=set_var(strlit "s") (ValWord(x+b)%w)s)in*.
assert(A:Ya st(strlit "a")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:Ya st(strlit "s") (x+b)%w)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval st(Cmp Lower(Var Local(strlit "s")) (Var Local(strlit "a")))=
Some(ValWord(if w2n(x+b)%w<? w2n x then n2w 1 else n2w 0)))by
(cbn[eval];rewrite S,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Run)as branch;destruct(N.ltb_spec(w2n(x+b)%w) (w2n x)).
- change(Some(ValWord(n2w 18446744073709551615))=Some out)in branch;injection branch as<-.
eexists;split;[reflexivity|pose proof(w2n_lt x)as Bound;change(w2n x<18446744073709551616)in Bound;change(w2n x<=18446744073709551615);lia].
- change(evaluate(panLang.Return(Var Local(strlit "s")),st)=(Some(panSem.Return out),u))in branch.
apply YtR in branch;change(FLOOKUP(locals st) (strlit "s")=Some out)in branch;rewrite S in branch;injection branch as<-;eauto.
Qed.

Lemma YaL5 {F} (s t:state 64 F)x out:code s=Yi ->Ya s(strlit "v")x ->
evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return out),t) ->
exists z,out=ValWord z/\ w2n x<=w2n z.
Proof.
intros C X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(rem&u&Val&Run&_).
cbn[eval extra.OPT_MMAP]in Val;rewrite X in Val;injection Val as<-.
match type of Run with evaluate(_,?entry)=_=>set(st:=entry)in*end.
assert(A:Ya st(strlit "v")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(R:exists w,Ya st(strlit "r")w)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;eexists;reflexivity).
destruct R as[w R]. assert(G:eval st(Cmp Equal(Var Local(strlit "r")) (panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(w=n2w 0)then n2w 1 else n2w 0)))
by(cbn[eval];rewrite R;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Run)as tail;destruct(bool_decide(w=n2w 0)).
- change(FLOOKUP(locals st) (strlit "v")=Some out)in tail;rewrite A in tail;injection tail as<-;exists x;split;reflexivity.
- cbn[bool_decide]in tail.
destruct(Ya8 _ _ _ _ _ _ _ _ tail)as(args&pc&ls&rt&val&mid&z&Args&L&Call&Return&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,R in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Call with evaluate(_,?entry)=_=>destruct(YaL4 entry mid x val ltac:(unfold Ya;vm_compute;reflexivity)Call)as(next& -> &bound)end.
apply YtR in Return;cbn[eval set_var set_locals locals]in Return;rewrite FLOOKUP_UPDATE in Return;injection Return as<-;eauto.
Qed.
Lemma YaL6 {F} (s t:state 64 F)x out:code s=Yi ->Ya s(strlit "n")x ->
evaluate(Yh guestFn_words_of,s)=(Some(panSem.Return out),t) ->
exists w,out=ValWord w/\ w2n x<=32*w2n w+31/\ w2n w<=576460752303423487.
Proof.
intros C X E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&mid&z&Args&L&Call&Return&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "ceil32")=Some([(strlit "v",One)],(Yh guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Call with evaluate(_,?entry)=_=>destruct(YaL5 entry mid x val C ltac:(unfold Ya;vm_compute;reflexivity)Call)as(ceil& -> &bound)end.
apply YtR in Return;cbn[eval set_var set_locals locals]in Return;rewrite FLOOKUP_UPDATE in Return.
change(Some(ValWord(word_lsr ceil 5))=Some out)in Return;injection Return as<-.
exists(word_lsr ceil 5);split;[reflexivity|];rewrite w2n_lsr;change(2^5)with 32.
pose proof(N.div_mod(w2n ceil)32 ltac:(discriminate));pose proof(N.mod_lt(w2n ceil)32 ltac:(discriminate)).
pose proof(w2n_lt ceil)as top;change(w2n ceil<18446744073709551616)in top;lia.
Qed.
End QdU.

Module QjK.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6.
Local Opaque evaluate.
Lemma YaL7 {F} (s:state 64 F)x y a b:
eval s x=Some(ValWord a) ->eval s y=Some(ValWord b) ->
eval s(Op Add[x;y])=Some(ValWord(a+b)%w).
Proof.
intros X Y;cbn[eval extra.OPT_MMAP];rewrite X,Y.
change(Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Ltac frame_offsets:=let H:=fresh "same_offset" in intro H;lazymatch type of H with(?p+n2w ?x)%w=(?p+n2w ?y)%w=>let B:=fresh "bad" in pose proof(proj1(Ydn p x y ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))H)as B;discriminate B end.
Theorem YaL8 {F} (s t:state 64 F)ev spent left err ret:
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s(strlit "err")err ->
eval s(Yba(strlit "ev")184)=Some(ValWord spent) ->
eval s(Yba(strlit "ev")64)=Some(ValWord left) ->
evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
memory t(ev+n2w 64)%w=panSem.Word(n2w 0) /\
memory t(ev+n2w 184)%w=panSem.Word(spent+left)%w/\
memory t(ev+n2w 160)%w=panSem.Word err.
Proof.
intros Ev Err Spent Left Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Burn&Tail).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Clear&Tail').
destruct(YcO _ _ _ _ _ _ Tail')as(z&Flag&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as<- <-|discriminate End].
pose proof(Ydx s _ ev 184 Ev)as A.
destruct(YbH _ _ _ _ _ _ A(YaL7 s _ _ _ _ Spent Left)Burn)as(_&Charged&_).
destruct(Ybj _ _ _ _ Burn)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(YbH _ _ _ _ _ _(Ydx u _ ev 64 Eu) (eq_refl:eval u(panLang.Const(n2w 0))=_)Clear)as(_&Zero&Other).
destruct(Ybj _ _ _ _ Clear)as(Lv&Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Er:eval v(Var Local(strlit "err"))=Some(ValWord err))by(cbn[eval];rewrite Lv,Lu;exact Err).
destruct(YbH _ _ _ _ _ _(Ydx v _ ev 160 Evv)Er Flag)as(_&Error&Rest).
change(memory z(ev+n2w 64)%w=panSem.Word(n2w 0) /\ memory z(ev+n2w 184)%w=panSem.Word(spent+left)%w/\ memory z(ev+n2w 160)%w=panSem.Word err).
split;[rewrite Rest;[exact Zero|frame_offsets]|split;[rewrite Rest,Other;[exact Charged|frame_offsets|frame_offsets]|exact Error]].
Qed.
End QjK.

Module QpO.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Definition YkV offset:exp 64:=panLang.Load One(Op Add[Var Local(strlit "child");panLang.Const(n2w offset)]).
Lemma YaL9 {F} (s t:state 64 F)e a b addr:
eval s e=Some(ValWord addr) ->evaluate(Store e(Op Add[a;b]),s)=(None,t) ->
forall x,x<>addr ->memory t x=memory s x.
Proof.
intros A E;destruct(YtD _ _ _ _ E)as(v&V).
destruct(YAX _ _ _ _ V)as(l&r&_&_& ->).
exact(proj2(proj2(YbH _ _ _ _ _ _ A V E))).
Qed.
End QpO.

Module QhR.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Definition Y75:=strlit "rep".
Definition Ygk:=Yba(strlit "ev").
Definition YaLA:exp 64:=Var Local Y75.
Definition YaLB offset op:prog 64:=
Store(Yfn(strlit "ev")offset) (Op op[Ygk offset;YaLA]).
Definition YaLC(tail:prog 64) :=
Seq(YaLB 64 Add) (Seq(YaLB 72 Sub) (Seq(YaLB 192 Sub)tail)).
Definition YaLD tail:prog 64:=
Dec Y75 One(Ygk 72)
(Seq(If(Cmp Lower(Ygk 192)YaLA)
(Assign Local Y75(Ygk 192))panLang.Skip) (YaLC tail)).
Definition YT6:=
match Yh guestFn_incorporate_child_on_success with
|Seq _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _ tail))))))=>tail
|_=>panLang.Skip end.



Lemma YaLE {F} (s t:state 64 F)ev a e target offset w:
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s a=Some(ValWord target) ->eval s(Ygk offset)=Some(ValWord w) ->
evaluate(Store a e,s)=(None,t) -> (ev+n2w offset)%w<>target ->
(exists v,eval s e=Some(ValWord v)) ->
eval t(Ygk offset)=Some(ValWord w).
Proof.
intros Ev A ReadSlot Store Dist(v&V).
pose proof(proj2(proj2(YbH _ _ _ _ _ _ A V Store))_ Dist)as Same.
destruct(Ybj _ _ _ _ Store)as(_&Gl).
assert(Et:FLOOKUP(globals t) (strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
unfold Ygk,Yba in*;cbn[eval]in ReadSlot|- *.
rewrite(Ydx s _ _ _ Ev)in ReadSlot;rewrite(Ydx t _ _ _ Et).
rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;rewrite A,V in Store.
cbn[ValWord]in Store;lazymatch type of Store with context[mem_stores ?a ?b ?c ?d]=>destruct(mem_stores a b c d)as[m|]end;try discriminate Store;cbn[ValWord]in Store;injection Store as<-.
cbn[set_memory structs memaddrs memory]in Same|- *.
unfold mem_load in ReadSlot|- *;cbn[ValWord mem_load_f set_memory structs memaddrs memory]in ReadSlot|- *;rewrite Same;exact ReadSlot.
Qed.
End QhR.

Module QY.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Definition Yj {F} (s:state 64 F)base offset:=memory s(base+n2w offset)%w.
Definition YaLF offset:=
Store(Yfn(strlit "ev")offset) (Op Add[Ygk offset;YkV offset]).
Lemma Ymk {F} (s:state 64 F)addr p w:
eval s addr=Some(ValWord p) ->eval s(panLang.Load One addr)=Some(ValWord w) ->
memory s p=panSem.Word w.
Proof.
intros A E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
injection E;auto.
Qed.
Lemma YaLG {F} (s t:state 64 F)ev child offset:
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s(strlit "child")child ->
evaluate(YaLF offset,s)=(None,t) ->
exists a b,Yj s ev offset=panSem.Word a/\ Yj s child offset=panSem.Word b/\
Yj t ev offset=panSem.Word(a+b)%w/\
(forall x,x<>(ev+n2w offset)%w ->memory t x=memory s x).
Proof.
intros Ev Child Run.
pose proof(Ydx s _ ev offset Ev)as P.
pose proof(QU.Ybd s _ _(n2w offset)Child)as Q.
destruct(YtD _ _ _ _ Run)as(v&V).
destruct(YAX _ _ _ _ V)as(a&b&A&B& ->).
exists a,b;split;[exact(Ymk _ _ _ _ P A)|].
split;[exact(Ymk _ _ _ _ Q B)|].
exact(proj2(YbH _ _ _ _ _ _ P V Run)).
Qed.

Definition YaLH:list N:= [64;72;184].
Definition YaLI(ev child:word 64) :=
forall i j,List.In i YaLH ->List.In j YaLH ->
(child+n2w i)%w<>(ev+n2w j)%w.

Theorem YaLJ {F} (s t:state 64 F)ev child ret:
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s(strlit "child")child ->
YaLI ev child ->
evaluate(Yh guestFn_incorporate_child_on_error,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\
(forall i,List.In i YaLH ->exists a b,
Yj s ev i=panSem.Word a/\ Yj s child i=panSem.Word b/\
Yj t ev i=panSem.Word(a+b)%w) /\
(forall x,(forall i,List.In i YaLH ->x<>(ev+n2w i)%w) ->memory t x=memory s x).
Proof.
intros Ev Child Sep Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&R&Tail).
destruct(YcO _ _ _ _ _ _ Tail)as(v&B&Tail').
destruct(YcO _ _ _ _ _ _ Tail')as(z&A&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as<- <-|discriminate End].
destruct(Ybj _ _ _ _ R)as(Lu&Gu).
destruct(Ybj _ _ _ _ B)as(Lv&Gv).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
assert(Cu:Ya u(strlit "child")child)by(unfold Ya;rewrite Lu;exact Child).
assert(Ev':FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Cv:Ya v(strlit "child")child)by(unfold Ya;rewrite Lv;exact Cu).
destruct(YaLG _ _ _ _ 64 Ev Child R)as(r&r' &R0&R1&R2&O0).
destruct(YaLG _ _ _ _ 72 Eu Cu B)as(b&b' &B0&B1&B2&O1).
destruct(YaLG _ _ _ _ 184 Ev' Cv A)as(a&a' &A0&A1&A2&O2).
change(memory(empty_locals z))with(memory z).
destruct(Ybj _ _ _ _ A)as(_&Gz).
split;[change(globals z=globals s);congruence|].
unfold Yj in*;cbn[empty_locals memory set_locals].
split.
- intros i[<-|[<-|[<-|[]]]].
+exists r,r';rewrite O2,O1 by frame_offsets;auto.
+exists b,b';rewrite O0 in B0 by frame_offsets;rewrite O0 in B1 by(apply Sep;cbn;auto).
rewrite O2 by frame_offsets;auto.
+exists a,a';rewrite O1,O0 in A0 by frame_offsets;rewrite O1,O0 in A1 by(apply Sep;cbn;auto);auto.
- intros x Outside;rewrite O2,O1,O0 by(apply Outside;cbn;auto);reflexivity.
Qed.

Definition YUj:prog 64:=
Call(Some(None,None)) (strlit "incorporate_child_on_error") [Var Local(strlit "child")].
Example success_merge_site:Yh guestFn_incorporate_child_on_success=
Seq YUj(Seq(YaLF 192) (YaLD YT6)).
Proof. reflexivity. Qed.
End QY.

Module Qa1a.
Import Base.
Open Scope N_scope.

 
Definition YaLK(x:N) :=2*N.log2 x+ (if N.odd x then 1 else 0).
Definition Y7m u v:=YaLK u+YaLK v.

Lemma YaLL x:0<x ->N.even x=true ->
YaLK(N.div2 x)<YaLK x.
Proof.
intros P E;destruct x as[|[p|p|]];try discriminate;try lia.
change(YaLK(N.pos p)<YaLK(2*N.pos p)).
unfold YaLK;rewrite N.log2_double by lia.
destruct(N.odd(N.pos p)),(N.odd(2*N.pos p));lia.
Qed.

Lemma YaLM x y:y<=x ->N.odd x=true ->N.odd y=true ->
YaLK(x-y)<YaLK x.
Proof.
intros Le X Y. unfold YaLK.
rewrite N.odd_sub by exact Le. rewrite X,Y;cbn[xorb].
pose proof(N.log2_le_mono(x-y)x ltac:(lia));lia.
Qed.

Inductive inverse_step: (N*N)%type -> (N*N)%type ->Prop:=
|half_left u v:0<u ->N.even u=true ->inverse_step(u,v) (N.div2 u,v)
|half_right u v:0<v ->N.even v=true ->inverse_step(u,v) (u,N.div2 v)
|subtract_left u v:v<=u ->N.odd u=true ->N.odd v=true ->inverse_step(u,v) (u-v,v)
|subtract_right u v:u<v ->N.odd u=true ->N.odd v=true ->inverse_step(u,v) (u,v-u).




Lemma YaLN bits u v:0<bits ->u<2^bits ->v<2^bits ->
Y7m u v<=4*bits-2.
Proof.
intros P U V.
assert(B:forall x,x<2^bits ->N.log2 x<bits).
{ intros[|p]H;[exact P|apply N.log2_lt_pow2;lia]. }
pose proof(B u U)as A. assert(C:N.log2 v<bits)by(apply B;exact V).
unfold Y7m,YaLK;destruct(N.odd u),(N.odd v);lia.
Qed.

Inductive inverse_trace: (N*N)%type ->N -> (N*N)%type ->Prop:=
|inverse_stop a:inverse_trace a 0 a
|inverse_more a b c n:inverse_step a b ->inverse_trace b n c ->inverse_trace a(N.succ n)c.
End Qa1a.

Module Qa1b.
Import Base.
Import words.
Import lemmas.
Open Scope N_scope.

Lemma YaLO low high bits:low<2^bits ->
N.lor low(high*2^bits)=low+high*2^bits.
Proof.
intro L;assert(D:N.land low(high*2^bits)=0).
{ apply N.bits_inj;intro i;rewrite N.land_spec,N.bits_0.
destruct(N.lt_ge_cases i bits)as[I|I].
- rewrite N.mul_pow2_bits_low by exact I;apply Bool.andb_false_r.
- rewrite<-(N.mod_small low(2^bits)L)at 1.
rewrite N.mod_pow2_bits_high by exact I;reflexivity. }
rewrite<-N.lxor_lor by exact D;symmetry;apply N.add_nocarry_lxor,D.
Qed.
Definition YRM(lo hi:word 64) :=word_or(word_lsr lo 1) (word_lsl hi 63).
Lemma YaLP lo hi:w2n(YRM lo hi)=w2n lo/2+ (w2n hi mod 2)*2^63.
Proof.
unfold YRM,word_or;rewrite w2n_n2w,w2n_lsr.
assert(H:w2n(word_lsl hi 63)=(w2n hi mod 2)*2^63).
{ change(w2n(n2w(w2n hi*2^63):word 64)=(w2n hi mod 2)*2^63);rewrite w2n_n2w.
change((w2n hi*2^63)mod(2*2^63)=(w2n hi mod 2)*2^63);apply N.mul_mod_distr_r;discriminate. }
rewrite H;change(N.lor(w2n lo/2) ((w2n hi mod 2)*2^63)mod(2^64)=w2n lo/2+(w2n hi mod 2)*2^63).
assert(S:w2n lo/2<2^63)by(apply N.div_lt_upper_bound;[discriminate|exact(w2n_lt lo)]).
rewrite YaLO by exact S;apply N.mod_small.
pose proof(N.mod_lt(w2n hi)2 ltac:(discriminate)).
change(w2n lo/2<9223372036854775808)in S.
change(w2n lo/2+w2n hi mod 2*9223372036854775808<18446744073709551616);lia.
Qed.

Fixpoint limbs_value(xs:list(word 64)) :N:=
match xs with[]=>0|x::rest=>w2n x+18446744073709551616*limbs_value rest end.
Fixpoint half_limbs(xs:list(word 64)) :list(word 64) :=
match xs with
| []=>[]
|x::rest=>(match rest with[]=>word_lsr x 1|y::_=>YRM x y end)::half_limbs rest
end.
Lemma YaLQ xs:limbs_value(half_limbs xs)=N.div2(limbs_value xs).
Proof.
rewrite N.div2_div;induction xs as[|x xs IH];[reflexivity|].
destruct xs as[|y ys].
- change(w2n(word_lsr x 1)+0=(w2n x+0)/2);rewrite w2n_lsr,!N.add_0_r;reflexivity.
- change(w2n(YRM x y)+18446744073709551616*limbs_value(half_limbs(y::ys))=
(w2n x+18446744073709551616*limbs_value(y::ys))/2).
rewrite IH,YaLP.
set(z:=limbs_value(y::ys)).
assert(R:z mod 2=w2n y mod 2).
{ unfold z;cbn[limbs_value];replace(18446744073709551616*limbs_value ys)with
((9223372036854775808*limbs_value ys)*2)by ring;apply N.mod_add;discriminate. }
rewrite<-R.
replace(18446744073709551616*z)with((9223372036854775808*z)*2)by ring.
rewrite N.div_add by discriminate. pose proof(N.div_mod z 2 ltac:(discriminate)).
change(w2n x/2+z mod 2*9223372036854775808+18446744073709551616*(z/2)=
w2n x/2+9223372036854775808*z);lia.
Qed.

Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT.
Definition YaLR:exp 64:=
match Yh guestFn_bls_fp_shr1 with panLang.Return e=>e|_=>panLang.Const(n2w 0)end.
Lemma YaLS(w:word 64) :word_or w(n2w 0)=w.
Proof. unfold word_or;change(n2w(N.lor(w2n w)0)=w);rewrite N.lor_0_r,n2w_w2n;reflexivity. Qed.
Lemma YaLT x y:word_or(word_lsr x 1) (word_or(word_lsl y 63) (n2w 0))=YRM x y.
Proof. rewrite YaLS;reflexivity. Qed.
Lemma YaLU {F} (s:state 64 F)a b c d e f:
FLOOKUP(locals s) (strlit "x")=Some(panSem.RStruct(List.map ValWord[a;b;c;d;e;f])) ->
eval s YaLR=Some(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d;e;f]))).
Proof.
intro X;cbn[YaLR Yh guestFn_bls_fp_shr1 body eval extra.OPT_MMAP];rewrite X.
change(Some(panSem.RStruct(List.map ValWord[word_or(word_lsr a 1) (word_or(word_lsl b 63) (n2w 0));word_or(word_lsr b 1) (word_or(word_lsl c 63) (n2w 0));word_or(word_lsr c 1) (word_or(word_lsl d 63) (n2w 0));word_or(word_lsr d 1) (word_or(word_lsl e 63) (n2w 0));word_or(word_lsr e 1) (word_or(word_lsl f 63) (n2w 0));word_lsr f 1]))=Some(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d;e;f])))).
rewrite !YaLT;reflexivity.
Qed.

Import Qa1a.
End Qa1b.

Module Qa1c.
Import Base.
Import words.
Import backend_common.
Import Qa1b Qa1a.
Open Scope N_scope.
Definition radix:N:=18446744073709551616.
Definition YaLV(y:word 64) :=word_xor y(word_sub(n2w 0) (n2w 1)).
Lemma YaLW y:w2n(YaLV y)=radix-1-w2n y.
Proof.
unfold YaLV,word_xor;rewrite w2n_n2w.
change((N.lnot(w2n y)64)mod radix=radix-1-w2n y).
assert(L:N.log2(w2n y)<64).
{ destruct(N.eq_dec(w2n y)0)as[->|P];[reflexivity|].
apply N.log2_lt_pow2;[lia|exact(w2n_lt y)]. }
rewrite N.lnot_sub_low by exact L.
change((radix-1-w2n y)mod radix=radix-1-w2n y);apply N.mod_small;unfold radix;lia.
Qed.
Definition YaLX(a b c:word 64) :=word_add_carry a(YaLV b)c.
Lemma YaLY a b c r k:w2n c<=1 ->YaLX a b c=(r,k) ->
w2n k<=1/\ w2n r+radix*w2n k+w2n b+1=w2n a+radix+w2n c.
Proof.
intros small;unfold YaLX,word_add_carry;rewrite YaLW.
assert(cin:(if decide(c=n2w 0)then 0 else 1)=w2n c).
{ destruct(decide(c=n2w 0))as[->|D];[reflexivity|].
assert(w2n c<>0)by(intro Z;apply D;apply word_eq_w2n;exact Z);lia. }
rewrite cin. set(s:=w2n a+(radix-1-w2n b)+w2n c).
assert(A:w2n a<radix)by exact(w2n_lt a).
assert(B:w2n b<radix)by exact(w2n_lt b).
change(dimword 64)with radix.
destruct(radix<=?s)eqn:D;intros[= <- <-].
- apply N.leb_le in D;change(1<=1/\ w2n(n2w s:word 64)+radix*1+w2n b+1=w2n a+radix+w2n c).
rewrite w2n_n2w;change(dimword 64)with radix.
replace(s mod radix)with(s-radix).
+unfold s in*;split;lia.
+apply N.mod_unique with(q:=1);unfold s,radix in*;lia.
- apply N.leb_gt in D;change(0<=1/\ w2n(n2w s:word 64)+radix*0+w2n b+1=w2n a+radix+w2n c).
rewrite w2n_n2w,N.mod_small by exact D;unfold s in*;split;lia.
Qed.

Inductive subtraction_chain:list(word 64) ->list(word 64) ->word 64 ->
list(word 64) ->word 64 ->Prop:=
|chain_end c:subtraction_chain[] []c[]c
|chain_limb a b c r k xs ys rs final:
YaLX a b c=(r,k) ->subtraction_chain xs ys k rs final ->
subtraction_chain(a::xs) (b::ys)c(r::rs)final.
Fixpoint limb_modulus(xs:list(word 64)) :=match xs with[]=>1|_::rest=>radix*limb_modulus rest end.
Lemma YaLZ xs:limbs_value xs<limb_modulus xs.
Proof.
induction xs as[|x xs IH];[reflexivity|].
change(w2n x+radix*limbs_value xs<radix*limb_modulus xs).
pose proof(w2n_lt x)as X;change(w2n x<radix)in X;unfold radix in*;lia.
Qed.
Lemma YaLa xs ys c rs f:subtraction_chain xs ys c rs f ->w2n c<=1 ->
w2n f<=1/\ limb_modulus rs=limb_modulus xs/\
limbs_value rs+limb_modulus xs*w2n f+limbs_value ys+1=limbs_value xs+limb_modulus xs+w2n c.
Proof.
intro run;induction run;intro C.
- cbn[limbs_value limb_modulus];repeat split;lia.
- destruct(YaLY _ _ _ _ _ C H)as[K L].
destruct(IHrun K)as[F[M T]];split;[exact F|];split;[cbn[limb_modulus];rewrite M;reflexivity|].
cbn[limbs_value limb_modulus];change 18446744073709551616 with radix.
pose proof(f_equal(N.mul radix)T)as S;rewrite !N.mul_add_distr_l in S.
rewrite N.mul_assoc in S;lia.
Qed.
Theorem YaLb xs ys rs f:
subtraction_chain xs ys(n2w 1)rs f ->limbs_value ys<=limbs_value xs ->
limbs_value rs=limbs_value xs-limbs_value ys/\ w2n f=1.
Proof.
intros Run Le;destruct(YaLa _ _ _ _ _ Run ltac:(reflexivity))as[F[M Eq]].
change(w2n(n2w 1:word 64))with 1 in Eq.
pose proof(YaLZ rs);rewrite M in H.
destruct(N.eq_dec(w2n f)0)as[Z|Z];[rewrite Z,N.mul_0_r in Eq;lia|].
assert(w2n f=1)as O by lia;rewrite O,N.mul_1_r in Eq;split;lia.
Qed.
End Qa1c.

Module Qa1d.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.

 
Fixpoint row_result {F} (p:prog 64) (s:state 64 F) :option(v 64) :=
match p with
|Dec x _ initial(Seq(Primitive y op es)rest) =>
match eval s initial with
|None=>None
|Some init=>
let entry:=set_var x init s in
match extra.OPT_MMAP(eval entry)es with
|None=>None
|Some args=>match pan_primop op args with
|None=>None|Some out=>row_result rest(set_var y out entry)end
end
end
|panLang.Return e=>eval s e
|_=>None
end.
 
Fixpoint row_program(p:prog 64) :=match p with
|Dec _ _ _(Seq(Primitive _ _ _)rest)=>row_program rest
|panLang.Return _=>true|_=>false end.
Lemma YaLc {F} p:row_program p=true ->
forall(s t:state 64 F)w,evaluate(p,s)=(Some(panSem.Return w),t) ->
row_result p s=Some w.
Proof.
revert p;fix IH 1;intro p;destruct p;try discriminate;intros Rows st t w E.
- destruct p;try discriminate Rows;destruct p1;try discriminate Rows.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[init|]eqn:I;[|discriminate E].
destruct(bool_decide _)eqn:Sh;[|discriminate E].
set(entry:=set_var m init st).
change(set_locals(locals st|+ (m,init))st)with entry in E.
destruct(evaluate(Seq(Primitive m0 p l)p2,entry))as[r u]eqn:R in E;injection E as Rw _;subst r.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite(evaluate_eqn(Primitive _ _ _))in R;cbn[evaluate_body]in R.
destruct(extra.OPT_MMAP(eval entry)_)as[args|]eqn:A;[|discriminate R].
destruct(pan_primop _ args)as[out|]eqn:O;[|discriminate R].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|discriminate R].
cbn[row_result];rewrite I;fold entry;rewrite A,O.
exact(IH p2 Rows _ _ _ R).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[v0|]eqn:V;[|discriminate E].
destruct(_<=?_)in E;[injection E as<- _;exact V|discriminate E].
Qed.

Import asm.
Definition YaLd:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition word_pair(a b:word 64) :=panSem.RStruct[ValWord a;ValWord b].
Definition YaLe {F} (s:state 64 F)key r k:=
set_var key(word_pair r k) (set_var key(word_pair(n2w 0) (n2w 0))s).
Definition YaLf(e:exp 64) :=Op Xor[e;Op Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)]].
Lemma YaLg(w:word 64) :word_xor w(n2w 0)=w.
Proof. unfold word_xor;change(n2w(N.lxor(w2n w)0)=w);rewrite N.lxor_0_r,n2w_w2n;reflexivity. Qed.
Lemma YaLh {F} (s:state 64 F)e w:eval s e=Some(ValWord w) ->
eval s(YaLf e)=Some(ValWord(YaLV w)).
Proof.
intro W;cbn[YaLf eval extra.OPT_MMAP];rewrite W.
change(Some(ValWord(word_xor w(word_xor(word_sub(n2w 0) (n2w 1)) (n2w 0))))=Some(ValWord(YaLV w))).
rewrite YaLg;reflexivity.
Qed.
Lemma YaLi {F} (s:state 64 F)key a b ci rest x y c r k:
let entry:=set_var key(word_pair(n2w 0) (n2w 0))s in
eval entry a=Some(ValWord x) ->eval entry b=Some(ValWord y) ->
eval entry ci=Some(ValWord c) ->YaLX x y c=(r,k) ->
row_result(Dec key(Comb[One;One])YaLd
(Seq(Primitive key panLang.AddCarry[a;YaLf b;ci])rest))s=
row_result rest(YaLe s key r k).
Proof.
intros entry A B C D;cbn[row_result].
change(eval s YaLd)with(Some(word_pair(n2w 0) (n2w 0))).
cbn iota;fold entry;cbn[extra.OPT_MMAP];rewrite A,(YaLh _ _ _ B),C.
destruct(YaLX x y c)as[u v]eqn:V;injection D as<- <-.
unfold YaLX in V.
change(match(let '(lo,hi):=word_add_carry x(YaLV y)c in Some(word_pair lo hi))with
|Some z=>row_result rest(set_var key z entry)|None=>None end=row_result rest(YaLe s key u v)).
rewrite V;reflexivity.
Qed.

Ltac Yk1:=
cbn[eval YaLe set_var set_locals locals];
rewrite ?FLOOKUP_UPDATE;repeat match goal with
|H:FLOOKUP(locals _)_=Some _|- _=>progress rewrite ?H
end;reflexivity.

Theorem YaLj {F} (s t:state 64 F)a0 a1 a2 a3 b0 b1 b2 b3 w:
FLOOKUP(locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord[a0;a1;a2;a3])) ->
FLOOKUP(locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord[b0;b1;b2;b3])) ->
evaluate(Yh guestFn_u256_sub,s)=(Some(panSem.Return w),t) ->
exists rs k,subtraction_chain[a0;a1;a2;a3] [b0;b1;b2;b3] (n2w 1)rs k/\
w=panSem.RStruct(List.map ValWord rs).
Proof.
intros A B E;pose proof(YaLc(Yh guestFn_u256_sub)eq_refl s t w E)as Q.
destruct(YaLX a0 b0(n2w 1))as[r0 k0]eqn:L0.
destruct(YaLX a1 b1 k0)as[r1 k1]eqn:L1.
destruct(YaLX a2 b2 k1)as[r2 k2]eqn:L2.
destruct(YaLX a3 b3 k2)as[r3 k3]eqn:L3.
exists[r0;r1;r2;r3],k3;split.
- repeat first[apply chain_end|eapply chain_limb;[eassumption|]].
- cbn[Yh guestFn_u256_sub body]in Q;fold YaLd in Q.
fold(YaLf(RField 0(Var Local(strlit "b"))))in Q.
fold(YaLf(RField 1(Var Local(strlit "b"))))in Q.
fold(YaLf(RField 2(Var Local(strlit "b"))))in Q.
fold(YaLf(RField 3(Var Local(strlit "b"))))in Q.
erewrite(YaLi _ _ _ _ _ _ a0 b0(n2w 1)r0 k0)in Q;[|Yk1|Yk1|Yk1|exact L0].
erewrite(YaLi _ _ _ _ _ _ a1 b1 k0 r1 k1)in Q;[|Yk1|Yk1|Yk1|exact L1].
erewrite(YaLi _ _ _ _ _ _ a2 b2 k1 r2 k2)in Q;[|Yk1|Yk1|Yk1|exact L2].
erewrite(YaLi _ _ _ _ _ _ a3 b3 k2 r3 k3)in Q;[|Yk1|Yk1|Yk1|exact L3].
cbn[row_result eval extra.OPT_MMAP YaLe set_var set_locals locals]in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as<-;reflexivity.
Qed.

Theorem YaLk {F} (s t:state 64 F)a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 w:
FLOOKUP(locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord[a0;a1;a2;a3;a4;a5])) ->
FLOOKUP(locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord[b0;b1;b2;b3;b4;b5])) ->
evaluate(Yh guestFn_bls_fp_sub_raw,s)=(Some(panSem.Return w),t) ->
exists rs k,subtraction_chain[a0;a1;a2;a3;a4;a5] [b0;b1;b2;b3;b4;b5] (n2w 1)rs k/\
w=panSem.RStruct(List.map ValWord(rs++[k])).
Proof.
intros A B E;pose proof(YaLc(Yh guestFn_bls_fp_sub_raw)eq_refl s t w E)as Q.
destruct(YaLX a0 b0(n2w 1))as[r0 k0]eqn:L0.
destruct(YaLX a1 b1 k0)as[r1 k1]eqn:L1.
destruct(YaLX a2 b2 k1)as[r2 k2]eqn:L2.
destruct(YaLX a3 b3 k2)as[r3 k3]eqn:L3.
destruct(YaLX a4 b4 k3)as[r4 k4]eqn:L4.
destruct(YaLX a5 b5 k4)as[r5 k5]eqn:L5.
exists[r0;r1;r2;r3;r4;r5],k5;split.
- repeat first[apply chain_end|eapply chain_limb;[eassumption|]].
- cbn[Yh guestFn_bls_fp_sub_raw body]in Q;fold YaLd in Q.
fold(YaLf(RField 0(Var Local(strlit "b"))))in Q.
fold(YaLf(RField 1(Var Local(strlit "b"))))in Q.
fold(YaLf(RField 2(Var Local(strlit "b"))))in Q.
fold(YaLf(RField 3(Var Local(strlit "b"))))in Q.
fold(YaLf(RField 4(Var Local(strlit "b"))))in Q.
fold(YaLf(RField 5(Var Local(strlit "b"))))in Q.
erewrite(YaLi _ _ _ _ _ _ a0 b0(n2w 1)r0 k0)in Q;[|Yk1|Yk1|Yk1|exact L0].
erewrite(YaLi _ _ _ _ _ _ a1 b1 k0 r1 k1)in Q;[|Yk1|Yk1|Yk1|exact L1].
erewrite(YaLi _ _ _ _ _ _ a2 b2 k1 r2 k2)in Q;[|Yk1|Yk1|Yk1|exact L2].
erewrite(YaLi _ _ _ _ _ _ a3 b3 k2 r3 k3)in Q;[|Yk1|Yk1|Yk1|exact L3].
erewrite(YaLi _ _ _ _ _ _ a4 b4 k3 r4 k4)in Q;[|Yk1|Yk1|Yk1|exact L4].
erewrite(YaLi _ _ _ _ _ _ a5 b5 k4 r5 k5)in Q;[|Yk1|Yk1|Yk1|exact L5].
cbn[row_result eval extra.OPT_MMAP YaLe set_var set_locals locals]in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as<-;reflexivity.
Qed.

Theorem YaLl {F} (s t:state 64 F)a0 a1 a2 a3 b0 b1 b2 b3 w:
let xs:=[a0;a1;a2;a3]in let ys:=[b0;b1;b2;b3]in
FLOOKUP(locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord xs)) ->
FLOOKUP(locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord ys)) ->
evaluate(Yh guestFn_u256_sub,s)=(Some(panSem.Return w),t) ->
limbs_value ys<=limbs_value xs ->exists rs,
w=panSem.RStruct(List.map ValWord rs) /\ limbs_value rs=limbs_value xs-limbs_value ys.
Proof.
intros xs ys A B E order;destruct(YaLj s t a0 a1 a2 a3 b0 b1 b2 b3 w A B E)
as(rs&k&chain&out).
destruct(YaLb _ _ _ _ chain order)as[diff carry].

exists rs;split;assumption.
Qed.
End Qa1d.
