From Candidate Require Import ProofBatch0092 ProofBatch0058 ProofBatch0054 ProofBatch0007 ProofBatch0045 ProofBatch0057 ProofBatch0046 ProofBatch0067 ProofBatch0006 ProofBatch0002 ProofBatch0091 ProofBatch0024 ProofBatch0023 ProofBatch0021 ProofBatch0090 ProofBatch0014 ProofBatch0018 ProofBatch0003 ProofBatch0035 ProofBatch0000 ProofBatch0066 ProofBatch0004 ProofBatch0013 ProofBatch0081 ProofBatch0086 ProofBatch0055 ProofBatch0036 ProofBatch0084 ProofBatch0083 ProofBatch0082 ProofBatch0044 ProofBatch0041 ProofBatch0022 ProofBatch0043 ProofBatch0034 ProofBatch0077 ProofBatch0005 ProofBatch0025 ProofBatch0062 ProofBatch0040 ProofBatch0065 ProofBatch0012 ProofBatch0032 ProofBatch0059 ProofBatch0011 ProofBatch0085 ProofBatch0056 ProofBatch0060 ProofBatch0078 ProofBatch0047 ProofBatch0051 ProofBatch0063 ProofBatch0073 ProofBatch0039 ProofBatch0080 ProofBatch0019 ProofBatch0074 ProofBatch0079 ProofBatch0001 ProofBatch0071 ProofBatch0037 ProofBatch0008 ProofBatch0010 ProofBatch0029 ProofBatch0009 ProofBatch0089 ProofBatch0087 ProofBatch0069 ProofBatch0064 ProofBatch0070 ProofBatch0068 ProofBatch0026 ProofBatch0033 ProofBatch0028 ProofBatch0052 ProofBatch0049 ProofBatch0072 ProofBatch0053 ProofBatch0038 ProofBatch0048 ProofBatch0030 ProofBatch0031 ProofBatch0020 ProofBatch0061 ProofBatch0075 ProofBatch0076.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib.Logic Require FunctionalExtensionality.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module QbSw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QlL Qeb Qee QaG Qap QpM QEg QEJ Qvj Qhh Qgp QZ Qaa.
Open Scope N_scope.
  Lemma YgBz {F}(s:state 64 F)base rec ev:chain_aligned s base rec ev ->YcNL ev rec base.
Proof.
intro Ch;induction Ch as[ev|rec ev parent prev Gap Fr High Room Fp P V Al Ch IH].
- now left.
- right;destruct IH as[->|[H R]];pose proof(w2n_lt parent);lia.
Qed.
Lemma YgC0 ev rec a:w2n rec+104<=w2n ev ->YNa rec ev a ->YPS ev rec a.
Proof.
intros Gap[[Small|High]|Large].
- replace a with(rec+n2w(w2n a-w2n rec))%w.
+apply Y9t;[exact Gap|now left|lia|lia].
+apply w2n_11;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- split;[now right|];intro E;subst a;rewrite Yq in High by(pose proof(w2n_lt ev);lia);lia.
- replace a with(rec+n2w(w2n a-w2n rec))%w.
+apply Y9t;[exact Gap|now left|lia|lia].
+apply w2n_11;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma YgC1 {F}(s t:state 64 F)base ev rec:w2n rec+104<=w2n ev ->chain_aligned s base rec ev ->Yl s base 16=panSem.Word(n2w 0) ->Yeu s t ev rec ->chain_aligned t base rec ev/\Yl t base 16=panSem.Word(n2w 0).
Proof.
intros Gap Ch Kind Keep;split.
- apply(YdH3 s t base rec ev Ch);intros a M;exact(Keep a(YgC0 ev rec a Gap M)).
- unfold Yl;rewrite Keep;[exact Kind|].
apply Y9t;[exact Gap|exact(YgBz s base rec ev Ch)|lia|lia].
Qed.
Theorem YgC2 {F}(s t:state 64 F)base credit ev rec:YEA s base credit ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->Yeu s t ev rec ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) -> (Yl t ev 32=Yl s ev 32 \/YdU t ev) ->YDk t base.
Proof.
intros(_&e&r&A&C&Al&Ch&Kind)E R Gap Keep At Rt Len.
unfold YF in A,E;rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
exists ev,rec;split;[exact At|split;[exact Rt|split]].
- destruct Len as[Same|L];[exact(Yty s t ev Al Same)|exact L].
- exact(YgC1 s t base ev rec Gap Ch Kind Keep).
Qed.
End QbSw.
Module QbSx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfa Qee QaH QJ Qab QZ QgH Qgp Qb1 QwK QaF Qaa FrameIterationWork Qa3 Qap QaV Qbo Qbp QaP QQ Qbu Qbc Qfx Qay QN Qao Qkh QfP.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgC3 {F}(s t:state 64 F)ev rec op fuel:Yyl YcN fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros Check Fetch M Fr Gap Live Call;set(en:=Ya2 s op).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:Yna ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:YvG s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base&h&cap&fp&top&B' &_&C' &_&_&_&L&_).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaE z ev rec/\Yl z ev 32=Yl s ev 32).
{ intros z r Run Good;unfold Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
assert(Flow:YaX r)by(destruct r;exact Good||contradiction).
split;[exact(Y3a leaf en z ev rec fuel r Check M Fr(proj1 Live) (proj1(proj2 Live)) (proj2(proj2 Live))Run Flow)|].
exact(Yf9U leaf en z ev rec fuel r _ Check M Fr Gap Live Apart Class Run Flow). }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Before);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(proj1 Lz)as(E&C&Empty&_).
destruct(QfP.exception_table_frame entry u ev rec err v Mz Empty E C Fr Gap Arg Body)as(_&Keep).
rewrite<-Before;unfold Yl;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
apply Keep;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
+cbn in I;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
+rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbSx.
Module QbSy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfa QbSx QbIU Qgu QZ QT QU QmM QeY Qb1 QwK QR7 QFI Qvr QaF Qaa Qap QaV Qx8 Qbo QQ Qbc Qfx Qaj Qmx QN QST QMT Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Lemma YgC4 {F}(s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaE s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Gap I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Run.
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye0s s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
unfold Yl;apply Keep;right;rewrite Yq by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition length_state {F}(origin x:state 64 F)ev rec:=YaE x ev rec/\Yl x ev 32=Yl origin ev 32.
Lemma YgC5 {F}(origin x y:state 64 F)ev rec:Yx y=Yx x ->length_state origin x ev rec ->length_state origin y ev rec.
Proof.
intros D(S&K);split;[exact(YeG x y ev rec D S)|].
unfold Yl;rewrite(f_equal fst D:memory y=memory x);exact K.
Qed.
Lemma YgC6 {F}(origin x y:state 64 F)ev rec stmt fuel rr:w2n rec+104<=w2n ev ->Yeo(effect_function YcN fuel)stmt=true ->mapped x ->YH ev ->length_state origin x ev rec ->evaluate(stmt,x)=(rr,y) ->YaX rr ->length_state origin y ev rec.
Proof.
intros Gap Check M Fr((St&Bk&R) &W)E Flow;split.
- exact(Y3a stmt x y ev rec fuel rr Check M Fr St Bk R E Flow).
- exact(eq_trans(YffU stmt x y ev rec fuel rr Check M Fr Gap(conj St(conj Bk R))E Flow)W).
Qed.
Lemma YgC7 {F} b(s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->length_state s t ev rec.
Proof.
intros Range O M Fr Gap Live Run Flow.
refine(Ye0v ev rec(fun x=>length_state s x ev rec)_ _ _ _ b s t r Range O M Fr _ Run Flow).
- exact(fun x y=>YgC5 s x y ev rec).
- intros x(S&_);exact(proj1 S).
- exact(fun stmt x y fuel rr=>YgC6 s x y ev rec stmt fuel rr Gap).
- intros x y i j sp rv Mx Fx I J H Li Lj(S&W)E.
split;[exact(proj1(Ye0w x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E))|].
exact(eq_trans(YgC4 x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)W).
- exact(conj Live eq_refl).
Qed.
Lemma YgC8 {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->length_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->length_state origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YgC5 origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L&W).
destruct(Ye0w en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N&K).
exact(conj N(eq_trans(YgC4 en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)W)).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YgC9 {F} exchange(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w(YNP exchange))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=Ya2 s(n2w(YNP exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->length_state s z ev rec).
{ intros z r Run Good;destruct(Ye2B exchange)as(Route&Look).
apply(YAT en z _ _ _(fun x=>length_state s x ev rec)r Route Look eq_refl M(fun x y=>YgC5 s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:length_state s entry ev rec)by(exact(conj Live eq_refl)).
destruct exchange; [refine(Ye1q ev rec(fun x=>length_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|refine(Ye1p ev rec(fun x=>length_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];first[exact(fun x(w:length_state s x ev rec)=>proj1(proj1 w)) |exact(fun x y=>YgC5 s x y ev rec) |exact(fun x y a b i j sp r=>YgC8 s x y ev rec a b i j sp r Gap)|idtac].
all:exact(fun stmt x y fuel rr=>YgC6 s x y ev rec stmt fuel rr Gap). }
exact(YffV s t ev rec _ Fetch M Fr Gap Action Call).
Qed.
Theorem YgCA {F}(s t:state 64 F)ev rec hp b:YrB b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Run;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(YgC9 false s t ev rec Fetch M Fr Gap Live Run).
+exact(YgC9 true s t ev rec Fetch M Fr Gap Live Run).
- apply orb_true_iff in Old as[Swap|Other].
+apply andb_true_iff in Swap as(L&H);apply N.leb_le in L,H.
refine(YffV s t ev rec _ Fetch M Fr Gap _ Run).
intros z r E Flow;exact(YgC7 b(Ya2 s(n2w b))z ev rec r(conj L H)eq_refl M Fr Gap Live E Flow).
+apply orb_true_iff in Other as[Push|Static].
*apply andb_true_iff in Push as(L&H);apply N.leb_le in L,H.
refine(YffV s t ev rec _ Fetch M Fr Gap _ Run).
intros z r E Flow;set(en:=Ya2 s(n2w b))in*.
split;[exact(proj1(Ydzo b en z ev rec hp r(conj L H)eq_refl M Fr Low Gap Hp Hi Live E Flow))|].
exact(YffY b en z ev rec hp r(conj L H)eq_refl M Fr Low Gap Hp Hi Live E Flow).
*exact(YgC3 s t ev rec _ 3 Static Fetch M Fr Gap Live Run).
Qed.
End QbSy.
Module QbSz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR8 QbSw QlL Qeb Qf3 QbSy QcE QZ QmM QeY Qb1 Qee QaF Qcm FrameIterationWork Qa3 QbS Qam Qcj Qbp QaP QQ QaH Qbu Qbc Qac Qay QJ Qab Qaj QE2 QTq QY QN QG Qao Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Lemma YgCB(op:word 8):YrB(w2n op)=false ->List.In(w2n op)YfTU.
Proof.
intros Bad;unfold YfTU;refine(YgBg N.of_nat(w2n op) (List.filter(fun i=>negb(YrB(N.of_nat i)))YBU) (N.to_nat(w2n op)) (N2Nat.id _)_).
refine(YgBf(fun i=>negb(YrB(N.of_nat i))) (N.to_nat(w2n op))YBU _ _);[exact(YgBd op)|].
now rewrite N2Nat.id,Bad.
Qed.
Definition YgCC {F}(s t:state 64 F)j:Prop:=YbS s t j \/exists pc(b:word 8)u,eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ evaluate(Yz,Ybp(YaZ s)pc)=(None,u) /\ Yj t=Yj u/\List.In(w2n b)YfTU.
Theorem YgCD {F}(start s t:state 64 F)j base credit:mapped s ->Yb4 start s ->YZ s ->YEA s base credit ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some j -> (YgCC s t j ->YDk t base) ->YDk t base.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&_) (hp&fp&sp& (Hp&_) &_&Hi&_)Meter Run Work Rest.
destruct(Ym9 s t j(proj1 M)Run Work)as[Finish|(pc&u&b&cost&Pc&Fetch&Call&Grade&End&Cost)].
- exact(Rest(or_introl Finish)).
- destruct(YrB(w2n b))eqn:Check.
2:{ apply Rest;right;exists pc,b,u;exact(conj Pc(conj Fetch(conj Call(conj End(YgCB b Check))))). }
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
set(en:=Ybp(YaZ s)pc)in*.
destruct(Ye2F en u ev rec hp(w2n b)Check Fetch M Fr Low Gap Hp Hi Live Call)as(Next&Keep).
destruct(proj1(YeG u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
destruct(proj1 Live)as(E&R&_).
refine(YgC2 s t base credit ev rec Meter E R Gap _ Et Rt _).
+intros a W;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Keep a W).
+left;unfold Yl;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(YgCA en u ev rec hp(w2n b)Check Fetch M Fr Low Gap Hp Hi Live Call).
Qed.
Definition YgCE {F}(start head:state 64 F)cut:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 -> (forall j,source_work YA YR(dec_clock x)=Some j ->YgCC(dec_clock x)y j ->YDk y base) /\YGX x y credit.
Theorem YgCF {F}(start head:state 64 F)cut:mapped start ->reached QG.entry_call start driver head ->YgCE start head cut ->YgBo start head cut.
Proof.
intros M Root Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
destruct(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as(Other&Gas).
split;[|exact Gas].
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix)))as Mx.
assert(Tick:YEA(dec_clock x)base credit).
{ destruct Meter as(G&ev&rec&E&C&Al&Ch&Kind).
split;[exact(YMr x(dec_clock x)credit eq_refl eq_refl G)|].
exists ev,rec;split;[exact E|split;[exact C|split;[exact Al|split;[|exact Kind]]]].
exact(YdH3 x(dec_clock x)base rec ev Ch(fun _ _=>eq_refl)). }
destruct(Yaz YA YR(dec_clock x))as(j&W).
exact(YgCD start(dec_clock x)y j base credit Mx(Yg5H start x Bank)Arena Tick Run W(Other j W)).
Qed.
End QbSz.
Module QbT0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlE QKN QbDQ QMC QkN QuZ Q2q QlL QcE QOs QbEe QUJ QBl Qxo QmM QyA QeG Qiu Qcm FrameIterationWork Qa3 QbQ QbS QbP QxL QxN QbEi QbEc QaP QQ Qbu Qb7 Qbc Qay QJ Qgm QbEh QbEd Q4q QWw QN QG Qao Qa2 QbEb QVr Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
  Theorem YgCG input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yb4 start s ->YZ s ->reached QG.entry_call start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ytx(dec_clock s)t e ->YRX e ->YSa e=false ->YRJ e=false ->YBo d s=Some n ->source_work YA YR(dec_clock s)=Some j -> ~YfTH(dec_clock s)t j ->exists depth,YcCk depth t n=true.
Proof.
intros D start Bank Arena At M On Tick Run Event Need Push Immediate Input Work Outside.
assert(NC:~YbS(dec_clock s)t j)by(intro C;apply Outside;now left).
destruct(YfEg _ _(Yfze start s Bank))as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ destruct On as(w&Guard&Pos);exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard Pos Tick)). }
assert(Obs:YdX(dec_clock s)t ev rec).
{ destruct(classic(YfTG(dec_clock s)))as[Fetch|Off].
{ destruct(YfTI input ctxt s0 k _ t ev rec j D Iter M Fr Gap Live Run Work Fetch)as[C|B];[contradiction|exact B]. }
assert(NoJumpRest:~YfKD(dec_clock s)t j)by(intro J;apply Outside;right;auto).
destruct(classic(YfEW(dec_clock s)t j))as[U0|U0].
- destruct(YfKE(dec_clock s)t ev rec j M Fr Gap Live Run Work U0);congruence.
- destruct(YfEX(dec_clock s)t ev rec j M Fr Gap Live Arena Run Work)as[Bad|Placed];[contradiction|exact Placed]. }
destruct Obs as(Next&Watch).
destruct Next as((Et&Rt&_) &_).
destruct(YEO(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
assert(Em:empty_word s)by exact(Ye8 input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:Y5n(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YCC(dec_clock s)t j q(proj1 M)Run Work Event).
- destruct(classic(In(w2n b)YfTF))as[Member|No].
{ unfold Y5n;apply orb_true_iff;left;apply N.ltb_lt;destruct Member as[Byte|[Byte|Member]].
- pose proof(YfSx input ctxt s0 k b q _ t j ev rec D Iter Run Work NC(eq_sym Byte)Fr(proj1 Live)Event);lia.
- pose proof(YfLD input ctxt s0 k b q _ t j ev rec D Iter Run Work NC(eq_sym Byte)Fr(proj1 Live)Event);lia.
- pose proof(YfL9 input ctxt s0 k b q _ t j ev rec D Iter Run Work NC Member Fr(proj1 Live)Event);lia. }
assert(NoJumpRest:~YfKD(dec_clock s)t j).
{ intro J;apply Outside;right;split;[exact J|];intros(p&byte&P0&B0&Yes);apply No.
destruct Event as(pc&z&rv&Pc&B&_);rewrite(YiD(dec_clock s)pc p b byte Pc P0 B B0);exact Yes. }
destruct(classic(YfEW(dec_clock s)t j))as[Unplaced|H].
{ destruct(YfTy _ _ _ _ _ Event Unplaced NoJumpRest)as[B|B];unfold Y5n;apply orb_true_iff;left;apply N.ltb_lt;first[pose proof(YfTs false(dec_clock s)t b q ev rec B M Fr(proj1 Live)Event)as PayJump;lia|pose proof(YfTs true(dec_clock s)t b q ev rec B M Fr(proj1 Live)Event)as PayJump;lia]. }
destruct(classic(144<=w2n b<=159))as[Range|OtherByte].
+pose proof(YfTT(dec_clock s)t b q ev Range M Fr Es(proj2(proj2(proj2(proj1 Live))))Event)as Debit.
unfold Y5n;apply orb_true_iff;left;apply N.ltb_lt;lia.
+pose proof(YfTZ(dec_clock s)t b q j Event Need Push Immediate H)as Member.
pose proof(YfTb _ Member OtherByte)as Unpaid.
destruct(YfTc(w2n b))eqn:Test.
*assert(InList:In(w2n b)YfTd)by(apply filter_In;split;[exact Unpaid|exact Test]).
unfold Y5n;apply orb_true_iff;left;apply N.ltb_lt;exact(YfTm(dec_clock s)t b q ev rec InList M Fr(proj1 Live)Event).
*unfold YfTc in Test;rewrite n2w_w2n in Test;destruct(YfKR 2 b)as[fee|]eqn:Q;[|discriminate Test].
apply N.eqb_neq in Test;pose proof(YfKW 2 b q fee(dec_clock s)t ev rec Q M Fr(proj1 Live)Event)as Debit.
unfold Y5n;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YfTO(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+exfalso;destruct Event as(pc&z&ex&Pc&Fetch&_);destruct Keep as(p&u&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfTR(Ybp(YaZ(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
apply Outside;right;split.
*right;exists pc,b;split;[exact Pc|split;[exact Fetch|]];rewrite Revert;repeat split;discriminate||reflexivity.
*intros(p&byte&Pc0&B0&Yes);rewrite<-(YiD(dec_clock s)pc p b byte Pc Pc0 Fetch B0),Revert in Yes;cbn in Yes;intuition discriminate.
+unfold Y5n;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YfTx(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
exact(YfTv(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input).
Qed.
Theorem YgCH input ctxt s0 k s t n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yb4 start s ->YZ s ->reached QG.entry_call start Yce s ->mapped s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->Yfx s n ->source_work YA YR(dec_clock s)=Some j -> ~YfTH(dec_clock s)t j ->YGX s t n.
Proof.
intros D start Bank Arena At M On Run Pot Work Outside e Event Need Push Imm.
destruct(Yfo s On)as(w&G&Pos&Tick).
destruct(proj1(Y2b _ _)Pot)as(d&Read).
destruct(YgCG input ctxt s0 k s t e d n j D Bank Arena At M(ex_intro _ w(conj G Pos))Tick Run Event Need Push Imm Read Work Outside)as(depth&Check).
unfold YcCk in Check;destruct(YBo depth t)as[m|]eqn:R;[|discriminate].
exists m;split;[apply Y2b;exists depth;exact R|apply N.ltb_lt in Check;lia].
Qed.
End QbT0.
Module QbT1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlE QkN QuZ Q2q QlL QcE QbQb QBl QmM Qb1 QyA QaF QeG Qcm FrameIterationWork Qa3 QbQ Qap QbS Qam QbP QaP QQ QRJ QHV Qbu Qbc Qay QFC QGp QJ Qgm Q4q QWw QN QG Qao Qa2 Qge Qku Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Theorem YgCI input ctxt s0 k(byte:word 8) (ready:state 64 HostMemory.HostMemory->Prop)s t n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte<>253 -> (forall s,ready s ->exists pc,eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w byte))) -> (forall s t ev rec j,mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some j -> ~YbS s t j ->YZ s ->ready s ->YdX s t ev rec) -> (forall s t(b:word 8)price ev rec,w2n b=w2n byte ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YZ s ->ready s ->Ytx s t(opcode_returned b price) ->spendable t ev<spendable s ev) ->Yb4 start s ->YZ s ->reached QG.entry_call start Yce s ->mapped s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->Yfx s n ->source_work YA YR(dec_clock s)=Some j -> ~YbS(dec_clock s)t j ->ready(dec_clock s) ->YGX s t n.
Proof.
intros D start NotRevert FetchHead Observe Charge Bank Arena At M On Run Pot Work NC Mem e Event Need Push Imm.
destruct(proj1(Y2b _ _)Pot)as(d&Input).
destruct(YfEg _ _(Yfze start s Bank))as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Observe(dec_clock s)t ev rec j M Fr Gap Live Run Work NC Arena Mem)as(Next&Watch).
destruct Next as((Et&Rt&_) &_).
destruct(YEO(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
destruct(FetchHead _ Mem)as(addr&Pc0&B0).
assert(Em:empty_word s)by exact(Ye8 input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:Y5n(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YCC(dec_clock s)t j q(proj1 M)Run Work Event).
- pose proof Event as(pc&z&rv&Pc&Fetch&_).
assert(Byte:w2n b=w2n byte)by exact(YiD(dec_clock s)pc addr b byte Pc Pc0 Fetch B0).
pose proof(Charge(dec_clock s)t b q ev rec Byte M Fr Gap Live Arena Mem Event)as Debit.
unfold Y5n;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YfTO(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+exfalso;destruct Event as(pc&z&ex&Pc&Fetch&_);destruct Keep as(p&u&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfTR(Ybp(YaZ(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
pose proof(YiD(dec_clock s)pc addr b byte Pc Pc0 Fetch B0)as Byte;lia.
+unfold Y5n;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YfTx(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
destruct(YfTv(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input)as(depth&Check).
unfold YcCk in Check;destruct(YBo depth t)as[m|]eqn:R;[|discriminate].
exists m;split;[apply Y2b;exists depth;exact R|apply N.ltb_lt in Check;lia].
Qed.
Lemma YgCJ input ctxt s0 k s t n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yb4 start s ->YZ s ->reached QG.entry_call start Yce s ->mapped s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->Yfx s n ->source_work YA YR(dec_clock s)=Some j -> ~YbS(dec_clock s)t j ->YfTK(dec_clock s) ->YGX s t n.
Proof.
intros D start;apply(YgCI input ctxt s0 k(n2w 81)YfTK s t n j D ltac:(discriminate) (fun s Ready=>proj1 Ready) (@YfTL HostMemory.HostMemory)).
intros a z b price ev rec Byte M Fr Gap Live Arena Ready Event.
destruct Ready as(_&Buf);pose proof(YfLf a z b price ev rec Byte M Fr(proj1 Live)(Buf ev(proj1(proj1 Live)))Arena Event);lia.
Qed.
Lemma YgCK wide input ctxt s0 k s t n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yb4 start s ->YZ s ->reached QG.entry_call start Yce s ->mapped s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->Yfx s n ->source_work YA YR(dec_clock s)=Some j -> ~YbS(dec_clock s)t j ->YfU5 wide(dec_clock s) ->YGX s t n.
Proof.
intros D start;apply(YgCI input ctxt s0 k(n2w(YfN5 wide)) (YfU5 wide)s t n j D ltac:(destruct wide;discriminate) (fun s Ready=>ltac:(destruct wide;exact(proj1 Ready))) (@YfUA HostMemory.HostMemory wide)).
intros a z b price ev rec Byte M Fr Gap Live Arena(_&Ready)Event.
destruct(Ready ev(proj1(proj1 Live)))as(Buf&Check).
destruct(Ye2p a ev rec Fr(proj1 Live)Buf Check)as(cur&gas&Len&Gas&Cap&Align&Roof).
assert(ByteEq:w2n b=YfN5 wide)by(destruct wide;exact Byte).
pose proof(Yg2w wide a z b price ev rec cur gas ByteEq M Fr Gap(conj(conj Live(fun _ _=>eq_refl))(conj Buf Arena))Len Gas Cap Align Roof Event);lia.
Qed.
End QbT1.
Module QbT2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QMC QbSz QlL QbT0 QbT1 Qeb QcE QaF Qcm FrameIterationWork Qa3 QbS Qus Qam QaG QbD Qcj Qbp QaP QQ QaH QHV Qbc Qac Qay QFC QJ QY QN QG Qao Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Definition YgCL:=List.filter(fun v=>negb((v=?82)||(v=?83)))Yg4w.
Lemma YgCM:YgCL= [32;49;55;57;59;60;62;63;71;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold YgCL;rewrite funded_residual_bytes_checked;reflexivity. Qed.
Definition YgCN {F}(s t:state 64 F)j:Prop:=YbS s t j \/exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ List.In(w2n b)YgCL.
Lemma YgCO input ctxt s0 k s t base n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yb4 start s ->YZ s ->reached QG.entry_call start Yce s ->mapped s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->YEA s base n ->n<=30000002 ->source_work YA YR(dec_clock s)=Some j -> (YgCN(dec_clock s)t j ->YGX s t n) ->YGX s t n.
Proof.
intros D start Bank Arena At M On Run Live Limit Work Rest.
destruct(classical_dec(YbS(dec_clock s)t j))as[Done|NC];[exact(Rest(or_introl Done))|].
destruct(classical_dec(YfTH(dec_clock s)t j))as[Other|Known].
2:{ exact(YgCH input ctxt s0 k s t n j D Bank Arena At M On Run(proj1 Live)Work Known). }
assert(Buf:forall ev,YF(dec_clock s)ev ->Yad(dec_clock s)ev).
{ intros ev E;destruct Bank as(e&rec&tail&root&stack& ((A&_) &_) &_&_&_&_&B&_).
change(YF s ev)in E;unfold YF in E,A;rewrite A in E;injection E as<-;exact B. }
destruct(classical_dec(YfTJ(dec_clock s)))as[ReadyLoad|No].
{ exact(YgCJ input ctxt s0 k s t n j D Bank Arena At M On Run(proj1 Live)Work NC(conj ReadyLoad Buf)). }
destruct(Yg4z(dec_clock s)t j(conj Other(or_intror No)))as[Done|(pc&b&Pc&Fetch&Member)];[contradiction|].
assert(Store:forall wide,w2n b=YfN5 wide ->YGX s t n).
{ intros wide Eq;refine(YgCK wide input ctxt s0 k s t n j D Bank Arena At M On Run(proj1 Live)Work NC _).
split;[exists pc;split;[exact Pc|rewrite<-Eq;exact Fetch]|].
intros ev E;split;[exact(Buf ev E)|].
exact(proj1(proj2(Ysc s(dec_clock s) (ex_intro _ base(ex_intro _ n(conj Live Limit)))eq_refl))ev E). }
destruct(w2n b=?82)eqn:Wide;[apply N.eqb_eq in Wide;exact(Store true Wide)|].
destruct(w2n b=?83)eqn:Byte;[apply N.eqb_eq in Byte;exact(Store false Byte)|].
apply Rest;right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
apply List.filter_In;split;[exact Member|now rewrite Wide,Byte].
Qed.
Definition YgCP {F}(start head:state 64 F)cut:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 -> (forall j,source_work YA YR(dec_clock x)=Some j ->YgCC(dec_clock x)y j ->YDk y base) /\ (forall j,source_work YA YR(dec_clock x)=Some j ->YgCN(dec_clock x)y j ->YGX x y credit).
Theorem YgCQ input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->YgCP start head cut ->YgBo start head cut.
Proof.
intros D start M Root Steps;apply(YgCF start head cut M Root).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
destruct(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as(Al&Gas).
split;[exact Al|].
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
destruct(Yaz YA YR(dec_clock x))as(j&W).
exact(YgCO input ctxt s0 k x y base credit j D Bank Arena At(path_mapped _ _ _ _ M At)On Run Meter Cap W(Gas j W)).
Qed.
End QbT2.
Module Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ Qab Qaj QbSz QlL Qeb QcE QaF Qcm FrameIterationWork Qa3 QbS Qam Qcj Qbp QaP QQ QaH Qbc Qac Qay QJ QY QN QG Qao Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Import QgZ QbT2 QbSG Qb1 QlP QbS Qb7 QbSw Qbu QTq Qad.
Definition YgCR:=List.filter(fun v=>negb(existsb(N.eqb v)YgBw))YfTU.
Lemma YgCS:YgCR= [32;49;55;57;59;60;62;63;71;81;82;83;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold YgCR;rewrite remaining_bank_bytes_checked;reflexivity. Qed.
Definition YgCT {F}(s t:state 64 F)j:Prop:=YbS s t j \/exists pc(b:word 8)u,eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ evaluate(Yz,Ybp(YaZ s)pc)=(None,u) /\ Yj t=Yj u/\List.In(w2n b)YgCR.
Lemma YgCU {F}(s:state 64 F)bs tx msg fence first:Yg9V s bs tx msg fence first ->YgBx s.
Proof.
intros(P& (hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_) &_).
exists bs;split;[exact Bs|change(w2n Yy)with scratchStart in Hi;lia].
Qed.
Lemma YgCV input ctxt s0 k s t base n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->Yb4 start s ->YgBx s ->reached QG.entry_call start Yce s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->YEA s base n ->source_work YA YR(dec_clock s)=Some j -> (YgCT(dec_clock s)t j ->YDk t base) ->YgCC(dec_clock s)t j ->YDk t base.
Proof.
intros D start M Bank Block At On Run Meter Work Rest Pending.
destruct(classical_dec(YbS(dec_clock s)t j))as[Done|NC];[exact(Rest(or_introl Done))|].
destruct Pending as[Done|(pc&b&u&Pc&Fetch&Call&End&Byte)];[contradiction|].
destruct(existsb(N.eqb(w2n b))YgBw)eqn:Test.
2:{ apply Rest;right;exists pc,b,u;split;[exact Pc|split;[exact Fetch|split;[exact Call|split;[exact End|]]]].
apply filter_In;split;[exact Byte|now rewrite Test]. }
apply existsb_exists in Test as(v&In&Eq);apply N.eqb_eq in Eq;subst v.
destruct(Yfo s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yk6 _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
set(en:=Ybp(YaZ(dec_clock s))pc)in*.
destruct(YgBy input ctxt s0 k en u ev rec(w2n b)D M Caller Fetch In Block Fr Gap Live Call)as((Next&Keep) &Len).
destruct(proj1(YeG u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
destruct(proj1 Live)as(E&R&_).
refine(YgC2 s t base n ev rec Meter E R Gap _ Et Rt _).
- intros a W;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a W).
- left;unfold Yl;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact Len.
Qed.
Definition YgCW {F}(start head:state 64 F)cut:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 -> (forall j,source_work YA YR(dec_clock x)=Some j ->YgCT(dec_clock x)y j ->YDk y base) /\ (forall j,source_work YA YR(dec_clock x)=Some j ->YgCN(dec_clock x)y j ->YGX x y credit).
Theorem YgCX input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YgBx x) ->YgCW start head cut ->YgBo start head cut.
Proof.
intros D start M Root Block Steps;apply(YgCQ input ctxt s0 k head cut D M Root).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
destruct(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as(Al&Gas).
split;[|exact Gas].
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
intros j W;exact(YgCV input ctxt s0 k x y base credit j D M Bank(Block x Prefix On ltac:(lia))At On Run Meter W(Al j W)).
Qed.
End Qpz.
Module QbT3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qaj QlL Qeb QcE QaF FrameIterationWork Qa3 QbS QaG QbD Qcj Qbp QaP QQ QaH QHV Qbc Qac Qay QJ QY QN QG Qao Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Import QgZ QbT2 Qb1 QbS QbSw Qbu QmM QaG Qpz Qzk QWY QHV Qku Qee Qgp Qap.
Lemma YgCY v:List.In v YgCR ->v=81 \/v=82 \/v=83 \/List.In v YgCL.
Proof.
rewrite YgCS,YgCM.
intros I;repeat destruct I as[<-|I];try contradiction;cbn[List.In];repeat(first[left;reflexivity|right]).
Qed.
Lemma YgCZ {F}(s t:state 64 F)ev rec b:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Yad s ev ->YZ s ->YMF(memory s)ev=true ->eval s Yar=Some(ValWord(n2w b)) ->(b=81 \/b=82 \/b=83) ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\YdU t ev.
Proof.
intros M Fr Gap(Live&L)Buf Arena Check Fetch Byte Run.
destruct(Ye2p s ev rec Fr(proj1 Live)Buf Check)as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Byte as[->|[->| ->]].
- split;[exact(YfM2 s t ev rec Fetch M Fr Gap Live Buf Arena Run)|].
exact(proj2(Yffc s t ev rec Fetch M Fr Gap Buf Arena(conj Live L)Run)).
- split;[exact(proj1(YfNA true s t ev rec cur gas Fetch M Fr Gap Live Buf Arena Len Gas Cap Align Roof Run))|].
exact(proj2(Yffg s t ev rec cur gas Fetch M Fr Gap Buf Arena Len Gas Cap Align Roof(conj Live L)Run)).
- split;[exact(proj1(YfNA false s t ev rec cur gas Fetch M Fr Gap Live Buf Arena Len Gas Cap Align Roof Run))|].
exact(proj2(Yffe s t ev rec cur gas Fetch M Fr Gap Buf Arena Len Gas Cap Align Roof(conj Live L)Run)).
Qed.
Local Opaque YgCL YgCR.
Lemma YgCa {F}(start s t:state 64 F)base credit j:mapped s ->Yb4 start s ->YZ s ->YEA s base credit ->credit<=30000002 -> (YgCN(dec_clock s)t j ->YDk t base) ->YgCT(dec_clock s)t j ->YDk t base.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&_&_&_&Buf&_)Arena Meter Limit Rest[Done|(pc&b&u&Pc&Fetch&Call&End&Byte)];[exact(Rest(or_introl Done))|].
assert(Memory:w2n b=81 \/w2n b=82 \/w2n b=83 \/List.In(w2n b)YgCL)by exact(YgCY _ Byte).
destruct(classical_dec(List.In(w2n b)YgCL))as[In|Off].
{ apply Rest;right;exists pc,b;exact(conj Pc(conj Fetch In)). }
assert(Three:w2n b=81 \/w2n b=82 \/w2n b=83)by(destruct Memory as[A|[A|[A|A]]];[left;exact A|right;left;exact A|right;right;exact A|exfalso;exact(Off A)]).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdU s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
pose proof(proj1(proj2(Ysc s s(ex_intro _ base(ex_intro _ credit(conj Meter Limit)))eq_refl))ev E)as Check.
set(en:=Ybp(YaZ(dec_clock s))pc)in*.
destruct(YgCZ en u ev rec(w2n b)M Fr Gap(conj Live Aligned)Buf Arena Check Fetch Three Call)as((Next&Keep) &Len).
destruct(proj1(YeG u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
refine(YgC2 s t base credit ev rec Meter E R Gap _ Et Rt _).
- intros a W;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a W).
- right;exact(Yty u t ev Len(f_equal(fun st:state 64 F=>memory st(ev+n2w 32)%w)End)).
Qed.
Definition YgCb {F}(start head:state 64 F)cut:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->YgCN(dec_clock x)y j ->YDk y base/\YGX x y credit.
Theorem YgCc input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YgBx x) ->YgCb start head cut ->YgBo start head cut.
Proof.
intros D start M Root Block Steps;apply(YgCX input ctxt s0 k head cut D M Root Block).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as Both.
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
split.
- intros j W;exact(YgCa start x y base credit j(path_mapped _ _ _ _ M At)Bank Arena Meter Cap(fun P=>proj1(Both j W P))).
- intros j W P;exact(proj2(Both j W P)).
Qed.
End QbT3.
Module QbT4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgp Qhh Qaa QbJ QaG Qbu Qo2 QN QjK Qa2 Qge Qih.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
  Theorem YgCd {F}(s t:state 64 F)ev rec tail origin stack n:nested_frames origin stack((ev,rec)::tail) ->YaC s ev rec tail ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yeu s t ev rec ->YgL s ev rec=1 ->spendable t ev<=spendable s ev ->Yfx s n ->exists next,Yfx t next/\next<=n.
Proof.
intros Nest(Es&Rs&Spill)Et Rt Obs On Drop Input.
destruct(YaK _ _ _ Nest)as((_&Gap&_) &_).
assert(High:YYy tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaK _ _ _ Old)as(G&_);exact(YbUa parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Yhk t tail=Yhk s tail).
{ apply(Y83 s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YqU s t ev rec _ _ Spill(proj1(Yra _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Yhk s((ev,rec)::tail)).
{ apply(YHY s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(P:Yfx t(Yhk t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
exists(Yhk t((ev,rec)::tail));split;[exact P|].
rewrite N.
change(spendable t ev+1+YgL t ev rec+Yhk t tail<=spendable s ev+1+YgL s ev rec+Yhk s tail).
assert(Bit:YgL t ev rec<=1)by(unfold YgL;destruct(_&&_)%bool;lia).
lia.
Qed.
End QbT4.
Module QbT5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSw QbT3 QlL QbSu QgZ Qeb Qzk QbT4 QbIV QbT2 QcE Qgp QmM Qb1 Qee QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QaG QbD Qcj Qbp QaP QQ QaH Qbu Qb7 Qbc Qhq QfW Qac Qay QlP QJ Qab Qaj QY QWw QN QG Qao Qge Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Definition YgCe {F}(start:state 64 F)byte:Prop:=forall s t ev rec,reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w byte)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Yad s ev ->YZ s ->forall origin,YlF origin ->Yj s=Yj origin ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\YdU t ev/\spendable t ev<=spendable s ev.
Lemma YgCf input ctxt s0 k rev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YgCe start(YN4 rev).
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin _ _ Run.
split;[exact(YfO0 input ctxt s0 k s t rev ev rec D At Fetch Ms Fr Gap(proj1 Live)Buf Arena Run)|].
split;[exact(Yffk start s t rev ev rec M At Fetch Ms Fr Gap Live Buf Arena Run)|].
exact(YgBu start s t rev ev rec M At Fetch Ms Fr Gap Live Buf Arena Run).
Qed.
Lemma YgCg {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yce s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->Yb4 start s ->YZ s ->YEA s base credit ->credit<=30000002 ->source_work YA YR(dec_clock s)=Some j ->~YbS(dec_clock s)t j ->eval(dec_clock s)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock s))pc)Yar=Some(ValWord(w2w b)) ->YgCe start(w2n b) ->YDk t base/\YGX s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(Yfo s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yk6 _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(Ym9(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdU s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybp(YaZ(dec_clock s))pc)in*.
destruct(Rule en u ev rec Caller Fetch Ms Fr Gap(conj Live Aligned)Buf Arena s(ex_intro _ base(ex_intro _ credit(conj Meter Limit)))eq_refl Call)as((Next&Keep) &Len&Pay).
destruct(proj1(YeG u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
assert(Obs:Yeu s t ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a A). }
split.
- refine(YgC2 s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(Yty u t ev Len);now rewrite(f_equal(@memory 64 _)End:memory t=memory u).
- intros _ _ _ _ _.
destruct(YEO(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YgCd s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yj t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
Definition YgCh:=filter(fun v=>negb((v=?243)||(v=?253)))YgCL.
Lemma YgCi:YgCh= [32;49;55;57;59;60;62;63;71;84;85;93;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. unfold YgCh;rewrite YgCM;reflexivity. Qed.
Definition YgCj {F}(bytes:list N)(s t:state 64 F)j:Prop:=YbS s t j \/exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ List.In(w2n b)bytes.
Definition YgCk {F} (bytes:list N)(start head:state 64 F)cut:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->YgCj bytes(dec_clock x)y j ->YDk y base/\YGX x y credit.
Theorem YgCl {F}(start head:state 64 F)cut bytes(test:N->bool):mapped start ->reached QG.entry_call start driver head -> (forall v,List.In v bytes ->test v=true ->YgCe start v) ->YgCk(filter(fun v=>negb(test v))bytes)start head cut ->YgCk bytes start head cut.
Proof.
intros M Root Rule Rest x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Rest x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as H.
destruct(classical_dec(YbS(dec_clock x)y j))as[Done|NC];[exact(H(or_introl Done))|].
destruct Pending as[Done|(pc&b&Pc&Fetch&Byte)];[contradiction|].
destruct(test(w2n b))eqn:C.
- pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
exact(YgCg start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch(Rule _ Byte C)).
- apply H;right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
apply filter_In;split;[exact Byte|now rewrite C].
Qed.
Definition YgCm {F}:=@YgCk F YgCh.
Theorem YgCn input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YgBx x) ->YgCm start head cut ->YgBo start head cut.
Proof.
intros D start M Root Block Steps.
apply(YgCc input ctxt s0 k head cut D M Root Block).
change(YgCk YgCL start head cut).
refine(YgCl start head cut YgCL(fun v=>(v=?243)||(v=?253))M Root _ Steps).
intros v _ Test;apply orb_true_iff in Test as[T|T];apply N.eqb_eq in T;subst v.
- exact(YgCf input ctxt s0 k false D M).
- exact(YgCf input ctxt s0 k true D M).
Qed.
End QbT5.
Module QbT6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlL QbSu QbSv QgZ QLt Qzk QbIW QbIV QbT5 QZ Qaw QeY Qan Qee QaF Qaa Qa3 Qap QbD Qnd Qmq QCw QYS Qbo Qbp QaP QQ QaH Qbc QJ QN QG Qar Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Lemma YgCo {F}(start e y:state 64 F)ev rec o:mapped start ->reached QG.entry_call start YsX e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->YZ e ->Y7Y e ->Yiq e ev rec ->evaluate(YsX,e)=(o,y) ->YaX o ->YiG e y ev rec.
Proof.
intros M Root Me Fr Gap Rlo Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YgBv start e y ev rec hp0 YcZ YcY _ o(proj1 M)Root Me Fr Gap Rlo(fun x z E=>Yoc e x z ev rec E) (Yffn _ e ev rec Me Fr Gap) (Y3H start e ev rec M Fr Gap)_ Ptr Hf Hlim Ste Pde As Ap Sp Pf(conj Live(N.le_refl _)) (proj1 Live)Buf Arena Run Flow).
intros x z Limit G Keep Sx Sz((_&L) &B).
change(w2n Yy)with scratchStart in Limit.
assert(Cells:forall i,i<=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply Keep;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(Yty x z ev L(Cells 32 ltac:(lia))))|].
rewrite(YP9 x z ev(Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B.
Qed.
Lemma YgCp input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YgCe start 32.
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin _ _ Run.
pose proof(YcS s ev rec(proj1 Live))as Low.
pose proof(YVU start s M(Qaw.Yaa guestAst _ s0 D)At)as Ready.
split;[exact(YfX0 input ctxt s0 k s t ev rec D At Fetch Ms Fr Gap Low(proj1 Live)Buf Arena Ready Run)|].
pose proof(Yffj start s t _ _ _ YfWw YfWv At Fetch Ms Run)as Hit.
set(e:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 32))))in*.
pose proof(YgCo start e)as K.
assert(Body:forall o y,evaluate(YsX,e)=(o,y) ->YaX o ->YiG e y ev rec)by(intros o y;exact(K y ev rec o M Hit Ms Fr Gap Low Buf Arena Ready Live)).
split.
- refine(proj2(Yffb s t ev rec _ _ _ YfWw YfWv _ Fetch Ms Fr Gap Live Run)).
intros o y E F;exact(proj1(Body o y E F)).
- refine(YgBt s t ev rec _ _ _ YfWw YfWv _ Fetch Ms Fr Gap Run).
intros o y E F;destruct(Body o y E F)as((L&_) &B);exact(conj L B).
Qed.
Definition YgCq:=filter(fun v=>negb(v=?32))YgCh.
Lemma YgCr:YgCq= [49;55;57;59;60;62;63;71;84;85;93;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. unfold YgCq;rewrite YgCi;reflexivity. Qed.
Definition YgCs {F}:=@YgCk F YgCq.
Theorem YgCt input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YgBx x) ->YgCs start head cut ->YgBo start head cut.
Proof.
intros D start M Root Block Steps.
apply(YgCn input ctxt s0 k head cut D M Root Block).
refine(YgCl start head cut YgCh(fun v=>v=?32)M Root _ Steps).
intros v _ Test;apply N.eqb_eq in Test;subst v;exact(YgCp input ctxt s0 k D M).
Qed.
End QbT6.
Module QbT7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QlL QbSt QbSu QbT6 QgZ Qeb QLt Qzk QbIW QbIV QbT5 QbDl QZ Ql5 QeY Qee QaF Qaa Qa3 Qap QbD Qbo Qbp QaP QQ QbDD Qnf QaH Qbc QJ QN QG Qmc Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Lemma YgCu {F}(start e y:state 64 F)ev rec cur gas o:mapped start ->reached QG.entry_call start YPX e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yiq e ev rec ->evaluate(YPX,e)=(o,y) ->YaX o ->YiG e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(YgBq start e y YPX YfO3 ev rec _ o rdc_copy_checked(proj1 Cs)Root M Fr Gap(fun x z E=>Yoc e x z ev rec E) (Yffn _ e ev rec M Fr Gap) (Y3H start e ev rec Cs Fr Gap)_ _(conj Live(N.le_refl _))(proj1 Live)Buf Arena Run Flow).
- intros q Mark x r z At Bx Body Fl;exact(YfOF e ev cur gas M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz((_&L) &B).
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo&Hi).
assert(Cells:forall i,i<=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply W;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(Yty x z ev L(Cells 32 ltac:(lia))))|].
rewrite(YP9 x z ev(Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B.
Qed.
Lemma YgCv input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YgCe start 62.
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin Meter Eq Run.
pose proof(YcS s ev rec(proj1 Live))as Low.
destruct(Ywc s ev Buf Arena(proj1(Ysc origin s Meter Eq)ev(proj1(proj1(proj1 Live)))))as(Lc&Gc&Gc2&Alc&Rfc).
split;[exact(YfON input ctxt s0 k s t ev rec _ _ D At Fetch Ms Fr Gap(proj1 Live)Buf Arena Lc Gc Gc2 Alc Rfc Run)|].
pose proof(Yffj start s t _ _ _ rdc_nullary rdc_lookup At Fetch Ms Run)as Hit.
set(e:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 62))))in*.
pose proof(YgCu start e)as K.
assert(Body:forall o y,evaluate(YPX,e)=(o,y) ->YaX o ->YiG e y ev rec)by(intros o y;exact(K y ev rec _ _ o M Hit Ms Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live)).
split.
- refine(proj2(Yffb s t ev rec _ _ _ rdc_nullary rdc_lookup _ Fetch Ms Fr Gap Live Run)).
intros o y E F;exact(proj1(Body o y E F)).
- refine(YgBt s t ev rec _ _ _ rdc_nullary rdc_lookup _ Fetch Ms Fr Gap Run).
intros o y E F;destruct(Body o y E F)as((L&_) &B);exact(conj L B).
Qed.
Lemma YgCw {F}(start e y:state 64 F)ev rec cur gas o:mapped start ->reached QG.entry_call start Yxo e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yiq e ev rec ->evaluate(Yxo,e)=(o,y) ->YaX o ->YiG e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YgBr start e y ev rec hp0 cur gas _ o(proj1 Cs)Root M Fr Gap Rlo(fun x z E=>Yoc e x z ev rec E) (Yffn _ e ev rec M Fr Gap) (Y3H start e ev rec Cs Fr Gap)_ Lc Gc Gc2 Alc Rfc Ptr High(conj Live(N.le_refl _))(proj1 Live)Buf Arena Run Flow).
- intros x z Gl W Sx Sz((_&L) &B).
assert(Cells:forall i,i<=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply W;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(Yty x z ev L(Cells 32 ltac:(lia))))|].
rewrite(YP9 x z ev(Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B.
Qed.
Lemma YgCx input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YgCe start 94.
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin Meter Eq Run.
pose proof(YcS s ev rec(proj1 Live))as Low.
destruct(Ywc s ev Buf Arena(proj1(Ysc origin s Meter Eq)ev(proj1(proj1(proj1 Live)))))as(Lc&Gc&Gc2&Alc&Rfc).
split;[exact(YfUV input ctxt s0 k s t ev rec _ _ D At Fetch Ms Fr Gap Low(proj1 Live)Buf Arena Lc Gc Gc2 Alc Rfc Run)|].
pose proof(Yffj start s t _ _ _ mcopy_nullary mcopy_lookup At Fetch Ms Run)as Hit.
set(e:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 94))))in*.
pose proof(YgCw start e)as K.
assert(Body:forall o y,evaluate(Yxo,e)=(o,y) ->YaX o ->YiG e y ev rec)by(intros o y;exact(K y ev rec _ _ o M Hit Ms Fr Gap Low Buf Arena Lc Gc Gc2 Alc Rfc Live)).
split.
- refine(proj2(Yffb s t ev rec _ _ _ mcopy_nullary mcopy_lookup _ Fetch Ms Fr Gap Live Run)).
intros o y E F;exact(proj1(Body o y E F)).
- refine(YgBt s t ev rec _ _ _ mcopy_nullary mcopy_lookup _ Fetch Ms Fr Gap Run).
intros o y E F;destruct(Body o y E F)as((L&_) &B);exact(conj L B).
Qed.
Definition YgCy:=filter(fun v=>negb((v=?62)||(v=?94)))YgCq.
Lemma YgCz:YgCy= [49;55;57;59;60;63;71;84;85;93;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. unfold YgCy;rewrite YgCr;reflexivity. Qed.
Definition YgD0 {F}:=@YgCk F YgCy.
Theorem YgD1 input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YgBx x) ->YgD0 start head cut ->YgBo start head cut.
Proof.
intros D start M Root Block Steps.
apply(YgCt input ctxt s0 k head cut D M Root Block).
refine(YgCl start head cut YgCq(fun v=>(v=?62)||(v=?94))M Root _ Steps).
intros v _ Test;apply orb_true_iff in Test as[T|T];apply N.eqb_eq in T;subst v.
- exact(YgCv input ctxt s0 k D M).
- exact(YgCx input ctxt s0 k D M).
Qed.
End QbT7.
Module QbT8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QrV Q3J QO8 QBV QT Ql5 QU Qb1 Qi9 Qaa Qap QbD QAb QaV Qbo QQ Qzo Qbe Qbc Qfx Qhq Qac Qaq QJ QbK Qaj Qbv QY QN QG QdU QJU QHv Qmc Qak Qqb Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YgD2 {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop)o:Yjk mark(effect_function(YfOS w)5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(YAS f=true \/f=strlit "charge_gas") ->YJ site f args ->YcR body e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydm u ->mapped u ->P u ->YaE u ev rec ->Yad u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->Ykx e x ev rec ->evaluate(q,x)=(r,z) ->YaX r ->globals z=globals x/\Yeh x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) -> (forall site args x p ls rt r z,reached body e site x ->YJ site w args ->Ykx e x ev rec ->QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->globals z=globals x/\Yeh x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) -> (forall x z,globals z=globals x ->Yeh x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->Yad x ev ->YaE x ev rec ->YaE z ev rec ->P x ->P z) ->P e ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(body,e)=(o,y) ->YaX o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Ykx e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YFs e x z ev rec D Bx))).
refine(proj1(YCA body e Q T _(Yqm _ _ Q T(YfOS w)_ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfOS,YZR in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YPi Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRb _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ylq _(YkU 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G&W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Ykx e z ev rec)by(apply(Y96 e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Ykx e z ev rec)by(apply(Y96 e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
End QbT8.
Module QYG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QlL QbT7 QbSu QgZ Qeb QLt Qzk QbIW QbT5 QeJ QbT8 QXc QZ Ql5 QgH Qb1 Qee QaF Qaa Qa3 Qap QbD QaV Qbo QTR Qbp QaP QQ QaH Qbc Qac Qay QJ Qaj QY QN QG Qao Qmc QfP Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Lemma YgD3 {F}(start e y:state 64 F)ev rec cur gas bs o:mapped start ->reached QG.entry_call start YJq e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->Yiq e ev rec ->evaluate(YJq,e)=(o,y) ->YaX o ->YiG e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(YgD2 start e y YJq(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked(proj1 Cs)Root M Fr Gap(fun x z E=>Yoc e x z ev rec E) (Yffn _ e ev rec M Fr Gap) (Y3H start e ev rec Cs Fr Gap)_ _ _(conj Live(N.le_refl _))(proj1 Live)Buf Arena Run Flow).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfOR e ev cur gas bs M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz((_&L) &B).
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo&Hi).
assert(Cells:forall i,i<=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply W;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(Yty x z ev L(Cells 32 ltac:(lia))))|].
rewrite(YP9 x z ev(Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B.
Qed.
Lemma metered_dispatch {F}(s t:state 64 F)ev rec op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->YiG s z ev rec) ->evaluate(Yz,s)=(None,t) ->YiG s t ev rec.
Proof.
intros Fetch M Fr Gap Action Call.
set(en:=Ya2 s op)in*.
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as((Lz&Al) &Pay);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(QfP.exception_table_frame entry u ev rec err v Mz Empty Ev Cur Fr Gap Arg Body)as(_&Kept).
apply(Yoc s u t ev rec(f_equal(@Yx _)End));split.
2:{ exact(N.le_trans _ _ _(YgBs entry u ev rec err v Mz Fr Gap Lz Arg Body)Pay). }
split.
+exact(YdzT entry u ev rec err v Mz Fr Gap Lz Arg Body).
+apply(Yty z u ev Al);apply Kept.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq.
*cbn in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
*rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgD4 input ctxt s0 k(data:bool):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YgCe start(if data then 55 else 57).
Proof.
intros D start M s t ev rec At Fetch Ms Fr Gap Live Buf Arena origin Meter Eq Run.
assert(Fetch':eval s Yar=Some(ValWord(copy_code data)))by(destruct data;exact Fetch).
destruct(Ywc s ev Buf Arena(proj1(Ysc origin s Meter Eq)ev(proj1(proj1(proj1 Live)))))as(Lc&Gc&Gc2&Alc&Rfc).
split;[exact(YfOf input ctxt s0 k s t data ev rec _ _ D At Fetch' Ms Fr Gap(proj1 Live)Buf Arena Lc Gc Gc2 Alc Rfc Run)|].
assert(Action:forall z r,evaluate(dispatcher,Ya2 s(copy_code data))=(r,z) ->Yah r ->YiG s z ev rec).
{ intros z r Step Flow.
apply(YfOb s t data _ z r Ms Fetch' Run(fun x y E=>Yoc s x y ev rec(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaX o)by(destruct o;exact Good||contradiction).
destruct(YgD3 start e y ev rec _ _(n2w 3)o M(reached_trans _ _ _ _ _ _ At Hit)(path_mapped _ _ _ _ Ms Hit)Fr Gap Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(YrJ s e ev rec MG Live)Body Fl)as(L&Pay).
split;[exact L|].
rewrite(YP9 s e ev(Gs 64)(Gs 192))in Pay;exact Pay. }
destruct(metered_dispatch s t ev rec _ Fetch' Ms Fr Gap Action Run)as((_&Al) &Pay);exact(conj Al Pay).
Qed.
Definition YgD5:=filter(fun v=>negb((v=?55)||(v=?57)))YgCy.
Lemma YgD6:YgD5=Yf2.
Proof. unfold YgD5;rewrite YgCz;reflexivity. Qed.
Definition YgD7 {F}:=@YgCk F Yf2.
Theorem YgD8 input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YgBx x) ->YgD7 start head cut ->YgBo start head cut.
Proof.
intros D start M Root Block Steps.
apply(YgD1 input ctxt s0 k head cut D M Root Block).
unfold YgD7 in Steps;rewrite<-YgD6 in Steps.
refine(YgCl start head cut YgCy(fun v=>(v=?55)||(v=?57))M Root _ Steps).
intros v _ Test;apply orb_true_iff in Test as[T|T];apply N.eqb_eq in T;subst v.
- exact(YgD4 input ctxt s0 k true D M).
- exact(YgD4 input ctxt s0 k false D M).
Qed.
End QYG.
Module QbT9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Import QbDt QbBC.
Import QbDu QbE0 Qbo Qjy QU QQ Qap QaG.
Import Parameters.
Import QbE2 Qac QeS QaG QU Qab.
Import finite_map alist.
Import list.
Theorem YgD9 {F}(en x t:state 64 F)args ev r:mapped en ->YF x ev ->lreach log_body en(panLang.Call(Some(None,None))(strlit "log_append")args)x ->evaluate(panLang.Call(Some(None,None))(strlit "log_append")args,x)=(r,t) ->YaX r ->exists u z log rv,Ya u(strlit "e")ev/\Ya u(strlit "log")log/\mapped u/\ Yj u=Yj x/\evaluate(Yh guestFn_log_append,u)=(Some(panSem.Return rv),z) /\Yj t=Yj z.
Proof.
intros M Ev At Run Flow.
pose proof(Y8 _ _ _ _ At)as R;pose proof(path_mapped _ _ _ _ M R)as X.
pose proof(Ygi _ _ _ _ _ _ At(conj eq_refl eq_refl))as Sites.
change(List.In args[[Var Global(strlit "ev");Var Local(strlit "log")]])in Sites;destruct Sites as[<-|[]].
destruct(YfQA x t _ _ r(proj1 X) (or_intror(or_intror(or_introl eq_refl)))Run Flow)as(body&ls&rt&rv&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold YF in Ev;rewrite Ev in Args.
destruct(FLOOKUP(locals x)(strlit "log"))as[value|]eqn:Read;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 X:code x=Yi),Fn in Look.
destruct(_&&_)%bool eqn:B in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as(_&Sh);apply bool_decide_spec in Sh.
assert(Shv:One=shape_of value)by(inversion Sh as[|? ? ? ? ? Tail];subst;inversion Tail;subst;assumption).
destruct value as[[log]|fields|name fields];cbn[shape_of]in Shv;try discriminate Shv.
lazymatch type of Exec with evaluate(_,?u)=_=>exists u,z,log,rv end.
split;[|split;[|exact(conj X(conj eq_refl(conj Exec eq_refl)))]];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QbT9.
Module QbTA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QbAu QbAY QZ QT QU QbBR Qap QQ QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Definition YgDA {F}(en x:state 64 F)l(floor:N)(hp:word 64):Prop:=forall data cap,Yl x l 0=panSem.Word data ->Yl x l 16=panSem.Word(n2w cap) ->cap<dimword 64 -> (Yl en l 0=panSem.Word data/\Yl en l 16=panSem.Word(n2w cap)) \/ (floor<=w2n data/\w2n data+8*cap<=w2n hp/\2<=cap/\(3<=cap \/Yl en l 16=panSem.Word(n2w 1))).
Lemma YgDB {F}(s:state 64 F)l floor hp:YgDA s s l floor hp.
Proof. intros d c D C _;now left. Qed.
Lemma YgDC {F}(en s t:state 64 F)l floor hp top:YgDA en s l floor hp ->w2n hp<=w2n top -> (forall i,i=0 \/i=16 ->Yl t l i=Yl s l i) ->YgDA en t l floor top.
Proof.
intros O Grow Keep d c D C Small.
rewrite Keep in D,C by auto.
destruct(O d c D C Small)as[Old|(Low&Bound&Size)];[now left|right;split;[exact Low|split;[lia|exact Size]]].
Qed.
Lemma YgDD {F}(en s t:state 64 F)ev l floor hp stop P entry rv:mapped s ->YH ev ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Yl s ev 88=panSem.Word l ->floor<=w2n hp ->YHI s ev l hp P ->YgDA en s l floor hp ->Yn t stop ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YgDA en t l floor stop.
Proof.
intros M Fe E Log L Low(data&n&c&H&Lim&V&Pos&Fit&Sl&Le&Span&_)O End Run.
pose proof Fe as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Size:16*c<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
pose proof V as(V0&V8&V16).
destruct(Yf77 s t ev entry l data hp n c rv M H Lim Sl Pos Fit Span ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log L V Run)as((H0&_&H16) &_).
destruct(Yf8y s t ev l hp n c rv M E L V8 V16 Fit Size H Lim Run)as(top&Ptr&Gain).
unfold Yn in Ptr,End;rewrite End in Ptr;injection Ptr as<-.
intros d cap D C Small.
rewrite H0 in D;injection D as<-.
destruct(n<?c)eqn:Spare.
- assert(H16':Yl t l 16=panSem.Word(n2w c))by exact H16.
assert(Ec:(n2w c:word 64)=n2w cap)by congruence.
apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by lia;subst cap.
destruct(O data c V0 V16 Small)as[Old|(Bound&Hi&Rest)];[now left|right;split;[exact Bound|split;[lia|exact Rest]]].
- assert(H16':Yl t l 16=panSem.Word(n2w(2*c)))by exact H16.
assert(Ec:(n2w(2*c):word 64)=n2w cap)by congruence.
apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by lia;subst cap.
right;split;[exact Low|split;[lia|split;[lia|]]].
destruct(N.eq_dec c 1)as[One|Big];[right|left;lia].
destruct(O data c V0 V16 ltac:(lia))as[(_&Cap)|(_&_&N&_)];[now rewrite One in Cap|lia].
Qed.
End QbTA.
Module QbTB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QbBS QZ QT QU Qgp Qaa QbBR Qap QbDs QQ QN QbOy QbGB Qae QbTA.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Definition log_guard {F}(en:state 64 F)ev rec l(floor:N)(P:word 64->Prop)(x:state 64 F):=Y75 en ev rec l x/\ FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\ FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ (forall a,P a ->memory x a=memory en a) /\ (forall i,i=112 \/i=168 \/i=176 ->Yl x ev i=Yl en ev i) /\ exists hp,floor<=w2n hp/\YgDA en x l floor hp/\YHI x ev l hp P.
Lemma YgDE {F}(en x t:state 64 F)ev rec l floor P:log_guard en ev rec l floor P x ->Y75 en ev rec l t ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") -> (forall a,P a ->memory t a=memory x a) -> (forall i,i=112 \/i=168 \/i=176 ->Yl t ev i=Yl x ev i) -> (forall i,i=0 \/i=8 \/i=16 ->Yl t l i=Yl x l i) -> (forall hp,Yn x hp ->w2n hp<=scratchStart ->exists stop,Yn t stop/\w2n hp<=w2n stop<=scratchStart) ->log_guard en ev rec l floor P t.
Proof.
intros(_&B&T&Keep&Slots&hp&Low&Origin&St)Meter Bs Ts Mem K Header Grow.
pose proof St as(_&_&_&H&Hi&_).
destruct(Grow hp H Hi)as(stop&Ptr&R).
split;[exact Meter|rewrite Bs,Ts;split;[exact B|split;[exact T|split]]].
- intros a A;rewrite Mem by assumption;auto.
- split;[intros i I;rewrite K by assumption;auto|].
exists stop;split;[lia|split].
+exact(YgDC en x t l floor hp stop Origin(proj1 R) (fun i I=>Header i ltac:(tauto))).
+exact(YfaJ x t ev l hp stop P P St Ptr R(fun _ A=>A)Header).
Qed.
Lemma YgDF {F}(en s t:state 64 F)ev rec l floor P entry rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->log_guard en ev rec l floor P s ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->log_guard en ev rec l floor P t.
Proof.
intros M Fe Gap E Log(Meter&B&T&W&Slots&hp&Low&Origin&St)Run.
pose proof Meter as((_&_&_&L) &_).
pose proof Fe as(_&Top&_).
destruct(YfCP s t ev entry l hp rv P M Top E Log L St Run)as(stop&Storage&_&Growth&_&Keep).
split;[exact(Yfzz en s t ev rec l entry rv M Fe Gap E Log Meter Run)|].
rewrite(YfPT s t _(strlit "bs")(proj1 M)ltac:(cbn;tauto)Run), (YfPT s t _(strlit "ts")(proj1 M)ltac:(cbn;tauto)Run).
split;[exact B|split;[exact T|split]].
- intros a A;rewrite Keep by(now left);auto.
- split.
2:{ exists stop;split;[lia|split;[|exact Storage]].
pose proof Storage as(_&_&_&End&_).
exact(YgDD en s t ev l floor hp stop P entry rv M Fe E Log L Low St Origin End Run). }
intros i I;rewrite<-(Slots i I);unfold Yl;apply Keep;right.
change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbTB.
Module QbTC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import Qbt Qfa QrV QZ QT Qi9 Qaa Qap Qcf QAb QCw QAB QbDu QQ Qbu Qax Qhq Qac Qe0 Qaq QJ QbK QY QN QG Qkh Qak Qad QbTB QbOz QMy Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YgDG {F}(start en:state 64 F)ev rec l floor(P:word 64->Prop): (forall a,P a ->w2n a+8<=floor) ->floor<=scratchStart ->mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,YfPh f=true ->YJ site f args ->YcR(Yh guestFn_op_log)en(log_guard en ev rec l floor P)site f args.
Proof.
intros Below Bound Ms Root M Fe Gap site f args B Here x p ls rt r t At Guard Enter Body Fl.
pose proof Guard as(Meter&_).
pose proof Meter as((Sx& (Low&Own) &Pl&L) &Bf&Ba&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Yg01 start en ev rec l Ms Root M Fe Gap site f args B Here x p ls rt r t At Meter Enter Body Fl)as Mt.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Own as(l0&d&n&c&LL&_&_&Top&_);rewrite L in LL;injection LL as<-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Header:forall i,i<=16 ->w2n(l+n2w i)%w=w2n l+i)by(intros;apply Yq;pose proof(w2n_lt ev);lia).
assert(Same:memory t=memory x/\globals t=globals x ->log_guard en ev rec l floor P t).
{ intros(Mem&G);eapply(YgDE en x t ev rec l floor P Guard Mt);try now rewrite G.
- intros;now rewrite Mem.
- intros;unfold Yl;now rewrite Mem.
- intros;unfold Yl;now rewrite Mem.
- intros h H R;exists h;unfold Yn;rewrite G;split;[exact H|lia]. }
assert(Stack:YcN f=true ->log_guard en ev rec l floor P t).
{ intros Se.
destruct(YDF _ en x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_&Keys&Heap).
apply(YgDE en x t ev rec l floor P Guard Mt).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a A;apply Heap;specialize(Below a A);lia.
- intros i I.
assert(K:Yna ev rec(ev+n2w i)%w).
{ split;[right;rewrite Off by lia;lia|intros j J E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J;intuition lia);cbn in J;intuition lia]. }
assert(Bank:YvG x ev(ev+n2w i)%w).
{ intros base cap H T.
destruct(proj1 Sx)as(_&_&_&base' &sp&cap' &fp&top&B1&_&B2&_&_&_&Fit&_).
rewrite H in B1;rewrite T in B2;injection B1 as<-;injection B2 as<-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(YD9 _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
- intros i I;specialize(Header i ltac:(lia)).
assert(K:Yna ev rec(l+n2w i)%w).
{ split;[right;lia|intros j J E;apply(f_equal w2n)in E;rewrite Header,Off in E by(cbn in J;intuition lia);lia]. }
assert(Bank:YvG x ev(l+n2w i)%w).
{ intros base cap H T;destruct(Pl base cap H T);lia. }
exact(proj2(proj2(YD9 _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
- intros h H R;exists h;unfold Yn;rewrite Keys by(cbn;tauto);split;[exact H|lia]. }
apply Ync in B;cbn in B.
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- apply Stack;reflexivity.
- exact(Same(YAW x t _ args p ls rt r YfPG(proj1 Mx)Enter Body)).
- apply Stack;reflexivity.
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfOy _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Yey Look)as(bytes& -> &Arg& ->).
destruct(Yd8(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1&Ptr&Grow&Hi&_&Mem&G).
apply(YgDE en x t ev rec l floor P Guard Mt).
+rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|];[discriminate|reflexivity].
+rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|];[discriminate|reflexivity].
+intros;rewrite Mem;reflexivity.
+intros;unfold Yl;rewrite Mem;reflexivity.
+intros;unfold Yl;rewrite Mem;reflexivity.
+intros h H R;change(Yn x h1)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists(Yac h bytes);split;[unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[|Ne];[reflexivity|contradiction Ne;reflexivity]|].
change scratchStart with(w2n Yy)in*;specialize(Grow R);lia.
- set(u:=set_locals ls(dec_clock x))in*.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(Ys4 start u(proj1 Ms)Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Keys&Hz&Heap).
apply(YgDE en x t ev rec l floor P Guard Mt).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros a A;apply Heap;specialize(Below a A);lia.
+intros i I;unfold Yl;apply Hz;[rewrite Off by lia;lia|..];intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia.
+intros i I;unfold Yl;apply Hz;[rewrite Header by lia;lia|..];intro E;apply(f_equal w2n)in E;rewrite Header,Off in E by lia;lia.
+intros h H R;exists h;unfold Yn;rewrite Keys by(cbn;tauto);split;[exact H|lia].
- exact(Same(YAW x t _ args p ls rt r YfPH(proj1 Mx)Enter Body)).
- apply Stack;reflexivity.
Qed.
End QbTC.
Module QbTD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QAx QbOy QbOz Qtq QLt QYG QZ QT QU QmM QeY QdM Qee QaF Qaa Qap QaG QbD QaV Qbo QbE4 QbE7 QbDr QQ Qbu Qbc QbT9 QJ QbK Qab Qaj QaS Qgz QY QN QG Qge QdU Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgDH {F}(en x t:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->globals t=globals x -> (forall a,scratchStart<=w2n a ->memory t a=memory x a) ->Y75 en ev rec l x ->Y75 en ev rec l t.
Proof.
intros Fe Gap G K((Sx&Logs) &Buf&Arena&Obs&Gas).
pose proof(YcS x ev rec Sx)as Low.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(Ydzl x t ev rec Fe Gap G(fun a B=>K a ltac:(lia))Sx)as St.
destruct(YfPQ x t ev Fe G K Buf Arena)as(Bt&At).
split;[split;[exact St|]|split;[exact Bt|split;[exact At|split]]].
- apply(Yg00 x t ev rec l Fe Logs);[intros i I;apply K;rewrite Off by(cbn in I;intuition lia);lia|intros a H;apply K;lia].
- intros a A;rewrite K;[exact(Obs a A)|].
destruct A as([(i&H& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- refine(Yrh en x t ev rec Gas St _);intros i H;apply K;rewrite Off by lia;lia.
Qed.
Lemma YgDI {F}(start en:state 64 F)ev rec l nt gas height:mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YF en ev ->YZ en ->Yl en ev 16=Word height ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->Yez(Yh guestFn_op_log)en(Y75 en ev rec l)(Yh guestFn_op_log).
Proof.
intros Ms Root M Fe Gap Nt Bound Ev(hp&fp&sp& (H&_) & (_&Hi&_))Height G Gas.
assert(Al:YaJ(w2n hp)(globals en))by(exists hp;split;[exact H|split;[lia|exact Hi]]).
apply(YfQL en nt(w2n hp)ev gas height _ M Nt Bound Al Fe Ev Height G Gas).
- intros x y Eq _ _;exact(YgDH en x y ev rec l Fe Gap(f_equal snd Eq) (fun a _=>f_equal(fun m=>fst m a)Eq)).
- intros x y Eq _ _ Keep;exact(YgDH en x y ev rec l Fe Gap Eq(fun a A=>Keep a(or_intror A))).
- exact(Yg01 start en ev rec l Ms Root M Fe Gap).
- intros x r y R Lx Run Flow.
destruct(YgD9 en x y _ ev r M(proj1(proj1(proj1(proj1 Lx))))R Run Flow)as(u&z&entry&rv&E&Lg&Mu&Pre&Exec&Post).
assert(Lu:Y75 en ev rec l u)by(change(Y75 en ev rec l(Yj u));rewrite Pre;exact Lx).
change(Y75 en ev rec l(Yj y));rewrite Post;exact(Yfzz en u z ev rec l entry rv Mu Fe Gap E Lg Lu Exec).
Qed.
Theorem YgDJ {F}(start a out:state 64 F)root stack ev rec tail l op gas height:mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad a ev ->YZ a ->Yl a ev 16=Word height ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->YdU a ev ->evaluate(Yz,a)=(None,out) ->YdX a out ev rec/\YdU out ev/\spendable out ev<=spendable a ev.
Proof.
intros Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(P:=fun z:state 64 F=>YdX a z ev rec/\YiG a z ev rec).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y SF(B&G);split;[exact(YsT a x y ev rec(f_equal(@Yx _)SF)B)|exact(Yoc a x y ev rec(f_equal(@Yx _)SF)G)]. }
set(en_d:=Ya2 a(n2w op)).
pose proof(Yjn _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfQS en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yj en=Yj a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(YfR a en root stack ev rec tail l N MG Dom Lx)as Xen.
pose proof Xen as(Sen&Pen&_).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yad en ev)by exact(Yem a en ev MG Bf).
assert(Baen:YZ en)by(unfold YZ,YaH in*;rewrite G;exact Ba).
assert(H16e:Yl en ev 16=Word height)by(unfold Yl in*;rewrite Mem;exact H16).
assert(G64e:Yl en ev 64=Word gas)by(unfold Yl in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y75 en ev rec l en).
{ split;[exact(conj Sen(Yfzy en ev rec tail l Fe Xen))|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(Yoc a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))))|apply N.le_refl]. }
pose proof(YgDI start en ev rec l _ gas height Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaX o)by(destruct o;[exact Fl|contradiction Fl]).
destruct(PP en o zz(reached_root _ _)L0 Body Lf)as((Sz&_) &_&_&Oz&Wz).
split;[split;[exact Sz|intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem)]|].
exact(YIx a en zz ev rec(Yoc a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _)))Wz). }
split;[exact(Y7D a out ev rec _ Fetch M Fe Gap(fun z r E G=>proj1(Transfer z r E G))Call)|].
destruct(metered_dispatch a out ev rec _ Fetch M Fe Gap(fun z r E G=>proj2(Transfer z r E G))Call)as((_&L) &B).
exact(conj L B).
Qed.
End QbTD.
Module QbTE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QZ QT QU Qee Qaa Qap QaG QbE4 QQ Qbu Qbc QbT9 QJ QbK Qab QaS QN QG Qar QbTB QbTC QbTD Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgDK {F}(en x t:state 64 F)ev rec l floor(P:word 64->Prop):YH ev ->w2n rec+104<=w2n ev ->(forall a,P a ->w2n a+8<=floor) ->globals t=globals x ->(forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory t a=memory x a) ->log_guard en ev rec l floor P x ->log_guard en ev rec l floor P t.
Proof.
intros Fe Gap Low G K Guard.
pose proof Fe as(Pf&Top&_);change scratchEnd with 2965299200 in Top.
pose proof Guard as(_&_&_&_&_&hp&_&_&St).
pose proof St as(d&n&c&_&_&_&_&_&Sl&Le&_).
apply(YgDE en x t ev rec l floor P Guard(YgDH en x t ev rec l Fe Gap G(fun a A=>K a(or_intror A))(proj1 Guard))).
- now rewrite G.
- now rewrite G.
- intros;apply K;left;auto.
- intros i I;unfold Yl;apply K;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;unfold Yl;apply K;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros h H R;exists h;unfold Yn;rewrite G;split;[exact H|lia].
Qed.
Lemma YgDL {F}(start en:state 64 F)ev rec l nt gas height hp(P:word 64->Prop):Yn en hp ->w2n hp<=scratchStart ->(forall a,P a ->w2n a+8<=w2n hp) ->mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YF en ev ->YZ en ->Yl en ev 16=Word height ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->Yez(Yh guestFn_op_log)en(log_guard en ev rec l(w2n hp)P)(Yh guestFn_op_log).
Proof.
intros H Hi Below Ms Root M Fe Gap Nt Bound Ev Arena Height G Gas.
assert(Al:YaJ(w2n hp)(globals en))by(exists hp;split;[exact H|split;[lia|exact Hi]]).
apply(YfQL en nt(w2n hp)ev gas height _ M Nt Bound Al Fe Ev Height G Gas).
- intros x y Eq _ _;exact(YgDK en x y ev rec l _ P Fe Gap Below(f_equal snd Eq) (fun a _=>f_equal(fun m=>fst m a)Eq)).
- intros x y Eq _ _ Keep;exact(YgDK en x y ev rec l _ P Fe Gap Below Eq Keep).
- exact(YgDG start en ev rec l _ P Below Hi Ms Root M Fe Gap).
- intros x r y R Lx Run Flow.
destruct(YgD9 en x y _ ev r M(proj1(proj1(proj1(proj1(proj1 Lx)))))R Run Flow)as(u&z&entry&rv&E&Lg&Mu&Pre&Exec&Post).
assert(Lu:log_guard en ev rec l(w2n hp)P u)by(change(log_guard en ev rec l(w2n hp)P(Yj u));rewrite Pre;exact Lx).
change(log_guard en ev rec l(w2n hp)P(Yj y));rewrite Post;exact(YgDF en u z ev rec l _ P entry rv Mu Fe Gap E Lg Lu Exec).
Qed.
End QbTE.
Module QbTF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QZ QT QU Qee Qap QaG QbE4 QQ Qbu Qbc QbT9 QJ QbK Qab QaS QN QG QbTB QbTC Qae QbTE QbDs QBh QaR Qb56.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgDM op:160<=op<=164 ->YVs(n2w op)=true.
Proof.
intros R;assert(op=160 \/op=161 \/op=162 \/op=163 \/op=164)by lia.
destruct H as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity.
Qed.
Definition YgDN(hp a:word 64):=w2n a+8<=w2n hp.
Lemma YgDO {F}(en x:state 64 F)ev rec tail l hp bs tx msg fence first owns:Y7 en bs tx msg fence first owns ->Yn en hp ->YvQ en ev rec tail ->YfQE en hp bs tx msg owns ev rec tail l x ->log_guard en ev rec l(w2n hp)(YfPU en hp bs tx msg owns tail)x ->YfPV en x ev hp bs tx msg owns tail.
Proof.
intros Rt H Pen((_& (Act&_) &_&L) &_) (_&_&_&_&_&h&_&_&d&n&c&_&_& (Data&_&Cap) &Pos&_&_&_&End&Clear)l0 data count cap Slot(D&_&C)Fit Low.
rewrite L in Slot;injection Slot as<-.
rewrite Data in D;injection D as<-.
rewrite Cap in C;injection C as Eq.
assert(Small:cap<dimword 64/\c<dimword 64)by(pose proof(w2n_lt l);lia).
rewrite !N.mod_small in Eq by lia;subst cap.
split.
- destruct Act as(tab&keys&nodes&ord&max&size&stride&_&_&_&_&_&_&Cl).
destruct(proj2(Cl l d c L Data Cap(proj2 Small))Low(c-1)ltac:(lia))as((cursor&_&Bound&Limit) &_).
change(w2n cursor<=scratchStart)in Limit;lia.
- intros a A;exact(proj2(Clear a A)).
Qed.
Lemma YgDP {F}(start en:state 64 F)root stack ev rec tail l hp bs tx msg fence first owns nt gas height:mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->nested_frames root stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yn en hp ->w2n hp<=scratchStart ->YvQ en ev rec tail ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YF en ev ->Yl en ev 16=Word height ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->Yez(Yh guestFn_op_log)en(fun x=>YfQE en hp bs tx msg owns ev rec tail l x/\ log_guard en ev rec l(w2n hp)(YfPU en hp bs tx msg owns tail)x)(Yh guestFn_op_log).
Proof.
intros Ms Root M N Rt H Hi Pen Nt Bound Ev Height G Gas.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(Al:YaJ(w2n hp)(globals en))by(exists hp;split;[exact H|split;[lia|exact Hi]]).
pose proof(YfPW en hp bs tx msg fence first owns ev rec tail Rt H Pen)as Below.
apply(YfQL en nt(w2n hp)ev gas height _ M Nt Bound Al Fe Ev Height G Gas).
- intros x y Eq D B(L&W);split;[exact(YfQF en x y root stack hp bs tx msg owns ev rec tail l N Eq D B L)|].
exact(YgDK en x y ev rec l _(YfPU en hp bs tx msg owns tail)Fe Gap Below(f_equal snd Eq) (fun a _=>f_equal(fun m=>fst m a)Eq)W).
- intros x y Eq D B Keep(L&W);split;[exact(YfQG en x y root stack hp bs tx msg fence first owns ev rec tail l N Rt H Pen Eq D B Keep L)|].
exact(YgDK en x y ev rec l _(YfPU en hp bs tx msg owns tail)Fe Gap Below Eq Keep W).
- intros site f args B Here x p ls rt r t At(L&W)Enter Body Fl;split.
+exact(log_calls start en root stack ev rec tail l hp bs tx msg fence first owns(proj1 Ms)Root M N Rt H site f args B Here x p ls rt r t At L Enter Body Fl).
+exact(YgDG start en ev rec l _(YfPU en hp bs tx msg owns tail)Below Hi Ms Root M Fe Gap site f args B Here x p ls rt r t At W Enter Body Fl).
- intros x r y R(L&Lx)Run Flow;split.
{ exact(YfQN en x y root stack ev rec tail l hp bs tx msg fence first owns r M N Rt H Pen R L(YgDO en x ev rec tail l hp bs tx msg fence first owns Rt H Pen L Lx)Run Flow). }
destruct(YgD9 en x y _ ev r M(proj1(proj1(proj1(proj1(proj1 Lx)))))R Run Flow)as(u&z&entry&rv&E&Lg&Mu&Pre&Exec&Post).
assert(Lu:log_guard en ev rec l(w2n hp)(YfPU en hp bs tx msg owns tail)u)by(change(log_guard en ev rec l(w2n hp)(YfPU en hp bs tx msg owns tail)(Yj u));rewrite Pre;exact Lx).
change(log_guard en ev rec l(w2n hp)(YfPU en hp bs tx msg owns tail)(Yj y));rewrite Post;exact(YgDF en u z ev rec l _(YfPU en hp bs tx msg owns tail)entry rv Mu Fe Gap E Lg Lu Exec).
Qed.
End QbTF.
Module QbTG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QbOy QLt QZ QT QU QeY QdM Qee QaF Qaa Qap QbD QaV Qbo QbE7 QQ Qbu Qbc QJ Qab Qaj Qgz QY QN QG QdU Qar QbTB QbTD Qae QbTE QbBR Qct QgH QfP Qay Qao QbTA.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YgDQ {F}(a z:state 64 F)ev rec(hp:word 64) (Q:word 64->Prop):=Ya9 z ev rec/\ FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals a)(strlit "bs") /\ FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals a)(strlit "ts") /\ (forall c,Q c ->memory z c=memory a c) /\ (forall i,i=112 \/i=168 \/i=176 ->Yl z ev i=Yl a ev i) /\ exists stop,Yn z stop/\aligned 3 stop/\w2n hp<=w2n stop<=scratchStart.
Theorem YgDR {F}(start a out:state 64 F)root stack ev rec tail l op gas height(hp:word 64) (Q:word 64->Prop):YHI a ev l hp Q ->mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad a ev ->YZ a ->Yl a ev 16=Word height ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->YdU a ev ->evaluate(Yz,a)=(None,out) ->YgDQ a out ev rec hp Q.
Proof.
intros Storage Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Storage as(data&count&cap&H&Hi&_&_&_&_&_&_&Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c A;exact(proj1(Cells c A))).
set(P:=fun z:state 64 F=>YgDQ a(Yj z)ev rec hp Q).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y)by(unfold P;intros x y E;now rewrite E).
set(en_d:=Ya2 a(n2w op)).
pose proof(Yjn _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfQS en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yj en=Yj a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(YfR a en root stack ev rec tail l N MG Dom Lx)as Xen.
pose proof Xen as(Sen&Pen&_).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yad en ev)by exact(Yem a en ev MG Bf).
assert(Baen:YZ en)by(unfold YZ,YaH in*;rewrite G;exact Ba).
assert(H16e:Yl en ev 16=Word height)by(unfold Yl in*;rewrite Mem;exact H16).
assert(G64e:Yl en ev 64=Word gas)by(unfold Yl in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y75 en ev rec l en).
{ split;[exact(conj Sen(Yfzy en ev rec tail l Fe Xen))|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(Yoc a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:Yn en hp)by(unfold Yn;rewrite G;exact H).
pose proof(YgDL start en ev rec l _ gas height hp Q Hen Hi Below Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaX o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)Q en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgDB|]. change(YHI(Yj en)ev l hp Q);rewrite SFa;exact Storage. }
destruct(PP en o zz(reached_root _ _)Init Body Lf)as(((Sz&_) &_&Arena&_) &B&T&Keep&Slots&stop&Le&_&_&_&_&Hs&Lim&_).
destruct Arena as(h&fp&sp& (Hh&_) &_&_&_&_&_&Align&_).
unfold Yn in Hs;rewrite Hh in Hs;injection Hs as<-.
rewrite G in B,T;rewrite Mem in Keep;unfold Yl in Slots;rewrite Mem in Slots.
exact(conj(proj1 Sz)(conj B(conj T(conj Keep(conj Slots(ex_intro _ h(conj Hh(conj Align(conj Le Lim))))))))). }
destruct(Yaz YA Yz a)as(kk&W).
destruct(YhL a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Transfer z _ Run Logic.I).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Mz:mapped z)by exact(YI _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(Yiv u out exn(proj1 Mz)Er Handler)as(err&ls&v&rv& -> &Arg&Body&End).
set(entry:=set_locals ls(dec_clock u))in*.
assert(Pre:YgDQ a entry ev rec hp Q)by exact(Transfer z _ Run eq_refl).
destruct Pre as((Ev&Cur&Empty&_) &B&T&Keep&Slots&stop&Hs&Align&Bounds).
destruct(Ypr entry v ev rec err rv(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Body)as(Keys&Words).
pose proof(YcS a ev rec(proj1 Lx))as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(MemO:memory out=memory v)by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals v)by exact(f_equal(@globals 64 F)End).
split;[exact(proj1(proj1(proj1(YgDJ start a out root stack ev rec tail l op gas height Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call))))|].
rewrite GO,(Keys(strlit "bs")ltac:(cbn;tauto)),(Keys(strlit "ts")ltac:(cbn;tauto)).
split;[exact B|split;[exact T|split]].
+intros c A;rewrite MemO,Words;[exact(Keep c A)|].
specialize(Below c A);split;[intros i I E;subst c;rewrite Off in Below by(cbn in I;intuition lia);lia|intros ->;lia].
+split.
*intros i I;rewrite<-(Slots i I);unfold Yl;rewrite MemO;apply Words;split.
-- intros j' J' E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J';intuition lia);cbn in J';intuition lia.
-- intro E;apply(f_equal w2n)in E;rewrite Off,R32 in E by lia;lia.
*exists stop;split;[unfold Yn;rewrite GO,Keys by(cbn;tauto);exact Hs|exact(conj Align Bounds)].
Qed.
End QbTG.
Module Qpg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QbOy QLt QZ QT QU QdM Qee QaF Qap QaG QbD QaV Qbo QbE4 QbE7 QQ Qbu Qbc QJ Qab Qaj Qgz QY QN QG QdU Qar QbTB Qae QbBR QgH Qay Qao QbDs QaR QBh QbTF Qey QbDq QbFS QtB Qkq QIo QoY QbTA.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YgDS {F}(x:state 64 F):Prop:=forall ev,YF x ev ->forall l data,Yl x ev 88=panSem.Word l ->Yl x l 0=panSem.Word data ->scratchStart<=w2n data.
Lemma YgDT {F}(s:state 64 F)ev rec tail l hp:xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart ->YgDS s ->YHI s ev l hp(YgDN hp).
Proof.
intros(((E&_) &_) & ((tab&keys&nodes&ord&max&size&stride&_&_&_& (l0&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&_) &_) &_) &_&L)H Hi Ready.
rewrite L in Slot;injection Slot as<-.
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
specialize(Ready ev E l data L(proj1 Vec)).
unfold YgDN;intros;lia.
Qed.
Theorem YgDU {F}(start a out:state 64 F)root stack ev rec tail l op gas height bs tx msg fence first hp:Ycx a bs tx msg fence first((ev,rec)::tail) ->Yn a hp ->w2n hp<=scratchStart -> (forall en owns,Yj en=Yj a ->Y7 en bs tx msg fence first owns ->YvQ en ev rec tail ->YHI en ev l hp(YfPU en hp bs tx msg owns tail)) ->mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad a ev ->YZ a ->Yl a ev 16=Word height ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->YdU a ev ->evaluate(Yz,a)=(None,out) ->rj_inv a ev rec tail l bs tx msg fence first out/\Yad out ev.
Proof.
intros C H Hi Storage Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(P:=fun z:state 64 F=>rj_inv a ev rec tail l bs tx msg fence first z/\Yad z ev).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y SF(I&B);split;[exact(Ykm x y a root stack ev rec tail l bs tx msg fence first N SF I)|].
change(Yad(Yj y)ev);rewrite SF;exact B. }
set(en_d:=Ya2 a(n2w op)).
pose proof(Yjn _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfQS en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yj en=Yj a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(YfR a en root stack ev rec tail l N MG Dom Lx)as Xen.
pose proof Xen as(Sen&Pen&_).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yad en ev)by exact(Yem a en ev MG Bf).
assert(Baen:YZ en)by(unfold YZ,YaH in*;rewrite G;exact Ba).
assert(H16e:Yl en ev 16=Word height)by(unfold Yl in*;rewrite Mem;exact H16).
assert(G64e:Yl en ev 64=Word gas)by(unfold Yl in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y75 en ev rec l en).
{ split;[exact(conj Sen(Yfzy en ev rec tail l Fe Xen))|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(Yoc a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:Yn en hp)by(unfold Yn;rewrite G;exact H).
pose proof(Yib a en _ _ _ _ _ _ Mem G Dom Be C)as(owns&Ren&Res).
pose proof(YgDP start en root stack ev rec tail l hp bs tx msg fence first owns _ gas height Ms Root Men N Ren Hen Hi Pen Nt Nb Ev H16e G64e Gas)as PP.
pose proof(YfQO en hp bs tx msg fence first owns ev rec tail l Xen Bfen Baen Ren Hen)as Base.
assert(Lf:YaX o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)(YfPU en hp bs tx msg owns tail)en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgDB|]. exact(Storage en owns SFa Ren Pen). }
destruct(PP en o zz(reached_root _ _)(conj Base Init)Body Lf)as((Xz&Bfz&Baz& (Fz&Ff) &Kb&Kt&Dz&Bez&stop&Hst&Ast&Sp) & (_&_&_&Oz&_) &_).
split;[split;[exact Xz|split]|exact Bfz].
- apply(YfPE en zz hp stop bs tx msg fence first((ev,rec)::tail)owns Ren Res);[|exact Hen|exact Hst|exact Ast|exact Sp|exact Kb|exact Kt|exact Dz|exact Bez|exact Fz|exact Ff].
pose proof Pen as(ActE&TlE&_).
intros pp qq[E|I];[injection E as<- <-;exact ActE|exact(TlE pp qq I)].
- intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem). }
destruct(Yaz YA Yz a)as(kk&W).
destruct(YhL a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(Pcl z u eq_refl(Transfer z _ Run eq_refl))as((Xu&Cu&Ou) &Bu).
assert(Mu:mapped u)by exact(YI _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split;[exact(YfY0 a u out root stack ev rec tail l bs tx msg fence first exn Mu N Xu Cu Ou Er Handler)|].
destruct(Yiv u out exn(proj1 Mu)Er Handler)as(err&ls&z' &v& -> &Arg&Body&End).
pose proof Xu as(((Evu&Curu&Emu&_) &_&_) &_).
change(Yad(Yj out)ev);rewrite End.
exact(Ydcs(set_locals ls(dec_clock u))z' ev rec err v Mu Emu Evu Curu Fe Gap Arg Body Bu).
Qed.
Theorem YgDV {F}(start a out:state 64 F)root stack ev rec tail l op gas height bs tx msg fence first hp:Ycx a bs tx msg fence first((ev,rec)::tail) ->YHI a ev l hp(YgDN hp) ->mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad a ev ->YZ a ->Yl a ev 16=Word height ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->YdU a ev ->evaluate(Yz,a)=(None,out) ->rj_inv a ev rec tail l bs tx msg fence first out/\Yad out ev.
Proof.
intros C Storage.
pose proof Storage as(d&n&c&H&Hi&_).
refine(YgDU start a out root stack ev rec tail l op gas height bs tx msg fence first hp C H Hi _).
intros en owns Eq Rt Pen.
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Eq;exact H).
assert(St:YHI en ev l hp(YgDN hp))by(change(YHI(Yj en)ev l hp(YgDN hp));rewrite Eq;exact Storage).
destruct St as(data&count&cap&_&_&Vec&Pos&Fit&Low&Top&Gap&Clear).
exists data,count,cap;split;[exact Ptr|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros q Q;exact(Clear q(YfPW en hp bs tx msg fence first owns ev rec tail Rt Ptr Pen q Q)).
Qed.
End Qpg.
Module QmW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qiq QbSs QmB QeJ QoL QcE Qas Qa3 QaP QaH Qcj QaI Qbp.
Open Scope N_scope.
Section Coupled.
Variables start head:state 64 HostMemory.HostMemory.
Variables bs pl rows n bo arr tx log buf address msg fence first:word 64.
Variable lo:N.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Read:=(YgBi bs pl rows n bo arr tx log builder msg fence first head).
Local Abbreviation Pack:=(fun cut=>YgBZ start head cut bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Sep:=(Ygn start bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YAK cut:Prop:=forall pre,driver_prefix head pre ->Yam Yap pre=true ->cut<clock pre ->Sep pre/\Yb4 start pre/\YfD bs pl rows n bo arr tx log builder msg fence first(dec_clock pre).
Definition YgDW lower:Prop:=forall cut,lower<=cut ->YAK cut ->Pack cut/\Read cut.
  Theorem YgDX lower: (forall cut,lower<=cut ->Pack cut ->forall pre,driver_prefix head pre ->Yam Yap pre=true ->cut<=clock pre ->Sep pre/\Yb4 start pre) -> (forall cut,lower<=cut ->Read cut ->forall pre,driver_prefix head pre ->Yam Yap pre=true ->cut<=clock pre ->Yvr bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)) ->YgDW lower ->Pack lower/\Read lower.
Proof.
intros Packets Reads Steps.
assert(Ind:forall d cut,lower<=cut ->clock head<=cut+d ->Pack cut/\Read cut).
{ induction d as[|d IH]using N.peano_ind;intros cut Lo Bound;apply(Steps cut Lo);intros pre Prefix On High.
- pose proof(Yas _ _ _ _(Yck head pre Prefix));lia.
- assert(Next:lower<=cut+1)by lia.
assert(Time:cut+1<=clock pre)by lia.
destruct(IH(cut+1)Next ltac:(lia))as(W&R).
destruct(Packets _ Next W pre Prefix On Time)as(S&B).
exact(conj S(conj B(Yg9w start pre bs pl rows n bo arr tx log builder msg fence first(Reads _ Next R pre Prefix On Time)B))). }
apply(Ind(clock head));lia.
Qed.
End Coupled.
End QmW.
Module QbTH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QN Qaa QZ Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qey QfB Qat QaJ QI8 QbTG QbBR QUO QeR QdJ QrX QjU Qb2 QEo Qfu Qau QaT QcU Qbv.
Import ListNotations.
Lemma YgDY {F}(s:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:YcG s ev rec ->Yl s ev 88=panSem.Word l ->Ykl s bs tx msg fence first ev ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YHI s ev l hp(Yi1 bs tx msg((old++fresh)++warm)).
Proof.
intros(tab&keys&nodes&ord&max&size&stride&_&_&_& (l0&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&_) &_)L Res Lay.
rewrite L in Slot;injection Slot as<-.
pose proof(YuH s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
pose proof Lay as(Hp&Al&Hi&F1&F2&F3&F4&F5&Bs&Ts&L1&L2&L3&Gr&Nd&Bd).
change(w2n hp<=scratchStart)in Hi.
exists data,count,cap;split;[exact Hp|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a A;specialize(Below a A);split;[exact Below|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above&owns&Rt&O).
destruct(YfHH s bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybl s hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y5i s s hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y5i s s hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y5i s s hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
Lemma YgDZ {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm:YZ9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->memaddrs t=memaddrs s ->be t=be s ->YgDQ s t ev rec hp(Yi1 bs tx msg((old++fresh)++warm)) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first/\ Ydk t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Layout0(_& (floor&R) &Links)Dom Byte(St&B&T&Keep&Slots&stop&Ht&Al&Bound).
pose proof(proj1 Layout0)as Layout.
destruct(Ydet s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout0 Ht Al Bound B T Dom Byte Keep)as(_&It).
split;[exact(conj St It)|split;[exact(proj1(proj1 It))|]].
destruct Layout as(_&_&_&_&_&_&Top&First&_&_&_&_&Warm&Group&_).
destruct(YWl s hp floor ev msg old fresh warm a b _ Warm Group R Links)as(-> &_).
assert(P:forall r,List.In r[a;b] ->YaT s floor r ->YaT t floor r).
{ intros r Member Row;apply(Yfc s t floor r Row Dom Byte);intros base len addr Seg Cell.
apply Keep;right;right;right;exists r,base,len;split;[apply in_or_app;right;exact Member|auto]. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)ev i=load_table(memory s)ev i)by(intros i J;unfold load_table;f_equal;exact(Slots i(or_intror J))).
assert(H:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i J;unfold load_table;f_equal;apply Keep;right;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(Pa&Pb&Wa&Wb&Ra&Rb&Sep).
split;[exists floor;unfold YfF;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a ltac:(cbn;auto)Ra)(conj(P b ltac:(cbn;auto)Rb)Sep))))))|].
unfold Ybi in*;rewrite !C,!H by auto;exact Links.
Qed.
End QbTH.
Module QoZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QmW QbTG QbTH Qeb Qiq QI8 Qas Qkq Qco QaF Qa3 QbJ QaG QbD Qcj Qbp QUO QaP QQ QaH Qbc Qac Qai Qcc QJ Qab QY QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Definition log_ready {F}(s:state 64 F)bs tx msg fence first:Prop:=forall ev,YF s ev ->Ykl s bs tx msg fence first ev.
Lemma YgDa start head lower cut bs pl rows n bo arr tx log buf address msg fence first lo a b(op:word 8):let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YlF x) ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<=clock b ->Y11 head a b ->Yvr bs pl rows n bo arr tx log builder msg fence first a ->160<=w2n op<=164 ->log_ready a bs tx msg fence first ->Yvr bs pl rows n bo arr tx log builder msg fence first b.
Proof.
intros builder M Base U P Root Le Before Past At Fetch Run Time Origin Live Range Ready.
destruct Origin as(pre&next&Prefix&On&_&_&Frame&_&_&Strict).
destruct(Before pre Prefix On ltac:(lia))as(((Full&C) &_) & (ev&rec&tail&root&stack&X&N&Spill&_&_&Buffer&_) &_).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm pre a pre root stack ev rec tail l bs tx msg fence first N Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(proj1(proj1 Xa))as(E&R&_).
destruct Live as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head pre Prefix))as Visit.
pose proof(Yme start pre Yce lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:Yad a ev)by(change(Yad(Yj a)ev);rewrite Frame;exact Buffer).
assert(Aa:YZ a)by(change(YZ(Yj a));rewrite Frame;exact Arena).
pose proof(proj1(Ysc pre a(Past pre Prefix On ltac:(lia))Frame))as Span.
destruct(Ywc a ev Buf Aa(Span ev E))as(H32&H64&Gas&Align&_).
destruct(YCH a _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&Layout).
pose proof Xa as(_& (Act&_) &_&L88).
pose proof(YgDY a ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Act L88(Ready ev E) (proj1 Layout))as Storage.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(YgDR start a b root stack ev rec tail l(w2n op)_ _ hp _ Storage M Site Range Fetch(path_mapped _ _ _ _ M Site)N Xa Buf Aa(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Run)as Protect.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YgDZ a b ev rec bs pl rows n bo arr tx log builder msg fence first aa ak hp old fresh warm Layout L Dom Byte Protect)as((St&Ib) &Lb).
split;[exact Ib|exists ev,rec,aa,ak;exact(conj Fr(conj Lo(conj Gap(conj St Lb))))].
Qed.
End QoZ.
Module Qp2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QN QZ Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qey QaR Qat QaJ QI8 QbBR Qau QaT.
Import ListNotations.
Import QbDs QBh Qmi Qnc Qab Qae.
Definition YXn {F}(s:state 64 F)ev(tail:list(word 64*word 64)):Prop:=forall l data cap,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->Yl s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->forall p r b len,List.In(p,r)tail ->YeY s p b len ->YU data(8*cap)b len.
Lemma Yta {F}(s t:state 64 F)bs tx msg fence first ev:Yj t=Yj s ->Ykl s bs tx msg fence first ev ->Ykl t bs tx msg fence first ev.
Proof.
intros Eq Res l data cap Slot Data Cap Small Low.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 F)Eq).
unfold Yl in Slot,Data,Cap;rewrite Mem in Slot,Data,Cap.
destruct(Res l data cap Slot Data Cap Small Low)as(Above&owns&Rt&O).
split;[exact Above|exists owns;split;[|exact O]].
apply(Yji s t bs tx msg fence first owns Rt(f_equal(@memaddrs 64 F)Eq)(f_equal(@be 64 F)Eq)).
- intros k _;change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals s)k);now rewrite Eq.
- intros a _;change(memory(Yj t)a=memory s a);now rewrite Eq.
Qed.
Lemma YgDb {F}(s:state 64 F)ev rec tail l bs tx msg fence first hp owns:YvQ s ev rec tail ->Yl s ev 88=panSem.Word l ->Ykl s bs tx msg fence first ev ->YXn s ev tail ->Y7 s bs tx msg fence first owns ->Yn s hp ->w2n hp<=scratchStart ->YHI s ev l hp(YfPU s hp bs tx msg owns tail).
Proof.
intros Pen L Res Tail Rt0 Hp Hi.
pose proof(YfPW s hp bs tx msg fence first owns ev rec tail Rt0 Hp Pen)as Below.
destruct(proj1 Pen)as(tab&keys&nodes&ord&max&size&stride&_&_&_& (l0&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&_) &_).
rewrite L in Slot;injection Slot as<-.
exists data,count,cap;split;[exact Hp|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a A;specialize(Below a A);split;[exact Below|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct A as[(old&fresh&warm&L1&L2&L3&Gr&A)|(p&r&b&len&I&Seg&Cell)].
2:{ specialize(Tail l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D p r b len I Seg).
unfold YU in Tail;unfold YD in Cell;lia. }
destruct(Res l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above&own&Rt&O).
destruct(YfHH s bs tx msg fence first own data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybl s hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y5i s s hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y5i s s hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y5i s s hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
End Qp2.
Module QbTI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QaD QbTG QbTH QI8 QZ QDW QQy Qwr Qvo Qmj QbBR QfB QaE QnT QeR Qbh QaJ QN Qau Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YgDc bs tx msg log L a:Prop:=Yi1 bs tx msg L a \/YD log YP a.
Lemma YgDd {F}(s:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:YcG s ev rec ->Yl s ev 88=panSem.Word l ->Ykl s bs tx msg fence first ev ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->w2n log+YP<=w2n tx ->Yv0 s bs pl rows n bo arr tx log builder msg fence first L -> (forall r,List.In r L ->Yau(YcF s ev)r) ->YHI s ev l hp(YgDc bs tx msg log(L++(old++fresh)++warm)).
Proof.
intros Act Slot Res Lay After Ext Apart.
destruct(YgDY s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Act Slot Res Lay)as(data&count&cap&H&Hi&Vec&Pos&Fit&Low&Top&Gap&Clear).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
pose proof Lay as(_&_&_&_&TX&FM&MF&FH&_).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
intros a[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J].
- apply Clear;now left.
- apply Clear;right;now left.
- apply Clear;right;right;now left.
- apply in_app_or in I as[I|I].
2:{ apply Clear;right;right;right;exists r,b,len;auto. }
destruct(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))as(B&W&Wide&Rep).
destruct(YcE s hp _ _ _ _ Rep B Wide b len Seg)as(_&_&End).
unfold YD in Cell;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Alloc:YcF s ev data(8*cap)).
{ right;exists l,cap;exact(conj Slot(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D eq_refl))))). }
specialize(Apart r I data _ b len Alloc Seg);unfold YU in Apart;lia.
- unfold YD in J;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
destruct(Res l data cap Slot(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above&_);lia.
Qed.
Lemma YgDe {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YgDQ s t ev rec hp(YgDc bs tx msg log(L++(old++fresh)++warm)) ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters(_&Bs&Ts&Keep&_&stop&Pt&At&Span).
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:Yhe t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r&b&len&I&Seg&Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r(in_or_app _ _ _(or_intror I))b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(Yf2u s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:Ydn t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydo t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yz4 t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yz4 t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yz4 t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End QbTI.
Module QbTJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qb56 QbTG QbTF QbTI QbSh QI8 Qas QdM Qvo QbRL Qmj Qco QaF QbD QaE QQ Qbu Qbc QJ QN Qat QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Definition YgDf {F}(en:state 64 F)ev parent bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=exists L,YbN en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\ (forall r,List.In r L ->Yau(YcF en ev)r) /\ (forall r,List.In r L ->Yau(YcF en parent)r).
Theorem YgDg {F}(start en u:state 64 F)root stack ev rec tail l op parent bs pl rows n bo arr tx log buf address msg fence first lo:mapped start ->reached QG.entry_call start Yz en ->160<=op<=164 ->eval en Yar=Some(ValWord(n2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Yad en ev ->YZ en ->YeD en ->Ykl en bs tx msg fence first ev ->w2n log+YP<=w2n tx ->YgDf en ev parent bs pl rows n bo arr tx log buf address msg fence first lo -> (forall b len,YcF u parent b len ->YcF en parent b len) ->evaluate(Yz,en)=(None,u) ->packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo.
Proof.
intros M Site Range Fetch Men N X Buf Arena Ready Res After(L&Rows&A&B)Back Call.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof X as(_& (Act&_) &_&L88).
pose proof(YgDd en ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm L Act L88 Res Lay After Ext A)as Storage.
destruct(Ywc en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
pose proof(YgDR start en u root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Men N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof(YVB en u _ Men Fetch(YgDM op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
apply(Y8k u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L).
- exact(YgDe en u ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm L Rows Lay After Dom Be J Foot).
- intros r I b len c k Alloc;exact(B r I b len c k(Back b len Alloc)).
Qed.
End QbTJ.
Module QbTK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbTG Qpg QbSf Qas QdM Qco QaF QbD QtB QQ Qbu Qbc QJ Qey QN QG Qae Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qp2 QI8 QbSG QZ Qab Q4X.
Lemma YgDh {F}(start en u:state 64 F)root stack ev rec tail l op bs tx msg fence first:mapped start ->reached QG.entry_call start Yz en ->160<=op<=164 ->eval en Yar=Some(ValWord(n2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yad en ev ->YZ en ->YeD en ->Ykl en bs tx msg fence first ev ->YXn en ev tail ->Yg9V en bs tx msg fence first ->evaluate(Yz,en)=(None,u) -> (rj_inv en ev rec tail l bs tx msg fence first u/\Yad u ev) /\ Yg9V u bs tx msg fence first.
Proof.
intros M Site Range Fetch Men N X C Buf Arena Ready Res Tail(owns&Rt&Prefix)Call.
pose proof Rt as(hp&_&_&_&Ptr&_&Hi&_).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_&Pen&_&L).
destruct(Ywc en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
split.
- refine(YgDU start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _ M Site Range Fetch Men N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
intros x more Eq Rtx Px.
assert(Top:Yn x hp)by(change(Yn(Yj x)hp);rewrite Eq;exact Ptr).
assert(Lx:Yl x ev 88=panSem.Word l)by(change(Yl(Yj x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:YXn x ev tail)by(change(YXn(Yj x)ev tail);rewrite Eq;exact Tail).
exact(YgDb x ev rec tail l bs tx msg fence first hp more Px Lx(Yta en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi).
- pose proof(YgDb en ev rec tail l bs tx msg fence first hp owns Pen L Res Tail Rt Ptr Hi)as Storage.
destruct(YgDR start en u root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Men N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as(_&Bs&Ts&Keep&_&stop&Top&Al&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
exists owns;split;[|exact Prefix].
apply(YexI en u bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Be).
intros old fresh warm B T W G a A;apply Keep;left;exists old,fresh,warm;auto.
Qed.
End QbTK.
Module Qpv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qoa QbSg Qp2 QbTJ QoZ QbTK Qeb QmB QbSI QbSG QcE Qkq Qaw Qgp Qhh Qb1 QdM QaF Qaa Qcm FrameIterationWork Qa3 QbS Qam QbJ QaG QbD Qah Qcj QaE Qbp QaP QQ QaH Qbu Qb7 Qbc Qac Qhb Qai Qcc Qay QoY QlP QJ Qab Qaj Q6B Qey QY QN QG Qao Qa2 Qs7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Definition root_log {F}(en:state 64 F)bs tx msg fence first:Prop:=log_ready en bs tx msg fence first/\forall ev rec tail,YaC en ev rec tail ->tail=[].
Definition YgDi {F}(en:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=log_ready en bs tx msg fence first/\ forall ev rec tail,YaC en ev rec tail ->YXn en ev tail/\ forall parent prev,List.In(parent,prev)tail ->YgDf en ev parent bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YgDj input ctxt s0 k lower head x y j pc(b:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ(dec_clock x))pc in eval en Yar=Some(ValWord(w2w b)) ->160<=w2n b<=164 ->w2n log+YP<=w2n tx ->YlF x ->YgDi en bs pl rows n bo arr tx log buf address msg fence first lo ->Head y/\Yb4 start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Range After Meter(Res&Protected).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Yme start x Yce lower M(Yaa guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
pose proof(proj1(Ysc x en Meter eq_refl))as Ready.
pose proof Live as(Rd&Witness&Sep).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaC(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(Protected ev rec tail(conj Ev(conj Cur(Yhj(dec_clock x)en ev rec _ eq_refl Spill))))as(Apart&Joint).
destruct(X ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first Nest eq_refl(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen&Cen&_).
assert(Buf:Yad en ev).
{ destruct Bx as(e&r&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
pose proof(fun u(Site:reached QG.entry_call start Yz en) =>YgDh start en u root stack ev rec tail l(w2n b)bs tx msg fence first M Site Range Fetch(path_mapped _ _ _ _ M Site)Nest Xen Cen Buf Arena Ready(Res ev(proj1(proj1(proj1 Xen))))Apart(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Witness))as Effects.
split.
2:{ apply(YgAu input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E&R&_).
change(YaE en child prev)in S.
pose proof(proj1 S)as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
destruct(Effects u Site Call)as((((St&_) &_&Obs) &Buffer) &_).
exact(conj(conj St Obs)Buffer). }
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yk6 _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(Ym9(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Effects u Site Call)as(((Xu&Cu&Ob) &_) &Owned).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(Yib u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(YfR u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yeu(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfX5 start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YZa start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End Owned). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(YmQ y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg9a u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
intros parent prev I.
destruct(Ymh _ _ _ _ _ Nest parent prev I)as(Above&Fp).
assert(Hi:Yp3 en u ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite Yq in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Y54 en u ev parent prev Hi Fp Above(proj1(proj2(proj1(proj2 Xen)))parent prev I))as Back.
exact(YgDg start en u root stack ev rec tail l(w2n b)parent bs pl rows n bo arr tx log buf address msg fence first lo M Site Range Fetch(path_mapped _ _ _ _ M Site)Nest Xen Buf Arena Ready(Res ev(proj1(proj1(proj1 Xen))))After(Joint parent prev I)Back Call).
Qed.
End Qpv.
Module QbTL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QbTF Qpg QoZ QbTH Qpv QbTI QbFl Qas QZ QdM QzU Qvo Qmj QbBR QbJ QaG Qyg QaE QeR Qbh QN Qau Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Definition YgDk {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=exists ev l data cap prior L r b len,YF s ev/\Yl s ev 88=panSem.Word l/\Yl s l 0=panSem.Word data/\ Yl s l 16=panSem.Word(n2w cap) /\cap<dimword 64/\w2n data<scratchStart/\ YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\ YgF prior(Yo r) /\lo<=w2n(Yo r) /\ YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\ List.In r L/\YV r b len/\~YU data(8*cap)b len.
Definition YgDl {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=YgDS s \/ (log_ready s bs tx msg fence first/\ (~YgDk s bs pl rows n bo arr tx log buf address msg fence first lo \/forall ev,YF s ev ->exists L,YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\ forall r,List.In r L ->Yau(YcF s ev)r)).
  Definition YgDm {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:= ~YgDl s bs pl rows n bo arr tx log buf address msg fence first lo/\ (log_ready s bs tx msg fence first ->YgDk s bs pl rows n bo arr tx log buf address msg fence first lo) /\ (YgDi s bs pl rows n bo arr tx log buf address msg fence first lo ->forall ev rec tail,YaC s ev rec tail ->tail=nil).
Lemma YgDn {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo: ~YgDl s bs pl rows n bo arr tx log buf address msg fence first lo ->YgDm s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros No;split;[exact No|split].
- intros R;destruct(classic(YgDk s bs pl rows n bo arr tx log buf address msg fence first lo))as[O|N].
+exact O.
+exfalso;apply No;right;split;[exact R|now left].
- intros(R&Parents)ev rec tail C;destruct tail as[|[parent prev]rest];[reflexivity|].
destruct(proj2(Parents ev rec _ C)parent prev(or_introl eq_refl))as(L&Rows&A&_).
exfalso;apply No;right;split;[exact R|right].
intros child H;unfold YF in H;rewrite(proj1 C)in H;injection H as<-.
exists L;auto.
Qed.
Lemma YgDo {F}(s:state 64 F)ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in xinv ev rec tail l s ->w2n log+YP<=w2n tx ->Yks s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->YgDl s bs pl rows n bo arr tx log buf address msg fence first lo ->exists L hp old fresh warm,YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ YHI s ev l hp(fun a=>YgDc bs tx msg log(L++(old++fresh)++warm)a \/w2n a+8<=w2n fence).
Proof.
intros builder X After(prior& (rn&L&State) &Floor)Ready.
pose proof(proj1(proj1(proj1 X)))as E.
pose proof X as(_& (Act&_) &_&L88).
destruct Ready as[Scratch|(Res& [ClearRows|Apart])].
- pose proof State as(_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_).
pose proof Lay as(H&_&Max&BT&TF&FM&MF&FH&_).
exists L,hp,old,fresh,warm;split;[exists prior;split;[exists rn;exact State|exact Floor]|split;[exact Lay|]].
destruct(YgDT s ev rec tail l hp X H Max Scratch)as(data&count&cap&Pt&Hi&Vec&Pos&Fit&Low&Top&Gap&Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
intros a Case;apply Clear;unfold YgDN.
destruct Case as[[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J]|U];unfold YD in*;try lia.
destruct(proj1(proj1(Ext hp old fresh warm Lay))r I)as((Base&_&Wide&Rep) &_).
pose proof(YcE s hp _ _ _ _ Rep Base Wide b len Seg);lia.
- destruct(YfZV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(ex_intro _ prior(conj(ex_intro _ rn(ex_intro _ L State))Floor)))as(items&Rows&Registered).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(_&_&_&_&TF&FM&MF&FH&_).
exists items,hp,old,fresh,warm;split;[exact Rows|split;[exact Lay|]].
specialize(Res ev E).
destruct(YgDY s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Act L88 Res Lay)as(data&count&cap&Pt&Hi&Vec&Pos&Fit&Low&Top&Gap&Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
assert(Above:w2n fence<=w2n data).
{ destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
destruct(Res l data cap L88(proj1 Vec)(proj2(proj2 Vec))Small D)as(A&_);lia. }
intros a[[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J]|U].
+apply Clear;now left.
+apply Clear;right;now left.
+apply Clear;right;right;now left.
+apply in_app_or in I as[I|I].
2:{ apply Clear;right;right;right;exists r,b,len;auto. }
destruct(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))as(B&W&Wide&Rep).
destruct(YcE s hp _ _ _ _ Rep B Wide b len Seg)as(_&_&End).
unfold YD in Cell;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
destruct(Registered r I)as(LowR&pri&R&Reg).
destruct(classic(YU data(8*cap)b len))as[A|Bad];[unfold YU in A;lia|].
exfalso;apply ClearRows;exists ev,l,data,cap,pri,items,r,b,len.
exact(conj E(conj L88(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D(conj R(conj Reg(conj LowR(conj Rows(conj I(conj Seg Bad)))))))))))).
+unfold YD in J;lia.
+lia.
- destruct(Apart ev E)as(items&Rows&Sep).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(_&_&_&_&TF&FM&MF&FH&_).
exists items,hp,old,fresh,warm;split;[exact Rows|split;[exact Lay|]].
specialize(Res ev E).
destruct(YgDd s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items Act L88 Res Lay After Ext Sep)as(data&count&cap&Pt&Hi&Vec&Pos&Fit&Low&Top&Gap&Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
intros a[Cell|Below];[exact(Clear a Cell)|].
split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
destruct(Res l data cap L88(proj1 Vec)(proj2(proj2 Vec))ltac:(pose proof(w2n_lt l);lia)D)as(Above&_);lia.
Qed.
End QbTL.
Module QbTM.
Import Qad Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ.
Open Scope N_scope.
Import Parameters.
Import QQ QY QG.
Import SourceSemantics.
Import QbFs QbFu Qjr Qkc Qbu QtB Qkq QaV Qap QdE QrX QdJ QeU Qf8 Qba Qan QaU Qah Qac QZ QyM.
Local Opaque evaluate guestAst Yi.
Theorem YgDp input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl h ev 112=Word cm ->Yl h cm 32=Word target -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yet en bs tx target) ->let P:=fun s=>rj_inv h ev rec tail l bs tx msg fence first s/\ Yff s bs pl rows n bo arr tx log builder msg fence first/\ Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
refine(YfZj body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
exact(conj(Ykm x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkO x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (proj2(YgQ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
exact(conj(YuY x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(Ysa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (proj2(YtG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(J&Ix&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yft en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yet en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(Yddw en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split.
+exact(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+exact(YfZf input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End QbTM.
Module QbTN.
Import Qad Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import QQ QY QG.
Import SourceSemantics.
Import Qbu QtB Qkq QaV Qap QdE QrX QdJ QeU Qf8 Qba Qan QaU Qah Qac QZ.
Local Opaque evaluate guestAst Yi.
Import Qiq QbTM QJ8 QaF Qgz Qbc QYZ Qab QaH FrameIterationWork.
Local Opaque dispatcher.
Import Qao Qay QFX QgH QadT QbIR QiD.
Lemma YgDq {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->exists a b,Ygl z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->evaluate(Yz,s)=(None,t) ->exists a b,Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=Ya2 s op)in*.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(a&b&Pre);exists a,b;exact(YgQ z(set_locals(locals s)z)ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Pre).
- destruct(Transfer z _ Run eq_refl)as(a&b&Pre);exists a,b.
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YgQ z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Pre)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YYP entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
apply(YgQ u t ev rec bs pl rows n bo arr tx log builder msg fence first a b End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(YdC4 entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem YgDr {F} root(start s t:state 64 F)op ev rec bs pl rows n bo arr tx log builder msg fence first a b:List.In op YDf ->reached root start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->let P:=fun x=>YeN x ev rec bs pl rows n bo arr tx log builder msg fence first/\ Ygl x ev rec bs pl rows n bo arr tx log builder msg fence first a b in let Q:=fun x=>YeN x ev rec bs pl rows n bo arr tx log builder msg fence first/\ exists aa ak,Ygl x ev rec bs pl rows n bo arr tx log builder msg fence first aa ak in P s -> (forall h y r,reached root start(Yh(YuP op))h ->Yj h=Yj s ->P h ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->Q y) ->evaluate(Yz,s)=(None,t) ->Yvr bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Byte Site Fetch M Fr Lo Gap P Q Live Body Call.
pose proof(Yjn root start s t _(proj1 M)Site Fetch Call)as At.
set(en:=Ya2 s(n2w op))in*.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Move:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y Eq(Ix&L);exact(conj(YkO x y ev rec bs pl rows n bo arr tx log builder msg fence first Eq Ix) (YgQ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq L)). }
assert(Post:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y Eq(Ix&aa&ak&L);split;[exact(YkO x y ev rec bs pl rows n bo arr tx log builder msg fence first Eq Ix)|].
exists aa,ak;exact(YgQ x y ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Eq L). }
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO root start en z op _ _ ret(YIc op Byte)(YIb op Byte)(proj1 M)Hop At Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Post y z Fin(Body h y _ Visit Eq(Move s h Eq Live)Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN root start en z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 M)Hop At Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Post y z Fin(Body h y _ Visit Eq(Move s h Eq Live)Eval eq_refl)). }
split.
- exact(proj2(Ydf3 s t ev rec _ bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Lo Gap(proj1 Live)(fun z r Run Good=>proj1(Transfer z r Run Good))Call)).
- destruct(YgDq s t ev rec _ bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Lo Gap(fun z r Run Good=>proj2(Transfer z r Run Good))Call)as(aa&ak&G).
exists ev,rec,aa,ak;exact(conj Fr(conj Lo(conj Gap G))).
Qed.
Theorem YgDs input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl s ev 112=Word cm ->Yl s cm 32=Word target -> (forall h,reached main sys body h ->Yj h=Yj s ->w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yet en bs tx target) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->Yvr bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
refine(YgDr main sys s t 71 ev rec bs pl rows n bo arr tx log builder msg fence first a b(or_introl eq_refl)At Fetch Ms Fr Lo Gap(conj(conj St Ix)(conj St L))_ Call).
intros h y r Site Eq((_&Ih) &_&Lh)Run Good.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yl h ev 112=Word cm)by(unfold Yl;rewrite Mem;exact C).
assert(Th:Yl h cm 32=Word target)by(unfold Yl;rewrite Mem;exact Target).
destruct(YgDp input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b D Sys Site U V Time Floor Order N Lim Ch Th(TK h Site Eq) (conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh))Run Good)as(Jy&Iy&Ly).
pose proof(proj1(proj1(proj1 Jy)))as Sy;split;[exact(conj Sy Iy)|exists a,b;exact(conj Sy Ly)].
Qed.
Import QV9 Qgu Qfx Qfa Qc0.
Lemma YzL:Yeo(effect_function YcN 2)Yka=true/\ keeps_local(strlit "addr")Yka=true/\keeps_local(strlit "c")Yka=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgDt input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->Yvr bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YDf)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(YgDr main sys s t op ev rec bs pl rows n bo arr tx log builder msg fence first a b Byte At Fetch Ms Fr Lo Gap(conj(conj St Ix)(conj St L))_ Call).
intros h y r Site Eq((_&Ih) &LF)Run Good.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(YffQ input ctxt s0 k _ YBD Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YffQ input ctxt s0 k _ hash_tail Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YffQ input ctxt s0 k _ size_tail YAy true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[exact(conj(proj1 Ly)Iy)|exists aa,ak;exact Ly].
Qed.
End QbTN.
Module QbTO.
Import asm.
Import Qad Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu QaV Qap Qba Qan Qah Qac.
Local Opaque evaluate guestAst Yi.
Import QiD QiZ Qar Qbj Qab.
Import extra.
Import Qak.
Import QoG QbF.
Import Qf2 QbD QXo QbIX QbIQ Qi9 QdU QbHQ.
Definition YwY:prog 64:=panLang.Call(Some(None,None))(strlit "extend_memory")[RField 1(panLang.Var Local(strlit "x"))].
Lemma YgDu {F}(s t:state 64 F)o:mapped s ->evaluate(YwY,s)=(Some o,t) ->Yah(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free YeU YwY=true)by(vm_compute;reflexivity).
exact(YjH(YwY,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.
Import Qee QLt Qtq QAb.
Theorem YgDv input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Yad t ev/\(YdU h ev ->YiG h t ev rec) \/YA5 fb h ev(strlit "warm_after_charge") /\YA5 fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAi u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\(YdU h ev ->YiG h u ev rec) /\ evaluate(YAi,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yffp input ctxt s0 k Ytf h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Root Buf Bh U P Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold Ytf in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDu x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YwY x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydh x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
destruct(Y1m start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygj h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yir _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
destruct(YffN input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(YfdV input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:YdU h ev ->YiG h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Ydm dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Ys4 start dx C Inside)as(amount&Arg&Small).
pose proof(Y3H start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al) (proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(Yoc h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(Yrh h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygj h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj Gu(conj Tail(eq_trans F Ft)))]]].
Qed.
End QbTO.
Module QbTP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc Qap QZ QaG.
Open Scope N_scope.
Import Parameters.
Import QQ Qam Qaq Qir QfR QwH Qc9 Qbr QwO QwQ QwV Qi9 Qjy.
Import QpM SiteTracker QwZ Qtc Qss Qwx Qkr QvR Qwf Qe0 QeS.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Import QFr Q7W QbD Qbv Qco.
  Theorem YgDw {F}(e u:state 64 F)q args(ev mem cur cap fp sp gas sp0:word 64):mapped e ->YH ev ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Yl e ev 16=panSem.Word sp0 ->Yl e ev 24=panSem.Word mem ->Yl e ev 32=panSem.Word cur ->Yl e ev 40=panSem.Word cap ->Yl e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n cur<=w2n cap ->w2n sp+64<=w2n ev ->xkeep(Yh guestFn_op_extcodecopy)e ev ->lreach(Yh guestFn_op_extcodecopy)e q u ->YJ q(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args.
Proof.
intros M Fr Ev S16 M24 M32 M40 M64 Gb Al Fp Sp Lm Lf Lc Lsp KW R Here Buf.
destruct(Yuu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
pose proof(lr0(Yh guestFn_op_extcodecopy)e)as P.
unfold Yh in R;cbn[guestFn_op_extcodecopy body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_op_extcodecopy)e bd e)in P end.
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(b1&ls1&rt1&v1&z1&En1&E1&Sh1&P1&R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "av")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1&S1&G1).
set(s1:=set_var _ _ _)in R1,P1,W1,S1.
assert(Gs1:Yl s1 ev 64=panSem.Word gas)by(unfold Yl,s1;cbn[memory set_var set_locals];rewrite G1;exact M64).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> &_)|(b2&ls2&rt2&v2&z2&En2&E2&Sh2&P2&R2)];[notsite Here|].
pose proof(KW _ _ _ _ b2 ls2 rt2 v2 z2 P1(conj eq_refl eq_refl)(or_introl eq_refl)En2 E2)as K2.
destruct(W_writer ev mem cur cap _ s1 b2 ls2(strlit "addr")v2 z2 W1 E2 K2)as(W2&S2&Gs2&Key2).
set(s2:=set_var _ _ _)in R2,P2,W2,S2,Gs2.
rewrite S1 in S2;rewrite Gs1 in Gs2.
assert(Ev2:FLOOKUP(globals z2)(strlit "ev")=Some(ValWord ev))by(rewrite Key2 by(left;reflexivity);exact Ev).
assert(Fp2:FLOOKUP(globals z2)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Key2 by(right;left;reflexivity);exact Fp).
assert(Sp2:FLOOKUP(globals z2)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Key2 by(right;right;reflexivity);exact Sp).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> &_)|(b3&ls3&rt3&v3&z3&En3&E3&Sh3&P3&R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "mstart")v3 z3 _ W2 Fr Ev2 S2 En3 E3)as(W3&S3&G3).
destruct(YGR v3 Sh3)as(a&b&c&d& ->).
set(s3:=set_var _ _ _)in R3,P3,W3,S3.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(-> &_)|(b4&ls4&rt4&v4&z4&En4&E4&Sh4&P4&R4)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s3 b4 ls4 rt4(strlit "cstart")v4 z4 _ W3 Fr Ev2 S3 En4 E4)as(W4&S4&G4).
set(s4:=set_var _ _ _)in R4,P4,W4,S4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(-> &_)|(b5&ls5&rt5&v5&z5&En5&E5&Sh5&P5&R5)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s4 b5 ls5 rt5(strlit "size")v5 z5 _ W4 Fr Ev2 S4 En5 E5)as(W5&S5&G5).
destruct(YGR v5 Sh5)as(h&i&j&k& ->).
set(s5:=set_var _ _ _)in R5,P5,W5,S5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d)).
{ unfold s5;rewrite YkJ by discriminate;unfold s4;rewrite YkJ by discriminate;unfold s3;exact(Yrf _ _ _ _). }
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5;exact(Yrf _ _ _ _)).
assert(La5:FLOOKUP(locals s5)(strlit "addr")=Some v2).
{ unfold s5;rewrite YkJ by discriminate;unfold s4;rewrite YkJ by discriminate;unfold s3;rewrite YkJ by discriminate;unfold s2;exact(Yrf _ _ _ _). }
assert(Gs5:Yl s5 ev 64=panSem.Word gas).
{ unfold Yl,s5;cbn[memory set_var set_locals];rewrite G5;unfold s4;cbn[memory set_var set_locals];rewrite G4;unfold s3;cbn[memory set_var set_locals];rewrite G3;exact Gs2. }
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YhN)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",YhN);(strlit "size",YhN)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P5 R5)as[(-> &_)|(b6&ls6&rt6&v6&z6&En6&E6&Sh6&P6&R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "sat_word")_ b6 ls6 rt6(strlit "n")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6&Mz6).
destruct(Yo1 s5 _ _ b6 ls6 rt6 _ _ _[quad h i j k](proj1 W5)Dsat En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz5;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",YhN)],[quad h i j k]))(dec_clock s5)))(strlit "v")=Some(YjS h i j k))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHi _ z6 h i j k v6 FLv E6)as ->.
set(s6:=set_var _ _ _)in R6,P6,W6.
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P6 R6)as[(-> &_)|(b7&ls7&rt7&v7&z7&En7&E7&Sh7&P7&R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "words_of")_ b7 ls7 rt7(strlit "w")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7&Mz7).
destruct v7 as[[wv]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,P7,W7.
assert(Lm7:FLOOKUP(locals s7)(strlit "mstart")=Some(quad a b c d))by(unfold s7,s6;rewrite !YkJ by discriminate;exact Lm5).
assert(Lz7:FLOOKUP(locals s7)(strlit "size")=Some(quad h i j k))by(unfold s7,s6;rewrite !YkJ by discriminate;exact Lz5).
assert(Ln7:FLOOKUP(locals s7)(strlit "n")=Some(ValWord(YhX h i j k)))by(unfold s7;rewrite YkJ by discriminate;unfold s6;exact(Yrf _ _ _ _)).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P7 R7)as[(-> &_)|(b8&ls8&rt8&v8&z8&En8&E8&Sh8&P8&R8)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s7(strlit "extend_memory_cost1")_ b8 ls8 rt8(strlit "x")v8 z8 W7 ltac:(vm_compute;reflexivity)En8 E8)as(W8&Mz8).
destruct(Yo1 s7 _ _ b8 ls8 rt8 _ _ _[quad a b c d;quad h i j k](proj1 W7)Dc1 En8 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm7,Lz7;reflexivity))as(-> & ->).
pose proof E8 as Q8;apply YdFz in Q8;[|exact(proj1 W7)];destruct Q8 as(fee&dl& -> &Bd).
assert(Cov:fee<>Ykj ->YhX h i j k=n2w 0 \/w2n(YhX a b c d)+w2n(YhX h i j k)<=w2n cur+w2n dl).
{ destruct W7 as(C7&M7&G7&C24&C32&C40).
refine(YdHl _ z8 ev cur a b c d h i j k fee dl(M7:mapped(set_locals _(dec_clock s7)))Fr _ C32 Al _ _ E8); [unfold YF;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev2|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s8:=set_var _ _ _)in R8,P8,W8.
assert(Gs8:Yl s8 ev 64=panSem.Word gas).
{ unfold Yl,s8;cbn[memory set_var set_locals];rewrite Mz8;unfold s7;cbn[memory set_var set_locals];rewrite Mz7;unfold s6;cbn[memory set_var set_locals];rewrite Mz6;exact Gs5. }
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P8 R8)as[(-> &_)|(b9&ls9&rt9&v9&z9&En9&E9&Sh9&P9&R9)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s8(strlit "access_gas_cost")_ b9 ls9 rt9(strlit "acc")v9 z9 W8 ltac:(vm_compute;reflexivity)En9 E9)as(W9&Mz9).
destruct v9 as[[accv]|fs9|nm9 fs9];try discriminate Sh9.
set(s9:=set_var _ _ _)in R9,P9,W9.
assert(Lc9:FLOOKUP(locals s9)(strlit "acc")=Some(ValWord accv))by(unfold s9;exact(Yrf _ _ _ _)).
assert(Lw9:FLOOKUP(locals s9)(strlit "w")=Some(ValWord wv))by(unfold s9,s8;rewrite !YkJ by discriminate;unfold s7;exact(Yrf _ _ _ _)).
assert(Lx9:FLOOKUP(locals s9)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s9;rewrite YkJ by discriminate;unfold s8;exact(Yrf _ _ _ _)).
assert(Gs9:Yl s9 ev 64=panSem.Word gas)by(unfold Yl,s9;cbn[memory set_var set_locals];rewrite Mz9;exact Gs8).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P9 R9)as[(-> &_)|(b10&ls10&rt10&v10&z10&En10&E10&Sh10&P10&R10)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s9(strlit "add_sat")_ b10 ls10 rt10(strlit "cost")v10 z10 W9 ltac:(vm_compute;reflexivity)En10 E10)as(W10&Mz10).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En10 as(vs10&A10&_&_).
pose proof A10 as A10o;cbn[extra.OPT_MMAP eval]in A10;rewrite Lc9,Lw9,Lx9 in A10;cbn in A10.
destruct(Yo1 s9 _ _ b10 ls10 rt10 _ _ _ vs10(proj1 W9)Dadd En10 A10o)as(-> & ->).
injection A10 as<-.
lazymatch type of E10 with evaluate(_,?en)=_=>set(aen:=en)in E10 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa&Ha).
destruct v10 as[[tot]|fs10|nm10 fs10];try discriminate Sh10.
set(s10:=set_var _ _ _)in R10,P10,W10.
assert(Gs10:Yl s10 ev 64=panSem.Word gas)by(unfold Yl,s10;cbn[memory set_var set_locals];rewrite Mz10;exact Gs9).
  destruct(tseq _ _ _ _ _ _ _ P10 R10)as[(-> &_)|[Rl|(w11&E11&P11&R11)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E11)as(b11&ls11&rt11&v11&z11&En11&Eb11& ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(Yo1 s10 _ _ b11 ls11 rt11 _ _ _[ValWord tot](proj1 W10)Dcg En11 ltac:(cbn[extra.OPT_MMAP eval];unfold s10;rewrite Yrf;reflexivity))as(-> & ->).
lazymatch type of Eb11 with evaluate(_,?en)=_=>set(gen:=en)in Eb11 end.
destruct W10 as(C10&M10&G10&C24_10&C32_10&C40_10).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G10;exact Ev2).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Ybc(strlit "ev")64)=Some(ValWord gas)).
{ apply(Yfl gen ev 64 gas EvG);[exact(Ycr gen ev 64(M10:mapped gen)Fr ltac:(lia)eq_refl)|exact Gs10]. }
destruct(YWQ gen z11 ev gas tot v11 EvG Amt Ld Eb11)as(after&_&Debit).
assert(Fin:fee<>Ykj).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord Ykj))as[Eq|NE].
- injection Eq as ->;change(w2n Ykj)with 18446744073709551615 in Debit;lia.
- destruct(YdGo aen z10 xa Ykj(ValWord tot)Ha Hb E10 NE)as(sum&Es&Ex);injection Es as<-.
change(w2n Ykj)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YKq gen z11 ev v11 EvG Eb11)as(Gz11&Mz11).
set(s11:=set_locals(locals s10)z11)in R11,P11.
assert(W11:Wst ev mem cur cap(globals z2)s11).
{ split;[unfold s11;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb11);exact C10|].
split;[exact(YI _ _ _ _ Eb11(M10:mapped gen))|].
split;[unfold s11;cbn[globals set_locals];rewrite Gz11;exact G10|].
unfold Yl,s11;cbn[memory set_locals];rewrite !Mz11 by(apply NO;lia);repeat split;assumption. }
assert(Lx11:FLOOKUP(locals s11)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s11,s10;cbn[set_locals locals];rewrite YkJ by discriminate;exact Lx9).
  destruct(tseq _ _ _ _ _ _ _ P11 R11)as[(-> &_)|[Rl|(w12&E12&P12&R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12&ls12&rt12&v12&z12&En12&Eb12& ->).
pose proof(KW _ _ _ _ b12 ls12 rt12 v12 z12(lrs _ _ _ _ _ _ P11(l_seql _ _ _))(conj eq_refl eq_refl)(or_intror(or_introl eq_refl))En12 Eb12)as K12.
destruct(W_stmt ev mem cur cap _ s11 b12 ls12 v12 z12 W11 Eb12 K12)as(W12&_&Key12).
set(s12:=set_locals(locals s11)z12)in R12,P12,W12.
assert(Ev12:FLOOKUP(globals z12)(strlit "ev")=Some(ValWord ev))by(rewrite Key12 by(left;reflexivity);exact Ev2).
assert(Fp12:FLOOKUP(globals z12)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Key12 by(right;left;reflexivity);exact Fp2).
assert(Sp12:FLOOKUP(globals z12)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Key12 by(right;right;reflexivity);exact Sp2).
assert(Lx12:FLOOKUP(locals s12)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s12;cbn[set_locals locals];exact Lx11).
  destruct(tseq _ _ _ _ _ _ _ P12 R12)as[(-> &_)|[Rl|(w13&E13&P13&R13)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E13)as(b13&ls13&rt13&v13&z13&En13&Eb13& ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(Yo1 s12 _ _ b13 ls13 rt13 _ _ _[ValWord dl](proj1 W12)Dem En13 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx12;reflexivity))as(-> & ->).
lazymatch type of Eb13 with evaluate(_,?en)=_=>set(een:=en)in Eb13 end.
change(evaluate(Ydm,een)=(Some(panSem.Return v13),z13))in Eb13;rewrite expand_is in Eb13.
destruct W12 as(C12&M12&G12&C24_12&C32_12&C40_12).
assert(Ge:globals een=globals z12)by exact G12.
destruct(YdGl mem cur cap fp sp dl Lm Lf ltac:(change scratchEnd with 2965299200;lia)Lc ltac:(lia))as(Bl&Bc).
destruct(YdI7 een z13 ev mem cur cap dl fp sp v13 C12 ltac:(rewrite Ge;exact Ev12)ltac:(unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)C24_12 C32_12 C40_12 ltac:(rewrite Ge;exact Fp12)ltac:(rewrite Ge;exact Sp12)Lm Lf Lc Lsp ltac:(lia)Bl Bc Eb13)as(len' &cap' &fp' &T24&T32&_&_&_&Te&_&_&_& ->).
set(s13:=set_locals(locals s12)z13)in R13,P13.
assert(C13:code s13=Yi)by(unfold s13;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb13);exact C12).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P13 R13)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&P14&R14)];[notsite Here|].
pose proof(KW _ _ _ _ b14 ls14 rt14 v14 z14 P13(conj eq_refl eq_refl)(or_intror(or_intror eq_refl))En14 E14)as(Kc14&Kg14).
set(s14:=set_var _ _ _)in R14,P14.
assert(C14:code s14=Yi)by(unfold s14;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E14);exact C13).
assert(Ln14:FLOOKUP(locals s14)(strlit "n")=Some(ValWord(YhX h i j k))).
{ unfold s14;rewrite YkJ by discriminate;unfold s13,s12,s11;cbn[set_locals locals];unfold s10,s9,s8;rewrite !YkJ by discriminate;exact Ln7. }
assert(Lm14:FLOOKUP(locals s14)(strlit "mstart")=Some(quad a b c d)).
{ unfold s14;rewrite YkJ by discriminate;unfold s13,s12,s11;cbn[set_locals locals];unfold s10,s9,s8;rewrite !YkJ by discriminate;exact Lm7. }
  destruct(tseq _ _ _ _ _ _ _ P14 R14)as[(-> &_)|[Rl|(w15&E15&P15&R15)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R15)as[(-> &_)|[Rl|(w16&_&Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YJf in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YdNE _ _ _ _ _ _ Rl)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YJf in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YmD _ _ _ _ _ _ _ _ Rb)as[(-> &_)|(b16&ls16&rt16&v16&z16&En16&E16&Sh16&R16)];[notsite Here|].
destruct(Yo1 s14 _ _ b16 ls16 rt16 _ _ _[quad a b c d]C14 Dsat En16 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm14;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",YhN)],[quad a b c d]))(dec_clock s14)))(strlit "v")=Some(YjS a b c d))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHi _ z16 a b c d v16 FLm E16)as ->.
destruct(YAW s14 z16(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C14 En16 E16)as(Mz16&Gz16).
set(s16:=set_var(strlit "ms")_ _)in R16.
assert(C16:code s16=Yi)by(unfold s16;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E16);exact C14).
destruct(YmD _ _ _ _ _ _ _ _ R16)as[(-> &_)|(b17&ls17&rt17&v17&z17&En17&E17&Sh17&R17)];[notsite Here|].
destruct(YAW s16 z17(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C16 En17 E17)as(Mz17&Gz17).
apply YGb in R17;destruct R17 as(-> & ->).
set(u:=set_var(strlit "cs")v17(set_locals(locals s16)z17)).
assert(NZ:YhX h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln14,Z in Gw;vm_compute in Gw;injection Gw as<-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Le];[contradiction|].
assert(U24:Yl u ev 24=panSem.Word mem).
{ unfold Yl,u;cbn[memory set_var set_locals];rewrite Mz17;unfold s16;cbn[memory set_var set_locals];rewrite Mz16;unfold s14;cbn[memory set_var set_locals];rewrite Kc14 by lia;unfold s13;cbn[memory set_locals];exact T24. }
assert(U32:Yl u ev 32=panSem.Word(cur+dl)%w).
{ unfold Yl,u;cbn[memory set_var set_locals];rewrite Mz17;unfold s16;cbn[memory set_var set_locals];rewrite Mz16;unfold s14;cbn[memory set_var set_locals];rewrite Kc14 by lia;unfold s13;cbn[memory set_locals];exact T32. }
assert(Evu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)).
{ unfold u;cbn[globals set_var set_locals];rewrite Gz17;unfold s16;cbn[globals set_var set_locals];rewrite Gz16;unfold s14;cbn[globals set_var set_locals];rewrite Kg14 by(left;reflexivity);unfold s13;cbn[globals set_locals];exact Te. }
assert(Lnu:FLOOKUP(locals u)(strlit "n")=Some(ValWord(YhX h i j k)))by(unfold u;rewrite YkJ by discriminate;unfold s16;rewrite YkJ by discriminate;exact Ln14).
assert(Lmu:FLOOKUP(locals u)(strlit "ms")=Some(ValWord(YhX a b c d)))by(unfold u;rewrite YkJ by discriminate;unfold s16;exact(Yrf _ _ _ _)).
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
cbn[YJ]in Here;destruct Here as[_ Ea];subst args.
intros vs o sz Av N4 N3.
destruct(mmap_nth _ _ _ 3 _ Av eq_refl)as(y3&Y3&Ea3);rewrite N3 in Y3;injection Y3 as<-.
destruct(mmap_nth _ _ _ 4 _ Av eq_refl)as(y4&Y4&Ea4);rewrite N4 in Y4;injection Y4 as<-.
cbn[eval]in Ea3;rewrite Lnu in Ea3;injection Ea3 as<-.
destruct(YKX _ _ _ _ Ea4)as(aa1&bb1&L1&B1&Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ mem Evu L1 U24)as Ha1;injection Ha1 as ->.
cbn[eval]in B1;rewrite Lmu in B1;injection B1 as<-.
change(Yad u ev)in Buf.
destruct Buf as(endptr&_&_&Cap&Roof).
assert(Mem:load_table(memory u)ev 24=mem)by(rewrite Ybx in U24;now injection U24).
assert(Len:load_table(memory u)ev 32=(cur+dl)%w)by(rewrite Ybx in U32;now injection U32).
rewrite Mem,Len in*.
assert(Sum:w2n(mem+YhX a b c d)%w=w2n mem+w2n(YhX a b c d)).
{ apply wadd;pose proof(w2n_lt endptr);change(dimword 64)with 18446744073709551616 in*;lia. }
rewrite Sum;lia.
Qed.
End QbTP.
Module QbTQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qcf Qaq QN QT QJ Qav Ql1 SiteTracker.
Import QTR Q7W QXo QY.
Definition YgDx:=Eval vm_compute in grow_preparation 16(source_callees(Yh guestFn_op_extcodecopy)).
Definition YgDy:=Ydz YgDx.
Example extcopy_lexical_scope:forallb(YaD YfJm YgDy)(functions guestAst)=true/\ forallb(YaD(fun _=>false)YgDy)(functions guestAst)=true/\excludes_site(fun _=>false)YgDy(Yh guestFn_op_extcodecopy)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YgDz {F}(en u:state 64 F)q:code en=Yi ->reached(Yh guestFn_op_extcodecopy)en q u ->YfJm q=true ->lreach(Yh guestFn_op_extcodecopy)en q u.
Proof. destruct extcopy_lexical_scope as(M&C&B);exact(YMt _ _ _ _ _ _ M C B). Qed.
Lemma YgE0 {F}(en x u:state 64 F)site args:code en=Yi ->reached(Yh guestFn_op_extcodecopy)en YAi x ->reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->lreach(Yh guestFn_op_extcodecopy)en site u.
Proof.
intros C At Sub Here;apply(YgDz en u site C).
- eapply reached_trans;[|exact Sub].
eapply reached_child;[exact At|apply seq_left_run].
- destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity.
Qed.
End QbTQ.
Module QbTR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeS QT Qag Ql1 Qe0 Qaq QJ QN SiteTracker.
Local Abbreviation body:=(Yh guestFn_op_extcodecopy).
Local Definition YgE1:=strlit "ext_code_of".
Local Definition scratch_key:=strlit "scratch_ptr".
Local Opaque evaluate Yi.
Local Definition YgE2(p:prog 64):bool:=match allcalls YgE1 p with[]=>true|_=>false end.
Local Definition YgE3:=Eval vm_compute in grow_preparation 16(List.map strlit["stack_pop";"to_address_masked";"sat_word";"words_of";"extend_memory_cost1";
"access_gas_cost";"add_sat";"charge_gas";"warm_after_charge";"extend_memory"]).
Local Definition YgE4 f:=List.existsb(fun g=>bool_decide(f=g))YgE3.
Local Fixpoint lookup_prefix(p:prog 64):bool:=match p with|Seq a b=>YgE2 a&&keeps_key scratch_key YgE4 a&&lookup_prefix b|DecCall _ _ f _ b=>if bool_decide(f=YgE1)then YgE2 b else YgE4 f&&lookup_prefix b|_=>false end.
Local Example lookup_prefix_checked:forallb(Qag.entry_ok scratch_key YgE4)(functions guestAst)=true/\ lookup_prefix body=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YgE5 {F}(en caller:state 64 F)p q args:YgE2 p=true ->lreach p en q caller ->YJ q YgE1 args ->False.
Proof.
unfold YgE2;destruct(allcalls YgE1 p)as[|a rest]eqn:NoneHere;[|discriminate].
intros _ At Here;pose proof(Ygi _ _ _ _ _ _ At Here)as Present;now rewrite NoneHere in Present.
Qed.
Local Lemma YgE6 {F} p:lookup_prefix p=true ->forall(en caller:state 64 F)q args,code en=Yi ->lreach p en q caller ->YJ q YgE1 args ->FLOOKUP(globals caller)scratch_key=FLOOKUP(globals en)scratch_key.
Proof.
induction p;intros Safe en caller q args Code At Here;cbn[lookup_prefix]in Safe;try discriminate Safe.
- apply andb_true_iff in Safe as[Before After];apply andb_true_iff in Before as[No Keep].
destruct(lreach_seq _ _ _ _ _ At)as[(-> &_)|[Left|(mid&Run&Right)]].
+contradiction.
+exact(False_rect _(YgE5 en caller p1 q args No Left Here)).
+assert(MidCode:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code).
rewrite(IHp2 After mid caller q args MidCode Right Here).
exact(Yao scratch_key YgE4(proj1 lookup_prefix_checked) (p1,en)Code Keep None mid Run).
- destruct(YmD _ _ _ _ _ _ _ _ At)as[(-> & ->)|(b&ls&rt&value&last&Enter&Run&_&Suffix)];[reflexivity|].
destruct(bool_decide(m0=YgE1))eqn:IsLookup.
+exact(False_rect _(YgE5 _ caller p q args Safe Suffix Here)).
+apply andb_true_iff in Safe as[Allow Rest].
set(next:=set_var _ _ _)in Suffix.
assert(NextCode:code next=Yi)by(unfold next;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code).
rewrite(IHp Rest next caller q args NextCode Suffix Here).
exact(Yao scratch_key YgE4(proj1 lookup_prefix_checked) (b,set_locals ls(dec_clock en))Code(YCw _ _(proj1 lookup_prefix_checked)_ _ _ _ _ _ Code Enter Allow)_ last Run).
Qed.
Theorem YgE7 {F}(en caller:state 64 F)q args:code en=Yi ->lreach body en q caller ->YJ q YgE1 args ->FLOOKUP(globals caller)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr").
Proof. exact(YgE6 body(proj2 lookup_prefix_checked)en caller q args). Qed.
End QbTR.
Module QbTS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qg0 QeS QT Qag Qa4 Qaa QbTR QLr Qap QQ Qbe Qac Ql1 Qe0 Qaq QJ QN SiteTracker Qak QFr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation xcc:=(Yh guestFn_op_extcodecopy).
Local Definition YgE8 f:=f=strlit "warm_after_charge" \/f=strlit "ext_code_of".
Local Definition YgE9 k:=k=strlit "ev" \/k=strlit "frame_mem_ptr".
Local Definition YgEA i:=i=16 \/i=24 \/i=32 \/i=40 \/i=64.
Local Definition YgEB:=Eval vm_compute in grow_preparation 16[strlit "warm_after_charge";strlit "ext_code_of"].
Local Definition YgEC f:=List.existsb(fun g=>bool_decide(f=g))YgEB.
Local Example extcopy_closed_keys k:YgE9 k ->forallb(Qag.entry_ok k YgEC)(functions guestAst)=true.
Proof.
intros[->| ->];vm_compute;reflexivity.
Qed.
Local Example extcopy_writer_entry f:YgE8 f ->YgEC f=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Local Example address_mask_decl:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example pop_keeps_ev:preserves_key(strlit "ev")16(strlit "stack_pop")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YgED {F}(en caller:state 64 F)ev q args:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->lreach xcc en q caller ->YJ q(strlit "to_address_masked")args ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Ev At Here;cbn[Yh guestFn_op_extcodecopy body]in At.
destruct(YmD _ _ _ _ _ _ _ _ At)as[(-> &_)|(body&ls&rt&val&returned&Enter&Run&_&Route)].
{ cbn[YJ]in Here;destruct Here as[Impossible _];discriminate Impossible. }
destruct(YmD _ _ _ _ _ _ _ _ Route)as[(_& ->)|(mask_body&mask_locals&mask_shape&YgEE&mask_return&_&_&_&Later)].
- destruct Enter as(vs&_&Found&_);rewrite Code in Found.
cbn[globals set_var set_locals].
rewrite(YbM(strlit "ev")16(strlit "stack_pop")pop_keeps_ev vs body ls rt Found(set_locals ls(dec_clock en))returned _ Code Run).
exact Ev.
- pose proof(Ygi _ _ _ _ _ _ Later Here)as Impossible.
vm_compute in Impossible;contradiction.
Qed.
Local Example warm_keeps_scratch:preserves_key(strlit "scratch_ptr")16(strlit "warm_after_charge")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example ext_code_decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YgEF {F}(en:state 64 F)ev:Prop:=forall q s f args body ls rt v z,lreach xcc en q s ->YJ q f args ->YgE8 f ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->forall i,YgEA i ->memory z(ev+n2w i)%w=memory s(ev+n2w i)%w.
Theorem YgEG {F}(en:state 64 F)ev top:mapped en ->YH ev ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord top) ->YgEF en ev ->xkeep xcc en ev.
Proof.
intros Map Fr Ev Scratch Cells q s f args body ls rt v z At Here Which Enter Run.
pose proof(path_mapped _ _ _ _ Map(Y8 _ _ _ _ At))as SiteMap.
pose proof(proj1 SiteMap)as C.
pose proof Enter as(vs&_&Found&_).
destruct Which as[->|Other].
- pose proof(Yal _ _ _ _ _ _ _ _ _ C address_mask_decl Found)as ->.
assert(Room:w2n ev+280<=dimword 64).
{ destruct Fr as(_&Limit&_);change(w2n ev+280<=2965299200)in Limit;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yxy(set_locals ls(dec_clock s))z ev v C(YgED en s ev q args(proj1 Map)Ev At Here)ltac:(lia)Run)as(Globals&MaskCells).
split.
+intros i Index;apply MaskCells;left;unfold YgEA in Index.
rewrite Yq by lia;lia.
+intros k _;now rewrite Globals.
- split.
+exact(Cells q s f args body ls rt v z At Here Other Enter Run).
+intros k Key.
destruct Key as[IsEv|[IsFrame| ->]].
*pose proof(extcopy_closed_keys k(or_introl IsEv))as Closed.
exact(Yao k YgEC Closed(body,set_locals ls(dec_clock s))C(YCw k YgEC Closed _ _ _ _ _ _ C Enter(extcopy_writer_entry f Other))_ z Run).
*pose proof(extcopy_closed_keys k(or_intror IsFrame))as Closed.
exact(Yao k YgEC Closed(body,set_locals ls(dec_clock s))C(YCw k YgEC Closed _ _ _ _ _ _ C Enter(extcopy_writer_entry f Other))_ z Run).
*destruct Other as[->| ->].
-- rewrite C in Found.
exact(YbM(strlit "scratch_ptr")16(strlit "warm_after_charge")warm_keeps_scratch vs body ls rt Found(set_locals ls(dec_clock s))z _ C Run).
-- pose proof(Yal _ _ _ _ _ _ _ _ _ C ext_code_decl Found)as ->.
assert(Top:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top)).
{ rewrite(YgE7 en s q args(proj1 Map)At Here);exact Scratch. }
rewrite Top;exact(Ydcb(set_locals ls(dec_clock s))z top v SiteMap Top Run).
Qed.
End QbTS.
Module QbTT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ.
Open Scope N_scope.
Import Parameters.
Import QQ.
Import SourceSemantics.
Import Qkc Qbu Qap QZ.
Local Opaque evaluate guestAst Yi.
Import Qbc Qab QaH FrameIterationWork.
Local Opaque dispatcher.
Import QXo Q7W QbD Qaq.
Import QbTP QbTQ QbTS BBCopy Qbv Qco Qb1.
Lemma Y9I {F}(s:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YeD s ->forall h,Yj h=Yj s ->YgEF h ev ->forall x,reached(Yh guestFn_op_extcodecopy)h YAi x ->forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args.
Proof.
intros M Fr Gap St Buf Check h Eq Writers x At site args u Sub Here Placed.
pose proof(proj1 St)as(Ev&_&_&base&ht&cap&fp&top&_&H&_&_&_&_&_&T&Fp&_&Le&_).
destruct(Yft s ev rec St)as(sp&Top&_&Bound).
rewrite T in Top;injection Top as<-.
destruct Buf as(endptr&Ptr&_&Len&Fit);rewrite Fp in Ptr;injection Ptr as<-.
pose proof(Check ev Ev)as Ck;unfold YzO in Ck;apply Bool.andb_true_iff in Ck as[Al Gb].
apply N.eqb_eq in Al;apply N.leb_le in Gb.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite Eq;exact M).
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
pose proof(YgEG h ev top Mh Fr ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact T)Writers)as KW.
refine(YgDw h u site args ev(load_table(memory s)ev 24)(load_table(memory s)ev 32)(load_table(memory s)ev 40)fp top(load_table(memory s)ev 64)ht Mh Fr _ _ _ _ _ _ Gb Al _ _ Fit Le Len _ KW(YgE0 h x u site args(proj1 Mh)At Sub Here)Here Placed).
- rewrite G;exact Ev.
- unfold Yl;rewrite Mem;exact H.
- rewrite Ybx,Mem;reflexivity.
- rewrite Ybx,Mem;reflexivity.
- rewrite Ybx,Mem;reflexivity.
- rewrite Ybx,Mem;reflexivity.
- rewrite G;exact Fp.
- rewrite G;exact T.
- lia.
Qed.
End QbTT.
Module QbTU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qaq QN QT QJ Qav SiteTracker.
Import QTR QXo.
Import Qe0.
Local Opaque evaluate Yi guestAst.
Section UniqueCall.
Variable name:funname.
Definition mark_call(p:prog 64):=match p with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=name) |_=>false end.
Definition absent:=excludes_site mark_call(fun _=>true).
Lemma YgEH {F} p(s:state 64 F)q u:lreach p s q u ->absent p=true ->absent q=true.
Proof.
intros R A;induction R;[exact A|].
unfold absent in*;inversion H;subst;cbn[excludes_site]in IHR;repeat rewrite Bool.andb_true_iff in IHR;try tauto.
destruct(negb _);tauto.
Qed.
Lemma no_call {F} p(s:state 64 F)q u args:absent p=true ->lreach p s q u ->YJ q name args ->False.
Proof.
intros A R C;pose proof(YgEH _ _ _ _ R A)as Q.
destruct q;cbn[YJ]in C;try contradiction;destruct C as[-> ->];unfold absent in Q;cbn[excludes_site mark_call]in Q;assert(Yes:bool_decide(name=name)=true)by(apply bool_decide_spec;reflexivity);rewrite Yes in Q;discriminate.
Qed.
Definition YgEI(p:prog 64):Prop:=forall F(s:state 64 F)q u args q' u' args',lreach p s q u ->YJ q name args ->lreach p s q' u' ->YJ q' name args' ->u=u' /\args=args'.
Lemma YgEJ o args:YgEI(panLang.Call(Some(o,None))name args).
Proof.
intros F s q u a q' u' a' R H R' H'.
destruct(YGb _ _ _ _ _ _ R)as(-> & ->);destruct(YGb _ _ _ _ _ _ R')as(-> & ->).
destruct H as(_& ->);destruct H' as(_& ->);auto.
Qed.
Lemma YgEK k sh args p:absent p=true ->YgEI(panLang.DecCall k sh name args p).
Proof.
intros A F s q u a q' u' a' R H R' H'.
destruct(YmD _ _ _ _ _ _ _ _ R)as[(-> & ->)|(b&ls&rt&v&z&_&_&_&T)]; [|exfalso;exact(no_call _ _ _ _ _ A T H)].
destruct(YmD _ _ _ _ _ _ _ _ R')as[(-> & ->)|(b&ls&rt&v&z&_&_&_&T)]; [|exfalso;exact(no_call _ _ _ _ _ A T H')].
destruct H as(_& ->);destruct H' as(_& ->);auto.
Qed.
Lemma YgEL k sh f args p:f<>name ->YgEI p ->YgEI(panLang.DecCall k sh f args p).
Proof.
intros Diff IH F s q u a q' u' a' R H R' H'.
destruct(YmD _ _ _ _ _ _ _ _ R)as[(-> &_)|(b&ls&rt&v&z& (vs&A&L&_) &E&_&T)]; [exfalso;exact(Diff(proj1 H))|].
destruct(YmD _ _ _ _ _ _ _ _ R')as[(-> &_)|(b' &ls' &rt' &v' &z' & (vs' &A' &L' &_) &E' &_&T')]; [exfalso;exact(Diff(proj1 H'))|].
rewrite A in A';injection A' as<-;rewrite L in L';injection L' as<- <- <-;rewrite E in E';injection E' as<- <-.
exact(IH _ _ _ _ _ _ _ _ T H T' H').
Qed.
Lemma YgEM p t:absent p=true ->YgEI t ->YgEI(panLang.Seq p t).
Proof.
intros A IH F s q u a q' u' a' R H R' H'.
destruct(lreach_seq _ _ _ _ _ R)as[(-> &_)|[L|(w&E&T)]];[contradiction|exfalso;exact(no_call _ _ _ _ _ A L H)|].
destruct(lreach_seq _ _ _ _ _ R')as[(-> &_)|[L|(w' &E' &T')]];[contradiction|exfalso;exact(no_call _ _ _ _ _ A L H')|].
rewrite E in E';injection E' as<-;exact(IH _ _ _ _ _ _ _ _ T H T' H').
Qed.
Lemma YgEN p t:YgEI p ->absent t=true ->YgEI(panLang.Seq p t).
Proof.
intros IH A F s q u a q' u' a' R H R' H'.
destruct(lreach_seq _ _ _ _ _ R)as[(-> &_)|[L|(w&E&T)]];[contradiction| |exfalso;exact(no_call _ _ _ _ _ A T H)].
destruct(lreach_seq _ _ _ _ _ R')as[(-> &_)|[L'|(w' &E' &T')]];[contradiction| |exfalso;exact(no_call _ _ _ _ _ A T' H')].
exact(IH _ _ _ _ _ _ _ _ L H L' H').
Qed.
End UniqueCall.
Import QbTS QbIM QbIS QbTQ.
Local Abbreviation body60:=(Yh guestFn_op_extcodecopy).
Definition writer60 f:=f=strlit "warm_after_charge" \/f=strlit "ext_code_of".
Lemma YgEO f:writer60 f ->YgEI f body60.
Proof.
intros[->| ->];rewrite Yffq;unfold copy_prefix,copy_bindings,Ytf,YGx,Yyb;do 10(apply YgEL;[vm_compute;discriminate|]);apply YgEM;[vm_compute;reflexivity| |vm_compute;reflexivity|].
- apply YgEN;[apply YgEJ|vm_compute;reflexivity].
- do 2(apply YgEM;[vm_compute;reflexivity|]);apply YgEK;vm_compute;reflexivity.
Qed.
Lemma YgEP {F} f(h u:state 64 F)q args:writer60 f ->code h=Yi ->reached body60 h q u ->YJ q f args ->lreach body60 h q u.
Proof.
intros Kind C R Here.
refine(YMt(mark_call f)YgDy _ _ _ _ _(proj1(proj2 extcopy_lexical_scope)) (proj2(proj2 extcopy_lexical_scope))C R _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[mark_call];apply bool_decide_spec;reflexivity.
Qed.
Theorem YgEQ {F}(h:state 64 F)ev:code h=Yi ->YA5 body60 h ev(strlit "warm_after_charge") ->YA5 body60 h ev(strlit "ext_code_of") ->YgEF h ev.
Proof.
intros C W X q s f args p ls rt rv z Site Here Kind En Run.
assert(Seen:YA5 body60 h ev f)by(destruct Kind as[->| ->];assumption).
destruct Seen as(q' &s' &args' &p' &ls' &rt' &rv' &z' &R&A&E&Call&Cells).
destruct(YgEO f Kind _ h q s args q' s' args' Site Here(YgEP f h s' q' args' Kind C R A)A)as(<- & <-).
destruct En as(vs&V&L&_);destruct E as(vs' &V' &L' &_).
rewrite V in V';injection V' as<-;rewrite L in L';injection L' as<- <- <-;rewrite Run in Call;injection Call as<- <-.
exact Cells.
Qed.
End QbTU.
Module QbTV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QIo QT QU Qkq QgH QaF QbD QaV QbFS QtB QQ Qbu Qbc Qay QJ Qab Qgz QN QJ8 Qao.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgER {F} main(start a out:state 64 F)root stack ev rec tail l op bs tx msg fence first:List.In op YDf ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) -> (forall h y r,reached main start(Yh(YuP op))h ->Yj h=Yj a ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->rj_inv h ev rec tail l bs tx msg fence first y/\Yad y ev) ->evaluate(Yz,a)=(None,out) ->rj_inv a ev rec tail l bs tx msg fence first out/\Yad out ev.
Proof.
intros Byte Site Fetch M N Body Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(P:=fun z:state 64 F=>rj_inv a ev rec tail l bs tx msg fence first z/\Yad z ev).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y SF(I&B);split;[exact(Ykm x y a root stack ev rec tail l bs tx msg fence first N SF I)|].
change(Yad(Yj y)ev);rewrite SF;exact B. }
set(en_d:=Ya2 a(n2w op)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Post:forall h y r,reached main start(Yh(YuP op))h ->Yj h=Yj a ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->P y).
{ intros h y o V Eq B G.
destruct(Body h y o V Eq B G)as((X&C&Obs) &Buf).
split;[split;[exact X|split;[exact C|]]|exact Buf].
intros addr H;rewrite(Obs addr H);exact(f_equal(fun x=>memory x addr)Eq). }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en_d z op _ _ ret(YIc op Byte)(YIb op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en_d z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)). }
destruct(Yaz YA Yz a)as(kk&W).
destruct(YhL a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(Pcl z u eq_refl(Transfer z _ Run eq_refl))as((Xu&Cu&Ou) &Bu).
assert(Mu:mapped u)by exact(YI _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split;[exact(YfY0 a u out root stack ev rec tail l bs tx msg fence first exn Mu N Xu Cu Ou Er Handler)|].
destruct(Yiv u out exn(proj1 Mu)Er Handler)as(err&ls&z' &v& -> &Arg&Exc&End).
pose proof Xu as(((Evu&Curu&Emu&_) &_&_) &_).
change(Yad(Yj out)ev);rewrite End.
exact(Ydcs(set_locals ls(dec_clock u))z' ev rec err v Mu Emu Evu Curu Fe Gap Arg Exc Bu).
Qed.
End QbTV.
Module Q3i.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu QtB Qkq QaV Qap QdJ QeU Qba Qan QaU Qah Qac QaG.
Local Opaque evaluate guestAst Yi.
Import Qiq QaF Qbc Qab QaH FrameIterationWork.
Local Opaque dispatcher.
Import QiD QbTN QbTO Q7W QbD Qaq QdU.
Import QbTT QbTU BBCopy.
Import QLt Qee.
Theorem YgES input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r -> (exists aa ak,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y) /\ Yad y ev/\(YdU h ev ->YiG h y ev rec).
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgDv input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site Time Order Bh Live Floor U V Run Good Ty)as[(Done&Bt&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&G&Tail&Frame)].
- split;[exists a,b;exact Done|exact(conj Bt K)].
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9I h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgEQ h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(Yfft u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r Mu Iu Bu Span Tail Good)as(I&Bt&K).
split.
+exists aa,ak;exact(Ygj h last y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak Frame I).
+split;[exact(Yem last y ev(f_equal(@Yx _)Frame)Bt)|].
intro Al;exact(Yoc h last y ev rec(f_equal(@Yx _)Frame)(K(G Al))).
Qed.
Theorem YgET input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->Yvr bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
refine(YgDr main sys s t 60 ev rec bs pl rows n bo arr tx log builder msg fence first a b ltac:(cbn;auto 8)At Fetch Ms Fr Lo Gap(conj(conj St Ix)(conj St L))_ Call).
intros h y r Site Eq((_&Ih) &LF)Run Good.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yem s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
destruct(YgES input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Run Good)as(Post&_).
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[exact(conj(proj1 Ly)Iy)|exists aa,ak;exact Ly].
Qed.
Import QbTV.
Theorem YgEU input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) -> (rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev) /\ Yvr bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
split.
2:{ exact(YgET input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call). }
refine(YgER main sys s t root stack ev rec tail l 60 bs tx msg fence first ltac:(cbn;auto 8)At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_&_&LF&Ih).
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yem s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
destruct(YgES input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Run Good)as((_&_&_&Jy&_) &By&_).
exact(conj Jy By).
Qed.
End Q3i.
Module QfY.
Import QU Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qbc QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qa3 Qap Qad Qmb QbD Qar Qcc Qai Qcj QY Qiq QmW QgA QaG Qb1 Qkh QdX QZ QaF Qaa Qab Qac Qhq QfW Qmc Qku QdT Qfp Qct Qdu.
Import Ql5 Qnf BBCopy Qae Qlb.
Import Qmq Qnd Qan Qou.
Definition Ynd {F}(s:state 64 F)(v:N):Prop:=v=32 \/((v=55 \/v=57 \/v=62 \/v=94) /\YeD s) \/v=81 \/(exists rev,v=YN4 rev) \/((v=82 \/v=83) /\forall ev,YF s ev ->YMF(memory s)ev=true).
Lemma YgEV input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s ->Ynd s v ->QYS.Y7Y s ->mapped s ->YZ s ->YaE s ev rec ->Yad s ev ->eval s Yar=Some(ValWord(n2w v)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yz,s)=(None,t) ->Ya9 t ev rec/\(forall key,List.In key Ynv ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Decl Site Kind Kready M A X Buf Fetch Fr Lo Gap Ptr Lim Call.
pose proof(proj1 X)as St;pose proof St as(E&R&_&Bank).
assert(Weaken:(Ya9 t ev rec/\(forall key,List.In key Ynv ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Ya9 t ev rec/\(forall key,List.In key Ynv ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros(S&K&Keep);split;[exact S|split;[exact K|]];intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia. }
destruct Kind as[->|Kind].
- destruct(YfWz input ctxt s0 k s t ev rec hp Decl Site Fetch M Fr Lo Gap X Buf A Ptr Kready Call)as(S&K&Keep).
split;[exact S|split;[exact K|]];intros;apply Keep;lia.
- destruct Kind as[(Copy&Ready)|Kind].
+destruct(Ywc s ev Buf A(Ready ev E))as(Lc&Gc&GM&Al&Roof).
destruct Copy as[->|[->|[->| ->]]].
*apply Weaken;exact(YfOe input ctxt s0 k s t true ev rec _ _ Decl Site Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
*apply Weaken;exact(YfOe input ctxt s0 k s t false ev rec _ _ Decl Site Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
*apply Weaken;exact(YfOM input ctxt s0 k s t ev rec _ _ Decl Site Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
*destruct(YfUU input ctxt s0 k s t ev rec hp _ _ Decl Site Fetch M Fr Lo Gap X Buf A Ptr Lc Gc GM Al Roof Call)as(S&K&Keep).
exact(conj S(conj K(fun addr _=>Keep addr))).
+apply Weaken;destruct Kind as[->|[(rev& ->)|(Store&Check)]].
*exact(YfMS s t ev rec Fetch M Fr Lo Gap St Buf A Call).
*exact(YfNy input ctxt s0 k s t rev ev rec Decl Site Fetch M Fr Lo Gap X Buf A Call).
*destruct(Ye2p s ev rec Fr St Buf(Check ev E))as(cur&gas&Lc&Gc&GM&Al&Roof).
destruct Store as[->| ->].
-- exact(YfNa s t ev rec cur gas Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
-- exact(YfNQ s t ev rec cur gas Fetch M Fr Lo Gap X Buf A Lc Gc GM Al Roof Call).
Qed.
Lemma YgEW input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s ->Ynd s v ->w2n YG<=w2n bs ->QYS.Y7Y s ->mapped s ->YZ s ->YaE s ev rec ->Yad s ev ->eval s Yar=Some(ValWord(n2w v)) ->Yvr bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->Yvr bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Decl Site Kind Sponge Kready M A X Buf Fetch(Ix&child&r&a&b&Fr&Lo&Gap&St&L)Call.
pose proof(proj1 X)as(E&R&_&Bank);pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Ptr&Align&Lim&_).
pose proof(YgEV input ctxt s0 k s t v ev rec hp Decl Site Kind Kready M A X Buf Fetch Fr Lo Gap Ptr Lim Call)as(Stack&Keys&Interval).
assert(Low:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros addr Start Stop;apply Interval;lia).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Ht:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;auto);exact Ptr).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;auto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;auto).
pose proof(YfZc s t bs pl rows n bo arr tx log builder msg fence first hp hp Ix Ptr Ht Align(conj(N.le_refl _)Lim)BG TG Dom Byte Low)as IxT.
split;[exact IxT|].
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap(conj Stack _)))).
destruct L as(G& (floor&Rows) &Links).
split;[exact(proj1(proj1 IxT))|].
assert(Slots:(forall off,off=168 \/off=176 ->Yl t ev off=Yl s ev off) -> (exists h,QjU.YfF t h ev a b) /\Qb2.Ybi t ev msg).
{ intro Keep;destruct(YfZd s t bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Ptr Rows Links Dom Byte Low Keep)as(Rt&Lt);split;[exists hp;exact Rt|exact Lt]. }
apply Slots.
intros off O.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Top&_);change scratchEnd with 2965299200 in Top;change(dimword 64)with 18446744073709551616;lia).
assert(H:w2n(ev+n2w off)%w=w2n ev+off)by(apply Yq;lia).
assert(D:forall i,i<=232 ->i<>off ->(ev+n2w off)%w<>(ev+n2w i)%w).
{ intros i B N Eq;apply(f_equal w2n)in Eq;rewrite H,Yq in Eq by lia;lia. }
assert(Cls:Yna ev rec(ev+n2w off)%w).
{ split;[right;lia|intros i I;apply D;cbn in I;intuition lia]. }
assert(Out:Yfq ev rec(ev+n2w off)%w).
{ split;[intros i I;apply D;cbn in I;intuition lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite H,Yq in Eq by lia;lia. }
assert(Cp:cellP s ev rec(ev+n2w off)%w(memory s(ev+n2w off)%w)).
{ split;[exact X|split;[|reflexivity]].
destruct Bank as(base&sp&cap&fp&top&B&_&C&_&_&_&End&_).
intros base' cap' B' C';rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia.
}
pose proof(D 32 ltac:(lia)ltac:(lia))as N32;pose proof(D 40 ltac:(lia)ltac:(lia))as N40.
unfold Yl;destruct Kind as[->|Kind].
- exact(YfWx input ctxt s0 k s t ev rec _ Decl Site Fetch M Fr Gap Lo Cls Out ltac:(lia)N32 N40 Buf A Cp Kready Call).
- destruct Kind as[(Copy&Ready)|Kind].
+destruct(Ywc s ev Buf A(Ready ev E))as(Lc&Gc&GM&Al&Roof).
destruct Copy as[->|[->|[->| ->]]].
*exact(YfOc input ctxt s0 k s t true ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
*exact(YfOc input ctxt s0 k s t false ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
*exact(YfOK input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
*exact(YfUS input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Lo Cls Out ltac:(lia)N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
+destruct Kind as[->|[(rev& ->)|(Store&Check)]].
*exact(YfMQ s t ev rec _ Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Buf A Cp Call).
*assert(Away:forall i,List.In i YT7 ->Ymy(w2n ev+i)8(ev+n2w off)%w).
{ intros i I;unfold Ymy;cbn in I;intuition lia. }
exact(YfNw input ctxt s0 k s t rev ev rec _ Decl Site Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Away Buf A Cp Call).
*destruct(Ye2p s ev rec Fr St Buf(Check ev E))as(cur&gas&Lc&Gc&GM&Al&Roof).
destruct Store as[->| ->].
-- exact(YfNY s t ev rec _ cur gas Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
-- exact(YfNO s t ev rec _ cur gas Fetch M Fr Gap Cls Out ltac:(lia)N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
Qed.
Import Qf3 QeJ Qa2 QnA QeU QoP Qb4.
Definition YgEX {F}(s:state 64 F)v:Prop:=List.In v Yf2 \/List.In v YgBV/\YgBX s v.
Lemma YgEY {F}(s:state 64 F)v: ~Ynd s v ->YIE v ->YgEX s v.
Proof.
intros No[W|[Range|[IsMload|[Hash|[Ret|Rev]]]]];[now left| | | | |].
- right;split;[exact Range|].
destruct(classic(YgBX s v))as[Failed|Safe];[exact Failed|].
exfalso;apply No;right.
assert(Split:(v=55 \/v=57 \/v=62 \/v=94) \/v=82 \/v=83)by(cbn in Range;intuition congruence).
destruct Split as[Copy|Store].
+left;split;[exact Copy|];intros ev Active.
unfold YzO;apply andb_true_iff;split.
*apply N.eqb_eq;apply NNPP;intro Bad;apply Safe;exists ev;split;[exact Active|now left].
*apply N.leb_le;apply N.nlt_ge;intro Bad;apply Safe;exists ev;split;[exact Active|].
right;right;split;[cbn;intuition congruence|exact Bad].
+right;right;right;split;[exact Store|];intros ev Active.
unfold YMF;apply andb_true_iff;split.
*apply N.eqb_eq;apply NNPP;intro Bad;apply Safe;exists ev;split;[exact Active|now left].
*apply N.ltb_lt;apply N.nle_gt;intro Bad;apply Safe;exists ev;split;[exact Active|].
right;left;split;[cbn;intuition congruence|exact Bad].
- exfalso;apply No;right;right;now left.
- exfalso;apply No;now left.
- exfalso;apply No;right;right;right;left;exists false;exact Ret.
- exfalso;apply No;right;right;right;left;exists true;exact Rev.
Qed.
Import QT Q3i QbTN Qf8 Qzs Qad QbJ Qkq.
Definition selfbalance_ready(s:state 64 HostMemory.HostMemory)bs tx:Prop:=forall ev,YF s ev ->exists cm target,w2n cm+40<=scratchStart/\Yl s ev 112=Word cm/\Yl s cm 32=Word target/\ (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall h en,Yj h=Yj s ->reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en ->Yet en bs tx target).
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@Ym3 HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>Yff x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (Yvr(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition YgEZ(head:state 64 HostMemory.HostMemory)lower:Prop:= (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Y11 head a b ->~Yev3 a -> ~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Y11 head a b ->RH a ->~Ynd a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->(w2n op=60 ->~YeD a) ->(w2n op=71 ->~selfbalance_ready a bs tx) -> (~Ylf op ->w2n op<>64 ->w2n op<>92 ->~Ydf7 a op ->~Ye6 a op ->YgEX a(w2n op) -> (forall ev,YF a ev ->Ybw a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\ (Ix b ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->~Yf6n a op ->~Ye6 a op ->YgEX a(w2n op) ->W b)).
End Residual.
Section JointSteps.
Variables start head:state 64 HostMemory.HostMemory.
Variables bs pl rows n bo arr tx log buf address msg fence first:word 64.
Variable lo:N.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Earlier:=(YAK start head bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgEa lower:Prop:=forall cut,lower<=cut ->Earlier cut ->YgBZ start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\ YgEZ bs pl rows n bo arr tx log builder msg fence first head cut.
Theorem YgEb lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YgEa lower ->YgDW start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros Decl Eq Sponge M Base Root U P Sys Path SysTime Steps cut Le Before.
destruct(Steps cut Le Before)as(Writers&Finish&Dispatch).
split;[exact Writers|split;[exact Finish|]].
intros a b op At Fetch Run Time Origin Live.
destruct(classic(Ynd a(w2n op)))as[H|No].
2:{ destruct(classic((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60/\YeD a \/w2n op=71/\selfbalance_ready a bs tx))as[Account|Other].
{ destruct Origin as(pre&next&Prefix&On&_&_&Frame&_&_&Strict).
destruct(Before pre Prefix On ltac:(lia))as(((Full&C) &_) & (ev&rec&tail&root&stack&X&N&Spill&_&_&Buffer&_) &_).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm pre a pre root stack ev rec tail l bs tx msg fence first N Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(proj1(proj1 Xa))as(E&R&_).
destruct Live as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Site:reached QG.entry_call(set_clock k s0)Yz a)by(rewrite<-Eq;exact(reached_trans _ _ _ _ _ _ Root At)).
pose proof(YfT input ctxt s0 k a bs tx Decl Site Bs Ts BT ltac:(lia))as Order.
assert(Sy:reached QG.entry_call(set_clock k s0) (Yh guestFn_process_unchecked_system_transaction)sys)by(now rewrite<-Eq).
unfold w2w in Fetch;destruct Account as[Code|[(Code&Span)|(Code&Ready)]].
{ destruct(YgDt input ctxt s0 k sys a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak Decl Code Sy(reached_trans _ _ _ _ _ _ Path At)ltac:(rewrite<-Eq;exact U)ltac:(rewrite<-Eq;exact P)SysTime Sponge Order N Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run)as(I&W).
split;intros;assumption. }
{ rewrite Code in Fetch.
assert(Buf:Yad a ev)by(change(Yad(Yj a)ev);rewrite Frame;exact Buffer).
destruct(YgET input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak Decl Span Buf Sy(reached_trans _ _ _ _ _ _ Path At)ltac:(rewrite<-Eq;exact U)ltac:(rewrite<-Eq;exact P)SysTime Sponge Order N Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run)as(I&W).
split;intros;assumption. }
rewrite Code in Fetch;destruct(Ready ev E)as(cm&target&Lim&Msg&Tgt&TK).
destruct(YgDs input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak Decl Sy(reached_trans _ _ _ _ _ _ Path At)ltac:(rewrite<-Eq;exact U)ltac:(rewrite<-Eq;exact P)SysTime Sponge Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run)as(I&W).
split;intros;assumption. }
destruct(Dispatch a b op At Fetch Run Time Origin Live No(fun code=>Other(or_introl(or_introl code))) (fun code=>Other(or_introl(or_intror(or_introl code)))) (fun code=>Other(or_introl(or_intror(or_intror code)))) (fun code span=>Other(or_intror(or_introl(conj code span)))) (fun code ready=>Other(or_intror(or_intror(conj code ready)))))as(I&W).
split;[intros Ar B T N Pr C;exact(I Ar B T N Pr(YgEY _ _ No C))|intros Ix Ar B T N Pr C;exact(W Ix Ar B T N Pr(YgEY _ _ No C))]. }
destruct Origin as(pre&next&Prefix&On&_&_&Frame&_&_&Strict).
destruct(Before pre Prefix On ltac:(lia))as(_& (ev&rec&tail&root&stack&X&_&_&_&_&Buf&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head pre Prefix))as Visit.
pose proof(Yme start pre Yce lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Fr:Yj a=Yj pre)by exact Frame.
assert(A:YZ a)by(change(YZ(Yj a));now rewrite Fr).
assert(E:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Fr).
assert(B:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Fr).
unfold w2w in Fetch.
assert(Site:reached QG.entry_call(set_clock k s0)Yz a)by(rewrite<-Eq;exact(reached_trans _ _ _ _ _ _ Root At)).
destruct(YgEW input ctxt s0 k a b(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first Decl Site H Sponge(YVU start a M Base(reached_trans _ _ _ _ _ _ Root At)) (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))A E B Fetch Live Run)as(I&W).
split;intros;assumption.
Qed.
End JointSteps.
End QfY.
Module QbTW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qjr QVo Qtq QLt Qzk Qas QZ QT QU Qkq QoG Qan Qee Qaa Qah QrX Qf8 QaV QtB QyM QQ QbF Qbu Qbc Qac Qai QJ QY QN Qkc QG Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YgEc input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_selfbalance)h ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->rj_inv h ev rec tail l bs tx msg fence first h ->YeN h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en ->Yet en bs tx target) ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->lower<=clock t ->YdU h ev ->YiG h t ev rec.
Proof.
intros D start Root N Lim Ptr Target Live IS Sponge U P TK Run Good Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Live0:Yiq h ev rec)by exact(conj(proj1(proj1 Live))Al).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YrS,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(YFH YrS h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee);destruct o;exact Good||contradiction. }
pose proof(YuY h mid h root stack ev rec tail l bs tx msg fence first YrS 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(YFH YrS h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee Logic.I)as Credit.
pose proof(Ysa YrS h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:Yl mid ev 112=Word cm).
{ unfold Yl;rewrite(YfZh h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yl mid cm 32=Word target).
{ unfold Yl;rewrite(YfZh h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YF3]balance_tail)in*.
assert(At:reached(Yh guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YF3])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfZi mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YF3](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(YkO mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(Ykm mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Key:Yet en bs tx target).
{ destruct TK as[Lo|[(Hi&Fit)|Gen]].
- exact(Yddw en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo).
- left;exact(conj Hi Fit).
- exact(Gen en GetAt). }
destruct(Ygo en bs tx target(proj2(proj2(proj1(proj2 ISe))))Key)as(Kp&Kb).
assert(Ka:Ya en(strlit "addr")target)by(unfold Ya,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Ya7 _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root GetAt)U P Body ltac:(lia)N Ien(proj1(proj1(proj2 ISe)))Sponge target Kp Kb Ka Spen SpLo SpRec)as Lz.
assert(Z:YiG h z ev rec).
{ apply(Yrh h en z ev rec(Yoc h mid en ev rec eq_refl Credit) (proj1(proj1 Lz))).
intros i I;unfold Yl.
assert(O:w2n(ev+n2w i)%w=w2n ev+i).
{ apply Yq;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
change(dimword 64)with 18446744073709551616;destruct I as[->|[->| ->]];lia. }
exact(Y7G input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root GetAt)(proj1(proj1(proj2 ISe)))target Kp Ka Spen ltac:(rewrite O;lia)ltac:(rewrite O;lia)U P Body ltac:(lia)). }
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as<- <-.
refine(Yoc h fin _ ev rec eq_refl _).
pose proof(Yoc h z last ev rec eq_refl Z)as Last.
apply(YIx h last fin ev rec Last).
apply(YFH balance_tail last fin ev rec 3 o selfbalance_tail_checked(YI _ _ _ _ Body Mm)Fr Gap(proj1 Last)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yip(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End QbTW.
Module QbTX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import QfQ.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Definition YgEd:=strlit "op_selfbalance".
Example Yahw:exists cost,Ygr(n2w 71)dispatcher=Some(cost,Some(Ykv YgEd)).
Proof. vm_compute;eexists;reflexivity. Qed.
Example balance_lookup:lookup_code Yi YgEd(@nil(panSem.v 64))=Some(Yh guestFn_op_selfbalance,(FEMPTY,One)).
Proof.
unfold lookup_code;assert(Fn:FLOOKUP Yi YgEd=Some([],(Yh guestFn_op_selfbalance,One)))by(vm_compute;reflexivity);rewrite Fn.
match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;constructor);rewrite B end;reflexivity.
Qed.
End QbTX.
Module QxI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QAx QfY QLt QYG QbTW Qas QOs QT Qkq QfQ QmM Qan Qee QaF QrX QbTX Qf8 QaV Qx8 QtB QQ QbF Qbu Qbc Qac Qai Qay QDZ QJ Qgz QY QN Qkc QG Qao Qge Qvx Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Lemma YQK {F} root(start s t:state 64 F) (op:word 64)f body: (exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(body,One)) ->reached root start Yz s ->eval s Yar=Some(ValWord op) ->mapped s ->evaluate(Yz,s)=(None,t) ->reached root start body(set_locals FEMPTY(dec_clock(Ya2 s op))).
Proof.
intros(cost&R)Fn Root Fetch M Call.
set(en:=Ya2 s op).
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->reached root start body(set_locals FEMPTY(dec_clock en))).
{ intros z r Run Good.
pose proof(YH3 _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached root start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
exact Inside. }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run&_)|(exn&h&Run&_)]).
- exact(Action z _ Run Logic.I).
- exact(Action z _ Run eq_refl).
Qed.
Theorem YgEe input ctxt s0 k s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->nested_frames root stack((ev,rec)::tail) ->selfbalance_ready s bs tx ->rj_inv s ev rec tail l bs tx msg fence first s ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YdU s ev ->YdX s t ev rec/\YdU t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start M Root N Ready Live IS Sponge U P Fetch Run Low Al.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Fn:FLOOKUP Yi YgEd=Some([],(Yh guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(YQK _ _ s t _ _ _ QbTX.Yahw Fn(reached_root _ _)Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 71))))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
destruct(Ready ev(proj1(proj1 IS)))as(cm&target&Lim&Ptr&Tgt&Key).
assert(K:w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en ->Yet en bs tx target).
{ destruct Key as[A|[A|A]];[now left|right;now left|right;right;intros en;exact(A h en eq_refl)]. }
assert(Action:forall z r,evaluate(dispatcher,Ya2 s(n2w 71))=(r,z) ->Yah r ->YdX s z ev rec/\YiG s z ev rec).
{ intros z r Step Good.
refine(YAT(Ya2 s(n2w 71))z _ _ _(fun x=>YdX s x ev rec/\YiG s x ev rec)r QbTX.Yahw QbTX.balance_lookup eq_refl Ms _ _ Step Good).
- intros x y Eq(B&C);exact(conj(YsT s x y ev rec Eq B)(Yoc s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N eq_refl Live)as(Xh&Ch&_).
assert(J:rj_inv h ev rec tail l bs tx msg fence first h)by exact(conj Xh(conj Ch(fun _ _=>eq_refl))).
assert(Ix:YeN h ev rec bs pl rows n bo arr tx log builder msg fence first)by exact(YkO s h ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl IS).
destruct(Yfef input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target D Site N Lim Ptr Tgt J Ix Sponge U P K Body Flow Time)as(X&_&Obs).
split;[exact(conj(proj1 X)Obs)|].
exact(YgEc input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target D Site N Lim Ptr Tgt J Ix Sponge U P K Body Flow Time Al). }
split;[exact(Y7D s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_&L) &B).
exact(conj L B).
Qed.
End QxI.
Module Qov.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QAx QLt Qzk QYG QxI QbNX QbNW QbIz QeY QbIy QbIx QbIr QbIm QT Qag QfQ QZl QmM QRA QazB QazA Qee QaF Qap QazD Qzs Qaxd QaV Qx8 QdJ QQ Qba Qbc Qac Qaf Qc4 QJ QY Qaxc QN QG Qge Qaz Qvx Qbz.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Example sload_route:exists cost,Ygr(n2w 84)dispatcher=Some(cost,Some(Ykv(strlit "op_sload"))).
Proof. vm_compute;eexists;reflexivity. Qed.
Theorem YgEf {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb a b:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx ->let h:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 84)))in(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\YdU t ev/\spendable t ev<=spendable s ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Order h All Frames Fetch Run.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
assert(Action:forall z r,evaluate(dispatcher,Ya2 s(n2w 84))=(r,z) ->Yah r ->YdX s z ev rec/\YiG s z ev rec).
{ intros z r Step Good.
refine(YAT(Ya2 s(n2w 84))z _ _ _(fun x=>YdX s x ev rec/\YiG s x ev rec)r sload_route(Yx4 _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq(B&C);exact(conj(YsT s x y ev rec Eq B)(Yoc s x y ev rec Eq C)).
- intros y o Body Flow.
exact(YfhI h y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Kb Lo Hi All Order Frames Live Body Flow). }
split;[exact(Y7D s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_&L) &B).
exact(conj L B).
Qed.
Import Qai QaU.
Import Qju Q1K QbNa QbIl QbR Qab SiteTracker.
Import QcD Qau.
Definition YPa {F}(start s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=forall kb,FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->exists ws item,Ya1 start ws/\ (forall b len,YoH ws item b len ->YU b len bs 80) /\ YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Lemma YgEg {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->YPa start(Yj h)bs pl rows n bo arr tx log builder msg fence first ->Yfvd start h bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M R Ev Fr Kb Lo Hi Sk Order Head site x args ls rt L Here En.
destruct(Head kb Kb)as(ws&item&Work&_&Start).
pose proof(YfZT(Yj h)h ws item kb bs pl rows n bo arr tx log builder msg fence first Start Lo Hi Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YUr h bs pl rows n bo arr tx log builder msg fence first ev kb a b R Lo Hi)as Ready.
destruct(QbIl.Yfh6 h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 R)Ev Fr(proj2(proj2 R))Kb Lo Hi Sk Order Ready x site(strlit "get_storage")args L Here(or_intror eq_refl))as((_&_& (_&Skx) &_) &Out).
split;[exact Skx|exists ws,item;split;[exact Work|]].
pose proof(proj1(proj2 Input))as Apart.
split;[exact Apart|].
exact(YfZP x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder msg fence first(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).
Qed.
Theorem YgEh input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YPa start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\YdU t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&_&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YM5 input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YQK main sys s t _ _ _ sload_route Fn Path Fetch Ms Run)as Body.
set(h:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 84)))).
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(YgEg start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Ms Ready(proj1(proj1(proj1 Live)))Fr Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi(proj2(All _ _ Path))Order Head)as Entry.
pose proof(Yfvf input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YfvK start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YfhW start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>YfhZ input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(YfvH input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YfhU input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
refine(YgEf s t ev rec bs pl rows n bo arr tx log builder msg fence first kb a b Ms Fr Gap Live R Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi Order _ Frames Fetch Run).
intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))).
Qed.
End Qov.
Module QbTY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD QcD Qov QeR Qp9 QbR Qab Qbh QaJ QN Qau Qcr QT QfK Qhr QG QJ.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import alignment.
  Theorem YgEi {F}(start s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:YbY s bs ws item ->sourceBase<=w2n ws ->Ya1 start ws -> (forall kb,FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n ws) ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YPa start(Yj s)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Low Work Keys(hp&old&fresh&warm&Layout)kb At.
specialize(Keys kb At).
pose proof Layout as(H&A&Cap&BT&TF&FM&MF&FH&_&_&_&_&_&Gr&_).
assert(Span:forall b len,YoH ws item b len ->w2n ws<=w2n b/\w2n b+len<=w2n bs).
{ intros b len Seg;split.
- destruct Seg as[(-> &_)|S];[lia|].
pose proof Cache as(_&_&_&Gap&Ready).
pose proof(YuG s bs item Ready b len S);lia.
- exact(proj2(proj2(Yl7 s bs ws item Low Cache b len Seg))). }
exists ws,item;split;[exact Work|].
split;[intros b len S;left;exact(proj2(Span b len S))|].
split.
- exists hp;split;[exact H|split;[exact A|split;[exact Cap|split;[exact Low|]]]].
exact(Yjd s(Yj s)bs hp ws item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- split.
+intros b len S;destruct(Span b len S);pose proof(Yk3 bs ltac:(lia));left;lia.
+split.
*intros b len S;destruct(Span b len S);right;lia.
*exists hp,old,fresh,warm;split.
{ exact(Ysg s(Yj s)bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout H A(conj(N.le_refl _)Cap)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
intros r I b len c k S T.
destruct(Span b len S).
destruct(proj1 Gr r I)as((Base&Width&Stride&Rep) &Away).
destruct(YcE s hp _ _ _ _ Rep Base Stride c k T)as(B&Min&End).
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early T).
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
left;lia.
Qed.
Theorem YgEj input ctxt s0 k sys p s bs pl rows n bo arr tx log builder msg fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->YbY s bs ws item ->Ya1 start ws ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YPa start(Yj s)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Path Cache Work Run.
refine(YgEi start s bs pl rows n bo arr tx log builder msg fence first ws item Cache _ Work _ Run).
- eapply N.le_trans;[|exact(proj1 Work)];vm_compute;discriminate.
- intros kb At.
pose proof(YfYw input ctxt s0 k sys p s kb ws D Sys Path At(proj1 Cache));lia.
Qed.
End QbTY.
Module QbTZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QuV QLt Qzk QM7 QbIW QYG QZ Qgp QmM Qb1 Qee QaF Qaa Qap QbQZ QaG QmE QaV QQ Qbc Qb4r Qb4 Qaj Qbv QN Q8y Qf4 Qa2 Qge QZL.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Lemma YgEk {F}(s z:state 64 F)ev rec(b:word 8)r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ybw s ev 16<YvA(w2w b) ->evaluate(dispatcher,Ya2 s(w2w b))=(r,z) ->Yah r ->YdX s z ev rec.
Proof.
intros M Fr Gap(St&Bank&Record)Short Step Flow;set(en:=Ya2 s(w2w b))in*.
set(P:=fun x:state 64 F=>(YTD s x ev rec/\Yeu s x ev rec) /\Yv8 x ev rec).
assert(Data:forall x y,Yx y=Yx x ->P x ->P y).
{ intros x y Eq((Live&Watch) &B);split;[split;[exact(Ye1r s x y ev rec Eq Live)|]|exact(Ydfe x y ev rec Eq B)].
intros a A;rewrite(f_equal fst Eq:memory y=memory x);exact(Watch a A). }
assert(Initial:P en)by(exact(conj(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Bank)).
assert(Body:P z).
{ refine(YerP ev rec P(fun x H=>proj1(proj1(proj1 H)))Data _ en z(w2w b)r Short eq_refl M Fr Initial Step Flow).
intros site x f args cost Price Mx Fx Here p ls rt o last(Live&B)Entry Call Good;split.
- exact(Yg2j s x ev rec site f args cost Price Mx Fx Gap Here p ls rt o last Live Entry Call Good).
- exact(Yg2k x ev rec f args cost p ls rt o last Price Mx Fx(proj1(proj1(proj1 Live)))Entry Call Good B). }
destruct Body as(((Live&_) &Watch) &B);split;[split;[exact Live|split;[exact B|]]|exact Watch].
destruct Record as(e&c&E&C&Fe&Low&G&Old).
unfold YF in E;rewrite(proj1 St)in E;injection E as<-;rewrite(proj1(proj2 St))in C;injection C as<-.
exists ev,rec;split;[exact(proj1 Live)|split;[exact(proj1(proj2 Live))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(W:forall i,i<64 ->i<>32 ->Yl z rec i=Yl s rec i).
{ intros i Bound Diff;apply Watch;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt ev);lia);lia]. }
unfold load_table;change(theWord(memory z(rec+n2w 48)%w))with(theWord(Yl z rec 48));change(theWord(memory z(rec+n2w 56)%w))with(theWord(Yl z rec 56));rewrite !W by lia;exact Old.
Qed.
Lemma YgEl {F}(s t:state 64 F)ev rec(op:word 8): (Ytg s op \/Ys1 s op) ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\YdU t ev/\spendable t ev<=spendable s ev.
Proof.
intros Case Fetch M Fr Gap(Stack&L)Call.
pose proof(proj1 Stack)as St.
split.
{ destruct Case as[E|(e&Active&Short)].
- exact(Yfet s t ev rec op E Fetch M Fr Gap Stack Call).
- unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
exact(Yg2l s t ev rec op M Fr Gap Stack Short Fetch Call). }
assert(Action:forall z r,evaluate(dispatcher,Ya2 s(w2w op))=(r,z) ->Yah r ->YiG s z ev rec).
{ intros z r Step Flow.
assert(Sz:YaE z ev rec).
{ destruct Case as[E|(e&Active&Short)].
- exact(YeG s z ev rec(f_equal(@Yx _) (Yfes s z op r E M Step Flow))Stack).
- unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
exact(proj1(YgEk s z ev rec op r M Fr Gap Stack Short Step Flow)). }
set(en:=Ya2 s(w2w op))in*.
set(Q:=fun x:state 64 F=>YTD s x ev rec/\globals x=globals s/\ forall a,YO2 ev a ->memory x a=memory s a).
assert(Act:Q z).
{ pose proof Step as Run;pose proof Flow as Good.
destruct Case as[Early|(e&Active&Short)].
{ pose proof(Yfes s z op r Early M Run Good)as Eq.
assert(G:globals z=globals s)by exact(f_equal(@globals 64 F)Eq).
assert(W:memory z=memory s)by exact(f_equal(@memory 64 F)Eq).
split;[apply(Ye1r s s z ev rec(f_equal(@Yx F)Eq));exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))|].
split;[exact G|intros a _;now rewrite W]. }
unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
refine(YerP ev rec Q(fun x H=>proj1(proj1 H))_ _ en z(w2w op)r Short eq_refl M Fr(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(conj eq_refl(fun _ _=>eq_refl)))Run Good).
- intros x y E(C&G&W);split;[exact(Ye1r s x y ev rec E C)|].
split;[exact(eq_trans(f_equal snd E)G)|intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A)].
- intros site x f args cost Price Mx Frame Here p ls rt res y(C&G&W)Entry Body End;split.
+exact(YerQ s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+destruct(Y5W x ev f args cost p ls rt res y Price Mx Fr(proj1(proj1 C))Entry Body End)as(K&Keep).
split;[now rewrite K|intros a A;rewrite Keep by exact A;exact(W a A)]. }
destruct Act as(_&_&W).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Keep:forall i,32<=i<=192 ->Yl z ev i=Yl s ev i).
{ intros i I;apply W;split.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(Yty s z ev L(Keep 32 ltac:(lia))))|].
rewrite(YP9 s z ev(Keep 64 ltac:(lia))(Keep 192 ltac:(lia)));lia. }
destruct(metered_dispatch s t ev rec _ Fetch M Fr Gap Action Call)as((_&Al) &Pay);exact(conj Al Pay).
Qed.
End QbTZ.
Module Ql2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSw QlL QgZ Qeb QbT4 QeJ QYG QbTZ QcE Qgp Qb1 Qee QaF Qcm FrameIterationWork Qa3 QbS Qam QaG Qcj Qbp QaP QQ QaH Qbu Qb7 Qbc Qac Qay Qb4 QlP QJ Qab Qaj QY QWw QN Qf4 QG Qao Qge Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Definition YgEm {F}(s t:state 64 F)j:=YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ytg s b/\ ~Ys1 s b/\ (List.In(w2n b)Yf2)).
Lemma YgEn {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yce s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->Yb4 start s ->YZ s ->YEA s base credit ->credit<=30000002 ->source_work YA YR(dec_clock s)=Some j ->~YbS(dec_clock s)t j ->eval(dec_clock s)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock s))pc)Yar=Some(ValWord(w2w b)) -> (Ytg(dec_clock s)b \/Ys1(dec_clock s)b) ->YDk t base/\YGX s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(Yfo s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yk6 _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(Ym9(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdU s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybp(YaZ(dec_clock s))pc)in*.
destruct(YgEl en u ev rec b Rule Fetch Ms Fr Gap(conj Live Aligned)Call)as((Next&Keep) &Len&Pay).
destruct(proj1(YeG u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
assert(Obs:Yeu s t ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a A). }
split.
- refine(YgC2 s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(Yty u t ev Len);now rewrite(f_equal(@memory 64 _)End:memory t=memory u).
- intros _ _ _ _ _.
destruct(YEO(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YgCd s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yj t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
Definition YgEo {F}(start head:state 64 F)cut:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->YgEm(dec_clock x)y j ->YDk y base/\YGX x y credit.
Theorem YgEp input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YgBx x) ->YgEo start head cut ->YgBo start head cut.
Proof.
intros D start M Root Block Steps.
apply(YgD8 input ctxt s0 k head cut D M Root Block).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct(classical_dec(YbS(dec_clock x)y j))as[Done|NC];[exact(Other(or_introl Done))|].
destruct Pending as[Done|(pc&b&Pc&Fetch&Byte)];[contradiction|].
destruct(classical_dec(Ytg(dec_clock x)b \/Ys1(dec_clock x)b))as[Short|Long].
- pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
exact(YgEn start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch Short).
- apply Other;right;split;[exact NC|];exists pc,b;split;[exact Pc|split;[exact Fetch|]].
exact(conj(fun E=>Long(or_introl E))(conj(fun S=>Long(or_intror S))Byte)).
Qed.
End Ql2.
Module QmF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSw QlL QmW QfY Qeb QbT4 QxI Ql2 QcE Qas QZ Qkq Qgp QmM Qb1 Qan Qee QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QaG QrX Qcj Qbp QaP QQ QbF QaH Qbu Qb7 Qbc Qac Qai Qay QlP QJ Qab Qaj QY QWw QN QG Qao Qge Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Import QbD.
Lemma YgEq {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yce s ->Yam Yap s=true ->evaluate(YR,dec_clock s)=(None,t) ->Yb4 start s ->YZ s ->YEA s base credit ->credit<=30000002 ->source_work YA YR(dec_clock s)=Some j ->~YbS(dec_clock s)t j ->eval(dec_clock s)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock s))pc)Yar=Some(ValWord(w2w b)) -> (forall en u root stack ev rec tail,reached QG.entry_call start Yz en ->reached YR(dec_clock s)Yz en ->Yad s ev ->Yj en=Yj s ->clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaC s ev rec tail ->YaE s ev rec ->YdU s ev ->eval en Yar=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->YdX en u ev rec/\YdU u ev/\spendable u ev<=spendable en ev) ->YDk t base/\YGX s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(Yfo s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yk6 _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(Ym9(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdU s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybp(YaZ(dec_clock s))pc)in*.
pose proof(Yk6 _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call)as((Next&Keep) &Len&Pay).
destruct(proj1(YeG u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
assert(Obs:Yeu s t ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a A). }
split.
- refine(YgC2 s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(Yty u t ev Len);now rewrite(f_equal(@memory 64 _)End:memory t=memory u).
- intros _ _ _ _ _.
destruct(YEO(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YgCd s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yj t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
Definition YgEr(s t:state 64 HostMemory.HostMemory)j bs tx:=YgEm s t j/\ (~YbS s t j ->forall pc,eval s(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ s)pc)Yar=Some(ValWord(n2w 71)) -> ~selfbalance_ready s bs tx).
Definition YgEs(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->YgEr(dec_clock x)y j bs tx ->YDk y base/\YGX x y credit.
Theorem YgEt input ctxt s0 k head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->YgEs start head cut bs tx ->YgEo start head cut.
Proof.
intros D start M Root Sponge U P Le Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct(classical_dec(YbS(dec_clock x)y j))as[Done|NC].
- apply Other;split;[exact Pending|contradiction].
- destruct(classical_dec(YgEr(dec_clock x)y j bs tx))as[Rest|Hit];[exact(Other Rest)|].
destruct Pending as[Done|(NCl&pc&b&Pc&Fetch&NE&NS&W)];[contradiction|].
assert(Ready:selfbalance_ready(dec_clock x)bs tx).
{ destruct(classical_dec(selfbalance_ready(dec_clock x)bs tx))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|intros;exact No]. }
assert(F71:eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(n2w 71))).
{ destruct(classical_dec(eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(n2w 71))))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|].
intros _ p E;rewrite Pc in E;injection E as<-;contradiction. }
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full&C) &_) &_&Ix&_).
refine(YgEq start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm x en x root stack ev rec tail l bs tx msg fence first Nest Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
assert(Id:Some(ValWord(w2w b:word 64))=Some(ValWord(n2w 71)))by exact(eq_trans(eq_sym Fetch)F71);pose proof(eq_trans Fe Id)as Fee.
assert(Rdy:selfbalance_ready en bs tx).
{ intros a A;assert(Ax:YF x a)by(change(YF(Yj x)a);rewrite<-Frame;exact A).
destruct(Ready a Ax)as(cm&target&Lim&Ptr&Tgt&Key).
exists cm,target;split;[exact Lim|].
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
unfold Yl;rewrite Mem;split;[exact Ptr|split;[exact Tgt|]].
destruct Key as[K|[K|K]];[now left|right;now left|right;right;intros h a0 E;apply(K h a0);now rewrite E,Frame]. }
exact(YgEe input ctxt s0 k en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D M Caller Nest Rdy(conj Xa(conj Ca(fun _ _=>eq_refl))) (YkO(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))Sponge U P Fee Call ltac:(lia)ltac:(change(YdU(Yj en)ev);rewrite Frame;exact Aligned)).
Qed.
End QmF.
Module QHe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QkZ QaB QiD Qas QZ QT QU QCk Qco Qaa Qap QaG QQ Qbu Qbc Qbr Qab Qbv Qbj QDU QkB QN Qat Qc9 Qjf Qae QcU Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Lemma warm_address_above {F}(s t:state 64 F)ev r hp addr ret:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run.
set(tab:=Yo r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(load_table(memory s)ev 168))by apply Ybx.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s ev 168(load_table(memory s)ev 168)Ev D(Ybx s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
intros a Hi.
rewrite(f_equal(@memory 64 _)EndFrame:memory t=memory mid),(f_equal(@memory 64 _)Inner:memory mid=memory fin).
exact(YOh en fin hp r addr(n2w 1)rv(proj1(Yh6 s en hp r eq_refl eq_refl eq_refl Row))Hp Lim Men eq_refl eq_refl eq_refl SetCall a Hi).
Qed.
Lemma YgEu {F}(s t:state 64 F)ev r hp addr c ret:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run a Hi.
change(evaluate(Seq(If YJB YZN panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(If YJB YZN panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
rewrite(f_equal(@memory 64 _)EndFrame:memory t=memory u).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJB eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydh s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
rewrite(f_equal(@memory 64 _)Inner:memory u=memory fin).
exact(warm_address_above en fin ev r hp addr rv Fr M Ev S168(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall a Hi).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;reflexivity.
Qed.
Lemma YgEv {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:mapped s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxC,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
intros cell HiCell;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
exact(YgEu en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(Yh6 s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.
End QHe.
Module Q5N.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qjr Qx1 QiD Qas QT QU Qkq QbIO QbIP Qan Qah Qf8 QtB Qul QQ QbF Qba Qbu Qbc Qac Qai QJ Qec QgY QY Qajk QaJ QN Qkc QG Qaz Qak Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Theorem YgEw input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run addr Above.
destruct(YaK _ _ _ N)as((_&Gap&_) &_).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ykm ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:Yb0 en bs tx)by exact(Yek ex en _ _ eq_refl Idx).
assert(Key:Yet en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y7G input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
destruct(YffF input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YdcM en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yy)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End Q5N.
Module QXp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qjr Qfa QiD Qtq QLt QHe Qas Qgu QZ QT QU Qkq QoG Qan Qee Qaa Qc0 Qah QrX Qf8 QaV Qbo QtB QdE QQ QbF Qbu Qbc Qfx Qac Qai QJ Qec QgY Qaj QY QN Qkc QG Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Import QXh Q5N QV9 Qx1 Qaz Qba.
Example size_meter_checks:Yeo(effect_function Yux 3)size_tail=true/\ Yeo(effect_function Yux 2)YAy=true.
Proof. vm_compute;split;reflexivity. Qed.
Example account_tail_meter_checks:Yeo(effect_function Yux 3)YBD=true/\ Yeo(effect_function Yux 3)QiD.hash_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YgEx(ext:bool)input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function Yux 3)T=true ->Yeo(effect_function YcN 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->Yeo(effect_function Yux 2)chg=true ->(ext=true ->Yaj bs tx) ->reached QG.entry_call start fb h ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->YdU h ev ->YiG h t ev rec.
Proof.
intros D start Shape Ct Cc Ka Kc Fee Order Root Bh Sponge U P Run Good Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:YiG h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done& (K&_) &_)|(u1&l1&_&S1&M1&B1& (K1&_) &_&_&R1&F1)].
{ exact(Yrh h h t ev rec Mh(proj1(proj1(proj1(proj2 Done))))K). }
apply(Yoc h l1 t ev rec(f_equal(@Yx _)F1)).
pose proof(Yrh h h u1 ev rec Mh(proj1(proj1(proj1(proj2 B1))))K1)as G1.
destruct(Yff4 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (K2&_) &_&A2&_&R2&F2).
apply(Yoc h l2 l1 ev rec(f_equal(@Yx _)F2)).
pose proof(Yrh h u1 u2 ev rec G1(proj1(proj1(proj1(proj2 B2))))K2)as G2.
destruct(Yff2 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Done& (K&_) &_)|(u3&l3&c&S3&M3&B3& (K3&_) &_&Loc3&R3&F3)].
{ exact(Yrh h u2 l2 ev rec G2(proj1(proj1(proj1(proj2 Done))))K). }
apply(Yoc h l3 l2 ev rec(f_equal(@Yx _)F3)).
pose proof(Yrh h u2 u3 ev rec G2(proj1(proj1(proj1(proj2 B3))))K3)as G3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YIx h u3 l3 ev rec G3(YFH chg u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1 G3)E Lf)). }
pose proof(YIx h u3 u4 ev rec G3(YFH chg u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as G4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
destruct(Yfeo u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(YgEv u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor&Top&_);change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:YiG h u5 ev rec).
{ apply(Yrh h u4 u5 ev rec G4(proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;change(w2n Yy)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(YffK u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YE bs)M4(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yoc h last l3 ev rec(f_equal(@Yx _)Ft)).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YffH input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (Yj5 u5 en _ _ eq_refl Cache5)(Yek u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:YiG h z ev rec).
{ apply(Yrh h en z ev rec(Yoc h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yl.
exact(YgEw input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (Yj5 u5 en _ _ eq_refl Cache5)(Yek u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body _ ltac:(rewrite Slot by exact I;lia)). }
pose proof(Yoc h z u6 ev rec eq_refl Z)as G6.
exact(YIx h u6 last ev rec G6(YFH T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
- destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yoc h last l3 ev rec(f_equal(@Yx _)Ft)).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yet en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:YiG h z ev rec).
{ apply(Yrh h en z ev rec(Yoc h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yl.
exact(Y7G input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia)ltac:(rewrite Slot by exact I;lia)U P Body ltac:(lia)). }
pose proof(Yoc h z u6 ev rec eq_refl Z)as G6.
exact(YIx h u6 last ev rec G6(YFH T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.
End QXp.
Module QXY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QAx QiD QXp QLt QYG QxI Qas QT QfQ QmM Qan Qee QaF QaV Qx8 QQ QbF Qbu Qbc Qac Qai QJ QY QN QG Qge Qvx.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import QV9 Qzs.
Import Q3i BBCopy QbD QdU QaH.
Inductive account_operation:=ReadHash|ReadBalance|ReadSize|ReadCopy.
Definition YVa(op:account_operation):word 64:=n2w(match op with ReadHash=>63|ReadBalance=>49|ReadSize=>59|ReadCopy=>60 end).
Definition YgEy(op:account_operation):=match op with ReadHash=>guestFn_op_extcodehash|ReadBalance=>guestFn_op_balance|ReadSize=>guestFn_op_extcodesize|ReadCopy=>guestFn_op_extcodecopy end.
Definition YelM(op:account_operation):=strlit(match op with ReadHash=>"op_extcodehash"|ReadBalance=>"op_balance"|ReadSize=>"op_extcodesize"|ReadCopy=>"op_extcodecopy" end).
Theorem YgEz(op:account_operation)input ctxt s0 k sys s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YeD s ->Yad s ev ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->eval s Yar=Some(ValWord(YVa op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YdU s ev ->YdX s t ev rec/\YdU t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start main M Sys RunAt GlobalTime Ready Buf Live Sponge U P Fetch Run Low Al.
pose proof(reached_trans _ _ _ _ _ _ Sys RunAt)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Live)as N.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Route:exists cost,Ygr(YVa op)dispatcher=Some(cost,Some(Ykv(YelM op))))by(destruct op;vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(YelM op)=Some([],(Yh(YgEy op),One)))by(destruct op;vm_compute;reflexivity).
pose proof(YQK _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(Ya2 s(YVa op))))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
assert(Action:forall z r,evaluate(dispatcher,Ya2 s(YVa op))=(r,z) ->Yah r ->YdX s z ev rec/\YiG s z ev rec).
{ intros z r Step Good.
refine(YAT(Ya2 s(YVa op))z _ _ _(fun x=>YdX s x ev rec/\YiG s x ev rec)r Route(Yx4 _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq(B&C);exact(conj(YsT s x y ev rec Eq B)(Yoc s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live)as(Nh& (Xh&Ch&_) &Lh&IH).
assert(J:Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj Nh(conj(conj Xh(conj Ch(fun _ _=>eq_refl)))(conj Lh IH))).
pose proof(proj1(proj1 IH))as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Root Bs Ts BT ltac:(lia))as Order.
destruct op.
+destruct(Yfeq input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Site J Sponge U P Body Flow Time)as(X&_&Obs).
split;[exact(conj(proj1 X)Obs)|].
exact(YgEx false input ctxt s0 k _ Yka QiD.hash_tail h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tail_meter_checks)eq_refl eq_refl eq_refl eq_refl ltac:(discriminate)Site J Sponge U P Body Flow Time Al).
+destruct(Yfer input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Site J Sponge U P Body Flow Time)as(X&_&Obs).
split;[exact(conj(proj1 X)Obs)|].
exact(YgEx false input ctxt s0 k _ Yka YBD h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tail_meter_checks)eq_refl eq_refl eq_refl eq_refl ltac:(discriminate)Site J Sponge U P Body Flow Time Al).
+destruct(YffM input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Site J Sponge U P Body Flow Time)as(X&_&Obs).
split;[exact(conj(proj1 X)Obs)|].
destruct size_checks as(_&Cc&Ka&Kc).
exact(YgEx true input ctxt s0 k _ YAy size_tail h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_meter_checks)Cc Ka Kc(proj2 size_meter_checks) (fun _=>Order)Site J Sponge U P Body Flow Time Al).
+assert(Rh:YeD h)by exact Ready.
destruct(YgES input ctxt s0 k sys h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Rh(Yem s h ev eq_refl Buf)Sys(reached_trans _ _ _ _ _ _ RunAt Hit)U P GlobalTime Sponge Order J Body Flow)as((aa&ak&_& (X&_&Obs) &_) &_&G).
exact(conj(conj(proj1 X)Obs)(G Al)).
}
split;[exact(Y7D s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_&L) &B).
exact(conj L B).
Qed.
End QXY.
Module Qpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfY QgA QXY QlL QmW Qeb QmF QcE Qas Qkq Qan Qee QaF Qcm FrameIterationWork Qa3 QbS Qam QaG QrX Qcj Qbp QaP QQ QaH Qb7 Qbc Qai Qay QJ Qab QY QN QG Qao Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Import Qaj QT QdU.
Definition YgF0(s t:state 64 HostMemory.HostMemory)j bs tx:=YgEr s t j bs tx/\ (~YbS s t j ->forall pc,eval s(Ybc(strlit "ev")0)=Some pc ->forall op,eval(Ybp(YaZ s)pc)Yar<>Some(ValWord(YVa op))).
Definition YgF1:list N:=[71;84;85;93;160;161;162;163;164;240;241;242;244;245;250;255].
Lemma account_remaining s t j bs tx pc(b:word 8):YgF0 s t j bs tx ->~YbS s t j ->eval s(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) ->List.In(w2n b)YgF1/\ (w2n b=71 ->~selfbalance_ready s bs tx).
Proof.
intros((Cases&Self) &Exclude)NC Pc Fetch.
destruct Cases as[Done|(_&p&v&E&F&_&_&W)];[contradiction|].
rewrite Pc in E;injection E as<-.
rewrite Fetch in F;injection F as Eq.
assert(Id:w2n b=w2n v).
{ pose proof(w2n_lt b);pose proof(w2n_lt v).
change(dimword 8)with 256 in*;change(dimword 64)with 18446744073709551616 in Eq.
now rewrite !N.mod_small in Eq by lia. }
rewrite<-Id in W;unfold w2w in Fetch;split.
- destruct W as[H|[H|[H|[H|H]]]].
+exfalso;apply(Exclude NC pc Pc ReadBalance);now rewrite<-H in Fetch.
+exfalso;apply(Exclude NC pc Pc ReadSize);now rewrite<-H in Fetch.
+exfalso;apply(Exclude NC pc Pc ReadCopy);now rewrite<-H in Fetch.
+exfalso;apply(Exclude NC pc Pc ReadHash);now rewrite<-H in Fetch.
+exact H.
- intros Code;apply(Self NC pc Pc);now rewrite Code in Fetch.
Qed.
Definition YgF2(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->YgF0(dec_clock x)y j bs tx ->YDk y base/\YGX x y credit.
Theorem YgF3 input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->YgF2 start head cut bs tx ->YgEs start head cut bs tx.
Proof.
intros D start main M Sys Path GlobalTime Sponge U P Le Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct(classical_dec(YbS(dec_clock x)y j))as[Done|NC].
- apply Other;split;[exact Pending|contradiction].
- pose proof(proj1 Pending)as[Done|(_&pc&b&Pc&Fetch&NE&NS&W)];[contradiction|].
destruct(classical_dec(exists op,eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(YVa op))))as[(op&Hit)|No].
2:{ apply Other;split;[exact Pending|].
intros _ p E h H;rewrite Pc in E;injection E as<-;exact(No(ex_intro _ h H)). }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full&C) &_) &_&Ix&Warm&_).
refine(YgEq start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm x en x root stack ev rec tail l bs tx msg fence first Nest Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
destruct(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
pose proof(proj1(proj1 Xa))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(YkO(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(proj1(Ysc x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
exact(YgEz op input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D M Sys(reached_trans _ _ _ _ _ _ Iter LocalSite)GlobalTime Ready(Yem x en ev(f_equal(@Yx _)Frame)Buf) (conj Nest(conj(conj Xa(conj Ca(fun _ _=>eq_refl)))(conj(conj Stack L)(proj2 IH))))Sponge U P(eq_trans Fe(eq_trans(eq_sym Fetch)Hit))Call ltac:(lia)ltac:(change(YdU(Yj en)ev);rewrite Frame;exact Aligned)).
Qed.
End Qpr.
Module Qps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfY QXY QlL QmW Qeb QmF QcE Qas Qee QaF Qcm FrameIterationWork Qa3 QbS Qam Qcj Qbp QaP QQ QaH Qb7 Qbc Qay QJ Qab QY QN QG Qao Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Import Qac Qaj QT.
Import QbTD Qpr Qco BBCopy QdM QdU Qar Qb4 Qf4.
Definition YgF4:list N:=[71;84;85;93;240;241;242;244;245;250;255].
Lemma YgF5 n:List.In n YgF1 ->~160<=n<=164 ->List.In n YgF4.
Proof.
intros I Ex.
assert(Test:forallb(fun x=>((160<=?x)&&(x<=?164))||existsb(N.eqb x)YgF4)YgF1=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Test n I)as Check.
apply orb_true_iff in Check as[H|H].
- apply andb_true_iff in H as(L&U);apply N.leb_le in L,U;contradiction Ex;auto.
- apply existsb_exists in H as(x&In&E);apply N.eqb_eq in E;now subst x.
Qed.
Definition log_pending(s t:state 64 HostMemory.HostMemory)j bs tx:=YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ytg s b/\ ~Ys1 s b/\ List.In(w2n b)YgF4/\(w2n b=71 ->~selfbalance_ready s bs tx)).
Definition YgF6(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->log_pending(dec_clock x)y j bs tx ->YDk y base/\YGX x y credit.
Theorem YgF7 start head cut bs pl rows n bo arr tx log buf address msg fence first lo:mapped start ->reached QG.entry_call start driver head ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->YgF6 start head cut bs tx ->YgF2 start head cut bs tx.
Proof.
intros M Root Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Pending))as[Done|(NC&pc&b&Pc&Fetch&NE&NS&W)];[exact(Other(or_introl Done))|].
destruct(classical_dec(160<=w2n b<=164))as[Log|No].
2:{ destruct(account_remaining _ _ _ _ _ pc b Pending NC Pc Fetch)as(In&Self).
apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YgF5 _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full&_) &_) &_).
refine(YgEq start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
pose proof(f_equal(@Yx _)Frame)as Eq.
pose proof(YfR x en root stack ev rec tail l Nest Eq(f_equal(@memaddrs 64 _)Frame)Xs)as Xen.
pose proof(Yem x en ev Eq Buf)as Ben.
assert(Aen:YZ en)by(change(YZ(Yj en));rewrite Frame;exact Arena).
pose proof(proj1(Ysc x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
destruct(Ywc en ev Ben Aen(Ready ev(proj1(proj1(proj1 Xen)))))as(H32&H64&Limit&_).
exact(YgDJ start en u root stack ev rec tail l(w2n b)_ _ M Caller Log Fe(path_mapped _ _ _ _ M Caller)Nest Xen Ben Aen(Ybx _ _ _)H64 Limit ltac:(change(YdU(Yj en)ev);rewrite Frame;exact Aligned)Call).
Qed.
End Qps.
Module QbTa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QAx QfY QLt QYG Qas QT QfQ QmM Qee QaF QaV Qx8 QQ QbF Qbu Qbc QJ QN Qge Qvx Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import QbIq QKZ QD2 QKm FirstDirectRows Qzk Qap QaJ Qbz Qaz QaE Qba.
Example tstore_route:exists cost,Ygr(n2w 93)dispatcher=Some(cost,Some(Ykv(strlit "op_tstore"))).
Proof. vm_compute;eexists;reflexivity. Qed.
Theorem YgF8 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\YdU t ev/\spendable t ev<=spendable s ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 93)))).
pose proof(YgW s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,Ya2 s(n2w 93))=(r,z) ->Yah r ->YdX s z ev rec/\YiG s z ev rec).
{ intros z r Step Good.
refine(YAT(Ya2 s(n2w 93))z _ _ _(fun x=>YdX s x ev rec/\YiG s x ev rec)r tstore_route(Yx4 _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq(B&C);exact(conj(YsT s x y ev rec Eq B)(Yoc s x y ev rec Eq C)).
- intros y o Body Flow.
exact(YfhE h y bs pl rows n bo arr tx log builder msg fence first ev rec kb o Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
split;[exact(Y7D s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_&L) &B).
exact(conj L B).
Qed.
End QbTa.
Module QbTb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qzk QbTa QT Qag QZl QmM QRA QazB QazA Qee QaF Qap QazD Qzs QaE Qaxd QQ Qbc Qac Qai Qaf Qc4 QJ QY Qaxc QaJ QN QG Qge.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YgF9 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Yak s bs pl rows n bo arr tx log builder msg fence first ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\YdU t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start main M Base Sys Path Time U P Journal After Fr Gap Live R Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeWa input ctxt s0 k sys lower bs tx D Sys Time U P Bs0 Order)as(log0&bo0&Before&_&_&Globals).
destruct(Globals _ _(reached_root _ _))as(J0&_);rewrite Journal in J0;injection J0 as<-.
destruct(Globals _ _ Path)as(J&Cap&Sk&_).
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&_&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YM5 input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
exact(YgF8 s t ev rec bs pl rows n bo arr tx log builder msg fence first kb(path_mapped _ _ _ _ M Site)Fr Gap Live R Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi Before After J Cap Sk Order Fetch Run).
Qed.
End QbTb.
Module Qpp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlL QmW Qps QfY Qeb Qzk QmF QbTb QcE Qas QT QaF Qcm FrameIterationWork Qa3 QbS Qam QrX Qcj QaE Qbp QaP QQ QaH Qbu Qb7 Qbc Qai Qay Qb4 QJ Qab QY QN Qf4 QG Qao Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Definition YgFA:list N:=[71;84;85;240;241;242;244;245;250;255].
Lemma YgFB n:List.In n YgF4 ->n<>93 ->List.In n YgFA.
Proof.
intros I Ex.
assert(Test:forallb(fun x=>(93=?x)||existsb(N.eqb x)YgFA)YgF4=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Test n I)as Check.
apply orb_true_iff in Check as[H|H].
- apply N.eqb_eq in H;congruence.
- apply existsb_exists in H as(x&In&E);apply N.eqb_eq in E;now subst x.
Qed.
Definition YgFC(s t:state 64 HostMemory.HostMemory)j bs tx:=YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ytg s b/\ ~Ys1 s b/\ List.In(w2n b)YgFA/\(w2n b=71 ->~selfbalance_ready s bs tx)).
Definition YgFD(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->YgFC(dec_clock x)y j bs tx ->YDk y base/\YGX x y credit.
Theorem YgFE input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n tx ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->YgFD start head cut bs tx ->YgF6 start head cut bs tx.
Proof.
intros D start main M Base Sys Path TimeSys U P Journal After Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=93))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YgFB _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_&_&Ix&_).
refine(YgEq start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YkO(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
assert(Low:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:E;cbn[snd]in TimeSys;exact(N.le_trans _ _ _ TimeSys(evaluate_clock _ _ _ _ E)). }
assert(A:Yiq en ev rec).
{ change(Yiq(Yj en)ev rec);rewrite Frame;exact(conj Live Aligned). }
unfold w2w in Fe;rewrite Code in Fe.
exact(YgF9 input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower D M Base Sys(reached_trans _ _ _ _ _ _ Iter LocalSite)Low U P Journal After Fr Gap A(proj1(proj1(proj2 IH)))Fe Call).
Qed.
End Qpp.
Module Qo5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA QlL QmW QfY Qeb Qzk QmF Qov Qpp QcE Qas QT QaF Qcm FrameIterationWork Qa3 QbS Qam QaG Qcj Qbp QaP QQ QaH Qb7 Qbc Qai Qay Qb4 QJ Qab QY QN Qf4 QG Qao Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Definition YgFF:list N:=[71;85;240;241;242;244;245;250;255].
Lemma sload_partition n:List.In n YgFA ->n<>84 ->List.In n YgFF.
Proof.
intros I Ex.
assert(Test:forallb(fun x=>(84=?x)||existsb(N.eqb x)YgFF)YgFA=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Test n I)as Check.
apply orb_true_iff in Check as[H|H].
- apply N.eqb_eq in H;congruence.
- apply existsb_exists in H as(x&In&E);apply N.eqb_eq in E;now subst x.
Qed.
Definition YgFG(s t:state 64 HostMemory.HostMemory)j bs tx:=YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ytg s b/\ ~Ys1 s b/\ List.In(w2n b)YgFF/\(w2n b=71 ->~selfbalance_ready s bs tx)).
Definition YgFH(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->YgFG(dec_clock x)y j bs tx ->YDk y base/\YGX x y credit.
  Definition YgFI(start head:state 64 HostMemory.HostMemory)cut bs pl rows n bo arr tx log buf msg fence first:=forall x y en u,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<clock y ->reached YR(dec_clock x)Yz en ->eval en Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YPa start(Yj x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Theorem YgFJ input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->YgFI start head cut bs pl rows n bo arr tx log buf msg fence first ->YgFH start head cut bs tx ->YgFD start head cut bs tx.
Proof.
intros D start main M Base Sys Path TimeSys U P Earlier Cache Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=84))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(sload_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_&_&Ix&Warm&_).
refine(YgEq start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
assert(A:Yiq en ev rec).
{ change(Yiq(Yj en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
assert(Iter:reached main sys YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
unfold w2w in Fe;rewrite Code in Fe.
refine(YgEh input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak lower D M Base Sys(reached_trans _ _ _ _ _ _ Iter LocalSite)Fr Gap A L TimeSys U P _ Fe Call).
rewrite Frame;exact(Cache x y en u Prefix On Run Next Time LocalSite Fe Call TimeU).
Qed.
End Qo5.
Module QnY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QUp QbOg QZ Qaa QaQ Qp9 Qau Qat Qcr.
Open Scope N_scope.
  Lemma Yr7 {F}(s t:state 64 F)ws bs lo hi tab:Yfyr s ws bs lo hi ->memory s(ws+n2w 32)%w=panSem.Word tab ->w2n ws+40<=w2n tab -> (forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a) ->Yfyr t ws bs lo hi.
Proof.
intros(q&bound&kinds&live&child&Slot&Gap&Before&Graph)H Span Keep.
rewrite Slot in H;injection H as<-.
pose proof Graph as(Root&Fit& (Blocks&Tags&Values) &Sep&In&End).
assert(W:forall a,Yfyj ws lo hi kinds live a ->memory t a=memory s a).
{ intros a C;pose proof(Yfyl s ws bs lo hi bound kinds live child a Graph C);apply Keep;lia. }
exists q,bound,kinds,live,child.
split;[rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt bs);lia);lia|].
split;[exact Gap|split;[exact Before|]].
split;[rewrite W;[exact Root|now left]|split;[exact Fit|split;[|exact(conj Sep(conj In End))]]].
split;[exact Blocks|split].
- apply(holds_local _(memory s) (memory t));[intros a C;apply W;right;left;exact C|exact Tags].
- apply(holds_local _(memory s) (memory t));[intros a C;apply W;right;right;exact C|exact Values].
Qed.
Lemma YgFK {F}(s t:state 64 F)ws bs lo hi hp item:Yfyr s ws bs lo hi ->YbY s hp ws item -> (forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a<>memory s a ->exists b len,YV item b len/\YD b len a) ->Yfyr t ws bs lo hi.
Proof.
intros Forest(_& (_&Slot) &_&Span&Ready)Writes.
unfold Yl in Slot.
pose proof Forest as(tab&bound&kinds&live&child&T&Gap&_).
rewrite Slot in T;injection T as<-.
apply(Yr7 s t ws bs lo hi _ Forest Slot Span).
intros a L U;apply NNPP;intro Bad.
destruct(Writes a L ltac:(lia)Bad)as(b&len&Seg&C).
pose proof(YuG s hp item Ready b len Seg).
unfold YD in C;lia.
Qed.
End QnY.
Module QbTc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaB QbOS QT QU QaM Qax Q6S QJ Qab Qalc Qbj QN Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Local Abbreviation hit:= (If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip:prog 64).
Local Abbreviation lookup:= (Call(Some(Some(Local,strlit "v"),None))(strlit "stor_lookup") [panLang.Load One(Op Add[Var Global(strlit "bs");Const(n2w 32)]);Var Local(strlit "addr");Var Local(strlit "key")]:prog 64).
Local Abbreviation miss:= (Seq record_call Ycy).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Local Abbreviation created_hit:=(If(Cmp NotEqual(Var Local(strlit "created"))(Const(n2w 0))) (panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0);Const(n2w 0)]))Skip:prog 64).
Definition YgFL:=match original with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Lemma YgFM {F} root(start s t:state 64 F)tail val:reached root start(Seq created_hit tail)s ->evaluate(Seq created_hit tail,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/ (reached root start tail s/\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s(Cmp NotEqual(Var Local(strlit "created"))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.
Theorem Y3O {F} root(start s t:state 64 F)addr val:reached root start original s ->code s=Yi ->Ya s(strlit "addr")addr ->evaluate(original,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/exists en fin before last rv,reached root start(Yh guestFn_record_pre_state_read)en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj before=Yj fin/\Ya before(strlit "addr")addr/\ reached root start Ycy before/\evaluate(Ycy,before)=(Some(panSem.Return val),last) /\Yj t=Yj last.
Proof.
intros At C Key Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
rewrite C in L.
pose proof(ProofBatch0064.Qalc.YdhD(strlit "htab_has")eq_refl vs p ls rt L(set_locals ls(dec_clock s))mid(Some(panSem.Return v))C Get)as First.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(YgFM root start after last YgFL val Post Tail)as[Same|(Visit0&More)].
{ left;exact(eq_trans Same First). }
assert(C0:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(Ybd _ _ _ _ _ _ _ _ More)as(va&pa&la&ra&value&ma&final&Aa&La&Read&Rest& ->).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Visit0 More)as(vb&pb&lb&rb&vb1&mb&final1&Ab&Lb&_&Read1&Visit1&Rest1).
rewrite Aa in Ab;injection Ab as<-;rewrite La in Lb;injection Lb as<- <- <-;rewrite Read in Read1;injection Read1 as<- <-.
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C0 D La)as ->.
lazymatch type of Rest with evaluate(_,?st)=_=>set(step:=st)in*end.
assert(K2:Ya step(strlit "addr")addr)by(unfold step,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Frame2:Yj step=Yj s)by exact(eq_trans(Ydzr(set_locals la(dec_clock after))ma value C0 Read)First).
destruct(YfyP root start step final miss val Visit1 Rest)as[Same|(SeqVisit&Miss)].
{ left;exact(eq_trans Same Frame2). }
assert(Ca:code step=Yi)by(change(code ma=Yi);rewrite(evaluate_code_invariant _ _ _ _ Read);exact C0).
destruct(YaG record_call _ _ _ _ eq_refl Miss)as(before&Mark&End).
assert(Visit:reached root start Ycy before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(Ydh step before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call step(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K2 in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,final,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame2|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K2|auto]]]]].
Qed.
End QbTc.
Module QbTd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import Q1J QA1 Qb9z Qas Qb9x Qb9a QTo Qan Qvo Qaa QaE QN Qau QfA Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgFN {F}(head s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp:let builder:=BuilderKeyBuffer buf in YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L ->Yn s hp ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->forall b len,Yf47 s bs pl rows n bo arr tx log builder msg fence first L b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\(forall a,YD b len a ->w2n pl<=w2n a).
Proof.
intros builder Gs Rs H Sponge PL BL After O BA b len I.
pose proof Rs as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(h&old&fresh&warm&P&Al&Limit&BT&TF&FM&MF&FH&_).
unfold Yn in P;rewrite H in P;injection P as<-.
assert(Pl88:88<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;lia).
assert(J:24<=YP)by(vm_compute;discriminate).
assert(Bo:w2n bo+72<=w2n hp).
{ pose proof(Yf0T s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1(proj1 Gs))H(bo+n2w 64)%w ltac:(unfold Yf6;cbn[List.In];tauto))as B.
rewrite Yq in B by(pose proof(w2n_lt arr);lia);lia. }
destruct I as[[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&Live&Sg)]]]]|[(-> & ->)|[(-> & ->)|(-> & ->)]]];try solve[unfold YD;repeat split;intros;lia].
destruct Live as(q&os&fs&ws&Data).
destruct(Yf45 s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(left;exists q,os,fs,ws,L;exact Data)Sg)as(Lb&Sz&Hi).
split;[exact Lb|split;[exact Sz|split;[exact Hi|]]].
intros a C.
assert(Fp:YeaS s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ do 4 right;exists r,b,len;split;[left;exists q,os,fs,ws,L;exact Data|auto]. }
pose proof(Yf34 s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B;lia.
Qed.
End QbTd.
Module QbTe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import alignment.
Import Qju QbOK Qb9z QDW Qwr QeR Qau Qat Qaz Qae Qad Qcr.
Open Scope N_scope.
  Definition YgFO {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L kb b len:=Yf47 s bs pl rows n bo arr tx log builder msg fence first L b len \/ (b=YE bs/\len=64) \/ (b=kb/\len=32).
Lemma YgFP {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L kb ws item:YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence L item ->Yau(YgFO s bs pl rows n bo arr tx log builder msg fence first L kb)item.
Proof.
intros C G b len c k[I|[(-> & ->)|(-> & ->)]]Seg.
- exact(YfxO s bs pl rows n bo arr tx log builder msg fence first L ws item kb C G b len c k I Seg).
- destruct(proj1(proj2 C)c k(or_intror Seg));[right|left];assumption.
- destruct(proj1(proj2(proj2 C))c k(or_intror Seg));[right|left];assumption.
Qed.
Theorem YgFQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L kb ws item hp:let X:=YgFO s bs pl rows n bo arr tx log builder msg fence first L kb in YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yv0 s bs pl rows n bo arr tx log builder msg fence first L ->Yn s hp ->(forall stop,Yn t stop ->aligned 3 stop) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (exists stop next,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\ YbY t stop ws next/\Yau X next/\ forall b len a,Yf47 s bs pl rows n bo arr tx log builder msg fence first L b len ->YD b len a ->memory t a=memory s a) ->exists next,YbV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhz bs pl bo tx log msg fence L next.
Proof.
intros X((h&_&_&_&Low&_) &Key&Kb&hq&old&fresh&warm&Lay&Sep)Ext H Al Bs Ts D B(stop&next&P&Span&Ready&Away&Keep).
pose proof(Ydo s hp hq H(proj1 Lay))as E;subst hq.
assert(Own:forall r,List.In r(L++(old++fresh)++warm) ->forall b len,YV r b len ->Yf47 s bs pl rows n bo arr tx log builder msg fence first L b len).
{ intros r I b len Sg;left;do 4 right;exists r;split;[exists hp,old,fresh,warm;exact(conj Lay(conj Ext I))|exact Sg]. }
exists next;split.
- split;[exists stop;exact(conj P(conj(Al stop P)(conj(proj2 Span)(conj Low Ready))))|].
split.
+intros b len[Ws|Sg];[apply Key;now left|].
destruct(Away _ _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))Sg);[right|left];assumption.
+split.
*intros b len[Ws|Sg];[apply Kb;now left|].
destruct(Away _ _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))Sg);[right|left];assumption.
*exists stop,old,fresh,warm;split.
-- apply(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay P(Al stop P)Span Bs Ts D B).
intros a[C|[C|[C|(r&b&len&I&Sg&C)]]].
++apply(Keep bs 80 a);[left;left;auto|exact C].
++apply(Keep tx 72 a);[left;right;left;auto|exact C].
++apply(Keep msg 176 a);[left;right;right;left;auto|exact C].
++exact(Keep b len a(Own r(in_or_app _ _ _(or_intror I))b len Sg)C).
-- intros r I c k b len[Ws|Sg]Rw;[apply(Sep r I c k b len);[now left|exact Rw]|].
destruct(Away b len c k(or_introl(Own r(in_or_app _ _ _(or_intror I))b len Rw))Sg);[right|left];assumption.
- intros b len c k Part Sg;apply(Away b len c k);[|exact Sg].
destruct Part as[A|[A|[A|[A|[A|[A|[A|(r&I&Rw)]]]]]]];try solve[left;unfold Yf47;tauto].
left;exact(Own r(in_or_app _ _ _(or_introl I))b len Rw).
Qed.
End QbTe.
Module QbTf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QsX QJ Qab Qann QN SiteTracker QarI QaVX QbIZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation empty_hit:=(If(Cmp NotEqual(Var Local(strlit "eq"))(Const(n2w 0))) (panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0);Const(n2w 0)]))Skip:prog 64).
Lemma YgFR {F} root(start s t:state 64 F)tail val:reached root start(Seq empty_hit tail)s ->evaluate(Seq empty_hit tail,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/ (reached root start tail s/\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s(Cmp NotEqual(Var Local(strlit "eq"))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.
Definition YX9:=match YuV with|DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ q)))=>q|_=>Skip end.
Local Abbreviation trie_call:=(DecCall(strlit "node")One(strlit "ws_storage_trie")[Var Local(strlit "root")]YX9).
Theorem YgFS {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YuV,s)=(Some(panSem.Return ret),t) ->exists x z v,reached YuV s Y8Y x/\Yj x=Yj s/\ evaluate(Y8Y,x)=(Some(panSem.Return v),z) /\ (Yj t=Yj z \/exists e y u last out,reached YuV s Ywa e/\Yj e=Yj z/\ evaluate(Ywa,e)=(Some(panSem.Return out),y) /\ reached YuV s YX9 u/\Yj u=Yj y/\ evaluate(YX9,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last).
Proof.
intros C Run.
destruct(YdrM _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail& ->).
assert(Decl:exists ps sh,FLOOKUP Yi(strlit "ws_storage_root_of")=Some(ps,(Y8Y,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct Decl as(ps&sh&D).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exists(set_locals ls(dec_clock s)),z,v;split;[eapply reached_child;[apply reached_root|eapply bound_run;exact En]|].
split;[reflexivity|split;[exact Get|]].
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in*end.
assert(Cm:code m=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(YdrM _ _ _ _ _ m last ret Tail)as(b2&ls2&rt2&ev&mid&fin&En2&Eq&Edge2&Tail2& ->).
assert(Dec:exists ps sh,FLOOKUP Yi(strlit "memeq")=Some(ps,(Yh guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct Dec as(ps2&sh2&D2).
pose proof En2 as(vs2&_&L2&_);unfold lookup_code in L2;rewrite Cm,D2 in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _|discriminate L2].
pose proof(YVr(set_locals ls2(dec_clock m))mid _ Cm Eq)as Frame.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Path:reached YuV s(Seq empty_hit trie_call)u).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(Ys6 _ _ _ _ Edge)]|exact(Ys6 _ _ _ _ Edge2)]. }
destruct(YgFR _ _ u fin trie_call ret Path Tail2)as[Same|(At&More)].
- left;exact(eq_trans Same Frame).
- right.
destruct(YdrM _ _ _ _ _ u fin ret More)as(b3&ls3&rt3&out&y&done_&En3&Read&Edge3&End& ->).
assert(Cu:code u=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Eq);exact Cm).
pose proof En3 as(vs3&_&L3&_);unfold lookup_code in L3;rewrite Cu,cache_decl in L3;destruct(_&&_)%bool in L3;[injection L3 as<- _ _|discriminate L3].
lazymatch type of End with evaluate(_,?st)=_=>exists(set_locals ls3(dec_clock u)),y,st,done_,out end.
split;[eapply reached_child;[exact At|eapply bound_run;exact En3]|].
split;[exact Frame|split;[exact Read|split;[exact(reached_child _ _ _ _ _ _ At(Ys6 _ _ _ _ Edge3))|]]].
exact(conj eq_refl(conj End eq_refl)).
Qed.
End QbTf.
Module QbTg.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QDJ QaC Qex QasR QaA Qgh QaY QcB Qan Qad Qae QJ Qax QaZ QQ QN QT Qag QasP QaM Ql1 Qak Qbg Qdi QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition YgFT:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)](Seq YMO Skip).
Definition YgFU:=DecCall(strlit "mark")One(strlit "heap_mark")[]YgFT.
Local Definition YgFV:=Eval vm_compute in grow_preparation 12[strlit "keccak256"].
Local Definition YgFW f:=existsb(fun k=>bool_decide(f=k))YgFV.
Local Example hash_keeps_heap_checked:forallb(Qag.entry_ok(strlit "heap_ptr")YgFW)(functions guestAst)=true/\ keeps_key(strlit "heap_ptr")YgFW YMO=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example account_hash_decl:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma YgFX {F}(s t:state 64 F):code s=Yi ->evaluate(YMO,s)=(None,t) ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros C E.
exact(Yao _ _(proj1 hash_keeps_heap_checked) (YMO,s)C(proj2 hash_keeps_heap_checked)_ _ E).
Qed.
Theorem YgFY {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s YcZ YcY YG ->evaluate(YgFU,s)=(None,t) ->Yn t(Yac hp(n2w 32)) /\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Heap Limit Scratch Run.
destruct(Yhn _ _ _ _ _ s t Run)as(args&body&ls&shape&val&mid&last&Args&Look&Mark&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)YPK Look)as ->.
assert(MarkValue:eval(set_locals ls(dec_clock s))(Var Global(strlit "heap_ptr"))=Some(ValWord hp))by exact Heap.
destruct(YmR _ _ _ _ _ MarkValue Mark)as(-> & ->).
lazymatch type of Tail with evaluate(_,?u)=_=>set(alloc_entry:=u)in*end.
unfold YgFT in Tail.
destruct(Yhn _ _ _ _ _ _ _ Tail)as(vs&alloc&locals_alloc&rt&dst&allocated&after_hash&Actual&Lookup&Alloc&HashThenSkip& ->).
destruct(Ya5 _ _ _ _ HashThenSkip)as(hashed&Hash&SkipRun).
rewrite evaluate_eqn in SkipRun;injection SkipRun as<-.
change(Some[ValWord(n2w 32)]=Some vs)in Actual;injection Actual as<-.
unfold lookup_code in Lookup;change(code alloc_entry)with(code s)in Lookup.
rewrite(proj1 M),Yey in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Alloc with evaluate(_,?u)=_=>set(allocator:=u)in*end.
destruct(Yd8 allocator allocated(n2w 32)dst(proj1 M)eq_refl Alloc)as(base&Base&Room&Top& -> &Mem&G).
change(Yn s base)in Base;unfold Yn in Heap,Base;rewrite Heap in Base;injection Base as<-.
lazymatch type of Hash with evaluate(_,?u)=_=>set(hash_entry:=u)in*end.
assert(Ch:code hash_entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
assert(Out:Ya hash_entry(strlit "h")hp)by apply YaS.
assert(Sh:Yb5 hash_entry YcZ YcY YG).
{ unfold Yb5 in*;change(globals hash_entry)with(globals allocated).
rewrite G,!FLOOKUP_UPDATE;exact Scratch. }
destruct(YbP _ _ _ _ _ Hash Logic.I)as(values&digest&formals&result_shape&ret&fin&HArgs&HLook&Call&_& ->).
pose proof HLook as EntryLook.
pose proof(Yal _ _ _ _ _ _ _ _ _ Ch account_hash_decl HLook)as ->.
assert(Entry:QJ.entry_call hash_entry(strlit "keccak256")(Ye5H(strlit "addr")20)hash_body formals result_shape).
{ exists values;split;[exact HArgs|split;[exact EntryLook|exact(YkD _ _ _ _ Hash)]]. }
pose proof(YgFX hash_entry _ Ch Hash)as KeepsHeap.
split.
- change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 32)))).
change(FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals allocated)(strlit "heap_ptr"))in KeepsHeap.
rewrite KeepsHeap,G,FLOOKUP_UPDATE;reflexivity.
- split;[exact(conj(Room Limit)Top)|].
intros a Above Below.
change(memory fin a=memory s a).
assert(Len:20<2^64)by(change(20<18446744073709551616);lia).
assert(Fits:w2n hp+32<=w2n Yy).
{ specialize(Room Limit);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room;lia. }
pose proof(Ye5L hash_entry fin(strlit "addr")20 hp a formals result_shape ret Ch Len Out Below Fits Above Sh Entry Call)as Kept.
change(memory fin a=memory allocated a)in Kept.
exact(eq_trans Kept(f_equal(fun m=>m a)Mem)).
Qed.
Local Definition YgFZ:=Eval vm_compute in grow_preparation 12[strlit "heap_mark";strlit "alloc";strlit "keccak256"].
Local Definition YgFa f:=existsb(fun k=>bool_decide(f=k))YgFZ.
Local Example prefix_key_checks k:k=strlit "ws" \/k=strlit "mpt_nib_scratch" ->forallb(Qag.entry_ok k YgFa)(functions guestAst)=true/\ keeps_key k YgFa YgFU=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.
Theorem YgFb {F}(s t:state 64 F)k:k=strlit "ws" \/k=strlit "mpt_nib_scratch" ->code s=Yi ->evaluate(YgFU,s)=(None,t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros K C Run;destruct(prefix_key_checks k K)as(Closed&Rule).
exact(Yao k _ Closed(YgFU,s)C Rule _ _ Run).
Qed.
End QbTg.
Module QbTh.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaVZ QAr Qr9 QuI QyY Qsr QU QaQ.
Open Scope N_scope.
Local Lemma YgFc {F}(s:state 64 F)node off w:Ya s(strlit "node")node ->eval s(Ycjb off)=Some(ValWord w) ->memory s(node+n2w off)%w=panSem.Word w.
Proof.
intros N Read.
destruct(Yb5n _ _ _ Read)as(addr&Value&_&Word).
unfold Ycja in Value;cbn[eval extra.OPT_MMAP]in Value;rewrite N in Value.
change(Some(ValWord(node+(n2w off+n2w 0))%w)=Some(ValWord addr))in Value.
rewrite(proj1 WORD_ADD_0)in Value;injection Value as<-;exact Word.
Qed.
Lemma YgFd {F}(s:state 64 F)kinds live node tag:holds(Ylx kinds live)(memory s) ->live node ->Ya s(strlit "node")node ->eval s(Ycjb 0)=Some(ValWord tag) ->tag=Ynl(kinds node).
Proof.
intros Graph Live N Read.
pose proof(YgFc s node 0 tag N Read)as Value.
rewrite(proj1 WORD_ADD_0)in Value.
destruct(Graph node Live)as(Tag&_);rewrite Value in Tag;exact Tag.
Qed.
Lemma YgFe {F}(s:state 64 F)kinds live node child:holds(Ylx kinds live)(memory s) ->live node ->kinds node=extension_block ->Ya s(strlit "node")node ->eval s(Ycjb 48)=Some(ValWord child) ->YfX live child.
Proof.
intros Graph Live Kind N Read.
pose proof(YgFc s node 48 child N Read)as Value.
destruct(Graph node Live)as(_&Edges);rewrite Kind in Edges.
cbn[YET]in Edges;rewrite Value in Edges;exact Edges.
Qed.
Definition YgFf:exp 64:=Op asm.Add[Var Local(strlit "nibs");Var Local(strlit "pos")].
Definition YgFg:exp 64:=LoadByte YgFf.
Definition YgFh:exp 64:=Op asm.Add[Var Local(strlit "node");Const(n2w 32);Panop Mul[YgFg;Const(n2w 8)]].
Definition YgFi:exp 64:=panLang.Load One YgFh.
Lemma YgFj {F}(s:state 64 F)node digit:Ya s(strlit "node")node ->eval s YgFg=Some(ValWord digit) ->eval s YgFh=Some(ValWord(QyY.slot_address node(w2n digit))).
Proof.
intros N Byte.
unfold YgFh;remember YgFg as YTZ in*;cbn[eval extra.OPT_MMAP];rewrite N,Byte.
change(Some(ValWord(node+(n2w 32+(digit*n2w 8+n2w 0)))%w)=Some(ValWord(QyY.slot_address node(w2n digit)))).
unfold QyY.slot_address.
rewrite(proj1 WORD_ADD_0),<-(n2w_w2n digit)at 1.
rewrite word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma YgFk {F}(s:state 64 F)kinds live node digit child:holds(Ylx kinds live)(memory s) ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->eval s YgFg=Some(ValWord digit) ->w2n digit<16 ->eval s YgFi=Some(ValWord child) ->YfX live child.
Proof.
intros Graph Live Kind N Byte Bound Read.
destruct(Yb5n _ _ _ Read)as(addr&A&_&Cell).
rewrite(YgFj s node digit N Byte)in A;injection A as<-.
destruct(Graph node Live)as(_&Edges);rewrite Kind in Edges.
specialize(Edges(w2n digit)Bound);unfold Ylm in Edges;rewrite Cell in Edges;exact Edges.
Qed.
Import QVU QAT.
Lemma YgFl {F}(s:state 64 F)nibs pos len:Ya s(strlit "nibs")nibs ->Ya s(strlit "pos")pos ->YzC s nibs len ->w2n pos<len ->exists digit,eval s YgFg=Some(ValWord digit) /\w2n digit<16.
Proof.
intros N P Prefix In.
destruct(Ybp6 s(nibs+pos)%w ltac:(rewrite<-(n2w_w2n pos);exact(Prefix(w2n pos)In)))as(i&Bound&Read).
assert(A:eval s YgFf=Some(ValWord(nibs+pos)%w)).
{ unfold YgFf;cbn[eval extra.OPT_MMAP];rewrite N,P.
change(Some(ValWord(nibs+(pos+n2w 0))%w)=Some(ValWord(nibs+pos)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
exists(n2w i);split.
- unfold YgFg;cbn[eval];rewrite A;exact Read.
- rewrite w2n_n2w,N.mod_small;[exact Bound|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QbTh.
Module QbTi.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVZ QbTh QAr Qr9 QaQ QAT Qbg QU QT QN QaZ QaC Qsg QZH QaBF Qdd QbC Qab QsX Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgFm:prog 64:=match Ycjf with Dec _ _ _(Seq lp _)=>lp|_=>panLang.Skip end.
Definition YgFn:prog 64:=match YgFm with While _ p=>p|_=>panLang.Skip end.
Definition YgFo:exp 64:=Cmp NotEqual(Var Local(strlit "node")) (Const(n2w 0)).
Example trie_walk_loop_checked:YgFm=While YgFo YgFn.
Proof. reflexivity. Qed.
Definition YgFp {F}(s:state 64 F)live nibs len:Prop:=exists node pos,Ya s(strlit "node")node/\YfX live node/\ Ya s(strlit "pos")pos/\w2n pos<=w2n len/\ Ya s(strlit "nibs")nibs/\Ya s(strlit "nlen")len.
Local Lemma YgFq {F}(s t:state 64 F)g pat:ends_path pat=true ->evaluate(If g pat panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)) /\t=s.
Proof.
intros End Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:Eval;try discriminate Run.
destruct(negb _)eqn:Take.
- exfalso;exact(Y7w pat End s t Run).
- apply Bool.negb_false_iff in Take;apply bool_decide_spec in Take;subst w.
rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Local Lemma YgFr {F}(s:state 64 F)nm v lit op:Ya s nm v ->eval s(Cmp op(Var Local nm)(Const lit))=Some(ValWord(if word_cmp op v lit then n2w 1 else n2w 0)).
Proof. intro Word;cbn[eval];rewrite Word;reflexivity. Qed.
Local Lemma YgFs {F}(s t:state 64 F)e:evaluate(Assign Local(strlit "node")e,s)=(None,t) ->exists v,eval s e=Some v/\t=set_var(strlit "node")v s.
Proof. intro E;destruct(Yc5 _ _ _ _ E)as(v&A& ->);exists v;auto. Qed.
Local Lemma YgFt {F} g yes no(s:state 64 F):eval s g=Some(ValWord(n2w 1)) ->evaluate(If g yes no,s)=evaluate(yes,s).
Proof. intro G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;try rewrite fix_clock_evaluate;reflexivity. Qed.
Local Example walk_memeq_declaration:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)], (Yh guestFn_memeq,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma YgFu {F}(s t:state 64 F)arguments tail:code s=Yi ->evaluate(DecCall(strlit "eq2")One(strlit "memeq")arguments tail,s)=(None,t) ->exists entry value last,code entry=Yi/\Yj entry=Yj s/\ locals entry=locals s|+ (strlit "eq2",value) /\ evaluate(tail,entry)=(None,last) /\t=YcX s last(strlit "eq2").
Proof.
intros Code Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(args&body&ls&shape&value&compared&last&_&Lookup&Compare&Tail& ->).
unfold lookup_code in Lookup;rewrite Code,walk_memeq_declaration in Lookup.
destruct(_&&_)%bool;[injection Lookup as<- <- <-|discriminate Lookup].
set(entry:=set_var(strlit "eq2")value(set_locals(locals s)compared))in*.
lazymatch type of Compare with evaluate(_,?input)=_=>pose proof(YVr input compared _ Code Compare)as Frame end.
exists entry,value,last;repeat split;try reflexivity.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Compare)Code).
- exact Frame.
- exact Tail.
Qed.
Definition YgFv:prog 64:=match YgFn with Dec _ _ _(Seq _(Seq _(If _ _ p)))=>p|_=>panLang.Skip end.
Theorem YgFw {F}(s t:state 64 F)kinds live node nibs pos len:holds(Ylx kinds live)(memory s) ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->Ya s(strlit "pos")pos ->w2n pos<=w2n len ->Ya s(strlit "nibs")nibs ->Ya s(strlit "nlen")len ->YzC s nibs(w2n len) ->evaluate(YgFv,s)=(None,t) ->YgFp t live nibs len.
Proof.
intros Graph Live Kind N P Range Nibs Len Key Run.
destruct(Ya5 _ _ _ _ Run)as(u&AtEnd&Body).
lazymatch type of AtEnd with evaluate(If ?g ?pat _,_)=_=>destruct(YgFq s u g pat eq_refl AtEnd)as(Guard& ->)end.
assert(Within:w2n pos<w2n len).
{ cbn[eval]in Guard;rewrite P,Len in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(pos=len))eqn:Equal;[discriminate Guard|].
destruct(N.eq_dec(w2n pos)(w2n len))as[Eq|Ne];[|lia].
assert(W:pos=len)by(rewrite<-(n2w_w2n pos),<-(n2w_w2n len),Eq;reflexivity).
pose proof(proj2(bool_decide_spec _)W)as Yes;congruence. }
destruct(Ya5 _ _ _ _ Body)as(u&AssignChild&Increment).
change(evaluate(Assign Local(strlit "node")YgFi,s)=(None,u))in AssignChild.
destruct(YgFs _ _ _ AssignChild)as(v&Read& ->).
destruct(YgT _ _ _ Read)as(child& ->).
destruct(YgFl s nibs pos(w2n len)Nibs P Key Within)as(digit&D&B).
pose proof(YgFk s kinds live node digit child Graph Live Kind N D B Read)as Child.
destruct(Yc5 _ _ _ _ Increment)as(v&R& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in R;rewrite FLOOKUP_UPDATE,P in R.
change(Some(ValWord(pos+(n2w 1+n2w 0))%w)=Some v)in R.
rewrite(proj1 WORD_ADD_0)in R;injection R as<-.
exists child,(pos+n2w 1)%w;repeat split;try assumption;try(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity).
rewrite Yq;pose proof(w2n_lt len);lia.
Qed.
Definition YgFx:prog 64:=match YgFn with Dec _ _ _(Seq _(Seq _(If _ p _)))=>p|_=>panLang.Skip end.
Local Lemma YgFy {F}(s t:state 64 F)live nibs len key:key<>strlit "node" ->key<>strlit "pos" ->key<>strlit "nibs" ->key<>strlit "nlen" ->YgFp t live nibs len ->YgFp(YcX s t key)live nibs len.
Proof.
intros Dn Dp Db Dl(node&pos&Hn&L&Hp&R&Hb&Hl).
exists node,pos;repeat split;try assumption;apply YcJ;assumption.
Qed.
Theorem YgFz {F}(s t:state 64 F)kinds live node nibs pos len:code s=Yi ->holds(Ylx kinds live)(memory s) ->live node ->kinds node=extension_block ->Ya s(strlit "node")node ->Ya s(strlit "pos")pos ->w2n pos<=w2n len ->Ya s(strlit "nibs")nibs ->Ya s(strlit "nlen")len ->evaluate(YgFx,s)=(None,t) ->YgFp t live nibs len.
Proof.
intros Code Graph Live Kind N P Range Nibs Len Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
destruct(YgT _ _ _ Read)as(sl& ->).
set(entry:=set_var(strlit "sl")(ValWord sl)s)in*.
destruct(Ya5 _ _ _ _ Tail)as(at_call&Guard&Compare).
lazymatch type of Guard with evaluate(If ?g ?pat _,_)=_=>destruct(YgFq entry at_call g pat eq_refl Guard)as(Test& ->)end.
assert(S:Ya entry(strlit "sl")sl)by apply YaS.
assert(P0:Ya entry(strlit "pos")pos)by(apply Yat;[discriminate|exact P]).
assert(L0:Ya entry(strlit "nlen")len)by(apply Yat;[discriminate|exact Len]).
assert(Within:w2n sl<=w2n len-w2n pos).
{ cbn[eval extra.OPT_MMAP]in Test;rewrite S,P0,L0 in Test.
assert(Diff:w2n(len-pos)%w=w2n len-w2n pos)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact Range]).
change(Some(ValWord(if((len-pos)<+sl)%w then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 0)))in Test.
rewrite word_lo_w2n in Test;destruct(w2n(len-pos)%w<?w2n sl)eqn:Bound in Test;[discriminate Test|].
apply N.ltb_ge in Bound;rewrite Diff in Bound;exact Bound. }
destruct(YgFu entry u _ _ Code Compare)as(checked&cmp&final&_&Frame&Loc&Rest& ->).
destruct(Ya5 _ _ _ _ Rest)as(next&Check&Updates).
lazymatch type of Check with evaluate(If ?g ?pat _,_)=_=>destruct(YgFq checked next g pat eq_refl Check)as(_& ->)end.
assert(Old:forall k w,k<>strlit "eq2" ->Ya entry k w ->Ya checked k w).
{ intros k w Diff W;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Sc:Ya checked(strlit "sl")sl)by(apply Old;[discriminate|exact S]).
assert(Pc:Ya checked(strlit "pos")pos)by(apply Old;[discriminate|exact P0]).
assert(Nc:Ya checked(strlit "node")node)by(apply Old;[discriminate|apply Yat;[discriminate|exact N]]).
assert(Bc:Ya checked(strlit "nibs")nibs)by(apply Old;[discriminate|apply Yat;[discriminate|exact Nibs]]).
assert(Lc:Ya checked(strlit "nlen")len)by(apply Old;[discriminate|exact L0]).
destruct(Ya5 _ _ _ _ Updates)as(moved&Advance&MoveNode).
destruct(Yc5 _ _ _ _ Advance)as(v&New& ->).
cbn[eval extra.OPT_MMAP]in New;rewrite Pc,Sc in New.
change(Some(ValWord(pos+(sl+n2w 0))%w)=Some v)in New.
rewrite(proj1 WORD_ADD_0)in New;injection New as<-.
destruct(YgFs _ _ _ MoveNode)as(v&Next& ->).
destruct(YgT _ _ _ Next)as(child& ->).
set(middle:=set_var(strlit "pos")(ValWord(pos+sl)%w)checked)in*.
assert(NodeMiddle:Ya middle(strlit "node")node)by(apply Yat;[discriminate|exact Nc]).
assert(GraphMiddle:holds(Ylx kinds live)(memory middle)).
{ change(holds(Ylx kinds live)(memory(Yj checked))).
rewrite Frame;exact Graph. }
pose proof(YgFe middle kinds live node child GraphMiddle Live Kind NodeMiddle Next)as Child.
set(inner_done:=set_var(strlit "node")(ValWord child)middle).
refine(YgFy s(YcX entry inner_done(strlit "eq2"))live nibs len(strlit "sl")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)_).
refine(YgFy entry inner_done live nibs len(strlit "eq2")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)_).
unfold inner_done.
exists child,(pos+sl)%w.
split;[apply YaS|split;[exact Child|]].
split;[apply Yat;[discriminate|apply YaS]|].
split.
- unfold word_add;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt len);lia.
- split.
+apply Yat;[discriminate|apply Yat;[discriminate|exact Bc]].
+apply Yat;[discriminate|apply Yat;[discriminate|exact Lc]].
Qed.
Lemma YgG0 {F}(s:state 64 F)node:Ya s(strlit "node")node ->eval s YgFo=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro N;unfold YgFo;rewrite(YgFr _ _ _ _ _ N).
cbn[word_cmp];destruct(bool_decide _);reflexivity.
Qed.
Theorem YgG1 {F}(s t:state 64 F)kinds live nibs len w:code s=Yi ->holds(Ylx kinds live)(memory s) ->YzC s nibs(w2n len) ->YgFp s live nibs len ->eval s YgFo=Some(ValWord w) ->w<>n2w 0 ->evaluate(YgFn,s)=(None,t) ->YgFp t live nibs len.
Proof.
intros Code Graph Key(node&pos&N&Live&P&Range&Nibs&Len)Guard Active Run.
assert(Nonzero:node<>n2w 0).
{ intro Z;subst node;rewrite(YgG0 _ _ N)in Guard.
injection Guard as<-;contradiction. }
destruct Live as[Bad|Live];[contradiction|].
destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
destruct(YgT _ _ _ Read)as(tag& ->).
pose proof(YgFd s kinds live node tag Graph Live N Read)as Tag.
set(checked:=set_var(strlit "k")(ValWord tag)s)in*.
destruct(Ya5 _ _ _ _ Tail)as(YgG2&GuardHash&Choose).
assert(CodeK:code checked=Yi)by exact Code.
pose proof(YIy _ _ checked YgG2 CodeK GuardHash)as ->.
assert(K:Ya checked(strlit "k")tag)by apply YaS.
assert(NotHash:tag<>n2w 0).
{ intro Zero;rewrite Zero in K.
lazymatch type of GuardHash with evaluate(If ?g ?ok ?bad,checked)=_=>assert(Yes:eval checked g=Some(ValWord(n2w 1)))by(rewrite(YgFr _ _ _ _ _ K);reflexivity);rewrite(YgFt g ok bad checked Yes)in GuardHash end.
exact(Y5S _ _ _ _ CodeK GuardHash I). }
destruct(Ya5 _ _ _ _ Choose)as(at_child&GuardLeaf&Move).
lazymatch type of GuardLeaf with evaluate(If ?g ?pat _,_)=_=>destruct(YgFq checked at_child g pat eq_refl GuardLeaf)as(Miss& ->)end.
assert(NotLeaf:tag<>n2w 1).
{ intro OneTag;rewrite OneTag in K.
change(eval checked(Cmp Equal(Var Local(strlit "k"))(Const(n2w 1)))=Some(ValWord(n2w 0)))in Miss.
rewrite(YgFr _ _ _ _ _ K)in Miss;discriminate Miss. }
assert(Nc:Ya checked(strlit "node")node)by(apply Yat;[discriminate|exact N]).
assert(Pc:Ya checked(strlit "pos")pos)by(apply Yat;[discriminate|exact P]).
assert(Bc:Ya checked(strlit "nibs")nibs)by(apply Yat;[discriminate|exact Nibs]).
assert(Lc:Ya checked(strlit "nlen")len)by(apply Yat;[discriminate|exact Len]).
refine(YgFy s u live nibs len(strlit "k")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)_).
destruct(kinds node)eqn:Kind.
- exfalso;apply NotHash;exact Tag.
- exfalso;apply NotLeaf;exact Tag.
- change(tag=n2w 2)in Tag;subst tag.
lazymatch type of Move with evaluate(If ?g ?yes ?no,checked)=_=>assert(Yes:eval checked g=Some(ValWord(n2w 1)))by(rewrite(YgFr _ _ _ _ _ K);reflexivity);rewrite(YgFt g yes no checked Yes)in Move end.
exact(YgFz checked u kinds live node nibs pos len CodeK Graph Live Kind Nc Pc Range Bc Lc Move).
- change(tag=n2w 3)in Tag;subst tag.
lazymatch type of Move with evaluate(If ?g ?yes ?no,checked)=_=>assert(No:eval checked g=Some(ValWord(n2w 0)))by(rewrite(YgFr _ _ _ _ _ K);reflexivity);rewrite(YYX g yes no checked No)in Move end.
exact(YgFw checked u kinds live node nibs pos len Graph Live Kind Nc Pc Range Bc Lc Key Move).
Qed.
End QbTi.
Module QbTj.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVZ QAr QaQ QbI Qav QJ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgG3(p:prog 64):bool:=match p with Store _ _|Store32 _ _|StoreByte _ _=>true|_=>false end.
Definition YgG4 f:=existsb(fun k=>bool_decide(f=k))(map strlit["memeq";"mpt_fail";"trap_with"]).
Local Example walk_has_no_writes:forallb(YaD YgG3 YgG4)(functions guestAst)=true/\ excludes_site YgG3 YgG4 Ycjf=true/\ YqZ Ycjf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgG5 {F}(s t:state 64 F)p:code s=Yi ->reached Ycjf s p t ->forall a,memory t a=memory s a.
Proof.
intros C E a;destruct walk_has_no_writes as(Closed&Stores&Checked).
apply(YaxN Ycjf s a p t C Checked);[|exact E].
split.
- intros e value u dst v At.
pose proof(YaR YgG3 YgG4 Closed _ _ _ _ C Stores At)as No.
discriminate No.
- intros e value u dst At.
pose proof(YaR YgG3 YgG4 Closed _ _ _ _ C Stores At)as No.
destruct e;discriminate No.
Qed.
End QbTj.
Module QbTk.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVZ QbTi QbTh QAr Qr9 QaQ QT QN QU Qa1 Qax Qab Qbg QaVY QsX QaBF QaVa Qsg Qwu Qdd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma YgG6 {F}(s t:state 64 F)e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->eval s e=Some ret.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|];[|discriminate];destruct(_<=?_);intros;congruence.
Qed.
Local Lemma YgG7 {F}(s t:state 64 F)p q ret:evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->evaluate(p,s)=(Some(panSem.Return ret),t) \/exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s))as[[out|]u]eqn:E.
- intros[= <- <-];left;reflexivity.
- intro R;right;exists u;auto.
Qed.
Local Lemma YgG8 {F}(s t:state 64 F)present ptr len:present<>n2w 0 ->evaluate(panLang.Return Ycje,s)=(Some(panSem.Return(Y0Z present ptr len)),t) ->False.
Proof.
intros Hit Run;pose proof(YgG6 _ _ _ _ Run)as Eq.
apply Hit;injection Eq;intros;congruence.
Qed.
Definition YgG9:prog 64:=match YgFn with Dec _ _ _(Seq _(Seq(If _ p _)_))=>p|_=>panLang.Skip end.
Theorem YgGA {F}(s t:state 64 F)kinds live node lo hi present ptr len:code s=Yi ->holds(YMN lo hi kinds live)(memory s) ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->evaluate(YgG9,s)=(Some(panSem.Return(Y0Z present ptr len)),t) ->present<>n2w 0 ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros C Values Live Kind N Run Hit.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(rl&last&_&Tail& ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YgG7 _ _ _ _ _ Tail)as[Compare|(empty_site&_&Miss)].
2:{ exfalso;exact(YgG8 _ _ _ _ _ Hit Miss). }
apply YcJ2 in Compare.
destruct(Ybd _ _ _ _ _ _ _ _ Compare)as(args&body&ls&shape&eq&checked&final&_&L&M&End& ->).
apply YcJ2 in End.
assert(Decl:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)], (Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite C,Decl in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
lazymatch type of M with evaluate(_,?input)=_=>pose proof(YVr input checked _ C M)as Frame end.
lazymatch type of End with evaluate(_,?st)=_=>set(result_at:=st)in*end.
assert(Nd:Ya result_at(strlit "node")node)by(unfold result_at,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
assert(Kept:holds(YMN lo hi kinds live)(memory result_at)).
{ change(holds(YMN lo hi kinds live)(memory(Yj checked))).
rewrite Frame;exact Values. }
exact(Ycjj result_at lo hi kinds live node present ptr len Kept Live Kind Nd(YgG6 _ _ _ _ End)).
Qed.
Theorem YgGB {F}(s t:state 64 F)kinds live node lo hi present ptr len:holds(YMN lo hi kinds live)(memory s) ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->evaluate(YgFv,s)=(Some(panSem.Return(Y0Z present ptr len)),t) ->present<>n2w 0 ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros Values Live Kind N Run Hit.
apply Y8F in Run;[|reflexivity];destruct Run as[Value|Update].
2:{ exfalso.
lazymatch type of Update with evaluate(?p,_)=_=>destruct(Ycjl p s t _ eq_refl Update)as(e&at_return&Impossible&_&_)end.
exact Impossible. }
destruct(returned_decl _ _ _ _ _ _ _ Value)as(v&final&Read&Tail& ->).
destruct(YgT _ _ _ Read)as(vl& ->).
set(entry:=set_var(strlit "vl")(ValWord vl)s)in*.
assert(V:Ya entry(strlit "vl")vl)by apply YaS.
assert(NotZero:vl<>n2w 0).
{ intro Z;subst vl.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite V in Tail.
change(evaluate(panLang.Return Ycje,entry)= (Some(panSem.Return(Y0Z present ptr len)),final))in Tail.
exact(YgG8 _ _ _ _ _ Hit Tail). }
apply Y8F in Tail;[|reflexivity];destruct Tail as[Empty|Return].
{ exfalso;exact(YgG8 _ _ _ _ _ Hit Empty). }
assert(Nd:Ya entry(strlit "node")node)by(apply Yat;[discriminate|exact N]).
assert(Length:eval entry(Ycjb 168)=eval entry(Var Local(strlit "vl"))).
{ change(eval entry(Ycjb 168)=Some(ValWord vl)).
rewrite<-Read;unfold Ycjb,Ycja;cbn[eval Galette.HOL.src.list.src.list.extra.OPT_MMAP];rewrite Nd,N;reflexivity. }
pose proof(YgG6 _ _ _ _ Return)as Result.
destruct(Ycji entry(Ycjb 160)(Var Local(strlit "vl"))present ptr len Result)as(_&_&ActualLength).
cbn[eval]in ActualLength;rewrite V in ActualLength;injection ActualLength as Eq.
apply(Ycjk entry lo hi kinds live node present ptr len Values Live Kind Nd Length); [congruence|exact Result].
Qed.
Local Lemma YgGC {F}(s t:state 64 F)g pat tail value:eval s g=Some(ValWord(n2w 0)) ->evaluate(Seq(If g pat panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intros G Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(YYX g pat panLang.Skip s G),(evaluate_eqn panLang.Skip)in Run;exact Run.
Qed.
Local Lemma YgGD {F}(s t:state 64 F)g pat tail value:eval s g=Some(ValWord(n2w 1)) ->ends_path pat=true ->evaluate(Seq(If g pat panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->evaluate(pat,s)=(Some(panSem.Return value),t).
Proof.
intros G End Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite G in Run.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(evaluate(pat,s))as[[ret|]u]eqn:E.
- injection Run as<- <-;reflexivity.
- exfalso;exact(Y7w pat End s u E).
Qed.
Local Lemma YgGE {F}(s t:state 64 F)present ptr len:present<>n2w 0 ->evaluate(YgFx,s)=(Some(panSem.Return(Y0Z present ptr len)),t) ->False.
Proof.
intros Hit Run;destruct(Ycjl YgFx s t _ eq_refl Run)as(e&entry&At&_&Read).
change(List.In e[Ycje;Ycje])in At.
destruct At as[<-|[<-|[]]];apply Hit;injection Read;intros;congruence.
Qed.
Local Lemma YgGF {F}(s:state 64 F)live nibs len w:YgFp s live nibs len ->eval s YgFo=Some(ValWord w) ->w<>n2w 0 ->exists node,Ya s(strlit "node")node/\live node.
Proof.
intros(node&pos&Nd&Live&_)G On.
exists node;split;[exact Nd|].
destruct Live as[->|Ok];[|exact Ok].
rewrite(YgG0 _ _ Nd)in G;injection G as<-;contradiction.
Qed.
Theorem YgGG {F}(s t:state 64 F)kinds live nibs nlen lo hi present ptr len w:code s=Yi ->holds(Ylx kinds live)(memory s) ->holds(YMN lo hi kinds live)(memory s) ->YgFp s live nibs nlen ->eval s YgFo=Some(ValWord w) ->w<>n2w 0 ->evaluate(YgFn,s)=(Some(panSem.Return(Y0Z present ptr len)),t) ->present<>n2w 0 ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Cur On Nonzero Run Hit.
destruct(YgGF s live nibs nlen w Cur On Nonzero)as(node&N&Live).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&final&Read&Rest& ->).
destruct(YgT _ _ _ Read)as(tag& ->).
pose proof(YgFd s kinds live node tag Graph Live N Read)as Tag.
set(checked:=set_var(strlit "k")(ValWord tag)s)in*.
assert(K:Ya checked(strlit "k")tag)by apply YaS.
assert(Nd:Ya checked(strlit "node")node)by(apply Yat;[discriminate|exact N]).
assert(Ck:code checked=Yi)by exact C.
destruct(kinds node)eqn:Kind.
- change(tag=n2w 0)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_=>assert(Yes:eval checked g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity);rewrite(evaluate_eqn(Seq _ _))in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest;rewrite(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest;rewrite Yes in Rest;destruct(evaluate(pat,checked))as[[r|]u]eqn:Fail end.
+injection Rest as FailedCode _;subst r;exfalso;exact(Y5S _ _ _ _ Ck Fail I).
+exfalso;exact(Y5S _ _ _ _ Ck Fail I).
- apply after_mpt_guard in Rest;[|exact Ck].
change(tag=n2w 1)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_=>assert(Yes:eval checked g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity);pose proof(YgGD checked final g pat q _ Yes eq_refl Rest)as Leaf end.
exact(YgGA checked final kinds live node lo hi present ptr len Ck Values Live Kind Nd Leaf Hit).
- apply after_mpt_guard in Rest;[|exact Ck].
change(tag=n2w 2)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_=>assert(No:eval checked g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity);pose proof(YgGC checked final g pat q _ No Rest)as Choose end.
rewrite(evaluate_eqn(If _ _ _))in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
exfalso;exact(YgGE _ _ _ _ _ Hit Choose).
- apply after_mpt_guard in Rest;[|exact Ck].
change(tag=n2w 3)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_=>assert(No:eval checked g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity);pose proof(YgGC checked final g pat q _ No Rest)as Choose end.
rewrite(evaluate_eqn(If _ _ _))in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
exact(YgGB checked final kinds live node lo hi present ptr len Values Live Kind Nd Choose Hit).
Qed.
Import FunctionalExtensionality.
Import QbTj QAT QVU QlV QJ Qaf Qlv Qlm.
Local Lemma YgGH {F} p(s:state 64 F)q t:reached p s q t ->memaddrs t=memaddrs s/\be t=be s.
Proof.
intro At;induction At as[|a u b v _[D B]Step];[split;reflexivity|].
rewrite<-D,<-B;destruct Step;try solve[split;reflexivity];match goal with Run:evaluate(_,?before)=(_,?after)|-_=>destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_);exact(conj Dom End)end.
Qed.
Local Lemma YgGI {F}(s t:state 64 F)p:code s=Yi ->reached Ycjf s p t ->memory t=memory s/\memaddrs t=memaddrs s/\be t=be s.
Proof.
intros C At;split;[|exact(YgGH _ _ _ _ At)].
apply functional_extensionality;intro a;exact(YgG5 s t p C At a).
Qed.
Local Lemma YgGJ {F} p:records_lexical_returns p=true ->forall(at_entry t:state 64 F),evaluate(p,at_entry)<>(Some Continue,t).
Proof.
induction p;cbn[records_lexical_returns];intros Checked at_entry t Run;try discriminate Checked.
all:try solve[exact(YasR _ _ _ _ Run)].
all:try solve[destruct o as[[[dst|][hook|]]|];try discriminate Checked;exact(YaI0 None _ _ _ _ Run)].
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval at_entry e);[|discriminate Run];destruct(bool_decide _);[|discriminate Run].
destruct(evaluate(p,_))as[ret u]eqn:E;injection Run as Code _;rewrite Code in E.
exact(IHp Checked _ _ E).
- destruct(eval at_entry e);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval at_entry e)as[[[w]| |]|],(eval at_entry e0)as[value|];try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- apply Bool.andb_true_iff in Checked as[A B];destruct(evaluate(p1,at_entry))as[[ret|]u]eqn:E.
+injection Run as Code _;rewrite Code in E;exact(IHp1 A _ _ E).
+exact(IHp2 B _ _ Run).
- apply Bool.andb_true_iff in Checked as[A B];destruct(eval at_entry e)as[[[w]| |]|];try discriminate Run.
destruct(negb _);[exact(IHp1 A _ _ Run)|exact(IHp2 B _ _ Run)].
- destruct(Galette.HOL.src.list.src.list.extra.OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]in Run;[|discriminate Run].
destruct(clock at_entry=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[ret|]u];[destruct ret|];try discriminate Run.
destruct(_&&_)%bool;[|discriminate Run].
destruct(evaluate(p,_))as[result final]eqn:E;injection Run as Code _;rewrite Code in E.
exact(IHp Checked _ _ E).
- destruct(eval at_entry e);[destruct(_<=?_)|];discriminate Run.
Qed.
Theorem YgGK {F}(start s t:state 64 F)kinds live nibs nlen lo hi present ptr len:code start=Yi ->holds(Ylx kinds live)(memory start) ->holds(YMN lo hi kinds live)(memory start) ->YzC start nibs(w2n nlen) ->reached Ycjf start YgFm s ->YgFp s live nibs nlen ->evaluate(YgFm,s)=(Some(panSem.Return(Y0Z present ptr len)),t) ->present<>n2w 0 ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Key;revert s.
intro s;remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel At Cur Run Hit.
rewrite trie_walk_loop_checked in Run.
rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s YgFo)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Active;[|discriminate Run].
assert(Nonzero:w<>n2w 0).
{ intro Z;apply Bool.negb_true_iff in Active;rewrite Z in Active;discriminate Active. }
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(NodeTest:eval(dec_clock s)YgFo=Some(ValWord w))by exact G.
assert(CurStep:YgFp(dec_clock s)live nibs nlen)by exact Cur.
assert(Cstep:code(dec_clock s)=Yi)by exact(YN _ _ C _ _ At).
destruct(YgGI start s YgFm C At)as(Mem&Domain&Endian).
assert(GraphStep:holds(Ylx kinds live)(memory(dec_clock s))).
{ change(holds(Ylx kinds live)(memory s));rewrite Mem;exact Graph. }
destruct(evaluate(YgFn,dec_clock s))as[[ret|]u]eqn:Step.
- destruct ret;try discriminate Run.
+exfalso;exact(YgGJ YgFn eq_refl(dec_clock s)u Step).
+injection Run as GotValue _;rewrite GotValue in Step.
assert(ValStep:holds(YMN lo hi kinds live)(memory(dec_clock s))).
{ change(holds(YMN lo hi kinds live)(memory s));rewrite Mem;exact Values. }
exact(YgGG(dec_clock s)u kinds live nibs nlen lo hi present ptr len w Cstep GraphStep ValStep CurStep NodeTest Nonzero Step Hit).
- assert(KeyStep:YzC(dec_clock s)nibs(w2n nlen)).
{ change(YzC s nibs(w2n nlen));unfold YzC,Ybp4,Yio in*.
rewrite Mem,Domain,Endian;exact Key. }
pose proof(YgG1(dec_clock s)u kinds live nibs nlen w Cstep GraphStep KeyStep CurStep NodeTest Nonzero Step)as Next.
assert(NextAt:reached Ycjf start YgFm u).
{ rewrite trie_walk_loop_checked in*.
exact(reached_child _ _ _ _ _ _ At(while_next_run _ _ s w None u G Nonzero Tick Step(or_introl eq_refl))). }
assert(Smaller:clock u<fuel).
{ pose proof(panSem.evaluate_clock _ _ _ _ Step)as Up.
change(clock u<=clock s-1)in Up;lia. }
apply(IH(clock u)Smaller u eq_refl NextAt Next);[rewrite trie_walk_loop_checked;exact Run|exact Hit].
Qed.
Theorem YgGL {F}(s t:state 64 F)kinds live root nibs nlen lo hi present ptr len:code s=Yi ->holds(Ylx kinds live)(memory s) ->holds(YMN lo hi kinds live)(memory s) ->YfX live root ->Ya s(strlit "node")root ->Ya s(strlit "nibs")nibs ->Ya s(strlit "nlen")nlen ->YzC s nibs(w2n nlen) ->evaluate(Ycjf,s)=(Some(panSem.Return(Y0Z present ptr len)),t) ->present<>n2w 0 ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Root Node Nibs Len Key Run Hit.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&final& [= <-] &Tail& ->).
set(entry:=set_var(strlit "pos")(ValWord(n2w 0))s)in*.
destruct(YgG7 _ _ _ _ _ Tail)as[Loop|(empty_site&_&Miss)].
2:{ exfalso;exact(YgG8 _ _ _ _ _ Hit Miss). }
assert(At:reached Ycjf s YgFm entry).
{ assert(Start:reached Ycjf s(Seq YgFm(panLang.Return Ycje))entry).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _)_).
apply dec_run;reflexivity. }
exact(reached_child _ _ _ _ _ _ Start(seq_left_run _ _ _)). }
assert(Cur:YgFp entry live nibs nlen).
{ exists root,(n2w 0);split;[apply Yat;[discriminate|exact Node]|split;[exact Root|]].
split;[apply YaS|split;[change(0<=w2n nlen);lia|]].
split;[apply Yat;[discriminate|exact Nibs]|apply Yat;[discriminate|exact Len]]. }
exact(YgGK s entry final kinds live nibs nlen lo hi present ptr len C Graph Values Key At Cur Loop Hit).
Qed.
End QbTk.
Module QbTl.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVZ QbTk QAr Qr9 QaQ QT QN QU QaB QaA Qa2Y Q9k Qbe QAT QaVY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgGM kinds live a:Prop:=cells(Ylx kinds live)a \/cells(YMN 0 0 kinds live)a.
Local Example lookup_key_encoder:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)], (Yh guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example lookup_trie_walk:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)], (Ycjf,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem YgGN {F}(s t:state 64 F)kinds live root key scratch lo hi present ptr len:code s=Yi ->holds(Ylx kinds live)(memory s) ->holds(YMN lo hi kinds live)(memory s) ->YfX live root ->Ya s(strlit "root")root ->Ya s(strlit "key_hash32")key ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord scratch) ->w2n scratch+64<=dimword 64 -> (forall a,YgGM kinds live a ->w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a) ->evaluate(Yh guestFn_trie_lookup,s)=(Some(panSem.Return(Y0Z present ptr len)),t) ->present<>n2w 0 ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Live Root Key Buf Fits SeparatedRanges Run Hit.
lazymatch type of Run with evaluate(?p,_)=_=>let ast:=eval cbv[Yh guestFn_trie_lookup panLang.body]in p in lazymatch ast with Seq ?head ?tail=>destruct(YaG head tail s t _ eq_refl Run)as(encoded&Encode&Walk)end end.
destruct(YbP _ _ _ _ _ Encode I)as(args&body&ls&shape&val&u&Args&Lookup&Read&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key,Buf in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,lookup_key_encoder in Lookup.
destruct(_&&_)%bool;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(encoder:=st)in*end.
assert(Room:w2n(n2w 32:word 64)+4<dimword 64)by(vm_compute;reflexivity).
change(w2n scratch+2*w2n(n2w 32:word 64)<=dimword 64)in Fits.
pose proof(YcEP encoder u scratch(n2w 32)val eq_refl eq_refl Room Fits Read)as Nibbles.
destruct(YaGK encoder u scratch(n2w 32)val eq_refl eq_refl Room Fits Read)as(Globals&Keep).
change(Yeh encoder u(w2n scratch)64)in Keep.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C).
destruct(YaU6 _ _ _ _ _ Walk)as(vs&body&refs&form&final&RArgs&RLook&RRun).
cbn[eval extra.OPT_MMAP set_locals locals globals]in RArgs;rewrite Globals in RArgs.
change(FLOOKUP(globals encoder)(strlit "mpt_nib_scratch")=Some(ValWord scratch))in Buf.
rewrite Root,Buf in RArgs;injection RArgs as<-.
unfold lookup_code in RLook;cbn[set_locals code]in RLook.
rewrite Cu,lookup_trie_walk in RLook;destruct(_&&_)%bool;[injection RLook as<- <- <-|discriminate RLook].
assert(Gu:holds(Ylx kinds live)(memory u)).
{ eapply holds_local;[|exact Graph];intros a A;apply Keep,SeparatedRanges;left;exact A. }
assert(Vu:holds(YMN lo hi kinds live)(memory u)).
{ eapply holds_local;[|exact Values];intros a A;apply Keep,SeparatedRanges;right;exact A. }
lazymatch type of RRun with evaluate(_,?st)=_=>set(entry:=st)in*end.
exact(YgGL entry final kinds live root scratch(n2w 64)lo hi present ptr len Cu Gu Vu Live eq_refl eq_refl eq_refl Nibbles RRun Hit).
Qed.
End QbTl.
Module QbTm.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QC8 QAl Qag QJ QT QN.
Local Opaque evaluate.
Local Transparent Yi.
Local Example decoder_digest_closure:forallb(fun k=>forallb(Qag.entry_ok k Y9P) (functions guestAst))YBY=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_digest_full:Y9P(strlit "rlp_decode_fully")=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_digest_slices:Y9P(strlit "rlp_list_to_slices")=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_digest_item:Y9P(strlit "rlp_item")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition YgGO {F}(s t:state 64 F):Prop:=forall key,List.In key YBY ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Lemma YgGP {F}(s t:state 64 F)f(args:list(v 64))p ls sh r:Y9P f=true ->lookup_code Yi f args=Some(p,(ls,sh)) ->code s=Yi ->evaluate(p,s)=(r,t) ->YgGO s t.
Proof.
intros Allowed Look C Run key In.
pose proof((proj1(forallb_forall _ _))decoder_digest_closure key In)as Closed.
assert(Callee:forall table,table=Yi ->lookup_code table f args=Some(p,(ls,sh)) ->keeps_key key Y9P p=true).
{ intros table Table Entry;unfold lookup_code in Entry.
destruct(FLOOKUP table f)as[[xs[b rt]]|]eqn:Found;[|discriminate].
destruct(_&&_)%bool in Entry;[injection Entry as<- _ _|discriminate].
rewrite Table in Found.
exact(YazV key Y9P f xs b rt Closed Found Allowed). }
exact(Yao key Y9P Closed(p,s)C(Callee Yi eq_refl Look)r t Run).
Qed.
End QbTm.
Module QbTn.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa0a Qa0Z QaWX QyP Q5z QtU QAE Qsg QC8 Qa1B Qar Qad QQ QN QT Qa1 Qax QU QaN QbTm.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Lemma after_mpt_guard {F} g args tail(s t:state 64 F)out:code s=Yi ->evaluate(Seq(If g(Call(Some(None,None))(strlit "mpt_fail")args)Skip)tail,s)= (Some(panSem.Return out),t) ->eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|tag fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn Skip)in E;exact(conj eq_refl E).
- destruct(evaluate(Call _ _ _,s))as[[r|]last]eqn:Bad.
+injection E as ->_;exfalso;exact(Y5S _ _ _ _ C Bad Logic.I).
+exfalso;exact(Y5S _ _ _ _ C Bad Logic.I).
Qed.
Definition YgGQ:prog 64:=match account_tail with|Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ fields)))=>fields|_=>Skip end.
Local Example slices_entry:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YgGR {F}(s t:state 64 F)hp fp sp ptr rem dst lo hi out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->Ya s(strlit "acct_out")dst ->lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->evaluate(decoder_body,s)=(Some(panSem.Return out),t) ->exists(en last:state 64 F)next,mapped en/\YaH en next fp sp/\YbD next fp sp/\ w2n hp+64<=w2n next/\ Ya en(strlit "arr")hp/\Ya en(strlit "acct_out")dst/\ Yrp en hp 4 lo hi/\YgGO s en/\ evaluate(YgGQ,en)=(Some(panSem.Return out),last) /\memory t=memory last.
Proof.
intros Map Arena Ord P N D Low Fit Bound Run.
unfold decoder_body,Yh in Run;cbn[guestFn_decode_account_from_leaf body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it&v&_&It& ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err&z&_&Err& ->).
lazymatch type of Err with evaluate(_,?x)=_=>set(start:=x)in*end.
destruct(YagL 20(strlit "it")(strlit "rlp_decode_fully") [Var Local(strlit "p");Var Local(strlit "n")]account_tail start z out(proj1 Map)Err)as(args&pc&ls&sh&value&parsed&Args&Look&Parse&Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as<-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
pose proof(YgGP parsed_entry parsed(strlit "rlp_decode_fully")_ _ _ _ _ decoder_digest_full Look(proj1 Map)Parse)as FixedAtParse.
assert(Was:QtU.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(YaHR _ _ _ _ Look s parsed_entry parsed hp fp sp value Was Parse)as(Mp&_&Hp&_).
destruct(YaAq ptr rem value(YaAp ptr rem pc ls sh(dec_clock start)parsed value Map Look Parse)ltac:(pose proof(w2n_lt hp);lia))as(tag&data&size& -> &Lower&End).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord size;ValWord rem]) (set_locals(locals start)parsed))in Tail.
destruct(after_mpt_guard _ _ _ before z out(proj1 Mp)Tail)as(_&ToSlices).
destruct(Ybd _ _ _ _ _ _ _ _ ToSlices)as(vs&b&l&rt&rv&sliced&q&A&Lookup&Slice&Next& ->).
cbn[extra.OPT_MMAP eval before set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A.
change(Some[ValWord data;ValWord size]=Some vs)in A;injection A as<-.
change(code before)with(code parsed)in Lookup;rewrite(proj1 Mp)in Lookup.
assert(LookupSlice:lookup_code Yi(strlit "rlp_list_to_slices")[ValWord data;ValWord size]=Some(Yh guestFn_rlp_list_to_slices, (FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size),Comb[One;One]))).
{ unfold lookup_code;rewrite slices_entry.
match goal with|- (if ?test then _ else _)=_=>assert(Check:test=true)by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);rewrite Check;reflexivity end. }
rewrite LookupSlice in Lookup;injection Lookup as<- <- <-.
lazymatch type of Slice with evaluate(_,?x)=_=>set(entry:=x)in*end.
pose proof(YgGP entry sliced(strlit "rlp_list_to_slices")_ _ _ _ _ decoder_digest_slices LookupSlice(proj1 Mp)Slice)as FixedAtSlice.
assert(Ptr:Ya entry(strlit "p")data).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "p")=Some(ValWord data)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:Ya entry(strlit "len")size).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "len")=Some(ValWord size)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Ycmi entry sliced hp fp sp data size rv Mp Hp Ord Ptr Len ltac:(lia)Slice)as(count& -> &Descs).
destruct(YbBo entry sliced hp fp sp _ Mp Hp Ord Slice)as(other&Eq&_&Frame).
injection Eq as<-.
set(after:=set_var(strlit "sl")(panSem.RStruct[ValWord hp;ValWord count])(set_locals(locals before)sliced))in Next.
pose proof(YI _ _ _ _ Slice Mp)as(Mc&Md).
destruct(after_mpt_guard _ _ _ after q out Mc Next)as(Four&Local).
cbn[eval after set_var set_locals locals]in Four;rewrite FLOOKUP_UPDATE in Four.
change(Some(ValWord(if negb(bool_decide(count=n2w 4))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Four.
destruct(bool_decide(count=n2w 4))eqn:Count;[apply bool_decide_spec in Count;subst count|discriminate Four].
destruct Frame as(Span&Ptr' &Ord' &_&_).
destruct(returned_decl _ _ _ _ _ _ _ Local)as(arr&finish&V&Fields& ->).
cbn[eval after set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord hp)=Some arr)in V;injection V as<-.
lazymatch type of Fields with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(A:Ya en(strlit "arr")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Dst:Ya en(strlit "acct_out")dst)by(unfold en,after,before,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
exists en,finish,(Yac hp(n2w(4*16)));split;[exact(conj Mc Md)|split; [exact Ptr'|split;[exact Ord'|split;[exact Span|split;[exact A|split;[exact Dst|split;[|split;[|exact(conj Fields eq_refl)]]]]]]]].
- intros j In;destruct(Descs j In)as(p&n&Cell&At&Nz&Fits).
exists p,n;split;[exact Cell|split;[lia|split;[exact Nz|lia]]].
- intros key In.
exact(eq_trans(FixedAtSlice key In)(FixedAtParse key In)).
Qed.
End QbTn.
Module QbTo.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbTn QaWT QyP QtU QU7 QU QQ QaN Qaa Qax QN QT Qar QC8 QbTm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation arr_key:=(strlit "arr").
Local Abbreviation out_key:=(strlit "acct_out").
Definition YgGS(name:mlstring)i tail:prog 64:=DecCall name(Comb[One;One;One;One])(strlit "rlp_item")(YcmW arr_key i)tail.
Definition YgGT:prog 64:=match YgGQ with DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ p))=>p|_=>Skip end.
Definition YgGU:prog 64:=match YgGT with DecCall _ _ _ _ p=>p|_=>Skip end.
Local Example account_code_hash_field:YgGT=YgGS(strlit "f3")3 YgGU.
Proof. reflexivity. Qed.
Local Example account_first_fields:YgGQ=YgGS(strlit "f0")0(YgGS(strlit "f1")1(YgGS(strlit "f2")2 YgGT)).
Proof. reflexivity. Qed.
Local Lemma YgGV {F}(s t:state 64 F)arr count lo hi fence:YSq s t fence ->w2n arr+16*count<=fence ->fence<dimword 64 ->Yrp s arr count lo hi ->Yrp t arr count lo hi.
Proof.
intros(_&_&Keep)Bound Room Rows j J;destruct(Rows j J)as(p&n&Cells&Fit).
exists p,n;split;[|exact Fit];unfold descriptor in*.
rewrite !Keep;[exact Cells| |].
- rewrite(proj2(YAm arr j 8)),Yq by lia;lia.
- rewrite(proj1(YAm arr j 8)),Yq by lia;lia.
Qed.
Local Lemma YgGW {F}(s t:state 64 F)name index tail hp fp sp arr dst lo hi out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s arr_key arr ->Ya s out_key dst ->name<>arr_key ->name<>out_key ->index<4 ->w2n arr+64<=w2n hp ->hi<dimword 64 ->Yrp s arr 4 lo hi ->evaluate(YgGS name index tail,s)=(Some(panSem.Return out),t) ->exists(entry last:state 64 F)tag ptr size total,Ya entry arr_key arr/\Ya entry out_key dst/\mapped entry/\ YaH entry hp fp sp/\Yrp entry arr 4 lo hi/\ FLOOKUP(locals entry)name=Some(panSem.RStruct[ValWord tag;ValWord ptr;ValWord size;ValWord total]) /\ lo<=w2n ptr/\w2n ptr+w2n size<=hi/\YgGO s entry/\ (forall key,key<>name ->FLOOKUP(locals entry)key=FLOOKUP(locals s)key) /\ evaluate(tail,entry)=(Some(panSem.Return out),last) /\memory t=memory last.
Proof.
intros Map Arena Ord A D AN DN Index Span Ceiling Rows Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&v&mid&last&Args&Look&Exec&Next& ->).
destruct(YcmY s mid arr_key arr index 4 lo hi vs b ls sh v Map A Rows Index Ceiling Args Look Exec)as(tag&ptr&size&total&Result&Min&Max).
rewrite(proj1 Map)in Look.
set(en:=set_locals ls(dec_clock s))in Exec.
pose proof(YgGP en mid(strlit "rlp_item")_ _ _ _ _ decoder_digest_item Look(proj1 Map)Exec)as Fixed.
assert(Pre:QtU.framed s en hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(Y0d _ _ _ _ Look s en mid hp fp sp v Pre Exec)as(M&_&P&Below&_).
set(entry:=set_var name v(set_locals(locals s)mid))in*.
assert(Ar:Ya entry arr_key arr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=arr_key));congruence).
assert(Dst:Ya entry out_key dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=out_key));congruence).
assert(Value:FLOOKUP(locals entry)name=Some(panSem.RStruct[ValWord tag;ValWord ptr;ValWord size;ValWord total]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Result;destruct(decide(name=name));[reflexivity|contradiction]).
assert(Keep:Yrp entry arr 4 lo hi).
{ apply(YgGV s entry arr 4 lo hi(w2n fp));[exact Below| |apply w2n_lt|exact Rows].
destruct Ord as(_&Up&Low&_);lia. }
exists entry,last,tag,ptr,size,total;split;[exact Ar|split;[exact Dst|split;[exact M|split;[exact P|split;[exact Keep|split;[exact Value|split;[exact Min|split;[exact Max|split;[exact Fixed|split;[|exact(conj Next eq_refl)]]]]]]]]]].
intros key Other;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=key));congruence.
Qed.
Theorem YgGX {F}(s t:state 64 F)hp fp sp ptr rem dst lo hi out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->Ya s out_key dst ->lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->evaluate(decoder_body,s)=(Some(panSem.Return out),t) ->exists(entry fin:state 64 F)tag root size total ct code_ptr code_size code_total,mapped entry/\Ya entry out_key dst/\ FLOOKUP(locals entry)(strlit "f2")=Some(panSem.RStruct[ValWord tag;ValWord root;ValWord size;ValWord total]) /\ FLOOKUP(locals entry)(strlit "f3")=Some(panSem.RStruct[ValWord ct;ValWord code_ptr;ValWord code_size;ValWord code_total]) /\ lo<=w2n root/\w2n root+w2n size<=hi/\YgGO s entry/\ evaluate(YgGU,entry)=(Some(panSem.Return out),fin) /\memory t=memory fin.
Proof.
intros M Arena Order P N D Low Fit Bound Run.
destruct(YgGR s t hp fp sp ptr rem dst lo hi out M Arena Order P N D Low Fit Bound Run)as(en&last&next&Me&Pe&Oe&Span&Arr&Dst&Rows&Fixed&Body&End).
assert(Ceiling:hi<dimword 64)by(pose proof(w2n_lt hp);lia).
rewrite account_first_fields in Body.
destruct(YgGW en last(strlit "f0")0 _ next fp sp hp dst lo hi out Me Pe Oe Arr Dst ltac:(discriminate)ltac:(discriminate)ltac:(lia)Span Ceiling Rows Body)as(u&z&_&_&_&_&Au&Du&Mu&Pu&Ru&_&_&_&Fixed0&_&V&E).
destruct(YgGW u z(strlit "f1")1 _ next fp sp hp dst lo hi out Mu Pu Oe Au Du ltac:(discriminate)ltac:(discriminate)ltac:(lia)Span Ceiling Ru V)as(x&y&_&_&_&_&Ax&Dx&Mx&Px&Rx&_&_&_&Fixed1&_&W&J).
destruct(YgGW x y(strlit "f2")2 _ next fp sp hp dst lo hi out Mx Px Oe Ax Dx ltac:(discriminate)ltac:(discriminate)ltac:(lia)Span Ceiling Rx W)as(k&p&tag&root&size&total&Ak&Dk&Mk&Pk&Rk&Field&Min&Max&Fixed2&_&Continue&Km).
rewrite account_code_hash_field in Continue.
destruct(YgGW k p(strlit "f3")3 _ next fp sp hp dst lo hi out Mk Pk Oe Ak Dk ltac:(discriminate)ltac:(discriminate)ltac:(lia)Span Ceiling Rk Continue)as(entry&fin&ct&payload&len&bytes&_&A&Map&_&_&Code&_&_&Fixed3&Other&Return&Done).
exists entry,fin,tag,root,size,total,ct,payload,len,bytes;split;[exact Map|split;[exact A|split;[rewrite Other by discriminate;exact Field|split;[exact Code|split;[exact Min|split;[exact Max|split;[|split;[exact Return|congruence]]]]]]]].
intros key In.
exact(eq_trans(Fixed3 key In)(eq_trans(Fixed2 key In) (eq_trans(Fixed1 key In)(eq_trans(Fixed0 key In)(Fixed key In))))).
Qed.
End QbTo.
Module QbTp.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QC8 QaMx QZH Qsg QaK QaO QZ QaZ QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgGY off field absent fail:prog 64:=let bytes:=RField 2(Var Local field)in If(Cmp Equal bytes(Const(n2w 0))) (Store(YcOt off)(Var Global absent)) (Seq(If(Cmp NotEqual bytes(Const(n2w 32))) (Call(Some(None,None))(strlit "mpt_fail")[Const(n2w fail)])Skip) (Store(YcOt off)(RField 1(Var Local field)))).
Lemma YgGZ {F}(s t:state 64 F)off field absent fail dst tag ptr size total default:code s=Yi ->Ya s YLR dst ->FLOOKUP(locals s)field=Some(panSem.RStruct[ValWord tag;ValWord ptr;ValWord size;ValWord total]) ->FLOOKUP(globals s)absent=Some(ValWord default) ->evaluate(YgGY off field absent fail,s)=(None,t) ->exists key, (key=default/\size=n2w 0 \/key=ptr/\size=n2w 32) /\Yl t dst off=panSem.Word key/\ globals t=globals s/\locals t=locals s/\ forall a,a<>(dst+n2w off)%w ->memory t a=memory s a.
Proof.
intros C D Field Absent Run.
assert(E:forall e key,eval s e=Some(ValWord key) ->evaluate(Store(YcOt off)e,s)=(None,t) ->Yl t dst off=panSem.Word key/\globals t=globals s/\locals t=locals s/\ forall a,a<>(dst+n2w off)%w ->memory t a=memory s a).
{ intros e key V StoreRun.
destruct(YbT _ _ _ _ _ _(YcPA s dst off D)V StoreRun)as(_&Cell&Other).
destruct(Ybr _ _ _ _ StoreRun)as(L&G).
exact(conj Cell(conj G(conj L Other))). }
unfold YgGY in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Field in Run.
change((if negb(bool_decide((if bool_decide(size=n2w 0)then n2w 1 else n2w 0)=n2w 0:>word 64))then evaluate(Store(YcOt off)(Var Global absent),s)else evaluate(Seq(If(Cmp NotEqual(RField 2(Var Local field))(Const(n2w 32))) (Call(Some(None,None))(strlit "mpt_fail")[Const(n2w fail)])Skip) (Store(YcOt off)(RField 1(Var Local field))),s))=(None,t))in Run.
destruct(bool_decide(size=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in Run;cbn[negb]in Run.
exists default;split;[left;auto|exact(E(Var Global absent)default Absent Run)].
- rewrite(proj2(bool_decide_spec _)eq_refl)in Run;cbn[negb]in Run.
destruct(Ya5 _ _ _ _ Run)as(u&Guard&StoreRun).
pose proof(YIy _ _ _ _ C Guard)as Same;subst u.
assert(Size:size=n2w 32).
{ rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Field in Guard.
destruct(bool_decide(size=n2w 32))eqn:X;[apply bool_decide_spec in X;exact X|exfalso].
change((if negb(bool_decide((if negb(bool_decide(size=n2w 32))then n2w 1 else n2w 0)=n2w 0:>word 64))then evaluate(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w fail)],s)else evaluate(Skip,s))=(None,s))in Guard.
rewrite X in Guard;cbn[negb]in Guard.
exact(Y5S _ _ _ _ C Guard Logic.I). }
exists ptr;split;[right;auto|].
apply(E(RField 1(Var Local field)));[cbn[eval];rewrite Field;reflexivity|exact StoreRun].
Qed.
End QbTp.
Module QbTq.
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
Import QbTo QbTp QAl QC8 Qag Qji QaM Qab QaB QZ QQ QJ Qaf QU QHh QT QN Qa7 Qar.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Definition YgGa:prog 64:=Seq(YgGY 40(strlit "f2")(strlit "empty_trie_root")23) (Seq(YgGY 48(strlit "f3")(strlit "empty_code_hash")24) (panLang.Return(Const(n2w 0)))).
Definition YgGb(p:prog 64):bool:=match p with|Seq(If(Cmp Equal(RField 2(Var Local key))(Const w))_ _)_=>bool_decide(key=strlit "f2")&&bool_decide(w=n2w 0) |_=>false end.
Definition YgGc:=map strlit["acct_out";"f2";"f3"].
Local Example root_digest_path:prefix_target YgGb YgGc YgGU=Some YgGa.
Proof. vm_compute;reflexivity. Qed.
Definition YgGd f:=bool_decide(f=strlit "mpt_fail" \/f=strlit "memzero").
Local Example digest_tail_constants:forallb(fun k=>forallb(Qag.entry_ok k YgGd)(functions guestAst) &&keeps_key k YgGd YgGU)YBY=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YgGe {F}(s t:state 64 F)dst tag root size total ct ptr len bytes empty code_empty out:code s=Yi ->Ya s YLR dst ->FLOOKUP(locals s)(strlit "f2")=Some(panSem.RStruct[ValWord tag;ValWord root;ValWord size;ValWord total]) ->FLOOKUP(locals s)(strlit "f3")=Some(panSem.RStruct[ValWord ct;ValWord ptr;ValWord len;ValWord bytes]) ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_empty) ->evaluate(YgGU,s)=(Some(panSem.Return out),t) ->exists key,Yl t dst 40=panSem.Word key/\(key=empty \/key=root/\size=n2w 32).
Proof.
intros C D F2 F3 Root Code Run.
destruct(Yhh _ _ _ _ root_digest_path _ _ _ _ _(reached_root YgGU s)Run)as(u&last&Path&At&Slots&Tail).
destruct(Ykq _ _ _ _ _ Path _ _ Tail)as(exit&Whole&Same).
rewrite Run in Whole;injection Whole as<-.
pose proof(f_equal(@memory _ _)Same:memory t=memory last)as Mem.
assert(Keep:forall k,List.In k YBY ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In.
pose proof((proj1(forallb_forall _ _))digest_tail_constants k In)as Q.
apply Bool.andb_true_iff in Q as(Closed&Rule).
exact(proj2(Yaf _ _ Closed _ _ _ _ C Rule At)). }
assert(Ru:FLOOKUP(globals u)(strlit "empty_trie_root")=Some(ValWord empty))by(rewrite Keep;[exact Root|cbn;auto]).
assert(Cu:FLOOKUP(globals u)(strlit "empty_code_hash")=Some(ValWord code_empty))by(rewrite Keep;[exact Code|cbn;auto]).
assert(Du:Ya u YLR dst)by(unfold Ya;rewrite Slots;[exact D|cbn;auto]).
assert(A:FLOOKUP(locals u)(strlit "f2")=Some(panSem.RStruct[ValWord tag;ValWord root;ValWord size;ValWord total]))by(rewrite Slots;[exact F2|cbn;auto]).
assert(B:FLOOKUP(locals u)(strlit "f3")=Some(panSem.RStruct[ValWord ct;ValWord ptr;ValWord len;ValWord bytes]))by(rewrite Slots;[exact F3|cbn;auto]).
unfold YgGa in Tail.
destruct(YaG(YgGY 40(strlit "f2")(strlit "empty_trie_root")23)_ _ _ _ eq_refl Tail)as(x&SetRoot&Rest).
destruct(YaG(YgGY 48(strlit "f3")(strlit "empty_code_hash")24)_ _ _ _ eq_refl Rest)as(y&SetCode&Return).
pose proof(YN _ _ C _ _ At)as CodeU.
destruct(YgGZ u x 40(strlit "f2")(strlit "empty_trie_root")23 dst tag root size total empty CodeU Du A Ru SetRoot)as(key&Choice&Value&G&L&_).
assert(CodeX:code x=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ SetRoot)CodeU).
assert(Dx:Ya x YLR dst)by(unfold Ya;now rewrite L).
destruct(YgGZ x y 48(strlit "f3")(strlit "empty_code_hash")24 dst ct ptr len bytes code_empty CodeX Dx ltac:(now rewrite L)ltac:(now rewrite G)SetCode)as(_&_&_&_&_&Frame).
pose proof(f_equal(@memory _ _) (YbW5 _ _ _ _ Return):memory last=memory y)as Kept.
exists key;split.
- unfold Yl in*;rewrite Mem,Kept,Frame;[exact Value|].
intro Eq;apply(proj1(YdI dst 40 48 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate.
- destruct Choice as[(-> &_)|(Eq&Sz)];[left;reflexivity|right;exact(conj Eq Sz)].
Qed.
Theorem YgGf {F}(s t:state 64 F)hp fp sp ptr rem dst lo hi empty code_empty out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->Ya s YLR dst ->lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_empty) ->evaluate(decoder_body,s)=(Some(panSem.Return out),t) ->exists key,Yl t dst 40=panSem.Word key/\(key=empty \/lo<=w2n key/\w2n key+32<=hi).
Proof.
intros M Arena Ordered P N D Low Fit Bound Empty CodeEmpty Run.
destruct(YgGX s t hp fp sp ptr rem dst lo hi out M Arena Ordered P N D Low Fit Bound Run)as(entry&last&tag&root&size&total&ct&payload&len&bytes&Map&Dst&F2&F3&Min&Max&Fixed&Tail&Mem).
assert(A:FLOOKUP(globals entry)(strlit "empty_trie_root")=Some(ValWord empty))by(rewrite Fixed;[exact Empty|cbn;auto]).
assert(B:FLOOKUP(globals entry)(strlit "empty_code_hash")=Some(ValWord code_empty))by(rewrite Fixed;[exact CodeEmpty|cbn;auto]).
destruct(YgGe entry last dst tag root size total ct payload len bytes empty code_empty out(proj1 Map)Dst F2 F3 A B Tail)as(key&Cell&Choice).
exists key;split.
- unfold Yl;rewrite Mem;exact Cell.
- destruct Choice as[IsEmpty|(-> &Sz)];[left;exact IsEmpty|right].
rewrite Sz in Max;change(w2n(n2w 32:word 64))with 32 in Max.
exact(conj Min Max).
Qed.
End QbTq.
Module QbTr.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaVX QaVY QbTq QAl QHh Qag Ql1 Qab QQ Qar Qad QZ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgGg:=YBY++map strlit["frame_mem_ptr";"scratch_ptr"].
Definition YgGh:=Eval vm_compute in grow_preparation 18[strlit "ws_get_account_optional"].
Definition YgGi f:=existsb(fun k=>bool_decide(f=k))YgGh.
Definition YgGj:=Eval vm_compute in grow_preparation 16[strlit "ws_account_leaf"].
Definition YgGk f:=existsb(fun k=>bool_decide(f=k))YgGj.
Local Example leaf_keeps_keys:forallb(fun k=>forallb(Qag.entry_ok k YgGk)(functions guestAst) &&keeps_key k YgGk YbW1)YgGg=true.
Proof. vm_compute;reflexivity. Qed.
Local Example optional_keeps_roots:forallb(fun k=>forallb(Qag.entry_ok k YgGi)(functions guestAst) &&keeps_key k YgGi YD8)YBY=true.
Proof. vm_compute;reflexivity. Qed.
Definition YgGl {F}(s:state 64 F)lo hi:Prop:=forall en out present ptr len,Yj en=Yj s ->evaluate(YbW1,en)=(Some(panSem.Return(Y0Z present ptr len)),out) ->present<>n2w 0 ->lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Theorem YgGm {F}(s t:state 64 F)hp fp sp lo hi empty code_hash out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->hi<=w2n hp ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->YgGl s lo hi ->evaluate(Y8Y,s)=(Some(panSem.Return out),t) ->exists root,out=ValWord root/\(root=empty \/lo<=w2n root/\w2n root+32<=hi).
Proof.
intros M Arena Ordered Limit Empty CodeHash Span Run;pose proof(proj1 M)as C.
destruct(YcjS s t out C Run)as(opt&optdone&account&OptFrame&OptRun&_&Choice).
pose proof(f_equal(@code _ _)OptFrame:code opt=code s)as Oc.
pose proof(f_equal(@globals _ _)OptFrame:globals opt=globals s)as Og.
assert(Co:code opt=Yi)by congruence.
destruct Choice as[(_&NoAccount)| (HasAccount&root& -> &Cell)].
- pose proof((proj1(forallb_forall _ _))optional_keeps_roots(strlit "empty_trie_root") (or_introl eq_refl))as Q.
apply Bool.andb_true_iff in Q as(Closed&Rule).
pose proof(Yao _ _ Closed(YD8,opt)Co Rule _ _ OptRun)as G.
change(FLOOKUP(globals optdone)(strlit "empty_trie_root")=FLOOKUP(globals opt)(strlit "empty_trie_root"))in G.
rewrite Og,Empty in G;rewrite G in NoAccount;injection NoAccount as<-.
exists empty;exact(conj eq_refl(or_introl eq_refl)).
- destruct(YcjX opt optdone(ValWord account)Co OptRun)as(leaf&leafdone&present&ptr&len&Start&LeafRun& [(_&E&_)|(Present&cut&last&Leaf&Cut&Call&CutMem)]).
{ injection E as E;contradiction. }
assert(Frame:Yj leaf=Yj s)by exact(eq_trans Start OptFrame).
pose proof(f_equal(@code _ _)Frame:code leaf=code s)as Lc.
pose proof(f_equal(@globals _ _)Frame:globals leaf=globals s)as Lg.
pose proof(f_equal(@memaddrs _ _)Frame:memaddrs leaf=memaddrs s)as Ld.
pose proof(f_equal(@globals _ _)Cut:globals cut=globals leafdone)as CutG.
pose proof(f_equal(@memaddrs _ _)Cut:memaddrs cut=memaddrs leafdone)as CutD.
pose proof(f_equal(@code _ _)Cut:code cut=code leafdone)as CutC.
assert(Cl:code leaf=Yi)by congruence.
assert(Cu:code cut=Yi)by exact(eq_trans CutC(eq_trans(evaluate_code_invariant _ _ _ _ LeafRun)Cl)).
destruct(YcjY cut last present ptr len(ValWord account)Cu Leaf Call)as(dec&fin&dst&value&Addr&Heap&G&_&DecC&Domain&Room&Cap&P&N&Dst&Decode&End).
injection Addr as<-.
destruct(Span leaf leafdone present ptr len Frame LeafRun Present)as(Low&Fit).
assert(Keys:forall k,List.In k YgGg ->FLOOKUP(globals cut)k=FLOOKUP(globals s)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))leaf_keeps_keys k In)as Q.
apply Bool.andb_true_iff in Q as(Closed&Rule).
rewrite CutG,<-Lg.
exact(Yao _ _ Closed(YbW1,leaf)Cl Rule _ _ LeafRun). }
assert(Hp:FLOOKUP(globals cut)(strlit "heap_ptr")=Some(ValWord hp)).
{ rewrite CutG.
exact(YbW7 leaf leafdone hp _ Cl ltac:(rewrite Lg;exact(proj1 Arena))LeafRun). }
rewrite Hp in Heap;injection Heap as<-.
assert(Fp:FLOOKUP(globals cut)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto));exact(proj1(proj2 Arena))).
assert(Sp:FLOOKUP(globals cut)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite(Keys(strlit "scratch_ptr")ltac:(cbn;auto));exact(proj2(proj2 Arena))).
set(next:=Yac hp(n2w 56))in*.
assert(Dir:YaH dec next fp sp)by(unfold YaH;rewrite G,!FLOOKUP_UPDATE;exact(conj eq_refl(conj Fp Sp))).
assert(Next:YbD next fp sp).
{ destruct Ordered as(At&Top&Bottom&Ord&EndSp&Ah&Af&As).
specialize(Room Top);change(w2n Yy)with scratchStart in Cap.
unfold YbD;repeat split;try assumption;try lia;unfold next,Yac;apply aligned_align. }
assert(Within:hi<=w2n next).
{ specialize(Room(proj1(proj2 Ordered)));lia. }
assert(MapDec:mapped dec).
{ split;[exact DecC|];rewrite Domain,CutD,(proj1(evaluate_invariants _ _ _ _ LeafRun)),Ld;exact(proj2 M). }
assert(E:FLOOKUP(globals dec)(strlit "empty_trie_root")=Some(ValWord empty))by(rewrite G,FLOOKUP_UPDATE,Keys by(cbn;auto);exact Empty).
assert(H:FLOOKUP(globals dec)(strlit "empty_code_hash")=Some(ValWord code_hash))by(rewrite G,FLOOKUP_UPDATE,Keys by(cbn;auto);exact CodeHash).
destruct(YgGf dec fin next fp sp ptr len hp lo hi empty code_hash value MapDec Dir Next P N Dst Low Fit Within E H Decode)as(key&Word&Range).
unfold Yl in Cell,Word;rewrite CutMem,End,Word in Cell;injection Cell as<-.
exists key;exact(conj eq_refl Range).
Qed.
End QbTr.
Module QbTs.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaQ QAr QJ Qaf QaM Qab QHh QN QT QU QaB QaA QuI Qdd QbX Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgGn:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ws");Const(n2w 24)]).
Definition YgGo:=[YgGn;Var Local(strlit "h")].
Definition YgGp:prog 64:=DecCall(strlit "r")(Comb[One;One;One]) (strlit "trie_lookup")YgGo YbVz.
Definition YgGq(p:prog 64):bool:=match p with DecCall _ _ name _ _=>bool_decide(name=strlit "trie_lookup")|_=>false end.
Local Example account_lookup_path:prefix_target YgGq[]YbW1=Some YgGp.
Proof. vm_compute;reflexivity. Qed.
Local Example account_lookup_decl:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)], (Yh guestFn_trie_lookup,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem YgGr {F}(s t:state 64 F)out:code s=Yi ->evaluate(YbW1,s)=(Some(panSem.Return out),t) ->exists caller entry final ws root key,reached YbW1 s YgGp caller/\ FLOOKUP(globals caller)(strlit "ws")=Some(ValWord ws) /\ memory caller(ws+n2w 24)%w=panSem.Word root/\ code entry=Yi/\ reached YbW1 s(Yh guestFn_trie_lookup)entry/\ Ya entry(strlit "root")root/\Ya entry(strlit "key_hash32")key/\ evaluate(Yh guestFn_trie_lookup,entry)=(Some(panSem.Return out),final) /\ caller_path YgGq YgGp caller YbW1 s/\ Yj entry=Yj caller.
Proof.
intros C Run.
destruct(Yhh _ _ _ _ account_lookup_path _ _ _ _ _(reached_root _ s)Run)as(caller&last&Path&Site&_&Eval).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Site Eval)as(vs&body&ls&shape&val&z&ret&Args&Lookup&At&Read&_&Tail).
change(extra.OPT_MMAP(eval caller)YgGo=Some vs)in Args.
cbn[YgGo extra.OPT_MMAP]in Args.
destruct(eval caller YgGn)as[root_value|]eqn:R;[|discriminate Args].
destruct(eval caller(Var Local(strlit "h")))as[key_value|]in Args;[|discriminate Args].
destruct(YgT _ _ _ R)as(root& ->);injection Args as<-.
rewrite(YN _ _ C _ _ Site)in Lookup.
unfold lookup_code in Lookup;rewrite account_lookup_decl in Lookup.
destruct(_&&_)%bool eqn:Shapes in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
apply Bool.andb_true_iff in Shapes as[_ Shapes];apply bool_decide_spec in Shapes.
assert(KeyShape:shape_of key_value=One).
{ inversion Shapes as[|a b xs ys _ Good];subst.
inversion Good as[|c d cs ds K _];symmetry;exact K. }
destruct(YfI key_value KeyShape)as(key& ->).
destruct(Yb5n _ _ _ R)as(address&A&_&Root).
cbn[eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(globals caller)(strlit "ws"))as[[[ws]| |]|]eqn:Ws in A;try discriminate A.
change(Some(ValWord(ws+(n2w 24+n2w 0))%w)=Some(ValWord address))in A.
rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(exit_entry:=st)in*end.
unfold YbVz in Tail.
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q exit_entry ret out eq_refl Tail)as(released&Release&End)end.
destruct(YbP _ _ _ _ _ Release I)as(_&_&_&_&_&last_release&_&_&_&_& ->).
unfold loc in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End.
assert(Binding:FLOOKUP(locals exit_entry)(strlit "r")=Some val)by(unfold exit_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[set_locals locals]in End;rewrite Binding in End.
destruct(_<=?_)in End;[injection End as Value _;subst val|discriminate End].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in*end.
exists caller,entry,z,ws,root,key;repeat split;try assumption;try reflexivity.
exact(YN _ _ C _ _ At).
Qed.
End QbTs.
Module QbTt.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbTg QbTs QHh QaXA QbTl QAr QaQ QaWc QaWd QgL QyY Qbl QcA Qab QbTr QcB Qan QaS QQ QT Qae Qaa Qad.
Open Scope N_scope.
Local Example account_leaf_uses_hash_prefix:before_mark YgGq YbW1=YgFU.
Proof. reflexivity. Qed.
Local Lemma YgGs(bound:word 64)floor kinds live:YjO(w2n bound)live kinds ->YEj 0 floor kinds live ->forall a,YgGM kinds live a ->floor<=w2n a.
Proof.
intros Layout Sep.
assert(Above:forall node,live node ->floor<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|Good];[|exact Good].
destruct(kinds node);cbn[Yc6]in Bad;lia. }
assert(Offset:forall node off,live node ->off+8<=Yc6(kinds node) ->floor<=w2n(node+n2w off)%w).
{ intros node off In Fit;pose proof(Above node In);pose proof(proj1 Layout node In).
rewrite Yq by(pose proof(w2n_lt bound);lia);lia. }
intros a[Shape|Value].
- change(Y4A kinds live a)in Shape.
destruct Shape as(node&In& [->|Other]);[exact(Above node In)|].
destruct(kinds node)eqn:Kind in Other;try contradiction.
+subst a;apply Offset;[exact In|now rewrite Kind].
+destruct Other as(i&Small& ->);unfold slot_address.
apply Offset;[exact In|rewrite Kind;cbn[Yc6];lia].
- change(YceL kinds live a)in Value.
destruct Value as(node&off&In&At& [->| ->]);apply Offset;[exact In| |exact In|];destruct(kinds node);cbn[YU3 Yc6]in*;try discriminate At;injection At as<-;lia.
Qed.
Theorem YgGt {F}(s:state 64 F)hp ws nib lo hi:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s YcZ YcY YG ->Y6d s ws lo hi ->w2n YG<=w2n ws ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->YgGl s lo hi.
Proof.
intros M Heap Limit Scratch Forest WsLow Nib NibLow en out present ptr len Frame Run Hit.
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as MemEn.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as GlobEn.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
destruct(YgGr en out _(proj1 Me)Run)as(caller&entry&final&found_ws&root&key&At&Found&AtRoot&Code&Visit&R&K&Lookup&Prefix&EntryFrame).
destruct(YfS _ _ _ _ _ Prefix)as(mid&Before&Data).
rewrite account_leaf_uses_hash_prefix in Before.
assert(HeapEn:Yn en hp)by(unfold Yn;now rewrite GlobEn).
assert(ScratchEn:Yb5 en YcZ YcY YG)by(unfold Yb5;now rewrite GlobEn).
assert(ForestEn:Y6d en ws lo hi).
{ unfold Y6d,Ykp;rewrite MemEn,GlobEn;exact Forest. }
destruct(YgFY en mid hp Me HeapEn Limit ScratchEn Before)as(HeapMid& (Lower&LimitMid) &Keep).
pose proof(f_equal fst Data:memory mid=memory caller)as Mem.
pose proof(f_equal snd Data:globals mid=globals caller)as Globals.
assert(Funded:YaJ(w2n hp)(globals caller)).
{ rewrite<-Globals;exists(Yac hp(n2w 32));split;[exact HeapMid|lia]. }
pose proof(YgFb en mid(strlit "ws")(or_introl eq_refl)(proj1 Me)Before)as Key.
pose proof(YcoO en caller ws hp lo hi ForestEn HeapEn Funded ltac:(now rewrite<-Globals) (fun a A B=>eq_trans(eq_sym(f_equal(fun m=>m a)Mem))(Keep a ltac:(lia)B)))as Published.
destruct Published as(bound&kinds&live&child&World&Root&_& (Blocks&Graph&Values) &Sep&Live).
assert(found_ws=ws)by(rewrite World in Found;now injection Found);subst found_ws.
assert(root=child)by(rewrite Root in AtRoot;now injection AtRoot);subst root.
pose proof(f_equal(@memory _ _)EntryFrame:memory entry=memory caller)as EntryMem.
pose proof(f_equal(@globals _ _)EntryFrame:globals entry=globals caller)as EntryGlob.
pose proof(YgFb en mid(strlit "mpt_nib_scratch")(or_intror eq_refl)(proj1 Me)Before)as Shift.
assert(NibEntry:FLOOKUP(globals entry)(strlit "mpt_nib_scratch")=Some(ValWord nib))by(rewrite EntryGlob,<-Globals,Shift,GlobEn;exact Nib).
assert(Fits:w2n nib+64<=dimword 64)by(pose proof(w2n_lt ws);lia).
assert(Apart:forall a,YgGM kinds live a ->w2n a+8<=w2n nib \/w2n nib+64<=w2n a).
{ intros a A;right;pose proof(YgGs bound(w2n ws+40)kinds live Blocks Sep a A);lia. }
apply(proj2(YgGN entry final kinds live child key nib lo hi present ptr len Code ltac:(now rewrite EntryMem)ltac:(now rewrite EntryMem)Live R K NibEntry Fits Apart Lookup Hit)).
Qed.
End QbTt.
Module QbTu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import alignment.
Import Qbf QaB Qr8 QZ QT QU Qjy FirstDirectRows QQ Qek QKu QaNX QbFa QJ Qaj Qann QN Qau Qat SiteTracker Qae Qa9 Qar QayU QayY Qad Qcr.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma cache_transfer {F}(x y:state 64 F)hp ws item:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YbY x hp ws item ->YbY y hp ws item.
Proof.
intros E D B(Binding& (Domain&WordAt) &Size&Older&Ready).
pose proof(f_equal fst E)as Mm;pose proof(f_equal snd E)as Gg;cbn in Mm,Gg.
split;[rewrite Gg;exact Binding|split].
- split;[rewrite D;exact Domain|unfold Yl in*;rewrite Mm;exact WordAt].
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ygu x y hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)Width eq_refl D B _).
intros b len a _ _;rewrite Mm;reflexivity.
Qed.
Lemma ws_slot_eval {F}(e:state 64 F)hp ws item:YbY e hp ws item ->eval e(panLang.Load One(Op asm.Add[Var Global(strlit "ws");panLang.Const(n2w 32)]))=Some(ValWord(Yo item)).
Proof.
intros(Binding& (Domain&WordAt) &_).
cbn. rewrite Binding. cbn.
assert(Z:(n2w 32+n2w 0)%w=(n2w 32:word 64))by(vm_compute;reflexivity). rewrite Z.
unfold Yl in WordAt. destruct(classical_dec _)as[_|No];[rewrite WordAt;reflexivity|exfalso;exact(No Domain)].
Qed.
Example trie_tables:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)) /\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)) /\ arithmetic_reader 8(strlit "htab_get")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.
  Local Lemma seq_child_cases {F} a b(u:state 64 F)q x:lchild(Seq a b)u q x ->(q=a/\x=u) \/(q=b/\evaluate(a,u)=(None,x)).
Proof. intros St;inversion St;subst;[left|right];split;auto. Qed.
Lemma dec_child {F} k sh ex q(s:state 64 F)r t:lchild(Dec k sh ex q)s r t ->r=q/\exists val,eval s ex=Some val/\t=set_var k val s.
Proof. intros St;inversion St;subst;split;[reflexivity|];eexists;split;[eassumption|reflexivity]. Qed.
Ltac bad_name H:=exfalso;first[discriminate H|(vm_compute in H;discriminate H)].
  Definition YgGu {F}(e t:state 64 F)(hp ws:word 64)(owns:word 64->N->Prop):=exists stop item',Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\YbY t stop ws item' /\ Yau owns item' /\forall b len a,owns b len ->YD b len a ->memory t a=memory e a.
Lemma YgGv {F}(e x y:state 64 F)hp ws owns:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YgGu e x hp ws owns ->YgGu e y hp ws owns.
Proof.
intros E D B(stop&it&P&S&C&A&K).
pose proof(f_equal fst E)as Mm;pose proof(f_equal snd E)as Gg;cbn in Mm,Gg.
exists stop,it;split;[unfold Yn in*;rewrite Gg;exact P|split;[exact S|split;[exact(cache_transfer x y stop ws it E D B C)|split;[exact A|]]]].
intros b len a O W;rewrite Mm;exact(K b len a O W).
Qed.
Theorem YgGw {F}(e t:state 64 F)root hp fp sp ws item owns v:mapped e ->Ya e(strlit "root")root ->YbY e hp ws item ->YaH e hp fp sp ->YbD hp fp sp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Ycg 32(YeMj ws owns)root ->evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->YgGu e t hp ws owns.
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec&Tset&Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yh]in Run.
destruct(YdMH _ _ _ _ e t _ Run ltac:(discriminate))as(val&u&Ev&_&Run1&Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as<-.
set(e1:=set_var(strlit "t")(ValWord(Yo item))e)in*.
destruct(YdrM _ _ _ _ _ e1 u v Run1)as(b1&ls1&rt1&mv&mid&last&En1&G1&Edge1&Tail1&Eu).
destruct(FirstDirectRows.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1&Gm1&Dm1&Bm1&Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Mn1:Yx n1=Yx e)by(unfold n1,Yx;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yi)by exact Cm1.
assert(Base:YgGu e e hp ws owns).
{ exists hp,item;split;[exact(proj1 P)|split;[lia|split;[exact Cache|split;[exact Ap|intros;reflexivity]]]]. }
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(YgH(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1&_&Bu1&_).
subst t u;apply(YgGv e e);[unfold Yx in*;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Base].
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _|-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as<-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(YdrM _ _ _ _ _ n1 last v Tail1)as(b2&ls2&rt2&nv&mid2&last2&En2&G2&Edge2&Tail2&Elast).
destruct(YdG n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)as(o2&Eb2&_&_);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in*.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaH e2 hp fp sp)by(unfold YaH in*;rewrite Ge2;exact P).
assert(Cache2:YbY e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YeMV e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop&Pstop&Span&CacheM).
destruct(YfYx e2 mid2 hp fp sp nv Me2 P2 O G2)as(stop' &Pstop' &Al&_).
assert(Es:stop'=stop)by(unfold Yn in*;rewrite Pstop in Pstop';injection Pstop' as ->;reflexivity).
subst stop'.
assert(Keep2:forall b len a,owns b len ->YD b len a ->memory mid2 a=memory e a).
{ intros b len a Ob Ca;destruct(Bound b len Ob)as(B88&_&Bh);unfold YD in Ca.
rewrite(YcRZ e2 mid2 hp fp sp nv a Me2 P2 O G2 ltac:(lia)).
- change(memory mid a=memory e a);rewrite Mm1;reflexivity.
- intro Bad;subst a.
assert(W24:w2n(n2w 0+n2w 24:word 64)=24)by(vm_compute;reflexivity).
rewrite W24 in Ca;lia. }
pose proof(YI _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in*end.
assert(Cn2:code n2=Yi)by exact(proj1 Mm2).
pose proof(fun Hf=>YaG _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3&Dc&Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3&ls3&rt3&v3&z3&En3&Run3&Eu3).
destruct(YdG n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)as(ot&Eb3&Eot&Hot);subst b3.
destruct(YdG n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)as(ok&_&Eok&Hok).
destruct(YdG n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)as(ov&_&_&Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yo item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
assert(Lr0:FLOOKUP(locals n2)(strlit "root")=Some(ValWord root)).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;exact Hr. }
cbn[eval lookup_kvar]in Eot,Eok;rewrite Lt in Eot;rewrite Lr0 in Eok;injection Eot as<-;injection Eok as<-.
set(e3:=set_locals ls3(dec_clock n2))in*.
assert(Me3:mapped e3)by exact Mm2.
assert(Cache3:YbY e3 stop ws item)by exact(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM).
assert(P3:Yn e3 stop)by exact Pstop.
assert(Bound3:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop)by(intros b len Ob;destruct(Bound b len Ob)as(X1&X2&X3);repeat split;lia).
destruct(YeMk e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)as(stop3&arrays&P3' &Al3&Span3&CacheZ&ApZ&KeepZ).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(YgH(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YI _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1&_&Br1&_).
subst t u last u3.
apply(YgGv e z3);[unfold Yx in*;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|].
exists stop3,(Yd7 item arrays);split;[exact P3'|split;[lia|split;[exact CacheZ|split;[exact ApZ|]]]].
intros b len a Ob Ca;rewrite(KeepZ b len a Ob Ca);change(memory mid2 a=memory e a);exact(Keep2 b len a Ob Ca).
Qed.
  End QbTu.
Module QbTv.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbV QU Qan QcB QQ Qac QbTt QaXA QJ QN Qat QarI QbTr QbIZ Qae Qar Qad Qcr QbTu QcH Qek QayY Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem YgGx {F}(e t:state 64 F)root hp fp sp ws item(owns:word 64->N->Prop)v:mapped e ->Ya e(strlit "root")root ->YbY e hp ws item ->YaH e hp fp sp ->YbD hp fp sp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->88<=w2n root ->w2n root+32<=w2n ws ->evaluate(Ywa,e)=(Some(panSem.Return v),t) ->YgGu e t hp ws owns.
Proof.
intros M R C A O Lim Low Sep Bounds L U Run.
set(X:=fun(b:word 64)len=>owns b len \/ (b=n2w 88/\len=w2n ws+40-88)).
pose proof C as(_&_&_&Before&Ready).
assert(Apart:Yau X item).
{ intros b len c k[I|(-> & ->)]Sg;[exact(Sep b len c k I Sg)|].
left;pose proof(proj1(Ydw e hp item c k Ready Sg));change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[I|(-> & ->)];[exact(Bounds b len I)|].
pose proof(proj2(Ydw e hp item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
  assert(Query:Ycg 32(YeMj ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a(j&J& ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;right;split;reflexivity|].
unfold YD;rewrite(YoW root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod(w2n root+j)8 ltac:(discriminate));lia. }
destruct(YgGw e t root hp fp sp ws item X v M R C A O Lim Low Apart Valid Query Run)as(top&next&Ptr&Grow&Cache&Clear&Keep).
exists top,next;split;[exact Ptr|split;[exact Grow|split;[exact Cache|split]]].
- intros b len c k I;exact(Clear b len c k(or_introl I)).
- intros b len a I;exact(Keep b len a(or_introl I)).
Qed.
Theorem YgGy {F}(s cache:state 64 F)hp fp sp lo hi(ws:word 64)empty code_hash:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->hi<=w2n hp ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->YgGl s lo hi ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->reached YuV s Ywa cache ->exists key,Ya cache(strlit "root")key/\88<=w2n key/\w2n key+32<=w2n ws.
Proof.
intros M Arena Order Bound Default Hash Witness Low High EmptyLow EmptyHigh Into.
destruct(Yfg6 s cache(proj1 M)Into)as(en&last&key&Frame&Run&Root).
pose proof(f_equal(@code _ _)Frame:code en=code s)as Code.
pose proof(f_equal(@memaddrs _ _)Frame:memaddrs en=memaddrs s)as Dom.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Globals.
assert(Map:mapped en)by(split;[rewrite Code;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
assert(Ar:YaH en hp fp sp)by(unfold YaH;now rewrite Globals).
assert(W:YgGl en lo hi).
{ intros u v present ptr len Fm Eval Hit.
exact(Witness u v present ptr len(eq_trans Fm Frame)Eval Hit). }
destruct(YgGm en last hp fp sp lo hi empty code_hash(ValWord key)Map Ar Order Bound ltac:(now rewrite Globals)ltac:(now rewrite Globals)W Run)as(actual&Eq&Span).
injection Eq as<-.
exists key;split;[exact Root|destruct Span as[->|[A B]];lia].
Qed.
Theorem YgGz {F}(s e t:state 64 F)hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)v:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s YcZ YcY YG ->Y6d s ws lo hi ->w2n YG<=w2n ws ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->w2n ws<=w2n hp ->88<=w2n empty ->w2n empty+32<=w2n ws ->reached YuV s Ywa e ->YZ e ->(exists h,Yn e h/\w2n hp<=w2n h/\YbY e h ws item) ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(Ywa,e)=(Some(panSem.Return v),t) ->YgGu e t hp ws owns.
Proof.
intros M A O Layout Forest Floor Nib Room Default Hash Lo Hi Ws EL EH Into(h&f&p&Ar&Ord) (h' &P&Span&C)Sep Bounds Run.
unfold Yn in P;rewrite(proj1 Ar)in P;injection P as<-.
pose proof(YgGt s hp ws nib lo hi M(proj1 A) (proj1(proj2 O))Layout Forest Floor Nib Room)as Leaf.
destruct(YgGy s e hp fp sp lo hi ws empty code_hash M A O ltac:(lia)Default Hash Leaf Lo Hi EL EH Into)as(root&R&L&U).
assert(Low:sourceBase<=w2n ws)by(change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
assert(Valid:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h)by(intros b len I;destruct(Bounds b len I)as(Lb&Sz&HiB);lia).
destruct(YgGx e t root h f p ws item owns v(path_mapped _ _ _ _ M Into)R C Ar Ord(proj1(proj2 Ord))Low Sep Valid L U Run)as(top&next&Ptr&Grow&Ready).
exists top,next;split;[exact Ptr|split;[lia|exact Ready]].
Qed.
End QbTv.
Module QbTw.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbV QbNX QbTf QbTv QT Qaw Qan Qah QcB QQ Qac Qai Qcc QaXA QgV QJ QbR Qab QY QN Qat QG QarI Qaya Qb48 QbIZ Qae Qar Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgH0 {F} root(start:state 64 F)q u v t w z:reached root start q u ->evaluate(root,start)=(Some(panSem.Return v),t) ->evaluate(q,u)=(Some(panSem.Return w),z) ->clock t<=clock z.
Proof.
intros Path Run Child.
assert(B:clock(snd(evaluate(root,start)))<=clock(snd(evaluate(q,u)))).
{ clear -Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|exact(YF5 _ _ _ _ H)]]. }
rewrite Run,Child in B;exact B.
Qed.
Theorem YgH1 input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YuV s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->YbY s hp ws item ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s YcZ YcY YG ->Y6d s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall u last top next,reached YuV s YX9 u ->Yn u top ->w2n top<=w2n Yy ->YbY u top ws next ->evaluate(YX9,u)=(Some(panSem.Return ret),last) ->lower<=clock last ->exists h,Yn last h/\YbY last h ws next) ->evaluate(YuV,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yau owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Tail Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgFS s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yn x hp)by(change(Yn(Yj x)hp);rewrite Frame;exact(proj1 A)).
destruct(Yep2 input ctxt s0 k sys x z lower hp hp ws item v D Sys(reached_trans _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(Yyt s x hp ws item Frame WC)Get(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yn(Yj t)h);rewrite Done;exact Hz|exact(conj(Yyt z t h ws item Done Cz)Sep)].
- assert(Ae:YZ e).
{ refine(Yld Yffu start e Ywa lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M(Yaa _ _ _ D)U P _(reached_trans _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(YgH0 _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Ydw s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yn e h)by(change(Yn(Yj e)h);rewrite Entry;exact Hz).
destruct(YgGz s e y hp fp sp lo hi ws nib empty code_hash item owns out Ms A O Layout Forest(proj1 Work)Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(Yyt z e h ws item Entry Cz))))Sep Bounds Call)as(top&next&Hy&Grow&Cy&Away&_).
assert(Hu:Yn u top)by(change(Yn(Yj u)top);rewrite Next;exact Hy).
destruct(Tail u last top next Site Hu(proj2 Grow)(Yyt y u top ws next Next Cy)Body(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yn(Yj t)fin);rewrite Exit;exact Hf|exact(conj(Yyt last t fin ws next Exit Cf)Away)].
Qed.
End QbTw.
Module QbTx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qaq Qav QcT QDJ Qad QHp QaY Qan Qae QG QiB QY QQ QU QaQ QbW QasR QbTf Qfm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QHN Qagv Qeq QdD Qdc.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QasI QGc QasQ QasO QasP QDJ Qav QeQ QaPV Qax QbG QdC.
Lemma YgH2 {F} (start:state 64 F)root(wrapper caller:state 64 F)(floor:N)call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=YcvL name n seq in Yq5 mark seq ->Yq5 seqmark bind ->excludes_site(Yiw mark(YjT mark))(fun _=>true)root=true ->excludes_site(Yiw seqmark(YjT seqmark))(fun _=>true)root=true ->mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaD allocmark Qdc.writer_family)(functions guestAst)=true) ->code start=Yi ->reached QG.entry_call start root wrapper ->YFd root=true ->tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->code wrapper=Yi ->YkB(YlB floor)wrapper ->reached root wrapper call caller ->exists dst,Ya caller name dst/\floor<=w2n dst/\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(QaPV.scoped_sole_parent root mark seq start wrapper caller call Parent S1 S2 Ex Off At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(QaPV.scoped_sole_parent root seqmark bind start wrapper mid seq Grand S1 S2 Gex Goff Visit Ghit)as(en&Alloc&Step).
destruct(Yqf allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YN _ _ C _ _ Alloc)as Ce.
unfold bind,YcvL in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yey in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(Yd8 st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yn en dst)in Old;unfold Yn in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Example trie_floor:YFd YX9=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgH3 {F}(start suffix u t:state 64 F)cap a rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YX9 suffix ->Yn suffix cap ->w2n cap<=w2n Yy ->w2n a+8<=w2n cap ->w2n YG<=w2n a ->reached YX9 suffix hash_body u ->evaluate(hash_body,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Proof.
intros M B Root H Hi Old Low At Run;pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Floor:YkB(YlB(w2n cap))suffix)by(exists cap;split;[exact H|lia]).
destruct sponge_entry_checks as(Decl&Parents&Mark).
destruct(Ygm YdJ3(fun _=>false)YdJ4 Decl Parents YX9 suffix u hash_body C eq_refl eq_refl At Mark)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
pose proof(YN _ _ C _ _ Visit)as Cc.
destruct(Ye5G YX9 suffix caller site args C eq_refl Visit Here)as[Hsh|Hsh].
- apply YdUd in Hsh;subst site;cbn[YJ]in Here;destruct Here as[_<-].
assert(Fresh:exists dst,Ya caller(strlit "h")dst/\w2n cap<=w2n dst/\w2n dst+32<=w2n Yy).
{ apply(YgH2 start YX9 suffix caller(w2n cap)YMO hash_tail(strlit "h")32 hash_site YbqB YbqC);first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|exact(proj1 M)|exact Root|exact trie_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst&D&New&Top).
exact(Ye5L caller t(strlit "addr")20 dst a ls rt rv Cc ltac:(vm_compute;reflexivity)D ltac:(lia)Top Low(YbqH start caller YMO M B eq_refl All)Enter Run).
- apply Ye5I in Hsh;subst site;cbn[YJ]in Here;destruct Here as[_<-].
assert(Fresh:exists dst,Ya caller(strlit "h")dst/\w2n cap<=w2n dst/\w2n dst+32<=w2n Yy).
{ apply(YgH2 start YX9 suffix caller(w2n cap)Ye51 Ye52(strlit "h")32 Ye53 Ye55 Ye56);first[exact(proj1 storage_hash_sources)|exact(proj1(proj2 storage_hash_sources))|exact(proj2(proj2 storage_hash_sources))|exact(proj1 M)|exact Root|exact trie_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst&D&New&Top).
exact(Ye5L caller t(strlit "key")32 dst a ls rt rv Cc ltac:(vm_compute;reflexivity)D ltac:(lia)Top Low(Ye5K start caller Ye51 M B eq_refl All)Enter Run).
Qed.
End QbTx.
Module QbTy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qael QbTx QbTf QT Qag Qan QaQ QQ Qc1 Qai Qaf QgV QJ QY QkH QN QG QasM Qae Qad Qjp Qef.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=YX9.
Definition YgH4(f:funname):=existsb(fun k=>bool_decide(f=k)) (map strlit["trie_lookup";"keccak256";"rlp_validate_items"]).
Local Example suffix_keeps_nibble:keeps_key YaF YsS body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgH5 {F}(start s t:state 64 F)rv nib cap a lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n YG<=w2n a ->w2n nib+64<=w2n a ->w2n a+8<=w2n cap ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros M Base Root U P H Hi Nib Floor Low End Run Cut.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
refine(YdJJ body s(Yjx a(memory s a))YgH4 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite<-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(Yxt _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold YgH4 in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(Ye5C en z nib a val(YN _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(YgH3 start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye5B start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End QbTy.
Module QbTz.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbV QbTw QbTf QbTy QT Qag Qaw Qan Qah QnM QcB QQ Qac Qai QaXA QJ QbR Qcw QY QN Qau Qat QG QarI Qaya QbIZ Qae Qar Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition reader_member f:=existsb(fun k=>bool_decide(f=k))Ydzt.
Local Example ws_frame:forallb(Qag.entry_ok(strlit "ws")reader_member)(functions guestAst)=true/\ keeps_key(strlit "ws")reader_member YX9=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YgH6 input ctxt s0 k sys s t lower hp ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YX9 s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->w2n hp<=w2n Yy ->YbY s hp ws item ->evaluate(YX9,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists h,Yn t h/\YbY t h ws item.
Proof.
intros D start main Sys At U P Work H Limit C Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
destruct(Yie YX9 s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;split;[exact Ptr|].
refine(YeMn s t hp top ws item C Grow Dom Byte(Yao _ _(proj1 ws_frame)(YX9,s)Code(proj2 ws_frame)_ _ Run)_).
intros b n a Region Cell.
destruct Work as(Floor&_&_&nib&K&Low).
pose proof(YjX input ctxt s0 k sys YX9 s D Sys At)as Eq.
destruct C as(_&_&_&End&Ready).
assert(Range:w2n ws<=w2n a/\w2n a+8<=w2n hp).
{ unfold YD in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(Ydw s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia.
- destruct(Ydw s hp item b n Ready Seg);lia. }
exact(YgH5 start s t ret nib hp a lower M(Yaa _ _ _ D)Root U P H Limit(eq_trans Eq K)ltac:(lia)ltac:(lia) (proj2 Range)Run Time).
Qed.
Theorem YgH7 input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YuV s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->YbY s hp ws item ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s YcZ YcY YG ->Y6d s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(YuV,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yau owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Run Time.
refine(YgH1 input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item owns ret D Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds _ Run Time).
intros u last top next Site Hu Lim Cu Body Cut.
exact(YgH6 input ctxt s0 k sys u last lower top ws next ret D Sys(reached_trans _ _ _ _ _ _ At Site)U P Work Hu Lim Cu Body Cut).
Qed.
End QbTz.
Module QbU0.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbTw QbTz QT Qan Qah QnM QcB QQ Qac Qai QaXA Q6S QJ QbR Qab Qann QY QN Qat QG Qaya QbIZ Qae Qar Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YgH8 {F}(s:state 64 F)ws:=YZ s/\ Yb5 s YcZ YcY YG/\ exists lo hi empty code_hash,Y6d s ws lo hi/\ FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) /\ FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) /\ 88<=lo/\hi<=w2n ws/\88<=w2n empty/\w2n empty+32<=w2n ws.
Theorem YgH9 input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->YbY s hp ws item ->YgH8 s ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yau owns next.
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Sep Bounds Run Time.
unfold Yn in H.
assert(Same:h=hp)by(unfold YaH in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(YjX input ctxt s0 k sys Ycy s D Sys At)as Eq.
destruct(YdrM _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YuV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Ycy s YuV e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y6d e ws lo hi).
{ apply(YcoO s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(YgH7 input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys(reached_trans _ _ _ _ _ _ At Path)U P Work(Yyt s e hp ws item eq_refl WC)A O Layout Fe(eq_trans Eq K)Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yj t=Yj z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yn(Yj t)top);rewrite Frame;exact Ptr|exact(conj(Yyt z t top ws next Frame Ready)Away)].
Qed.
End QbU0.
Module QbU1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbV QnY Qhe QbOf QbU0 QZ QT QnM Qai Qp9 Q6S QJ QbR QN Qau Qat QG QbOX Qb9y Qae Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SourceSemantics.
Theorem YgHA input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret pl bs msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->YbY s hp ws item ->w2n hp<=w2n Yy ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->Ycm s ws bs ->YlC pl bs msg item ->YgH8 s ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycm t ws bs/\ exists top next,Yn t top/\YbY t top ws next/\ Yau owns next/\YlC pl bs msg next.
Proof.
intros D start main Sys At U P Work H Cache Limit PL BM MH(lo&hi&Min&Placed)Locations Reader Away Bounds Run Time.
pose proof Work as(Sponge&_&_&nib&K&Floor).
assert(Low:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
pose proof Cache as(_& (_&Slot) &_&Span&Ready).
pose proof(proj2(Ydw s hp item(Yo item)88 Ready(or_introl(conj eq_refl eq_refl))))as Space.
set(hold:=fun b len=>owns b len \/ (b=ws/\len=w2n(Yo item)-w2n ws) \/ (b=bs/\len=w2n msg+176-w2n bs)).
assert(Sep:Yau hold item).
{ intros b len c width[Own|[(-> & ->)|(-> & ->)]]Seg.
- exact(Away b len c width Own Seg).
- left;pose proof(YuG s hp item Ready c width Seg);lia.
- destruct(Locations c width Seg);unfold YU;lia. }
assert(Range:forall b len,hold b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Own|[(-> & ->)|(-> & ->)]];[exact(Bounds b len Own)|lia|].
pose proof(Locations(Yo item)88(or_introl(conj eq_refl eq_refl))).
destruct Placed as(tab&_&_&_&_&Ptr&Gap&_).
unfold Yl in Slot;rewrite Slot in Ptr;injection Ptr as<-;lia. }
split.
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t ws bs lo hi _ Placed Slot Span).
pose proof(YjX input ctxt s0 k sys Ycy s D Sys At)as Eq.
pose proof(YEZ input ctxt s0 k sys s hp ws item lower hold D Sys At U P H Limit Work Cache Sep ltac:(rewrite Run;exact Time))as Sites.
intros a L B.
refine(Yf46 input ctxt s0 k sys s t ret nib hp a lower hold D Sys At U P H Limit(eq_trans Eq K)ltac:(lia)ltac:(lia)_ Sites Run Time).
exists ws,(w2n(Yo item)-w2n ws).
split;[right;left;auto|split;[unfold YD;lia|apply Range;right;left;auto]].
- destruct(YgH9 input ctxt s0 k sys s t lower hp ws item hold ret D Sys At U P Work H Cache Reader Sep Range Run Time)as(stop&next&Ptr&New&Apart).
exists stop,next;split;[exact Ptr|split;[exact New|split]].
+intros b len c width Own;exact(Apart b len c width(or_introl Own)).
+intros c width S.
specialize(Apart bs(w2n msg+176-w2n bs)c width(or_intror(or_intror(conj eq_refl eq_refl)))S).
pose proof New as(_&_&_&Gap&Next).
pose proof(YuG t stop _ Next c width S);unfold YU in Apart;lia.
Qed.
End QbU1.
Module QbU2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QbTd QbTe Qju QA1 QbOK Qb9z Qas QT Qwr Qan Qvo Qah QaE QQ Qc1 Qac Qai Q6S QJ Qcw QY QN Qat QG Qb9y QasV Qae Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgHB input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in let X:=Yf47 s bs pl rows n bo arr tx log builder msg fence first L in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->YFT s X ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first -> (exists top next,Yn t top/\YbY t top ws next/\ Yau(YgFO s bs pl rows n bo arr tx log builder msg fence first L kb)next) ->exists next,YbV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhz bs pl bo tx log msg fence L next.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time C(top&next&Ptr&Ready&Apart).
destruct(Yf48 input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time)as(_&Rt).
pose proof Rs as(_& (_&_&_&_&_& (hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&Bs&Ts&_) &_&Ext&_) &_).
pose proof Rt as(_& (_&_&_&_&_& (hq&o&f&w&Hq&Aq&_&_&_&_&_&_&Bt&Tt&_) &_) &_).
pose proof(Ydo t top hq Ptr Hq)as E;subst hq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(Yie Ycy s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&P&Span).
pose proof(Ydo t top q Ptr P)as Eq;subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YgFQ s t bs pl rows n bo arr tx log builder msg fence first L kb ws item hp C Ext H ltac:(intros z Z;rewrite(Ydo t top z Ptr Z);exact Aq) (eq_trans Bt(eq_sym Bs)) (eq_trans Tt(eq_sym Ts))D Byte).
exists top,next;split;[exact Ptr|split;[exact Span|split;[exact Ready|split;[exact Apart|]]]].
intros b len a Part W.
destruct(YgFN head s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp Gs Rs H Sponge PL BL After O BA b len Part)as(Lb&Sz&Hi&Above).
pose proof(Above a W).
apply(Yf46 input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time].
Qed.
End QbU2.
Module QbU3.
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
Import alignment.
Import QT QN Qae Qad QcB QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKd Qa4.
Import QaKe ProtectedGlobal Qdc.
Import Qc1.
Theorem YgHC {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists hash nib,FLOOKUP(globals t)(strlit "empty_trie_root")=Some(ValWord hp) /\ FLOOKUP(globals t)(strlit "empty_code_hash")=Some(ValWord hash) /\FLOOKUP(globals t)YaF=Some(ValWord nib) /\ w2n hp+32<=w2n hash/\w2n hash+32<=w2n nib.
Proof.
intros C H Hi E;change(evaluate(allocation_prefix YcTs(Seq(Ymm YaF 64)YcTt),s)=(Some(panSem.Return ret),t))in E.
destruct(YaG(Ymm(strlit "empty_trie_root")32)_ s t ret eq_refl E)as(a&R&Tail).
destruct(Ytu s a _ 32 hp C H Hi eq_refl R)as(Aft&AHi&_&Ga).
set(hash:=Yac hp(n2w 32))in*.
assert(Ha:Yn a hash)by(unfold Yn;rewrite Ga,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ R)C)as Ca.
destruct(YaG(Ymm(strlit "empty_code_hash")32)_ a t ret eq_refl Tail)as(b&S&Rest).
destruct(Ytu a b _ 32 hash Ca Ha AHi eq_refl S)as(Bft&BHi&_&Gb).
set(nib:=Yac hash(n2w 32))in*.
assert(Hb:Yn b nib)by(unfold Yn;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ S)Ca)as Cb.
destruct(YaG(Ymm YaF 64)YcTt b t ret eq_refl Rest)as(c&Nib&After).
destruct(Ytu b c _ 64 nib Cb Hb BHi eq_refl Nib)as(_&CHi&_&Gc).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Nib)Cb)as Cc.
set(cnext:=Yac nib(n2w 64))in*.
assert(Hc:Yn c cnext)by(unfold Yn;rewrite Gc,!FLOOKUP_UPDATE;reflexivity).
destruct(YaG YcFg _ c t ret eq_refl After)as(d&Alloc&Tail2).
destruct(Ytu c d _ 40 cnext Cc Hc CHi eq_refl Alloc)as(_&DHi&_&Gd).
set(dnext:=Yac cnext(n2w 40))in*.
assert(Hd:Yn d dnext)by(unfold Yn;rewrite Gd,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cc)as CodeAfterAllocation.
destruct(YaG YcFh YcFf d t ret eq_refl Tail2)as(z&Key&Finish).
destruct(Ytu d z _ 16 dnext CodeAfterAllocation Hd DHi eq_refl Key)as(_&_&_&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)CodeAfterAllocation)as Cz.
assert(Keep:forall k,call_global_check k(preserves_key k 6)YcFf=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k K;exact(YbU k _(YbM k 6)YcFf K z t _ Cz Finish). }
exists hash,nib;repeat split;try assumption;rewrite Keep by(vm_compute;reflexivity);rewrite Gz,Gd,Gc,Gb,Ga,!FLOOKUP_UPDATE;reflexivity.
Qed.
End QbU3.
Module QbU4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import Qbq QQ QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qar Qwt Qav Qbs QmQ Qmo QG Qlc QbB.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag QzR.
Import Parameters.
Import Qav QY.
Import alignment.
Import QmQ Qak Qb9 Qdc Qar QQ Qag Qav Qbs.
Local Opaque guestAst Yi Ybk.
  Import SourceSemantics.
Import Qv2 Qd4 Qa9 Qat QbU3 QkH Qc1 Qar Qag.
Local Example root_prefix_exclusions:forallb(YaD YiI YI1)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YgHD {F} a b(s dest:state 64 F)p:code s=Yi ->YiI(Seq a b)=false ->excludes_site YiI YI1 a=true ->YiI p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaR _ _ root_prefix_exclusions _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Local Example roots_after_mpt:forallb(fun k=>forallb(Qag.entry_ok k YsS)(functions guestAst) &&keeps_key k YsS YGr) [strlit "empty_trie_root";strlit "empty_code_hash";YaF]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgHE {F}(s u:state 64 F)p q t:mapped s ->base_addr s=n2w sourceBase ->YiI p=true ->reached QG.entry_call s p u ->reached p u q t ->exists root hash nib,FLOOKUP(globals t)(strlit "empty_trie_root")=Some(ValWord root) /\ FLOOKUP(globals t)(strlit "empty_code_hash")=Some(ValWord hash) /\FLOOKUP(globals t)YaF=Some(ValWord nib) /\ sourceBase<=w2n root/\w2n root+32<=w2n nib.
Proof.
intros M Base Mark Path Desc;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q0&t0&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YdJ7 YgO _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdJ7 YnI _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdJ7 Yn3 _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
destruct(YgHD mpt_ssz_start _ c u p(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(YI _ _ _ _ Mem M)as Ma.
pose proof(YI _ _ _ _ Sha Ma)as Mb.
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
pose proof(YI _ _ _ _ Ssz Mc)as Md.
destruct(YgHD YD5 _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall p(x y:state 64 F),arena_check YA8 p=true ->mapped x ->YZ x ->evaluate(p,x)=(None,y) ->YZ y).
{ intros a0 x y Safe Map A Run;exact(YwS _ YK5 a0 Safe x y None Map A Run Logic.I). }
pose proof(Yzy entry a M Base Mem)as Aa.
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac Ssz)as(hp&fp&sp& (Ptr&_) &Low&Hi&_).
pose proof(reached_trans _ _ _ _ _ _ T5 Desc)as Runtime.
assert(Keep:forall k,List.In k[strlit "empty_trie_root";strlit "empty_code_hash";YaF] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
{ intros k InK;pose proof roots_after_mpt as R;rewrite List.forallb_forall in R.
apply R,Bool.andb_true_iff in InK as(Closed&Safe).
exact(proj2(Yaf _ _ Closed _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))Safe Runtime)). }
destruct(YbP _ _ _ _ _ Mpt Logic.I)as(vs1&pc1&locals1&sh1&val1&z1&Args1&Look1&Run1&Other1&Eq1).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look1)as BodyEq.
rewrite BodyEq in Run1.
destruct(YgHC(set_locals locals1(dec_clock d))z1 hp val1(proj1 Md)Ptr Hi Run1)as(hash&nib&R&H&N&E1&E2).
assert(GlobalEq:globals e=globals z1).
{ rewrite Eq1;reflexivity. }
exists hp,hash,nib;split.
- rewrite(Keep(strlit "empty_trie_root") (or_introl eq_refl)),GlobalEq;exact R.
- split.
+rewrite(Keep(strlit "empty_code_hash") (or_intror(or_introl eq_refl))),GlobalEq;exact H.
+split.
*rewrite(Keep YaF(or_intror(or_intror(or_introl eq_refl)))),GlobalEq;exact N.
*split;[exact Low|lia].
Qed.
End QbU4.
Module Q4Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ QT QN QG Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QgW ProtectedGlobal QtT QaRm.
Local Abbreviation sys:=(Yh guestFn_process_checked_system_transaction).
Import QgG Qb9 Qbd QaW.
Definition YgHF f:=negb(existsb(fun k=>bool_decide(k=f)) [strlit "process_checked_system_transaction";strlit "process_unchecked_system_transaction";strlit "process_general_purpose_requests"]).
Example output_before_system_check:forallb(cut_entry YiI YKa YgHF)(functions guestAst)=true/\ YfA YiI YKa YgHF QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YOn {F}(start s:state 64 F)p:code start=Yi ->YKa p=true ->YiI p=false ->reached QG.entry_call start p s ->exists out,reached QG.entry_call start Yaq out/\reached Yaq out p s.
Proof.
intros C Target NotCut At;destruct output_before_system_check as(Closed&Allowed).
assert(Fails:YfA YiI YKa YgHF p=false).
{ destruct p;cbn[YfA]in*;try rewrite NotCut;try rewrite Target;reflexivity. }
destruct(Yfu _ _ _ Closed _ _ _ _ C Allowed Fails At)as(q&out&Mark&Root&Tail).
pose proof(Yc7 YiI _ _ _ _ C Root Mark)as Member.
destruct block_output_dominates_messages as(_&_&_&Unique&_).
rewrite Unique in Member;destruct Member as[<-|[]];exists out;auto.
Qed.
End Q4Z.
Module QbU5.
Import Qaw.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT Qah QnM QQ Qai Q6S QJ QbR Qab QY QN Qat QG QbU0 QbU4 Qahh Q4Z Qb9 Qcc Qav QiZ Qf7 QaXC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YgHG(p:prog 64):=match p with|DecCall _ _ name _ _=>bool_decide(name=strlit "ws_get_storage") |_=>false end.
Local Example YgBb:forallb(YaD YgHG Ynx)(functions guestAst)=true/\ forallb(YaD YgHG Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YgHH input ctxt s0 k sys s lower ws bs lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->lower<=clock s ->88<=lo ->YsU s ws bs lo hi ->YgH8 s ws.
Proof.
intros D start main Sys At U P Work Time Lo Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YOn start sys main(proj1 M)eq_refl eq_refl Sys)as(out&Init&Before).
pose proof(reached_trans _ _ _ _ _ _ Before At)as Path.
split.
- refine(Yld YgHG start s Ycy lower(proj1 YgBb)(proj2 YgBb)eq_refl eq_refl _ _ _ M Base U P _(reached_trans _ _ _ _ _ _ Sys At)Time).
+vm_compute;reflexivity.
+destruct tag;reflexivity.
+intros tag tail;destruct tag;reflexivity.
+vm_compute;reflexivity.
- split;[exact(YdXn start out s Yaq Ycy M Base eq_refl Init Path)|].
destruct(YgHE start out Yaq Ycy s M Base eq_refl Init Path)as(root&hash&nib&T&H&K&Low&End).
destruct Work as(_&_&_&n&Kn&Fit).
pose proof(eq_trans(eq_sym K)(eq_trans(YjX input ctxt s0 k sys Ycy s D Sys At)Kn))as E;injection E as<-.
exists lo,hi,root,hash;split;[exact(YcoR s ws bs lo hi Forest)|].
split;[exact T|split;[exact H|]].
destruct Forest as(_&_&_&High);unfold sourceBase in Low;lia.
Qed.
End QbU5.
Module QbU6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QbTd QbTe QbU1 QbU2 Qju QbOg Qhe QA1 QbOf QbOK Qb9z QbU5 QfK QaXC Qas QT Q6a Qan Qvo QaE Qc1 Qai Q6S QJ QbR QN QG Qaz QbOX Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QbU0.
  Definition cache_carry(hp:word 64)item next:Prop:=forall X:word 64->N->Prop,Yau X item -> (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yau X next.
Theorem YgHI input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in let X:=Yf47 s bs pl rows n bo arr tx log builder msg fence first L in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n(YE bs)+64<=w2n log ->88<=w2n kb ->w2n kb+32<=w2n pl ->Ya1 start ws ->w2n pl+64<=w2n ws ->Ycm s ws bs ->YlC pl bs msg item ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence L item ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycm t ws bs/\ exists next,YbV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhz bs pl bo tx log msg fence L next/\YlC pl bs msg next/\ forall h,Yn s h ->cache_carry h item next.
Proof.
intros D start builder G R X Sys At U P Gs Rs PL BL After O BA Low Sponge Nib Bound KeyGap K88 Kpl Work PW Placed Loc C Sep Run Time.
pose proof(proj1 C)as(hp&H&_&Limit&_&Ready).
pose proof Rs as(_& (_&_&_&_&_& (q&_&_&_&Hq&_&_&BT&TF&FM&MF&FH&Bs&_) &_) &_).
unfold Yn in Hq;rewrite H in Hq;injection Hq as<-.
pose proof Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
assert(Block:QaXC.YsU s ws bs beg last).
{ refine(Yfyk s s ws bs beg last bound kinds live child Graph Bs _(proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
pose proof(YgHH input ctxt s0 k sys s lower ws bs beg last D Sys At U P Work(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run))Min Block)as Reader.
set(owns:=YgFO s bs pl rows n bo arr tx log builder msg fence first L kb).
assert(Fit:forall base len,owns base len ->88<=w2n base/\24<=len/\w2n base+len<=w2n hp).
{ intros base len[I|[(-> & ->)|(-> & ->)]].
- destruct(YgFN head s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp Gs Rs H Sponge PL BL After O BA base len I)as(Lb&Sz&Hi&_);auto.
- pose proof(QfK.Yk3 bs ltac:(pose proof(w2n_lt hp);lia));lia.
- lia. }
destruct(YgHA input ctxt s0 k sys s t lower hp ws item owns ret pl bs msg D Sys At U P Work H Ready Limit PW ltac:(lia)ltac:(lia)Placed Loc Reader(YgFP s bs pl rows n bo arr tx log builder msg fence first L kb ws item C Sep)Fit Run Time)as(Pt&top&next&Ptr&New&Apart&Locations).
pose proof(YEZ input ctxt s0 k sys s hp ws item lower X D Sys At U P H Limit Work Ready(YfxO s bs pl rows n bo arr tx log builder msg fence first L ws item kb C Sep)ltac:(rewrite Run;exact Time))as Sites.
destruct(YgHB input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret ws item kb D Sys At U P Gs Rs PL BL After O BA Low Sponge Nib Bound Sites Run Time C(ex_intro _ top(ex_intro _ next(conj Ptr(conj New Apart)))))as(row&Ct&Gap).
pose proof(proj1 Ct)as(h&_&_&_&_&_& (_&A) &_&_&R1).
pose proof New as(_& (_&B) &_&_&R2).
rewrite A in B;injection B as Same.
assert(row=next)by(rewrite<-(YecU t h row R1),<-(YecU t top next R2),Same;reflexivity).
subst row;split;[exact Pt|exists next;split;[exact Ct|split;[exact Gap|split;[exact Locations|]]]].
intros h0 P0 X0 Away Bounds.
unfold Yn in P0;rewrite H in P0;injection P0 as<-.
destruct(YgH9 input ctxt s0 k sys s t lower hp ws item X0 ret D Sys At U P Work H Ready Reader Away Bounds Run Time)as(stop0&row0&_& (_& (_&Name) &_&_&R0) &Keep).
pose proof New as(_& (_&SlotNext) &_). rewrite SlotNext in Name;injection Name as Same0.
assert(row0=next)by(rewrite<-(YecU t stop0 row0 R0),<-(YecU t top next R2),<-Same0;reflexivity).
now subst row0.
Qed.
End QbU6.
Module QyT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QD4 Qju QnY Qhe QbTc QA1 QbU6 Qup QbOf QFa QbOL QbOK QbON Qas QZ QT QU Qan Qvo QaE QnM QQ Qba QtJ QbA4 Qac Qai Q6S QgV QJ QbR Qab QY QN QG Qaz QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Lemma Yhg {F}(s t:state 64 F)ws bs item kb pl rows n bo arr tx log builder msg fence first:YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm s ws bs -> (forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->Ycm t ws bs.
Proof.
intros C(l&h&Min&P)Keep.
pose proof(proj1 C)as(hp&_&_&_&_&_& (_&Slot) &_&Span&_).
pose proof P as(tab&b&k&v&c&S&Fit&_).
unfold QZ.Yl in Slot.
rewrite S in Slot;injection Slot as Eq.
exists l,h;split;[exact Min|].
apply(Yr7 s t ws bs l h tab P S);[now rewrite Eq|].
intros a L U;apply Keep;lia.
Qed.
Lemma Ypg {F}(s t:state 64 F)ws bs:Yj t=Yj s ->Ycm s ws bs ->Ycm t ws bs.
Proof.
intros E H;change(Ycm(Yj t)ws bs);rewrite E;exact H.
Qed.
Theorem YgHJ input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ya c(strlit "addr")addr ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yfv c bs addr ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items item ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->Ycm c ws bs ->YlC pl bs msg item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ycm t ws bs/\exists next,YbV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhz bs pl bo tx log msg fence items next/\YlC pl bs msg next/\ forall base:word 64,(forall x,reached original c Ycy x ->exists h,Yn x h/\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yc2 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Y3O original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- split;[exact(Ypg c t ws bs Frame Placed)|].
exists item;exact(conj(YcV c t ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cache)(conj Sep(conj Loc(fun _ _ _ Clear _=>Clear)))).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(YfxQ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yi7 c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(YfxW mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yi7 c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcV marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycy,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YF5 _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory c ptr).
{ intros ptr L H;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked), (Slab ptr L H).
rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c);reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_&_&_&nib&Nib&_).
pose proof(YjX input ctxt s0 k sys Ycy before D Sys Visit)as Eq.
pose proof(Yhg c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Keep a ltac:(lia)H))as Pb.
destruct(YgHI input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (NibOrder nib Nib)Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd&next&Cn&Sn&Locations&Carry).
split;[exact(Ypg done_ t ws bs Exit Pd)|].
exists next;split;[exact(YcV done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Cn)|split;[exact Sn|split;[exact Locations|]]].
intros base Reach X Clear Fit.
destruct(Reach before AtWitness)as(top&Pt&Growth).
apply(Carry top Pt X Clear);intros b z U0;specialize(Fit b z U0);lia.
Qed.
End QyT.
Module QeD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qa3 QaP QaH Qbp.
Open Scope N_scope.
Import Qa2 FrameIterationWork Qee BBCopy Qab.
Local Opaque evaluate guestAst.
Import Qeb.
Definition Yrj {F}(head:state 64 F)cut:Prop:=forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YlF x.
  End QeD.
Module QbU7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QeJ Qas QT QaF FrameIterationWork Qcj QoL QQ QaH Qb7 Qbc QJ QaU Qab QY QN QG QbI6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbp QaP Qa3.
Lemma YgHK {F}(start sys head x:state 64 F)lower:let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz x ->lower<=clock(snd(evaluate(main,sys))) ->exists pre,Qbp.driver_prefix head pre/\Yam Yap pre=true/\ lower<clock pre/\Yj x=Yj pre.
Proof.
intros main M Root Path At Time.
destruct(YfeN start sys head x(proj1 M)Root Path At)as(pre&Prefix&On&Eq).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head pre Prefix))as Visit.
destruct(Yfo pre On)as(w&G&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))as Iter.
assert(Cut:lower<clock pre).
{ pose proof(YaP _ _ _ _ Iter)as End.
destruct(evaluate(YR,dec_clock pre))as[r last]eqn:Run.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock pre-1)in Le.
change(lower<=clock(snd(evaluate(main,sys))))in Time.
change(clock(snd(evaluate(main,sys)))<=clock last)in End;lia. }
exists pre;exact(conj Prefix(conj On(conj Cut Eq))).
Qed.
Import QfY.
Import ListNotations.
Definition YgHL:list N:= [49;59;60;63;71;84;85;160;161;162;163;164;240;241;242;244;245;250;255].
Lemma YgHM {F}(x:state 64 F)v:v<>93 ->YgEX x v ->(forall op,~YgBX x op) ->List.In v YgHL.
Proof.
intros No[W|(_&Bad)]Safe;[|exfalso;exact(Safe _ Bad)].
assert(Check:forallb(fun n=>existsb(N.eqb n)(93::YgHL))Yf2=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Check v W)as I.
apply existsb_exists in I as(n&In&E);apply N.eqb_eq in E;subst n.
destruct In as[Eq|In];[congruence|exact In].
Qed.
End QbU7.
Module QbU8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QmW QeD Qeb QT Qkq QdM QaF Qa3 QbJ QbD Qcj QQ QaH Qbu Qbc Qai Qcc QJ Qab Qey QY QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qbp QaP.
  Definition YvN(start head a:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=exists cut pre,lower<=cut/\Qbp.driver_prefix head pre/\Yam Yap pre=true/\ cut<clock pre/\Yj a=Yj(dec_clock pre) /\ YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut/\ Yrj head cut.
Theorem Y0g start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz a ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head a lower bs pl rows n bo arr tx log buf address msg fence first lo ->YZ a/\YeD a/\ exists root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) /\xinv ev rec tail l a/\ Ycx a bs tx msg fence first((ev,rec)::tail) /\Yad a ev.
Proof.
intros main M Base U P Sys Path At Time(cut&pre&Le&Prefix&On&Strict&Frame&Before&Past).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct(Before pre Prefix On ltac:(lia))as(((Full&C) &_) & (ev&rec&tail&root&stack&X&N&Spill&_&_&Buffer&_) &_).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm pre a pre root stack ev rec tail l bs tx msg fence first N Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head pre Prefix))as Visit.
pose proof(Yme start pre Yce lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:Yad a ev)by(change(Yad(Yj a)ev);rewrite Frame;exact Buffer).
assert(Aa:YZ a)by(change(YZ(Yj a));rewrite Frame;exact Arena).
pose proof(proj1(Ysc pre a(Past pre Prefix On ltac:(lia))Frame))as Span.
split;[exact Aa|split;[exact Span|]].
exists root,stack,ev,rec,tail,l;exact(conj N(conj Xa(conj Ca Buf))).
Qed.
End QbU8.
Module QbU9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qhr QcD QD4 QbTG QoZ QbTH Qov QZ Qag QZl QdM Qco QaF QbBR QfB QaG QbD QeR QQ Qbu Qbc Qac QJ Qab Qaxc QN Qau QG Qae Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Import ListNotations.
  Definition YgHN {F}(s:state 64 F)bs tx msg fence first:Prop:=log_ready s bs tx msg fence first/\ forall ev,YF s ev ->forall l data cap,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->Yl s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->forall ws item,Yay s ws item ->forall base len,YoH ws item base len ->YU base len data(8*cap).
Lemma YgHO {F}(s:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item:YcG s ev rec ->Yl s ev 88=panSem.Word l ->YF s ev ->YgHN s bs tx msg fence first ->Yay s ws item ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YHI s ev l hp(fun a=>Yi1 bs tx msg((old++fresh)++warm)a \/exists base len,YoH ws item base len/\YD base len a).
Proof.
intros Act Slot E(Res&Extra)Cache Layout.
destruct(YgDY s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Act Slot(Res ev E)Layout)as(data&count&cap&H&Hi&Vec&Pos&Fit&Low&Top&Gap&Apart).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a[Cell|(base&len&R&W)];[exact(Apart a Cell)|].
pose proof Cache as(h&Hh&_&_&Ws&Live).
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-.
destruct(Yl7 s hp ws item Ws Live base len R)as(_&_&Bound).
unfold YD in W;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
specialize(Extra ev E l data cap Slot(proj1 Vec)(proj2(proj2 Vec))Small D ws item Cache base len R).
unfold YU in Extra;lia.
Qed.
Theorem YgHP {F}(start s t:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached QG.entry_call start Yz s ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->YZ s ->YeD s ->YgHN s bs tx msg fence first ->evaluate(Yz,s)=(None,t) ->YPa start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->YPa start(Yj t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Site Range Fetch N X Buf Arena Ready LogReady Call Cache kb Key.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof X as(((E&_) &_) & (Act&_) &_&L88).
destruct(Ywc s ev Buf Arena(Ready ev E))as(H32&H64&Gas&Align&_).
assert(K:FLOOKUP(globals s)YeE=Some(ValWord kb)).
{ pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record&Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcV t(Yj t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
destruct(YcV(Yj s)s ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Input)as(Live&Apart&KeyBuf&hp&old&fresh&warm&Layout&Sep).
pose proof(YgHO s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item Act L88 E LogReady Live Layout)as Storage.
destruct(YgDR start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as(_&Bs&Ts&Keep&_&stop&Ptr&Al&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
split.
- destruct Live as(h&H&_&_&Low&C).
pose proof(proj1 Layout)as H0;unfold Yn in H,H0;rewrite H0 in H;injection H as<-.
exists stop;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(Yjd s t hp stop ws item C(proj1 Bounds)_ D B _).
+exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
+intros base len a R W;apply Keep;right;exists base,len;auto.
- split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
exact(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout Ptr Al Bounds Bs Ts D B(fun a A=>Keep a(or_introl A))).
Qed.
End QbU9.
Module QbUA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QbU9 QcD Qju Qpg QbTL QbTI QbOK Qas QdM Qvo QbBR QaE QeR QN Qau Qat Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbOx QTb.
Lemma YgHQ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top os fs wm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yhe s bs pl rows n bo arr tx log builder msg fence first top os fs wm ->hp=top/\old=os/\fresh=fs/\warm=wm.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&O&T&W& (E&_) &_) (P&_&_&_&_&_&_&_&_&_&O' &T' &W' & (E' &_) &_).
split;[unfold Yn in H,P;rewrite H in P;now injection P|].
split.
- refine(Yxk s hp top bs _ old os O O' _ _).
+intros q I;exact(proj1(E q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
+intros q I;exact(proj1(E' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- split.
+refine(Yxk s hp top tx _ fresh fs T T' _ _).
*intros q I;exact(proj1(E q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
*intros q I;exact(proj1(E' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
+refine(Yxk s hp top msg _ warm wm W W' _ _).
*intros q I;exact(proj1(E q(in_or_app _ _ _(or_intror I)))).
*intros q I;exact(proj1(E' q(in_or_app _ _ _(or_intror I)))).
Qed.
Definition YgHR {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=YgHN s bs tx msg fence first/\ YgDl s bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YgHS {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:YgDS s ->YgHR s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros S;split.
- split;intros ev A l data cap Slot Data Cap Small D;pose proof(S ev A l data Slot Data);lia.
- now left.
Qed.
Lemma YgHT {F}(s:state 64 F)ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm:let builder:=BuilderKeyBuffer buf in xinv ev rec tail l s ->w2n log+YP<=w2n tx ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yhz bs pl bo tx log msg fence L0 item ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 ->YgHR s bs pl rows n bo arr tx log buf address msg fence first lo ->exists L,Yhz bs pl bo tx log msg fence L item/\ YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ YHI s ev l hp(fun a=>YgDc bs tx msg log(L++(old++fresh)++warm)a \/w2n a+8<=w2n bs \/exists base len,YoH ws item base len/\YD base len a).
Proof.
intros builder X After Prefix Lay Gap0 Live((_&Extra) &Ready).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof X as(_&_&_&L88).
pose proof Live as(prior& (rn&State) &Floor).
destruct(YgDo s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo X After(ex_intro _ prior(conj(ex_intro _ rn(ex_intro _ L0 State))Floor))Ready)as(R&top&os&fs&wm&Rows&Lookup&Storage).
destruct(YgHQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top os fs wm Lay Lookup)as(<- & <- & <- & <-).
destruct(Yfzu s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 R Live Rows)as(items&Common&Sub).
exists items;split.
{ intros b k c len J Seg;apply(Gap0 b k c len);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(r&Hit&S)]]]]]]];try tauto.
do 7 right;exists r;exact(conj(proj1(Sub r Hit))S). }
split;[exact Common|].
pose proof Lay as(_&_&_&BT&TF&_).
destruct Storage as(data&count&cap&Pt&Hi&Vec&Pos&Fit&Low&Top&Gap&Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
intros a[Cell|[U|(base&len&Reg&W)]].
+apply Clear;left.
destruct Cell as[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J];try solve[unfold YgDc,Yi1;tauto].
left;right;right;right;exists r,b,len;split;[|auto].
apply in_or_app;apply in_app_or in I as[I|I];[left;exact(proj2(Sub r I))|now right].
+apply Clear;right;lia.
+pose proof(proj1 Prefix)as(h&Hh&_&_&Ws&Cache).
unfold Yn in Pt,Hh;rewrite Pt in Hh;injection Hh as<-.
destruct(Yl7 s hp ws item Ws Cache base len Reg)as(_&_&Bound).
unfold YD in W;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
specialize(Extra ev E l data cap L88(proj1 Vec)(proj2(proj2 Vec))Small D ws item(proj1 Prefix)base len Reg).
unfold YU in Extra;lia.
Qed.
End QbUA.
Module QbUB.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qhr QcD Qb56 QmW QbU8 QbTG QbUA QbTF QbTI QyT QE5 Qas QT Qag Qco QaF QaE QeR QQ QaH Qbc Qac Qai QJ QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YgHU start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo kb:let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->YgHR s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros main builder M Base U P Root Path At Time Funding Range Fetch Call After Ready(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live).
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time Funding)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgHT s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm X After Prefix Lay Gap0 Live Ready)as(L&Gap&Rows&Storage).
destruct(Ywc s ev Buf Arena(Copy ev E))as(H32&H64&Gas&Align&_).
pose proof(YgDR start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St&Bs&Ts&Keep&High&top&Pt&Al&Span).
pose proof(YVB s t _ Ms Fetch(YgDM op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(row0&b&len&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists row0,b,len;split;[apply in_or_app;now right|auto]. }
exists ws,item,L;split;[exact Work|split;[exact PW|split]].
- apply(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros a _ End;apply Keep;right;now left.
- split;[exact Loc|split].
2:{ split;[exact Gap|].
exact(YgDe s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L Rows Lay After Dom Byte J(conj St(conj Bs(conj Ts(conj(fun a K=>Keep a(or_introl K))(proj2(proj2(proj2(proj2 Foot))))))))). }
split.
+destruct Cache as(h&H0&_&_&Low&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(Yjd s t hp top ws item C0(proj1 Span)_ Dom Byte _).
*exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
*intros base len a R W;apply Keep;right;right;exists base,len;auto.
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span Bs Ts Dom Byte LK).
Qed.
End QbUB.
Module QbUC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QmW QbU7 QeD Qeb QT Qkq QdM QaF Qa3 QbJ QbD Qcj QQ QaH Qbu Qbc Qai Qcc QJ Qab Qey QY QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem funded_frame start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz a ->lower<=clock(snd(evaluate(main,sys))) ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->Yrj head lower ->YZ a/\YeD a/\ exists root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) /\xinv ev rec tail l a/\ Ycx a bs tx msg fence first((ev,rec)::tail) /\Yad a ev.
Proof.
intros main M Base U P Sys Path At Time Before Past.
destruct(YgHK start sys head a lower M Sys Path At Time)as(pre&Prefix&On&Strict&Frame).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct(Before pre Prefix On ltac:(lia))as(((Full&C) &_) & (ev&rec&tail&root&stack&X&N&Spill&_&_&Buffer&_) &_).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm pre a pre root stack ev rec tail l bs tx msg fence first N Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head pre Prefix))as Visit.
pose proof(Yme start pre Yce lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:Yad a ev)by(change(Yad(Yj a)ev);rewrite Frame;exact Buffer).
assert(Aa:YZ a)by(change(YZ(Yj a));rewrite Frame;exact Arena).
pose proof(proj1(Ysc pre a(Past pre Prefix On ltac:(lia))Frame))as Span.
split;[exact Aa|split;[exact Span|]].
exists root,stack,ev,rec,tail,l;exact(conj N(conj Xa(conj Ca Buf))).
Qed.
End QbUC.
Module QbUD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import QeO QaD Qio Q9L QD4 Qju QbNn Qhe Qb9V QbNf QbNg QbNm QyT QA1 QbNh Qup QFa QbOG QbON QbO5 QbOM QbFk QbFi Qas QZ QT QEW QU Qbg Qeu FirstDirectRows Qve QwW Qvo QgJ QaE QQ Qba QtJ QbA4 QbO Qab QN Qau Qat SiteTracker Qaz Qbz QIJ QLj QaT QbE Qa0 QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YgHV {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yaj bs tx ->G s ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(Yep 24 "k",s)=(None,t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros builder G R M After Order Before Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf2i s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YIv(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybv s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yo item).
set(key:=YE bs).
destruct(Ymj s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 24=Word tab)by(change(Yl(Yj en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:Yfw6 en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:Yfw1 en O tab key).
{ exact(YfxR head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(Yfw8 en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(Ywg s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final&Protected&_).
pose proof(Ywg fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YD b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
intros ptr Lp Up;apply(Keep(n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold YbE;do 5 right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem YgHW {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in w2n pl+64<=w2n ws ->88<=w2n pl ->Ycm c ws bs ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfv c bs addr ->G c ->R c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Ygf c YDz mid/\ evaluate(YDz,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ycm mid ws bs/\ Ya mid(strlit "addr")addr/\Yfv mid bs addr/\YbV mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R PW Base Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Ygf Yh guestFn_get_storage body]in Run.
destruct(Yxm Ygf c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YCn)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YGf c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjU c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(Y1D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
pose proof(YD2 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(Yc2 c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc))as Rz.
pose proof(Yc2 z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rz)as Rx.
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- apply(Yhg c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a La U;rewrite(YgHV head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx Rx(YaS _ _ _)Mark a ltac:(lia)U).
change(memory z1 a=memory c1 a);apply U1;left;lia.
- split.
+destruct(YbP _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YgW c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YfxE c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yi7 c c1 bs addr eq_refl Key))as Kz.
exact(YfxF x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs) (YgW z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (Yi7 z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
split.
*pose proof(Y68 c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcV c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(YfxV head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcV z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
*refine(YfxT head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx Rx(YaS _ _ _)Mark).
Qed.
End QbUD.
Module QbUE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QD4 Qju Qhe QyT QA1 QbU6 QbUD Qup QbOf QFa QbOL QbOK QbON QbFk QbOS Qas QT QU Qan Qvo QaE QnM QQ Qba QtJ QbA4 Qac Qai Q6S QgV QJ QbR Qab QY QN SiteTracker QG Qaz Qbz QdZ.
Import Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgHX input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys Ygf c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yfv c bs addr ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items item ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->Ycm c ws bs ->YlC pl bs msg item ->G c ->R c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ycm t ws bs/\exists next,YbV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhz bs pl bo tx log msg fence items next/\YlC pl bs msg next/\ forall base:word 64,(forall x,reached Ygf c Ycy x ->exists h,Yn x h/\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yc2 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YgHW head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb PW ltac:(lia)Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&Lmid&EndRun&Close&Pm&A&Km&Cm&Gm&Rm).
pose proof(Y8 _ _ _ _ Lmid)as Mid.
destruct(YfyQ Ygf c mid last addr v Mid(proj1(path_mapped _ _ _ _ M Mid))A EndRun)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- pose proof(eq_trans Close Frame)as E.
split;[exact(Ypg mid t ws bs E Pm)|].
exists item;exact(conj(YcV mid t ws item kb bs pl rows n bo arr tx log builder msg fence first E Cm)(conj Sep(conj Loc(fun _ _ _ A _=>A)))).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(YfxQ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yi7 mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(YfxW mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcV mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yi7 mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcV marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(Ygf,c)))<=clock(snd(evaluate(Ycy,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YF5 _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory mid ptr).
{ intros ptr L H;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked), (Slab ptr L H).
rewrite(f_equal(@memory 64 _)Entry:memory mark=memory mid);reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_&_&_&nib&Nib&_).
pose proof(YjX input ctxt s0 k sys Ycy before D Sys Visit)as Eq.
pose proof(Yhg mid before ws bs item kb pl rows n bo arr tx log builder msg fence first Cm Pm(fun a L H=>Keep a ltac:(lia)H))as Pb.
destruct(YgHI input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (NibOrder nib Nib)Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd&next&Cn&Sn&Locations&Carry).
pose proof(eq_trans Close Exit)as E.
split;[exact(Ypg done_ t ws bs E Pd)|].
exists next;refine(conj(YcV done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first E Cn)(conj Sn(conj Locations _))).
intros base BoundAt X Apart Bounds.
destruct(BoundAt before AtWitness)as(h&Ptr&LowH).
apply(Carry h Ptr X Apart).
intros b len I;specialize(Bounds b len I);lia.
Qed.
End QbUE.
Module QbUF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qqp QT Qav Qdc Qe3 Qfd Q6S Qaq QJ QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YgHY(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_storage") |_=>false end.
Lemma YgHZ:forallb(YaD YgHY writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgHa {F}(s en:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->reached(Yh guestFn_op_sload)s Ycy en ->exists top,Yn en top/\w2n hp<=w2n top<=w2n Yy.
Proof.
intros C H Lim At.
assert(Check:excludes_site Ynb Yno(Yh guestFn_op_sload)=true)by(vm_compute;reflexivity).
refine(Yom(Yh guestFn_op_sload)s(w2n hp)C _ YgHY YgHZ ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))_ _ At eq_refl).
intros p u args R Here.
pose proof(YaR _ _(proj1 permanent_sponge_checks)_ _ _ _ C Check R)as Absent.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
End QbUF.
Module QbUG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QD4 Qju QA1 Qup QbOI QbOJ QFa QbOK Qh0 Qas QZ QT Qan Qvo Qap QaE QdJ QQ Qba QtJ QbA4 Qac Qai Qaq QJ QbR QY QN SiteTracker QG Qaz Qbz QdZ Qad.
Import QyT QbUE Qhe QbOf QbU6 Qae QbUF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgHb input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache ->G h ->R h ->lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ycm t ws bs/\exists next,YbV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhz bs pl bo tx log msg fence items next/\YlC pl bs msg next/\ (forall base,Yn h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep PW Placed Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YfxL head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YfxM h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(YfxN x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhg h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pc.
destruct(YgHX input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yi7 x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep K88 ltac:(lia)PW Pc Loc(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time)as(PlacedOut&nextOut&CacheOut&GapOut&LocOut&Carry).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase;apply(Carry base).
intros u Path.
pose proof(proj1 Cache)as(cursor&Pcursor&_&Bound&_).
unfold Yn in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as<-.
destruct(YgHa h u base(proj1 M)Hbase Bound(reached_trans _ _ _ _ _ _ Body Path))as(top&Pt&Growth&_).
exists top;auto.
Qed.
End QbUG.
Module QbUH.
Import QbA0 Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import panLang.
Import QlK Qfa Qbf Qju QbNn Qtq Qzk QMm QbO7 QA1 QbO8 QbOB QbOZ QbIr QbOI QFa QbOK QbIn QbOa Qh0 Qas QZ QT Qa4 Qan Qvo Qap QaE QaV QdJ QQ QbF Qba Qzo Qf2 QtJ Qac Qai QdF QJ QbR Qaj Qb5m QY QN SiteTracker QG QMy Qaz Qbz QdZ Qad.
Import QyT Qhe QbOf QYN QbUG QbU6 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5d=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgHc input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache ->G h ->R h ->w2n rec+104<=w2n ev ->Yiq h ev rec ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->Ycm t ws bs/\exists next,YbV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhz bs pl bo tx log msg fence items next/\YlC pl bs msg next/\ (forall base,Yn h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib PW Ph Loc Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YfhH h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun(y:state 64 HostMemory)row=>YbV y ws row kb bs pl rows n bo arr tx log builder msg fence first).
set(LiveCache:=fun y=>Ycm y ws bs/\exists row,C y row/\ Yhz bs pl bo tx log msg fence items row/\YlC pl bs msg row/\ (forall base,Yn h base ->cache_carry base cache row)).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte((Px&row&Cx&Sx) &Gx&Rx).
split.
{ split.
- apply(Yhg x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;now rewrite(f_equal fst Eq:memory y=memory x).
- exists row;split;[|exact Sx].
apply(YzN ws row kb bs pl rows n bo arr tx log builder msg fence first x y);try assumption.
+intros;now rewrite(f_equal snd Eq:globals y=globals x).
+now rewrite(f_equal snd Eq:globals y=globals x).
+intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:YlR x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx) (YzW x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(proj1 Post). }
refine(Y1j(Yh guestFn_op_sload)h Q Move YP8 _ M sload_checked r t(conj(conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ A _=>A)))))) (conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Y8 _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YP8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ destruct LiveX as(Px&row&Cx&Sx).
split.
- apply(Yhg x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply LowW;lia.
- exists row;split;[|exact Sx].
refine(YzN ws row kb bs pl rows n bo arr tx log builder msg fence first x z _ _ Dom Byte LowW Cx).
+intros k' I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbM _ 7 f((proj1(forallb_forall _ _))stack_ws f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ refine(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbM _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YxN x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbM key 7 f((proj1(forallb_forall _ _))Check f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(Yb3 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxe guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(Yfx4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px&row&Cx&Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(Yhg x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:YeU f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeF _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split.
exact(YgHb input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Y8 _ _ _ _ L))Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh Visit Here En Body ltac:(lia)).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
exact(YfyV input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Y8 _ _ _ _ L))Top Away Ptr Cell Key Cache Sep HeadNib KeyHead(YCX pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Here En Body ltac:(lia)).
+assert(Allowed:YIj f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(YfxK head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px&row&Cx&Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(Yhg x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply W;lia||assumption.
Qed.
End QbUH.
Module QbUI.
Import QnM QbA0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QbNa QD4 Qju Qzk QA1 QzF Qup QbNd QbNX QbOb QbOI QFa QbOK QbNW QbIy QbIz QbIx Qas QZ QT Qag QZl QeY QRA QazB QazA Qan Qvo QaF Qap Qzs QaE Qaxd QdJ QQ QtJ QbA4 Qac Qai Qct Qaf Qc4 QJ QaU QbR Qaj QY Qaxc QN SiteTracker QG Qaz Qbz QdZ.
Import QbUH QyT Qhe QbOf QYN Qhr Qdu QbU6 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YgHd input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->(exists p,reached main sys p head) ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->YOT start pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Yfv s bs target ->Ya1 start ws ->w2n pl+64<=w2n ws ->Ycm s ws bs ->YlC pl bs msg cache ->YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\ Ycm t ws bs/\exists next,YbV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhz bs pl bo tx log msg fence items next/\YlC pl bs msg next/\ (forall base,Yn s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path(phead&AtHead)Time U P Sponge Nib Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Room Away Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb0)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as<-.
assert(KeyHead:FLOOKUP(globals head)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YjX input ctxt s0 k sys phead head D Sys AtHead)as HeadNib.
pose proof(Early kb Init)as Kpl.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(YCX pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
  set(Post:=Ycm t ws bs/\exists next,YbV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhz bs pl bo tx log msg fence items next/\YlC pl bs msg next/\ (forall base,Yn s base ->cache_carry base cache next)).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name Ynv ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya9 t ev rec).
2:{ destruct Result as(Rt&Qt&St);exact(conj Rt(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(Yfvr Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YrJ s h ev rec Data Live)as Stack.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)YeE=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:Yfvd start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(YfxL head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Y8 _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(YfZS _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcV x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(Yfvf input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YfvK start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YfhW start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>YfhZ input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(YfvH input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YfhU input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(Yfya input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Room Away Ptr Cell(Yi7 s h bs target Eq Account)Ch Sep HeadNib InputGap Gh Rh Gap Stack Frames Eval Good End)as(Gy&Ry&Bank&_).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
destruct(YgHc input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Room Away Ptr Cell(Yi7 s h bs target Eq Account)Ch Sep HeadNib PW(Ypg s h ws bs Eq Placed)Loc Gh Rh Gap Stack Frames Eval Good End)as(Py&next&Cy&Sn&Locations&Carry).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(Yhg y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold Yn;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Hbase. }
exact(YzN ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End QbUI.
Module QbUJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qbm QZ QaL QtJ Qnz QbO Qec QcF Qxy QajJ QaJ Qau Qat QaT Qae QdB QbE QcU.
Open Scope N_scope.
Local Lemma block_read_table_after_record {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp row:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yan s bs 72(Yo row) ->YaT s hp row ->w2n bs+80<=w2n(Yo row).
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&_&_&Group&_&Bounds)Heap Slot Linked.
unfold Yn in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block Member)as(pre&chosen&post&Old& ((_&Cell) &_)).
assert(InRow:List.In chosen((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready&Apart).
assert(Same:chosen=row).
{ apply(Yba s hp hp chosen row Ready(proj1 Linked));change(Yl s bs 72=Word(Yo chosen))in Cell;pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbE;right;right;right;right;right;auto. }
assert(Head:YV row(Yo row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold YU in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.
Theorem YgHe {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb7 s tx ->Yb0 s bs tx ->w2n addr+20<=w2n bs ->account_key_phase true s tx addr/\Yfv s bs addr.
Proof.
intros R Floor((hp&r&H&Slot&Row&Size) & (top&q&P&Cell&Tr&Width))Early.
pose proof R as(_&_&_&_&_&_&_&Order&_).
split;right.
- exists hp,r;refine(conj H(conj Slot(conj Row(conj Size _)))).
pose proof(Floor(Build_record_table 8 20 24 32)(Yo r)(or_introl eq_refl)(proj2 Slot))as Sep.
unfold Ydam,Ydal,YdBc;left;rewrite Size;lia.
- exists top,q;refine(conj P(conj Cell(conj Tr(conj Width _)))).
pose proof(block_read_table_after_record s bs pl rows n bo arr tx log builder msg fence first top q R P Cell Tr).
unfold Ydal,YdBc;left;rewrite Width;lia.
Qed.
End QbUJ.
Module QbUK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qbq QbIa QbOO QbA1 QT Qag Qa4 Qb9v Qap QFc Qc6 QQ Qij Qct Q6S QD5 QaJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Abbreviation mark:=(Yh guestFn_record_pre_state_read).
Local Example mark_keys:List.forallb(fun k=>call_global_check k(enabled(YHB k))mark)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgHf {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec v:mapped x ->YH ev ->Ya9 x ev rec ->Yak x bs pl rows n bo arr tx log builder msg fence first ->evaluate(mark,x)=(Some(panSem.Return v),z) ->Ya9 z ev rec.
Proof.
intros M Fr Live R Body.
refine(YfxX x z ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros k In;exact(YbU k _(@Yoh F k)_(proj1(forallb_forall _ _)mark_keys k In)x z _(proj1 M)Body).
- exact(Yf4A x z bs pl rows n bo arr tx log builder msg fence first v R M Body).
Qed.
Local Example suffix_keys:List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") || (List.forallb(Qag.entry_ok k Yf44)(functions guestAst) &&Qag.keeps_key k Yf44 Ycy))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example suffix_scratch:arena_check YfgA Ycy=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgHg {F}(x z:state 64 F)sp v:mapped x ->Ym8 sp(globals x) ->evaluate(Ycy,x)=(Some(panSem.Return v),z) ->forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros M Sp Run k In.
pose proof(proj1(List.forallb_forall _ _)suffix_keys k In)as G.
apply orb_true_iff in G as[G|G].
- apply bool_decide_spec in G;subst k.
pose proof(Yp4 YrI(@YtF(Ym8 sp)F) (@YE3(Ym8 sp)(YXT sp)F)Yfg9 storage_seed(Yfg8 sp))as Env.
change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Sp.
exact(Yqo _(YXT sp)_ Env _ suffix_scratch x z _ M Sp Run Logic.I).
- apply andb_true_iff in G as[A B].
exact(Qag.Yao k Yf44 A(Ycy,x)(proj1 M)B _ z Run).
Qed.
End QbUK.
Module QbUL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbNX QbIf QbNW QbIy QbIc QbIz QbIx QT QgJ QQ Qac Qai Qcc Qk2 Q6S Qaq QJ QaU QbR QD5 QY QN SiteTracker QG QbNY QarI QbIZ Qae QFs Qar Qad Qcr.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Theorem YgHh input ctxt s0 k sys s h lower ws item x z v sp floor bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s h ->w2n h<=w2n Yy ->YbY s h ws item ->lower<=clock(snd(evaluate(Ycy,s))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->reached Ycy s YLM x ->Ym8 sp(globals x) ->scratchStart<=floor ->w2n sp<=floor ->evaluate(YLM,x)=(Some(panSem.Return v),z) ->Ywx x z floor.
Proof.
intros D start main M Base Sys Pre U P Work Heap0 Lim WC Time Bs Limit At Ptr High Low Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Pre)as H.
pose proof(reached_trans _ _ _ _ _ _ H At)as RootX.
pose proof(reached_trans _ _ _ _ _ _ Pre At)as Visit.
pose proof(YaP _ _ _ _ At)as T0;rewrite Run in T0;cbn[snd]in T0.
assert(EndX:lower<=clock z)by lia.
refine(YfgQ x z floor sp v(path_mapped _ _ _ _ M RootX)Ptr Low _ _ Run).
- intros site y args L Here.
pose proof(Y8 _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(YaP _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:YdPL site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
refine(Yld YdPL start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
+vm_compute;reflexivity.
+destruct tag;reflexivity.
+intros tag tail;destruct tag;reflexivity.
- assert(Trie:YfvG x sp lower floor).
{ intros site y args b ls rt zz val L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 My)En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qk2.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(YfvP input ctxt s0 k sys s e h lower ws item D Sys Pre U P Work Heap0 Lim WC Time Call)as(hp&Heap&Ready).
assert(WS:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;refine(N.le_trans _ _ _ _ Floor);vm_compute;discriminate).
assert(A:YZ e).
{ refine(Yld Yffu start e Ywa lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0&fp&sp0&Pt&O).
assert(E:Yn e h0)by exact(proj1 Pt).
unfold Yn in E,Heap;rewrite Heap in E;injection E as<-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a Big;exact(Yfgj e zz hp fp sp ws item val(path_mapped _ _ _ _ M Path)Pt O WS Ready Body a(N.le_trans _ _ _ Low Big)). }
pose proof(YfhZ input ctxt s0 k x floor D RootX High(YfvH input ctxt s0 k sys x z sp lower v bs floor D M Base Sys Visit U P Bs Limit Ptr EndX Run High Low Trie))as Writers.
intros q y f inputs body local sh u rv L Call Leaf Entry Body.
destruct Leaf as[Root|[Read|[Hash| ->]]].
+exact(Writers q y f inputs body local sh u rv L Call(or_introl Root)Entry Body).
+exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_introl Read))Entry Body).
+exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_intror Hash))Entry Body).
+intros a A;exact(YfhR input ctxt s0 k sys x u bs inputs body local sh rv D M Sys Visit Bs Limit q y L Entry Body a(N.le_trans _ _ _ High A)).
Qed.
End QbUL.
Module QbUM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbf QbUL QbIc QbCY QT FirstDirectRows QgJ QQ Qac Qai QdF Qk2 Q6S QJ QbR Qaj Qdx Qfz QD5 QY QN SiteTracker QG Qae QFs Qad Qcr.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Import HostMemory.
Import ListNotations.
Definition YgHi f:=arithmetic_reader 8 f||bool_decide(f=strlit "ws_get_storage").
Lemma YgHj:Yfm Yqe YgHi Ycy=true/\ Yfm Yqe storage_quiet Ycy=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YgHk input ctxt s0 k sys s h lower ws item t ret sp floor bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s h ->w2n h<=w2n Yy ->YbY s h ws item ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->Ym8 sp(globals s) ->scratchStart<=floor ->w2n sp<=floor ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ywx s t floor.
Proof.
intros D start main M Base Sys Pre U Pair Work Heap Lim WC Bs Limit Ptr Low Bound Run Time.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>Ywx s x floor).
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H a A;rewrite(f_equal fst Eq:memory y=memory x);exact(H a A). }
refine(YfIB Ycy s P Same YgHi _ Ms(proj1 YgHj)_ t(fun _ _=>eq_refl)Run Logic.I).
intros site f args Allowed Here x b ls rt r z L H En Body Flow a High.
pose proof(Ydb _ _ _ _(proj1 Ms)L)as C.
rewrite<-(H a High).
unfold YgHi in Allowed;apply orb_true_iff in Allowed as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- apply bool_decide_spec in Writer;subst f.
destruct(YcD x z(strlit "ws_get_storage")args b ls rt r C ltac:(vm_compute;reflexivity)En Body Flow)as(v& ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YLM,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
pose proof(YfgM s x Ycy sp site Ms Ptr(proj2 YgHj)L)as K.
exact(YgHh input ctxt s0 k sys s h lower ws item(set_locals ls(dec_clock x))z v sp floor bs D M Base Sys Pre U Pair Work Heap Lim WC ltac:(rewrite Run;exact Time)Bs Limit(reached_child _ _ _ _ _ _(Y8 _ _ _ _ L)(Qk2.call_child _ _ _ _ _ _ _ Here En))K Low Bound Body a High).
Qed.
End QbUM.
Module QbUN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QD4 Qju QbTc QbOO QbON QbUK QbUM QT QU FirstDirectRows Qap QQ QtJ QbA4 Qac Qai Qct Q6S QJ QaU QbR Qab Qaj QY QaJ QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Lemma YrO {F}(x z:state 64 F)ev rec:Yj z=Yj x ->Ya9 x ev rec ->Ya9 z ev rec.
Proof. intros Eq;exact(YiU x z ev rec(f_equal(@Yx _)Eq)). Qed.
Theorem YgHl input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycy before ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya9 mark ev rec ->mapped mark ->Yak mark bs pl rows n bo arr tx log builder msg fence first ->YbV mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yfv mark bs addr ->Ya mark(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->Yj before=Yj marked ->evaluate(Ycy,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->Ya9 done_ ev rec.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Fr Stack Mk Tk Cache Key K Write Next Read End.
pose proof(YgHf mark marked bs pl rows n bo arr tx log builder msg fence first ev rec value Mk Fr Stack Tk Write)as Live.
pose proof(YrO marked before ev rec Next Live)as Sb.
pose proof Sb as(_&_&_&base&sp&cap&fp&top&_&_&_&_&_&_&_&Ptr&_&_&_&Bound).
pose proof(YfxW mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value Cache Key Mk K Write)as Ck.
pose proof(YcV marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp&Heap&_&Lim&_&WC).
refine(YfxX before done_ ev rec(w2n ev)Fr(N.le_refl _)_ _ Sb).
- exact(YgHg before done_ top v(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Visit))Ptr Read).
- exact(YgHk input ctxt s0 k sys before hp lower ws item done_ v top(w2n ev)bs D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr(proj1 Fr)Bound Read End).
Qed.
Theorem YgHm input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys original c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya9 c ev rec ->Yak c bs pl rows n bo arr tx log builder msg fence first ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yfv c bs addr ->Ya c(strlit "addr")addr ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya9 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Live R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(Y3O original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(YrO c t ev rec Frame Live).
- apply(YrO done_ t ev rec Exit).
pose proof(YaP _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(YgHl input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb ev rec D Map Base Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr(YrO c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)_(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yi7 c mark bs addr Entry Key)K Write Next Read ltac:(lia)).
exact(YgW c mark _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry) (f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)).
Qed.
End QbUN.
Module QbUO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import QZ QT QU QbH2 QaL Qs9 QQ QJ Qab Qic QN Qa1 QaxX QaxZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition YHa {F}(s:state 64 F):=forall v,FLOOKUP(locals s)(strlit "value")=Some v ->length(flatten v)=4%nat.
Lemma YgHn {F}(x:state 64 F)args ls rt:code x=Yi ->QJ.entry_call x(strlit "set_storage")args(Yh guestFn_set_storage)ls rt ->YHa(set_locals ls(dec_clock x)).
Proof.
intros C(vs&A&Look&_)value Read.
assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:G in Look;[injection Look as<- <-|discriminate Look].
apply andb_true_iff in G as(_&Shapes);apply bool_decide_spec in Shapes.
apply Yfcl.
cbn[set_locals dec_clock locals]in Read.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Read.
destruct(ALOOKUP _ _)as[w|]eqn:R;[injection Read as ->|discriminate Read].
apply ALOOKUP_In in R;apply List.in_rev in R.
pose proof(Qs9.zip_shapes _ vs(strlit "value")value Shapes R)as I.
destruct I as[E|[E|[E|[]]]];try discriminate E;now injection E as<-.
Qed.
Lemma YgHo {F}(s t:state 64 F)addr key ret:mapped s ->Ya s(strlit "addr")addr ->Ya s(strlit "key")key ->evaluate(Yh guestFn_set_storage,s)=(Some(panSem.Return ret),t) ->exists account after v en fin,reached(Yh guestFn_set_storage)s(Yh guestFn_get_account_optional)account/\ Ya account(strlit "addr")addr/\evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) /\ Yj account=Yj s/\Yj en=Yj after/\Yj t=Yj fin/\ (YHa s ->YHa en) /\ Ya en(strlit "addr")addr/\Ya en(strlit "key")key/\ (forall ts tab,FLOOKUP(globals after)(strlit "ts")=Some(ValWord ts) ->Yan after ts 32 tab ->Ya en(strlit "outer")tab) /\ evaluate(YeJ5,en)=(Some(panSem.Return ret),fin).
Proof.
intros M A K Run.
change(Yh guestFn_set_storage)with(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]YeJ9)in Run.
destruct(YMU _ s s t _ _ _ _ _ ret(reached_root _ s)Run)as(vs&b&ls&rt&val&after&last&Args&Look&At&Get&_&Rest&Exit).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(account:=x)in*end.
lazymatch type of Rest with evaluate(_,?x)=_=>set(c:=x)in*end.
unfold YeJ9 in Rest;rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest.
destruct(eval c YeJ8)as[[[w]|fs|tag fs]|]eqn:G;try discriminate Rest.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Rest.
2:{ rewrite(evaluate_eqn(Raise _ _))in Rest;cbn[evaluate_body eval]in Rest;destruct(FLOOKUP _ _)in Rest;try destruct(_&&_)%bool in Rest;discriminate Rest. }
rewrite(evaluate_eqn panLang.Skip)in Rest;cbn[evaluate_body]in Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(out&fin&Loaded&Tail& ->).
set(en:=set_var(strlit "outer")out c)in*.
exists account,after,val,en,fin;refine(conj At(conj eq_refl(conj Get(conj eq_refl(conj eq_refl(conj Exit(conj _(conj _(conj _(conj _ Tail)))))))))).
- intros Shape value Read;apply Shape;unfold en,c in Read;cbn[set_var set_locals locals]in Read;now rewrite !FLOOKUP_UPDATE in Read.
- unfold en,c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A.
- unfold en,c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- intros ts tab Ts(Slot&Stored);cbn[YeJ7 eval extra.OPT_MMAP]in Loaded.
change(FLOOKUP(globals c)(strlit "ts")=Some(ValWord ts))in Ts;rewrite Ts in Loaded.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs c)(memory c)(structs c)=Some out)in Loaded.
rewrite(proj1 WORD_ADD_0)in Loaded;cbn[mem_load mem_load_f]in Loaded;destruct(classical_dec _)in Loaded;[|discriminate Loaded].
unfold Yl in Stored;change(memory c(ts+n2w 32)%w=Word tab)in Stored;rewrite Stored in Loaded;injection Loaded as<-.
unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbUO.
Module QbUP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QaB QbUO QT QU Qb3x QaO QQ QaWh Qax QJ Qab QY QN QdV Qat Qb0B QLs Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Permutation.
Import lemmas.
Lemma YgHp {F}(s t:state 64 F)hp ret:YHa s ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->exists en fin,reached YKg s YeIu en/\mapped en/\locals en=locals s|+(strlit "v",ValWord hp) /\globals en=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\memaddrs en=memaddrs s/\be en=be s/\ (forall x,w2n x<w2n hp \/w2n hp+32<=w2n x ->memory en x=memory s x) /\evaluate(YeIu,en)=(None,fin) /\Yj t=Yj fin.
Proof.
intros Width M H Fit Run;unfold YKg in Run.
destruct(YTq _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&body&ls&rt&val&z&last& [= <-] &Look&_&Call&Continuation&Body& ->).
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(Yd8 entry z(n2w 32)val(proj1 M)eq_refl Call)as(p&P&Room&Limit& -> &Mem&G).
change(Yn s p)in P;unfold Yn in H,P;rewrite H in P;injection P as<-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaG value_store _ _ _ _ eq_refl Body)as(en&Store&Rest).
destruct(YaG YeIu _ _ _ _ eq_refl Rest)as(fin&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybr _ _ _ _ Store)as(L&Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&Byte&_);destruct(evaluate_invariants _ _ _ _ Call)as(D' &_&Byte' &_).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(YI _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[|auto].
intros x[Low|High].
- rewrite(YtE b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low).
change(memory z x=memory s x);rewrite Mem;reflexivity.
- destruct(Qb3x.Y4z _ _ _ _ Store)as(value&Read).
pose proof(proj2(Qb3x.Yeo0 b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp value Mb V Read Store))as Preserve.
change(FLOOKUP(locals b)(strlit "value")=Some value)in Read.
unfold b in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
pose proof(Width value Read)as Size.
assert(Sz:Galette.HOL.src.list.src.list.LENGTH(flatten value)=4)by(rewrite Galette.HOL.src.list.src.list.LENGTH_length,Size;reflexivity).
rewrite Preserve by(rewrite Sz;exact High);change(memory z x=memory s x);rewrite Mem;reflexivity.
Qed.
Theorem YgHq {F}(s t:state 64 F)hp row key ret:YHa s ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "inner")(Yo row) ->Ya s(strlit "key")key ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->exists en fin rv,reached YKg s(Yh guestFn_jset)en/\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\ Yj t=Yj fin/\mapped en/\Ya en(strlit "t")(Yo row) /\Ya en(strlit "key")key/\Ya en(strlit "value")hp/\ globals en=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\ memaddrs en=memaddrs s/\be en=be s/\forall x,w2n x<w2n hp \/w2n hp+32<=w2n x ->memory en x=memory s x.
Proof.
intros Width M H Fit T K Run;destruct(YgHp s t hp ret Width M H Fit Run)as(u&last&Site&Mu&Loc&G&Span&Dom&Byte&Old&Write&End).
destruct(Yeaf u last row hp key(strlit "inner")(strlit "key")(strlit "v")Mu ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en&fin&rv&Deep&Entry&Exit&Te&Ke&Ve&Body).
exists en,fin,rv;refine(conj(QY.reached_trans _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _(conj _ _))))))))))).
- change(mapped(Yj en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal(@globals 64 F)Entry)G).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
- intros x B;change(memory(Yj en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End QbUP.
Module QbUQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbUN QbOO QbUP QbUO QT QU Qap QaE Qsl QQ Qac Qct QJ QDU Qks QR8 QNP Qajr QN Qau Qat QDL QLs Qae Qfu QcU Qb0K Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import ListNotations.
Theorem YgHr {F}(s t:state 64 F)hp log inner key value ret ev rec:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YaT s hp inner ->w2n log+YP<=w2n(Yo inner) ->w2n log+YP<=w2n hp ->YH ev ->Ya9 s ev rec ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")(Yo inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya9 t ev rec.
Proof.
intros M H Lim Row Far Room Fr0 Live J Cap T K V Run.
pose proof(w2n_lt hp)as Dim.
destruct(Yeax _ s s t hp log inner key value ret Row M H Lim ltac:(lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&count&At&Ev&Fr&_&Te&Ke&Ve&Al&Span&_&Ge&De&Be&Jf).
set(top:=Yac hp(n2w(Yaw inner)))in*.
assert(Hen:Yn en top).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:YaT en top inner).
{ apply(Y0U en hp top inner);[|exact(proj1 Span)].
apply(Yfc s en hp inner Row De Be).
intros b len a Seg C.
pose proof(Yjz s hp inner b len Row Seg).
pose proof(YLf s hp log inner Row Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YD,YU in*;lia. }
apply(YrO fin t ev rec Fr).
refine(YfxX s fin ev rec scratchStart Fr0(proj1 Fr0)_ _ Live).
- intros name I;rewrite(YXd en fin _(proj1(path_mapped _ _ _ _ M At))Ev name I).
rewrite Ge;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a High;change scratchStart with(w2n Yy)in High.
rewrite(YOh en fin top inner key value rv(proj1 R)Hen(proj2 Span) (path_mapped _ _ _ _ M At)Te Ke Ve Ev a High).
apply Jf;lia.
Qed.
Theorem YgHs {F}(s t:state 64 F)hp log target key ret ev rec:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YaT s hp target ->w2n log+YP<=w2n(Yo target) ->w2n log+YP<=w2n hp ->YH ev ->Ya9 s ev rec ->YHa s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "inner")(Yo target) ->Ya s(strlit "key")key ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->Ya9 t ev rec.
Proof.
intros M H Fit Tr Far Room Fr Live Width J Cap T K Run.
destruct(YgHq s t hp target key ret Width M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yac hp(n2w 32))in*.
assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Re:YaT en h target).
{ apply(Ysp en hp h target);[apply(Yfc s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;left;pose proof(YCN s hp target b len Tr Seg);unfold YD in W;lia. }
apply(YrO fin t ev rec Exit).
refine(YgHr en fin h log target key hp rv ev rec Me He(proj2 Span)Re Far ltac:(lia)Fr _ Je C Tab Key Val Ev).
refine(YfxX s en ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros name I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a High;apply Old;right;change scratchStart with(w2n Yy)in High;lia.
Qed.
End QbUQ.
Module QbUR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QbOO QT Qag Qap QFc QbI QR4 Qfn Qt7 QQ QPc Qax Qct QJ Qab Qbj QN Qae QcI Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma YgHt:forallb(fun key=>forallb(entry_ok key YVF)(functions guestAst) &&keeps_key key YVF(Yh guestFn_htab_new))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgHu {F}(s t:state 64 F)name hp ev rec:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YH ev ->Ya9 s ev rec ->evaluate(YeGr name,s)=(None,t) ->Ya9 t ev rec.
Proof.
intros M H Fit Fr Live Run.
destruct(Ydh s t(Some name)_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
pose proof(Ybq2(dec_clock s)vs ls rt body(proj1 M)Lookup)as Lex.
pose proof(table_decl)as D.
unfold lookup_code in Lookup;rewrite(proj1 M),D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
refine(YfxX s t ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros k I;change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)YgHt k I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yao _ _ Closed(_,en)(proj1 M)Checked _ _ Body).
- intros a High;change(memory(Yj t)a=memory s a);rewrite Frame.
change(Yh guestFn_htab_new)with(DecCall(strlit "t")One(strlit "alloc")[panLang.Const(n2w 88)]table_fields)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(av&pc&ll&sh&val&u&last&A&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
assert(C:code en=Yi)by exact(proj1 M).
unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(Yd8 st u(n2w 88)val C eq_refl Call)as(p&Ptr&Room&Lim& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n hp+88<=w2n(Yac hp(n2w 88)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
pose proof(proj1(YI _ _ _ _ Call M))as Cu.
assert(W:YfJ table_fields bound a).
{ apply(Ybpy bound hp a);[exact Cu|reflexivity| |change scratchStart with(w2n Yy)in High;lia].
intros key shape Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold YLC;unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE.
repeat match goal with|-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key shape Known). }
change(memory last a=memory s a).
rewrite(Yh0 table_fields bound a Cu W(table_fields,bound)(reached_root _ _)ltac:(vm_compute;reflexivity)_ _ Tail).
change(memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
End QbUR.
Module QbUS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QbUR QbUQ QbUN QU Qap QaE QBA QQ QPc QJO Qct Qab QR8 QNP QN Qau Qat QHq Qae Qfu QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgHv {F}(s t:state 64 F)tx hp log kb target registry addr ev rec:mapped s ->YnR s tx hp log kb target registry ->w2n log+YP<=w2n hp ->YH ev ->Ya9 s ev rec ->Ya s(strlit "outer")(Yo target) ->Ya s(strlit "addr")addr ->evaluate(Yq6,s)=(None,t) ->Ya9 t ev rec.
Proof.
intros M(_&_&Base&Al&H&Fit&J&Cap& (Tr&Far&_) &_)Bound Fr Live T K Run.
unfold Yq6 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeH4,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGs s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeIt mid t target hp addr(strlit "outer")(strlit "addr")(strlit "inner") (YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yj en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact(YI _ _ _ _ Alloc M)).
assert(He:Yn en h)by(change(Yn(Yj en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Re:YaT en h target).
{ apply(Ysp en hp h target);[apply(Yfc s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YCN s hp target b len Tr Seg);unfold YD in W;lia. }
apply(YrO fin t ev rec Exit).
refine(YgHr en fin h log target addr hp rv ev rec Me He(proj2 Span)Re Far ltac:(lia)Fr _ _ _ Tab Key Val Ev).
- apply(YrO mid en ev rec Entry). exact(YgHu s mid(strlit "inner")hp ev rec M H Fit Fr Live Alloc).
- rewrite Gl,G by(cbn;tauto);exact J.
- rewrite Gl,G by(cbn;tauto);exact Cap.
Qed.
End QbUS.
Module QbUT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import QT QU QSH QPU QaE QaxU QQ Qaxa Qbh QaJ QN Qau Qat Qae QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Theorem YgHw {F}(s t:state 64 F)hp log target key val ret owns peers:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->YaT s hp target ->YPd s hp target key ->Ya s(strlit "t")(Yo target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Ydn s hp owns(target::peers) -> (forall q,List.In q peers ->Yo target<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(js,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yo row=Yo target/\Yaw row=Yaw target/\ YaT t top row/\Ydn t top owns(row::peers) /\ (forall b len a,owns b len ->YU b len log YP ->YD b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:Yau(fun b n=>b=log/\n=YP)target).
{ intros b n c k[-> ->]D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_&_&End).
destruct(YeJ0 s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap Away Q M T K V Run)as(top&row&P&A&Grow&Id&Width&Done&Apart&Keep).
assert(Each:forall q b len,List.In q peers ->YV q b len -> (88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\YU b len log YP/\ Yau(fun c k=>c=b/\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base&W&Wide&Rep) &Gap).
split;[exact(YcE s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold YU in*;tauto|].
intros x n c k[-> ->]D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->YV q b len ->YD b len a ->memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L&N&E) &Gap&S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply YeXe.
+destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YlZ s t hp top owns peers(YxY s hp owns(target::peers)peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+exact(proj1 Done).
+intros b n c k O D.
refine(Apart b n(proj2(proj2(Bounds _ _ O)))_ b n c k(conj eq_refl eq_refl)D).
intros x m d l[-> ->]S;exact(Safe _ _ _ _ O S).
+intros q I _.
assert(Gap:Yau(YV q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_&_&E) &_&S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L&N&E).
refine(Keep b len a L N E Gap _ W);intros x m c k[-> ->]S;exact(Safe _ _ _ _ O S).
Qed.
End QbUT.
Module QbUU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QbUT QZ QT QU Qaxf Qdr QO7 Qaa QC5 QaE QaL QQ QPc QJO Qab Qaxa QR8 QNP Qbh QaJ QN Qau Qat QQ3 QHq Qae Qfu QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Theorem YgHx {F}(s t:state 64 F)hp log target key owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->YaT s hp target ->YPd s hp target key ->Ya s(strlit "outer")(Yo target) ->Ya s(strlit "addr")key ->Ydn s hp owns(target::peers) -> (forall q,List.In q peers ->Yo target<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(Yq6,s)=(None,t) ->exists top row src,Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Yo row=Yo target/\Yaw row=Yaw target/\ Yo src=hp/\Yaw src=32/\YaT t top src/\YeB t(Yo src) /\ Ya t(strlit "inner")(Yo src) /\ (forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ Ydn t top owns(src::row::peers) /\ (forall q,List.In q(row::peers) ->Yo src<>Yo q) /\ (forall b len a,owns b len ->YU b len log YP ->YD b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.
unfold Yq6 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeH4,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGs s mid(strlit "inner")hp owns _ M H Base Fit Al Group(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeIt mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner") (YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yj en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact(YI _ _ _ _ Alloc M)).
assert(He:Yn en h)by(change(Yn(Yj en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Ge:Ydn en h owns(target::src::peers)).
{ eapply(YlZ mid en h h owns _(YeXR mid h owns(src::target::peers) (target::src::peers)ltac:(intros;cbn;tauto)Peers) (N.le_refl _)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Entry). }
assert(Re:YaT en h target).
{ apply(Ysp en hp h target);[apply(Yfc s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YCN s hp target b len Tr Seg);unfold YD in W;lia. }
assert(Qe:YPd en h target key).
{ destruct Q as[Z|(Allocated&Pre&Apart)].
- left;unfold YeB,Yl;rewrite Old;[exact Z|].
pose proof(YCN s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Allocated b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
assert(Ne':forall q,List.In q(src::peers) ->Yo target<>Yo q).
{ intros q[<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(YgHw en fin h log target key hp rv owns(src::peers)Me He(proj2 Span)ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Re Qe Tab Key Val Ge Ne' ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)as(top&row&P&At&Grow&Id&Size&Done&Gf&Keep&Rest).
assert(Same:forall b len a,YV src b len ->YD b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(Yj t)a=memory(Yj mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:Yan mid(Yo src)24(n2w 0))by(rewrite Addr;exact(YeJ4 s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeJP mid h src Ready Z)as(Src&Empty&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exists top,row,src;split;[change(Yn(Yj t)top);rewrite Exit;exact P|].
split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]].
split;[exact(Ysp t h top src(Yfc mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold YeB,Yl;rewrite(Same(Yo src)88);[exact Empty|left;auto|].
unfold YD;rewrite Addr,Yq by(pose proof(w2n_lt h);lia);lia.
- split;[unfold Ya;rewrite(kl _ _(strlit "inner")_ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+eapply(YlZ fin t top top owns _(YeXR fin top owns(row::src::peers) (src::row::peers)ltac:(intros;cbn;tauto)Gf) (N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
*intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
+split.
*intros q[<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
*split.
-- intros b len a O Gap W;change(memory(Yj t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YD in W;lia))).
-- intros q b len a I Seg W;change(memory(Yj t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq&Wq&Wide&Rep).
pose proof(YcE s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold YD in W;lia))).
Qed.
End QbUU.
Module QbUV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaD QZ QDW QME QPU Qaa QaE QeR Qhl QcF Q0l QaJ QN Qau Qat QaT Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgHy {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated:let owns:=YS bs pl rows n bo arr tx log builder fence first in let items:=(old++fresh)++warm in Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yn t top -> (forall b len a,owns b len ->YU b len log YP ->YD b len a ->memory t a=memory s a) ->Ydn t top owns(next++updated) -> (forall m,List.In m items ->exists q,List.In q updated/\Yo q=Yo m) -> (forall r m,List.In r next ->List.In m items ->Yo r<>Yo m) ->Yv0 t bs pl rows n bo arr tx log builder msg fence first next.
Proof.
intros owns items Lay Before After Pt Keep Group Cover Ne h os fs ws Post.
pose proof Lay as(_&_&_&_&Tx&Fm&Mf&Fh&_&_&Bl&Tl&Wl&_).
pose proof Post as(Ph&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr&_).
unfold Yn in Pt,Ph;rewrite Pt in Ph;injection Ph as<-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->Yl t(owner_record o bs tx msg)(record_offset spec)=Yl s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(YeVn o spec I)as B.
pose proof(w2n_lt hp);unfold Yl;destruct o;cbn[owner_record]in*.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold YD;rewrite Yq by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold YD;rewrite Yq by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YD;rewrite Yq by lia;lia. }
assert(From:forall q,List.In q((os++fs)++ws) ->exists m,List.In m items/\Yo q=Yo m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+destruct(Yez2 s t bs _ _ _ Bl Bo(Cells block_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+destruct(Yez2 s t tx _ _ _ Tl To(Cells transaction_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(Yez2 s t msg _ _ _ Wl Wo(Cells warm_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
split.
- apply(YxY t top owns(next++updated));[|exact Group].
intros q I;apply List.in_app_or in I as[I|I];[apply List.in_or_app;left;exact I|].
destruct(From q I)as(m&Im&E);destruct(Cover m Im)as(r&Ir&Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
rewrite(Yba t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)));exact Ir'.
- intros r q Ir Iq;destruct(From q Iq)as(m&Im&E);rewrite E;exact(Ne r m Ir Im).
Qed.
End QbUV.
Module QbUW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import QbUT QZ QT QU Qdr Qaa QaE QQ Qab Qaxa QR8 QNP Qbh QaJ QN Qau Qat Qb0X QLs Qae Qfu QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Theorem YgHz {F}(s t:state 64 F)hp log target key ret owns peers:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->YaT s hp target ->YPd s hp target key ->Ya s(strlit "inner")(Yo target) ->Ya s(strlit "key")key ->Ydn s hp owns(target::peers) -> (forall q,List.In q peers ->Yo target<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yo row=Yo target/\Yaw row=Yaw target/\ YaT t top row/\Ydn t top owns(row::peers) /\ (forall b len a,owns b len ->YU b len log YP ->YD b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K Group Ne Bounds Log Run.
destruct(YebC s t hp target key ret M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yac hp(n2w 32))in*.
assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Below:forall r b len,List.In r(target::peers) ->YV r b len ->w2n b+len<=w2n hp).
{ intros r b len I Seg;destruct(proj1(proj1 Group r I))as(B&W&Wide&Rep).
exact(proj2(proj2(YcE s hp _ _ _ _ Rep B Wide b len Seg))). }
assert(Ge:Ydn en h owns(target::peers)).
{ apply(YlZ s en hp h owns _ Group ltac:(lia)Dom Byte).
intros r b len a I Seg W;apply Old;specialize(Below _ _ _ I Seg);unfold YD in W;lia. }
assert(Re:YaT en h target).
{ apply(Ysp en hp h target);[apply(Yfc s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YCN s hp target b len Tr Seg);unfold YD in W;lia. }
assert(Qe:YPd en h target key).
{ destruct Q as[Z|(Alloc&Pre&Apart)].
- left;unfold YeB,Yl;rewrite Old;[exact Z|].
pose proof(YCN s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
destruct(YgHw en fin h log target key hp rv owns peers Me He(proj2 Span)Je C Re Qe Tab Key Val Ge Ne ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)as(top&row&P&A&Grow&Id&Width&Done&Gf&Keep&Rest).
exists top,row;split;[change(Yn(Yj t)top);rewrite Exit;exact P|].
split;[exact A|split;[lia|split;[exact Id|split;[exact Width|split;[exact(YiZ fin t top row Exit Done)|]]]]].
split.
- apply(YlZ fin t top top owns _ Gf(N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
- split.
+intros b len a O Gap W;change(memory(Yj t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YD in W;lia))).
+intros q b len a I Seg W;change(memory(Yj t)a=memory s a);rewrite Exit.
exact(eq_trans(Rest _ _ _ _ I Seg W)(Old a ltac:(specialize(Below _ _ _(or_intror I)Seg);unfold YD in W;lia))).
Qed.
End QbUW.
Module QbUX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import QbUW QH6 QbC QaB QT QU QaE QQ QN Qau Qat Qae QcU Qad QaJ Qbh Qaxa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Theorem YgI0 {F}(s t:state 64 F)hp log target key ret owns peers:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->YaT s hp target ->YPd s hp target key ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yo target)]) ->Ya s(strlit "key")key ->Ydn s hp owns(target::peers) -> (forall q,List.In q peers ->Yo target<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yo row=Yo target/\Yaw row=Yaw target/\ YaT t top row/\Ydn t top owns(row::peers) /\ (forall b len a,owns b len ->YU b len log YP ->YD b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q Pair K Group Ne Bounds Log Run.
destruct(YaG YCp _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YCp in Sel;rewrite evaluate_eqn in Sel;cbn[YFV evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(Yc5 _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yo target))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yo target))s)in*.
assert(T:Ya u(strlit "inner")(Yo target))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")key)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Gu:Ydn u hp owns(target::peers)).
{ exact(YlZ s u hp hp owns _ Group(N.le_refl _)eq_refl eq_refl(fun _ _ _ _ _ _ _=>eq_refl)). }
exact(YgHz u t hp log target key ret owns peers M H Fit J Cap(YiZ s u hp target eq_refl Tr) (YeJA s u hp target key eq_refl Q)T Ku Gu Ne Bounds Log Tail).
Qed.
End QbUX.
Module Qr3.
Import Base.
Import words.
Import panSem.
Import QaJ Qpl Qat QlC QBA Qab QT QJ.
Open Scope N_scope.
Definition Yhf {F}(s:state 64 F)hp sources(X:word 64->N->Prop) :=forall row,List.In row sources ->Yaw row=32 ->Ybl s hp row/\ forall b len,YV row b len ->X b len.
Lemma YgI1 {F}(s:state 64 F)tx hp log kbuf outer sources(X:word 64->N->Prop):YnR s tx hp log kbuf outer sources -> (forall row,List.In row sources ->Yaw row=32 ->forall b len,YV row b len ->X b len) ->Yhf s hp sources X.
Proof.
intros(_&_&_&_&_&_&_&_& (_&_&Rows&_) &_)Cover row I Width.
exact(conj(proj1(proj1(Rows row I)))(Cover row I Width)).
Qed.
Lemma YgI2 {F}(s t:state 64 F)hp sources X(Y:word 64->N->Prop):Yhf s hp sources X ->memaddrs t=memaddrs s ->be t=be s -> (forall b len,X b len ->Y b len) -> (forall row,List.In row sources ->Yaw row=32 ->Ycf(YV row)s t) ->Yhf t hp sources Y.
Proof.
intros Rows D B More K row I Size;destruct(Rows row I Size)as((Base&Width&Wide&Contents) &Cover).
split;[|intros b len Part;exact(More b len(Cover b len Part))].
refine(conj Base(conj Width(conj Wide _))).
exact(Ymt s t hp hp(Yo row)(Yaw row)(table_stride row)(table_lanes row)(table_arrays_at row)Contents(N.le_refl _)Width eq_refl D B(K row I Size)).
Qed.
Lemma YgI3 {F}(s t:state 64 F)hp sources X:Yhf s hp sources X ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t ->Yhf t hp sources X.
Proof.
intros R D B Kept;apply(YgI2 s t hp sources X X R D B(fun _ _ W=>W)).
intros row I Size b len a Part W;exact(Kept b len a(proj2(R row I Size)b len Part)W).
Qed.
Lemma YTC {F}(s t:state 64 F)hp sources X:Yj t=Yj s ->Yhf s hp sources X ->Yhf t hp sources X.
Proof.
intros E R;apply(YgI3 s t hp sources X R(f_equal(@memaddrs 64 F)E) (f_equal(@be 64 F)E)).
intros b len a Part W;exact(f_equal(fun z=>memory z a)E).
Qed.
Definition Yc9 sources b len:=exists row,List.In row sources/\Yaw row=32/\YV row b len.
Lemma YgI4 {F}(s t:state 64 F)hp sources X(Y:word 64->N->Prop):Yhf s hp sources X ->memaddrs t=memaddrs s ->be t=be s -> (forall b len,X b len ->Y b len) ->Ycf(Yc9 sources)s t ->Yhf t hp sources Y.
Proof.
intros Rows D B More Keep;apply(YgI2 s t hp sources X Y Rows D B More).
intros row I Size b len a Part W;apply(Keep b len a);[exists row;auto|exact W].
Qed.
End Qr3.
Module QbUY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qae Qa0 Qdq QaT Qbm QQ QG QJ Qaf QY Qab Qac QU Qad QT Qag QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QaQ Qag QhB Qaq Qci QG QaI Qy0 Qav Qasg QzS Qb5.
Local Abbreviation YhH:=(YhT false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWr Qn1 QdC QatU QatW Qpl Qbk Qbb Qau Qag QatX Qaum Qaun Qauo Qfi Qlc QQm Qkl.
Example index_set_heap_observer:forallb(YaD YGh Qlc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem builder_index_setter_heap_range {F}storage(initial s en:state 64 F):let allocation:=YhT storage in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->YgZ s ->reached allocation s setter en ->YgZ en.
Proof.
intros allocation M Base Root Range At.
assert(Rel:YXK allocation s 0).
{ intros p u args body ls sh w R;exact(Yxd initial M Base p u args body ls sh w(reached_trans _ _ _ _ _ _ Root R)). }
refine(Ybdm allocation s 0(YN _ _(proj1 M)_ _ Root) (eq_trans(YR6 _ _ _ _ Root)Base)Rel YGh index_set_heap_observer Range ltac:(destruct storage;reflexivity)setter en At eq_refl(N.le_0_l _)).
Qed.
Example index_allocation_keeps_destination storage:forallb(Qag.entry_ok(Yag storage)YQr)(functions guestAst)=true/\ keeps_key(Yag storage)YQr(YhT storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.
Theorem builder_index_allocation_updates_row {F}storage(initial s t:state 64 F)hp r buf rv owns:let allocation:=YhT storage in let protected:=YuR owns buf in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->Yaw r<=60 ->YaB s hp r ->Yau protected r -> (forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->aligned 3 buf ->w2n buf+64<=dimword 64 ->Ya s(strlit "kb")buf ->FLOOKUP(globals s)(Yag storage)=Some(ValWord(Yo r)) ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->exists top arrays,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YaB t top(Yd7 r arrays) /\Yau protected(Yd7 r arrays) /\ (Yd7 r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\ forall b len x,owns b len ->YD b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros allocation protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(proj1 Ms)as C.
destruct(YeBr storage s t rv C Run)as(en&z&ret&Site&SetRun&End).
destruct(Ye0n storage s en C Site)as(tab&key&val&Table&T&K&V).
rewrite(proj2(Yaf _ _(proj1(index_allocation_keeps_destination storage))_ _ _ _ C(proj2(index_allocation_keeps_destination storage))Site)),Name in Table;injection Table as<-.
pose proof(YeBv storage s en buf C KB Site)as Arg.
destruct(Yqf YbkB allocation s en setter(w2n hp)setter_floor_checked C ltac:(destruct storage;vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h&Ptr&Grow&Limit).
destruct(builder_index_setter_heap_range storage initial s en M Base Root(ex_intro _ hp(conj H(conj Low(conj Max A))))Site)as(h' &P&_&_&Al).
rewrite Ptr in P;injection P as<-.
assert(Live:YaB en h r).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ygu s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbH _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(Yh1 s hp _ _ _ _ Content L Wide b len Seg)as(_&_&B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Away.
apply(Ye8G storage s en hp buf Ms H Max KB Fit Site a);unfold YD in Cell;unfold YU in Away;lia. }
destruct(YeBw en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit Width Live Apart ltac:(intros b len O;specialize(Bounds b len O);lia)Align Fit T Arg V SetRun)as(top&arrays&Hp&Ag&Span&New&Away&Origin&Words).
exists top,arrays;split;[change(Yn(Yj t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|split;[|split;[exact Away|split]]]]].
- change(YaB(Yj t)top(Yd7 r arrays));rewrite End;exact New.
- destruct Origin as[Same|NewArrays];[left;exact Same|right;lia].
- intros b len x O Cell Outside;change(memory(Yj t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
apply(Ye8G storage s en hp buf Ms H Max KB Fit Site x);[specialize(Bounds b len(or_introl O));unfold YD in Cell;lia|exact Outside].
Qed.
Import Qaup QlC.
  End QbUY.
Module QbUZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import extra.
Import alignment.
Import Qbf QeS QT QU Qeu QCJ QnC QaE QiN Qx2 Qfe QQ Qax Qkm Qe0 QbX Qaq QjJ QN SiteTracker Ql3 Qae Qad.
Import QC5.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem YgI5 {F}(s y:state 64 F)log tab hp p args:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")tab ->lreach(Yh guestFn_jset)s p y ->YJ p(strlit "htab_set")args ->Ya y(strlit "t")tab/\Yy8 s y hp log/\mapped y.
Proof.
intros M Hp Hi0 LogFit J Cap T L Hc.
unfold Yn in Hp.
pose proof(proj1 M)as C;unfold Ya in T.
cbn[Yh guestFn_jset body]in L.
apply Yfy in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&S1&_&L)];[ncall E0 Hc|].
destruct(YIa v1 S1)as(ox&oy& ->).
pose proof En1 as(vs1&_&Lk1&_);unfold lookup_code in Lk1;rewrite C in Lk1.
pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock s))z1 _ C Run1)as Data.
injection Data as Mem1 Gl1.
set(x1:=set_var(strlit "old")(panSem.RStruct[ValWord ox;ValWord oy])(set_locals(locals s)z1))in L.
assert(C1:code x1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(Gx1:globals x1=globals s)by exact Gl1.
assert(Mx1:memory x1=memory s)by exact Mem1.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
apply YdW in L;destruct L as[[E0 _]|[L|(x2&E2&L)]];[ncall E0 Hc|exfalso;refine(Yjh _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
assert(E2':evaluate(journal_guard,x1)=(None,x2))by(rewrite<-E2;f_equal;f_equal;vm_compute;reflexivity).
destruct(Yd34 x1 x2 _ C1 ltac:(rewrite Gx1;exact Cap)E2')as(-> &n0&N0&Room).
change(w2n n0<YbQ)in Room.
apply Ymr in L;destruct L as[[E0 _]|(v3&Ev3&_&L)];[ncall E0 Hc|].
destruct(ld1 x1 _ v3 Ev3)as(ad&_& ->).
assert(V3:exists bytes,Val(memory x1 ad)=ValWord bytes)by(destruct(memory x1 ad)as[w];exists w;reflexivity).
destruct V3 as(bytes&V3);rewrite V3 in L.
set(x3:=set_var(strlit "klen")(ValWord bytes)x1)in L.
apply Yfy in L;destruct L as[[E0 _]|(b4&ls4&rt4&v4&z4&En4&Run4&_&_&L)];[ncall E0 Hc|].
pose proof En4 as(vs4&A4&Lk4&_).
cbn[extra.OPT_MMAP eval]in A4;unfold x3 in A4;rewrite Ypo in A4;cbn in A4;injection A4 as<-.
unfold lookup_code in Lk4;change(code x3)with(code x1)in Lk4;rewrite C1,Yey in Lk4.
destruct(_&&_)%bool in Lk4;[injection Lk4 as<- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY|++list.ZIP(List.map fst[(strlit "n",One)],[ValWord bytes]))(dec_clock x3))in Run4.
assert(Hn:Ya c4(strlit "n")bytes)by(unfold Ya,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd8 c4 z4 bytes v4 C1 Hn Run4)as(p0&Pp&Room4&Lim4& -> &Mem4&G4).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite Gx1,Hp in Pp;injection Pp as<-.
set(stop:=Yac hp bytes)in*.
specialize(Room4 Hi0).
set(x4:=set_var(strlit "kc")(ValWord hp)(set_locals(locals x3)z4))in L.
assert(C4:code x4=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C1).
assert(Gx4:globals x4=globals s|+(strlit "heap_ptr",ValWord stop))by(change(globals z4=globals s|+(strlit "heap_ptr",ValWord stop));rewrite G4;change(globals x1|+(strlit "heap_ptr",ValWord stop)=globals s|+(strlit "heap_ptr",ValWord stop));rewrite Gx1;reflexivity).
assert(Mx4:memory x4=memory s)by(change(memory z4=memory s);rewrite Mem4;exact Mx1).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4&_&B4&_).
apply YdW in L;destruct L as[[E0 _]|[L|(x5&E5&L)]];[ncall E0 Hc| |].
{ destruct(call_leaf _ _ _ _ _ L)as(E0&_);ncall E0 Hc. }
assert(Lkc:eval x4(Var Local(strlit "kc"))=Some(ValWord hp))by(cbn[eval];unfold x4;lk;reflexivity).
assert(Lkl:eval x4(Var Local(strlit "klen"))=Some(ValWord(n2w(w2n bytes))))by(rewrite n2w_w2n;cbn[eval];unfold x4,x3;lk;reflexivity).
rewrite YGa in Lim4,Hi0.
pose proof(copy_call_range x4 x5 _ _ _ hp(w2n bytes)C4 Lkc Lkl ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)E5)as W5.
assert(G5:globals x5=globals x4).
{ exact(Ql3.globals_check_sound _ YC2(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "kc");Var Local(strlit "key");Var Local(strlit "klen")])eq_refl x4 x5 None C4 E5). }
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(C5:code x5=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E5)C4).
assert(Lt5:FLOOKUP(locals x5)(strlit "t")=Some(ValWord tab))by(rewrite(kl _ _(strlit "t")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;exact T).
assert(Lo5:FLOOKUP(locals x5)(strlit "old")=Some(panSem.RStruct[ValWord ox;ValWord oy]))by(rewrite(kl _ _(strlit "old")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;reflexivity).
assert(Lk5:FLOOKUP(locals x5)(strlit "kc")=Some(ValWord hp))by(rewrite(kl _ _(strlit "kc")_ E5 ltac:(vm_compute;reflexivity));unfold x4;lk;reflexivity).
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
assert(J5:FLOOKUP(globals x5)(strlit "journal")=Some(ValWord log))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J).
assert(N5:FLOOKUP(globals x5)(strlit "journal_n")=Some(ValWord n0))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-Gx1;exact N0).
apply Ymr in L;destruct L as[[E0 _]|(v6&Ev6&_&L)];[ncall E0 Hc|].
pose proof(Yd35 x5 log n0 J5 N5)as Es;change(eval x5 Yd33=Some v6)in Ev6;rewrite Es in Ev6;injection Ev6 as<-.
set(slot:=YhU log n0)in*.
set(x6:=set_var(strlit "r")(ValWord slot)x5)in L.
destruct(YeVh log n0 LogFit Room)as(SE&SH);fold slot in SE,SH.
assert(SL:w2n log<=w2n slot)by lia.
assert(I6:jinv x6 s tab ox hp slot log oy(globals x5)).
{ unfold jinv,x6;lk;split;[exact Lt5|split;[exact Lo5|split;[exact Lk5|split;[reflexivity|]]]].
split;[reflexivity|split;[exact C5|split;[exact(eq_trans D5(eq_trans D4 D1))|split;[exact(eq_trans B5(eq_trans B4 B1))|]]]].
intros a Low _;change(memory x5 a=memory s a);rewrite(W5 a(or_introl Low));rewrite Mx4;reflexivity. }
jst I6 L Hc x7 E7 0 SL SH LogFit.
jst I6 L Hc x8 E8 8 SL SH LogFit.
jst I6 L Hc x9 E9 16 SL SH LogFit.
jst I6 L Hc x10 E10 24 SL SH LogFit.
apply YdW in L;destruct L as[[E0 _]|[L|(xi&Ei&L)]];[ncall E0 Hc|apply YJf in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|].
pose proof I6 as(Lt&_&_&_&G&Cx&Dx&Bx&Mo).
assert(N10:FLOOKUP(globals x10)(strlit "journal_n")=Some(ValWord n0))by(rewrite G;exact N5).
pose proof(YeVi x10 xi n0 N10 Ei)as ->.
apply YdW in L;destruct L as[[E0 _]|[L|(xr&_&L)]];[ncall E0 Hc| |apply YJf in L;[ncall L Hc|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
split;[exact Lt|split;[exact Mo|split;[exact Cx|exact(eq_trans Dx(proj2 M))]]].
Qed.
End QbUZ.
