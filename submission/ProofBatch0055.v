From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0025 ProofBatch0021 ProofBatch0026 ProofBatch0013 ProofBatch0002 ProofBatch0035 ProofBatch0003 ProofBatch0022 ProofBatch0036 ProofBatch0001 ProofBatch0006 ProofBatch0005 ProofBatch0029 ProofBatch0028 ProofBatch0014 ProofBatch0037 ProofBatch0032 ProofBatch0004 ProofBatch0018 ProofBatch0010 ProofBatch0011 ProofBatch0038 ProofBatch0054 ProofBatch0039 ProofBatch0009 ProofBatch0043 ProofBatch0041 ProofBatch0044 ProofBatch0008 ProofBatch0030 ProofBatch0046 ProofBatch0024 ProofBatch0040 ProofBatch0031 ProofBatch0033 ProofBatch0034 ProofBatch0042 ProofBatch0020 ProofBatch0047 ProofBatch0045 ProofBatch0053 ProofBatch0049 ProofBatch0051 ProofBatch0052 ProofBatch0050 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
Module Qaad.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QZ Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QaA Qjz QvN Qho QiP.
Import alignment.
Import QxU Qag Qhg.
Local Opaque Yi guestAst evaluate.
Import Qo8 QaaL QaaK QaaW Qwe QaaP.
Lemma Yd1f {F}(s t:state 64 F)tab keys nodes order m j e key:mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->j<18 ->Yd1G s tab keys nodes order j ->eval s e=Some(ValWord key) ->w2n key+27<=w2n tab ->evaluate(Y89 e,s)=(None,t) ->Yd1G t tab keys nodes order(j+1) /\Yl t m 40=Yl s m 40/\ locals t=locals s/\FLOOKUP(globals t)YFI=FLOOKUP(globals s)YFI.
Proof.
intros M Aa Low J(pos&next&root&live&tag&Back&Fresh& [Route Link] &Before&Positive&Slots)K Sep E.
assert(Ready:Yxu s tab keys nodes order 20 24 64 pos next)by(split;[exact Fresh|exists root,live,tag;auto]).
pose proof(YbdW s t(Y89 e)None keys nodes order 64(Ybda _)M Back E(or_introl eq_refl))as Bt.
pose proof(Yao _ _ protected_precompiles(Y89 e,s) (proj1 M)eq_refl _ _ E)as Global.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "aa";e;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 M),Fn in Look. destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
assert(Query:YBZ tab order 64 key 20)by(right;lia).
assert(Fit:w2n key+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
pose proof(Ybd6 en mid tab keys nodes order pos 20 24 64 next(panSem.Word(n2w 1))key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Query Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Out.
pose proof(Yd1O en mid tab keys nodes order pos 20 24 64 root next live tag _ key ret(proj1 Fresh)Route(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Query Fit Before M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Routed.
pose proof(Yd11 en mid tab keys nodes order pos 20 24 64 root next live tag _ key ret(proj1 Fresh)Route Link(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Before M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Linked.
assert(One:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Next:w2n(next+n2w 1)%w=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Two:w2n((next+n2w 1)+n2w 1)%w=w2n next+2)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Ne:pos<>(pos+n2w 1)%w)by(intro Eq;rewrite<-Eq in One;lia).
pose proof(Yd14 mid tab keys nodes order root 20 24 pos next 64 live tag Ne Routed Linked)as Aligned.
split.
- destruct Out as[(F0&r&l&g&I&B)|(F1&r&l&g&I&B)];destruct Aligned as[Old|(p&d&New)].
+exists pos,next,root,live,tag;split;[exact Bt|split;[exact F0|split;[exact Old|split;[exact Before|lia]]]].
+destruct(Yd12 mid tab nodes order _ _ _ _ _ 64 _ _ _ _(proj1 I)(proj1(proj1 New)))as[Eq _];contradiction.
+destruct(Yd12 mid tab nodes order _ _ _ _ _ 64 _ _ _ _(proj1(proj1 Old))(proj1 I))as[Eq _];contradiction.
+eexists _,_,_,_,_;split;[exact Bt|split;[exact F1|split;[exact New|split]]].
*intros i[Live|[Eq|Eq]];try subst i;[specialize(Before i Live)| |];lia.
*lia.
- split;[|split;[reflexivity|exact Global]].
apply(YbdL en mid tab keys nodes order pos 20 24 64 next _ key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Query Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body).
left;rewrite Yq by(pose proof(w2n_lt tab);lia);lia.
Qed.
End Qaad.
Module Qaae.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX QZ Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy Qbg QiP.
Import alignment.
Import QxU.
Local Opaque Yi guestAst evaluate.
Import Qwe Qd0 Qf0 QAG Q8f QaaP Qaad.
Lemma Yd1g {F}(s t:state 64 F)tab keys nodes order m base j:mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->j<18 ->Yd1G s tab keys nodes order j ->FLOOKUP(globals s)YFI=Some(ValWord base) ->w2n base+367<=w2n tab ->Ya s Ywy(n2w j) ->evaluate(Ybdi,s)=(None,t) ->Ya t Ywy(n2w(j+1)) /\Ya t(strlit "aa")tab/\Yd1G t tab keys nodes order(j+1) /\Yl t m 40=Yl s m 40/\FLOOKUP(globals t)YFI=Some(ValWord base).
Proof.
intros M Aa Low J Ready Ptr Space I Run;rewrite evaluate_eqn in Run;cbn[Ybdi evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y89 Ybdg,s))as[[r|]u]eqn:Insert in Run;[discriminate|].
assert(Key:eval s Ybdg=Some(ValWord(base+n2w(j*20))%w)).
{ cbn[Ybdg eval extra.OPT_MMAP];rewrite Ptr,I.
change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
assert(Fit:w2n(base+n2w(j*20))%w+27<=w2n tab)by(rewrite Yq by(pose proof(w2n_lt tab);lia);lia).
destruct(Yd1f s u tab keys nodes order m j Ybdg _ M Aa Low J Ready Key Fit Insert)as(A&G&L&P).
assert(Iu:Ya u Ywy(n2w j))by(unfold Ya;rewrite L;exact I).
rewrite evaluate_eqn in Run;cbn[Ybdh evaluate_body]in Run;rewrite(Ybj u Ywy _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
rewrite word_add_n2w;split;[apply YaS|split].
- apply Yat;[discriminate|unfold Ya;rewrite L;exact Aa].
- split;[exact A|split;[exact G|exact(eq_trans P Ptr)]].
Qed.
Theorem Yd1h {F}(s t:state 64 F)tab keys nodes order m base j:mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->j<=18 ->Yd1G s tab keys nodes order j ->FLOOKUP(globals s)YFI=Some(ValWord base) ->w2n base+367<=w2n tab ->Ya s Ywy(n2w j) ->evaluate(warm_loop,s)=(None,t) ->Ya t(strlit "aa")tab/\Yd1G t tab keys nodes order 18/\Yl t m 40=Yl s m 40.
Proof.
remember(18-j)as left;revert j s Heqleft;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros j s ->M Aa Low Range Ready Ptr Space I Run.
rewrite evaluate_eqn in Run;cbn[warm_loop evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Ybdj)as[[[w]| | ]|]eqn:Guard in Run;try discriminate.
destruct(negb _)eqn:On in Run.
2:{ injection Run as<-;assert(Eq:j=18).
{ destruct(N.eq_dec j 18)as[Done|Ne];[exact Done|].
assert(Check:forallb(fun k=>((n2w(N.of_nat k):word 64)<n2w 18)%w)(List.seq 0 18)=true)by(vm_compute;reflexivity).
apply forallb_forall with(x:=N.to_nat j)in Check;[|apply in_seq;lia].
rewrite N2Nat.id in Check;cbn[Ybdj eval]in Guard;rewrite I in Guard;cbn[ValWord word_cmp]in Guard;rewrite Check in Guard;injection Guard as<-;discriminate On. }
subst j;auto. }
assert(J:j<18).
{ destruct(N.eq_dec j 18)as[->|Ne];[|lia].
cbn[Ybdj eval]in Guard;rewrite I in Guard;change(Some(ValWord(n2w 0))=Some(ValWord w))in Guard;injection Guard as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|].
destruct(evaluate(Ybdi,dec_clock s))as[[r|]u]eqn:Step in Run.
{ pose proof(YfU Ybdi eq_refl(dec_clock s)u _ Step)as Ex;destruct r;try discriminate;contradiction. }
destruct(Yd1g(dec_clock s)u tab keys nodes order m base j M Aa Low J Ready Ptr Space I Step)as(Iu&Au&R&Gas&P).
destruct(IH(18-(j+1))ltac:(lia) (j+1)u eq_refl(YI _ _ _ _ Step M)Au Low ltac:(lia)R P Space Iu Run)as(At&Final&G);exact(conj At(conj Final(eq_trans G Gas))).
Qed.
Lemma Yd1i {F}(start s t:state 64 F)m base tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y8T s ->mapped s ->Ybdb s m ->Ya s(strlit "aa")tab ->FLOOKUP(globals s)YFI=Some(ValWord base) ->w2n base+367<=w2n tab ->follows_route Ybek Y8T s YTK t ->exists keys nodes order,Ya t(strlit "aa")tab/\Yd1G t tab keys nodes order 18/\Yl t m 40=Yl s m 40.
Proof.
intros Ms Base At M Init A Ptr Space Path.
destruct(Yd1H start s m Ms Base At Init)as(a&keys&nodes&order&Aa&Low&Ready);unfold Ya in Aa;rewrite A in Aa;injection Aa as<-.
rewrite warming_commands in Path;destruct Path as(q&x& [= <-] &E1&b&y& [= <-] &E2&r&z& [= <-] &E3&_& <-).
inversion E1;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion E2;subst;match goal with E:evaluate(Assign Local Ywy _,_)=(None,_) |- _=>rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate]end.
inversion E3;subst.
lazymatch goal with E:evaluate(warm_loop,?st)=(None,_) |- _=>exists keys,nodes,order;apply(Yd1h st _ tab keys nodes order m base 0 M ltac:(apply Yat;[discriminate|exact A])Low ltac:(lia)Ready Ptr Space(YaS _ _ _)E)end.
Qed.
End Qaae.
Module Qaaf.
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
Import QdH QcL.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ Qk6 QaFx.
Import QRh QaJz QaJy Qbv QaK2 QaZk QaK3.
Fixpoint framed_rollback_run(passes depth:nat)(m:YFK)tab(saved:word 64) (owned:word 64->bool):bool:=if w2n(load_table m tab 24)<=?w2n saved then true else match passes with O=>false|S rest=>YcCJ depth m tab(fun leaf=>List.forallb owned(Ycyv m tab leaf) &&framed_rollback_run rest depth(YJ8 m tab leaf)tab saved owned)end.
Lemma Yd1j {F} (s t:state 64 F):evaluate(truncate_body,s)<>(Some panSem.Break,t).
Proof. intro Run;exact(YiM truncate_body eq_refl _ _ _ Run). Qed.
Lemma Yd1k {F}(s u finish:state 64 F)tab r:mapped s ->Ya s(strlit "t")tab ->Yam YIV s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YKU,s)=(r,finish) ->r<>Some TimeOut ->exists(findst z:state 64 F)leaf,locals u=locals s/\memory findst=memory s/\Ya findst(strlit "t")tab/\leaf<>n2w 0/\ evaluate(Yh guestFn_htab_find_leaf,findst)=(Some(panSem.Return(ValWord leaf)),z) /\ memory u=YJ8(memory s)tab leaf.
Proof. intros M T On Body Loop Done.
destruct(Yb7A truncate_body(dec_clock s) (dec_clock s)u(reached_root _ _) (proj1 M)Body)as(Loc&rv&Call&Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1)))as[E|E];[exact E|exfalso];specialize(Fail E).
apply(Ybw0 YIV truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args&ls&sh&entry&last&RS&C&Fr&_&Del&End&Arg).
pose proof(f_equal(@memory 64 F)Fr)as Me;change(memory entry=memory s)in Me.
pose proof(f_equal(@code 64 F)Fr)as Ce;change(code entry=code s)in Ce.
destruct(YcCC entry last tab(eq_trans Ce(proj1 M))(Arg tab T)Del)as(findst&z&leaf&Tf&Ff&NZ&Lookup&Result).
pose proof(f_equal(@memory 64 F)Ff:memory findst=memory entry)as Mf.
pose proof(f_equal(@memory 64 F)End)as Out;change(memory u=memory last)in Out.
exists findst,z,leaf;split;[exact Loc|split;[congruence|split;[exact Tf|split;[exact NZ|split;[exact Lookup|rewrite Out,Result,Me;reflexivity]]]]].
Qed.
Theorem Yd1l {F} passes depth(s t:state 64 F)tab saved owned:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->framed_rollback_run passes depth(memory s)tab saved owned=true ->evaluate(YKU,s)=(None,t) ->forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
revert s;induction passes as[|p IH];intros s Map T N Check Run cell Outside;pose proof Run as Loop.
all:change(evaluate(While YIV truncate_body,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s YIV)as[[[v]| | ]|]eqn:G;try discriminate Run;destruct(negb(bool_decide(v=n2w 0)))eqn:Take in Run;try solve[injection Run as<-;reflexivity];assert(NZ:v<>n2w 0)by(intro D;subst;discriminate Take);cbn[framed_rollback_run]in Check;rewrite(YcCL _ _ _ _ T N G NZ)in Check;try discriminate Check.
destruct(clock s=?0)eqn:C in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(truncate_body,dec_clock s))as[[exit|]u]eqn:Body in Run.
{ destruct exit;try discriminate Run;exfalso;first[exact(Yd1j _ _ Body)|exact(Yaa2 _ _ Body)]. }
assert(On:Yam YIV s=true)by(unfold Yam;rewrite G;cbn[ValWord];rewrite Take,C;reflexivity).
destruct(Yd1k s u t tab None Map T On Body Loop ltac:(discriminate))as(st&z&leaf&Loc&Mem&Tb&Nonzero&Lookup&Image).
rewrite<-Mem in Check;destruct(YcCK _ _ _ _ depth _ Tb Check Lookup)as(i&E&Paid);injection E as<-.
destruct Paid as[Z|Paid];[contradiction|];rewrite Mem in Paid;apply Bool.andb_true_iff in Paid as[Slots Next];rewrite<-Image in Next.
transitivity(memory u cell).
- apply(IH u(YI _ _ _ _ Body Map));[unfold Ya;rewrite Loc;exact T|unfold Ya;rewrite Loc;exact N|exact Next|exact Run|exact Outside].
- rewrite Image;apply Ycyw;intro In;apply List.forallb_forall with(x:=cell)in Slots;congruence||exact In.
Qed.
End Qaaf.
Module Qaag.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qa1 Qjj.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QcL.
Import asm.
Import QmZ Qbg QQ QaP Qao Qay Qf0 QpE QJ.
Import Qbv QaK2 QaK3 QaK1 Qaaf QaK6 QaA.
Lemma Yd1m depth mem nodes bits(P Q:word 64->bool): (forall i,P i=true ->Q i=true) ->forall i,check_lookup_tree depth mem nodes bits P i=true ->check_lookup_tree depth mem nodes bits Q i=true.
Proof.
intros Weaken;induction depth as[|d IH];intros i Good;cbn[check_lookup_tree]in*;destruct(bool_decide(i=n2w 0));try reflexivity;destruct(bool_decide(YgE mem nodes i 24=bits));try exact(Weaken i Good);try discriminate Good.
apply Bool.andb_true_iff in Good as[L R];apply Bool.andb_true_iff;split;apply IH;assumption.
Qed.
Lemma Yd1n passes depth m tab saved owned:framed_rollback_run passes depth m tab saved owned=true ->check_rollback_run passes depth m tab saved=true.
Proof.
revert m;induction passes as[|p IH];intros m Good;cbn[framed_rollback_run]in Good;cbn[check_rollback_run];destruct(w2n(load_table m tab 24)<=?w2n saved);try reflexivity;try discriminate Good.
unfold YcCJ in*;eapply Yd1m;[|exact Good].
intros i Q;apply Bool.andb_true_iff in Q as[_ Tail];exact(IH _ Tail).
Qed.
Lemma Yd1o {F} g p(s t:state 64 F)value:falls_through p=true ->evaluate(While g p,s)<>(Some(panSem.Return value),t).
Proof.
intro Shape;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
- destruct r;try discriminate E;pose proof(YiM p Shape _ _ _ B);contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as K;cbn[clock dec_clock set_clock]in K;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Theorem Yd1p {F} (s t:state 64 F)tab saved passes depth owned ret k:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->framed_rollback_run passes depth(memory s)tab saved owned=true ->evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_htab_truncate)s=Some k ->k<=YcCf passes/\ forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
intros M T N Check Run Work;split.
- exact(YcCg s t tab saved depth _ k passes M T N(Yd1n _ _ _ _ _ _ Check)Run ltac:(discriminate)Work).
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&_&Tail& ->).
set(entry:=set_var(strlit "stride")v s)in*.
destruct(YdO YKU(panLang.Return(panLang.Const(n2w 0)))entry fin ret(fun a b w=>Yd1o YIV truncate_body a b w eq_refl)Tail)as(u&Loop&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
exact(Yd1l passes depth entry u tab saved owned M(Yat s(strlit "stride")v(strlit "t")tab ltac:(discriminate)T) (Yat s(strlit "stride")v(strlit "n")saved ltac:(discriminate)N)Check Loop).
Qed.
End Qaag.
Module Qaah.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ QaP Qf0 QpE QJ QaJw Qbv QaJy QaZh QVu QlW QaZj Qaa3.
Theorem Yd1q {F}(s:state 64 F)tab nodes order root bytes current cap live tag:YE5 s tab nodes order root bytes current cap live tag ->tag root=(bytes*n2w 8)%w ->0<w2n current ->load_table(YJ8(memory s)tab root)tab 56=n2w 0.
Proof.
intros T Tag Pos;pose proof T as(R&Cap&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & (_&Live&Idx&Leaves) &Slots).
set(m:=memory s).
assert(N:load_table m tab 40=nodes)by(unfold m,load_table,Yl in*;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order)by(unfold m,load_table,Yl in*;rewrite Ord;reflexivity).
assert(C:load_table m tab 24=current)by(unfold m,load_table,Yl in*;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root)by(unfold m,load_table,Yl in*;rewrite Root;reflexivity).
destruct(Slots _(Ycyk current Pos))as(i&Entry&LI).
assert(New:load_table(YXA m tab root)tab 56=root).
{ transitivity(load_table m tab 56);[|exact H];apply(Ycyr _ _ _ cap);rewrite ?N,?O,?C.
- exact R.
- exact(proj1(Leaves root Live Tag)).
- unfold m;rewrite Entry;exact(Idx _ LI). }
change(load_table(YcC4(YXA m tab root)tab(load_table m tab 40)root)tab 56=n2w 0).
rewrite N;unfold YcC4;rewrite New;destruct(bool_decide(root=root))eqn:E.
- exact(Yd0Y _ tab nodes root cap(Ycyo _ _ _ _ R)(Idx _ Live)).
- assert(bool_decide(root=root)=true)by(apply bool_decide_spec;reflexivity);congruence.
Qed.
End Qaah.
Module Q5Y.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbv QaQ Q1I QT QpE QaP QaN6.
Open Scope N_scope.
Local Opaque evaluate.
Definition journal_region {F} tab bytes nodes order cap(m:YxU) :=load_table m tab 56=n2w 0 \/exists(s:state 64 F)root current live tag,memory s=m/\ YzU s tab nodes order root bytes current cap live tag.
End Q5Y.
Module Qaai.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import QaQ QoS Q1I Qaa1 QaZx QaZm QaL Qfg Qe6 QaK1.
Open Scope N_scope.
Definition Yd1r tab nodes order cap(a:word 64) := (exists off,off<64/\ a=(tab+n2w off)%w) \/ (exists(i:word 64)off,w2n i<=cap/\ off<32/\ a=Yb6 nodes i(n2w off)) \/ (exists i,w2n i<=cap/\ a=Yf8 order i).
Theorem Yd1s {F} (s:state 64 F)m tab nodes order root bytes current cap live tag:YzU s tab nodes order root bytes current cap live tag -> (forall a,Yd1r tab nodes order cap a ->m a=memory s a) ->YzU(set_memory m s)tab nodes order root bytes current cap live tag.
Proof.
intros(Table&Parents&Entries)Same.
destruct Table as(Ranges&Size&Bytes&Count&Nodes&Order&Root&Tree&Slots).
pose proof Tree as(Ord&RootLive&Bound&_).
assert(Header:forall off x,off<64 ->Yan s tab off x ->Yan(set_memory m s)tab off x).
{ intros off x Fit(Dom&Cell);split;[exact Dom|].
change(m(tab+n2w off)%w=Word x);rewrite Same;[exact Cell|left;exists off;auto]. }
assert(Node:forall i off,live i ->off<32 ->m(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off L Fit;apply Same;right;left;exists i,off;auto. }
assert(Field:forall i off,live i ->off<32 ->YgE m nodes i off=YgE(memory s)nodes i off).
{ intros i off L Fit;unfold YgE;rewrite Node by assumption;reflexivity. }
assert(Item:forall j,w2n j<w2n current ->m(Yf8 order j)=memory s(Yf8 order j)).
{ intros j J;apply Same;right;right;exists j;split;[lia|reflexivity]. }
split.
- split;[exact Ranges|split;[exact Size|]].
split;[apply Header;[lia|exact Bytes]|split;[apply Header;[lia|exact Count]|]].
split;[apply Header;[lia|exact Nodes]|split;[apply Header;[lia|exact Order]|split;[apply Header;[lia|exact Root]|]]].
split.
+apply(Y4g s(set_memory m s)nodes nodes root(bytes*n2w 8)%w cap live tag Tree).
intros i off L Fit;split;[apply Node;assumption|auto].
+intros j J;destruct(Slots j J)as(i&Read&L);exists i;split;[exact(eq_trans(Item j J)Read)|exact L].
- split.
+change(journal_parent_links m nodes root(bytes*n2w 8)%w live tag).
destruct Parents as[NZ Top Back Dist Parent]. constructor.
*exact NZ.
*rewrite(Field root 0 RootLive eq_refl);exact Top.
*intros i off L Int Lane.
assert(Fit:off<32)by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
assert(Child:live(YgE(memory s)nodes i off)).
{ destruct(Ord i L)as(_&_&Edges);destruct(Edges Int)as(l&h&A&B&LL&HH&_).
destruct Lane as[->| ->];[rewrite(Y6k _ _ _ _ _ A);exact LL|rewrite(Y6k _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
*intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
*intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D)as(P&I&Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
+change(Yd0L m nodes order current live tag(bytes*n2w 8)%w).
intros j J;destruct(Entries j J)as(i&Cell&L&Tag&Position).
exists i;rewrite(Item j J),(Field i 16 L eq_refl);auto.
Qed.
End Qaai.
Module Qaaj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ QaP Qf0 QpE QJ QRh Qbv QaJy QaK4 QaZh QaK1 QaZj QaQ QaZu Qaa1 Q1I Qaah QaZm QaZl.
Definition Yd1t {F} tab bytes(m:YFK):Prop:=load_table m tab 56=n2w 0 \/exists(s:state 64 F)nodes order root current cap live tag,memory s=m/\ YzU s tab nodes order root bytes current cap live tag.
Lemma Yd1u depth m nodes bits accept:covered_lookup_leaves depth m nodes bits accept(n2w 0).
Proof. destruct depth;cbn[covered_lookup_leaves];exact I. Qed.
Theorem Yd1v {F} tab bytes saved m: @Yd1t F tab bytes m ->exists n,rollback_pass_bound(N.to_nat(w2n(load_table m tab 24)-w2n saved)) (N.to_nat(w2n(bytes*n2w 8)%w))m tab saved=Some n/\ N.of_nat n<=w2n(load_table m tab 24)-w2n saved.
Proof.
intro Initial;eapply(Ycz3 _ tab saved(@Yd1t F tab bytes));[|exact Initial|lia].
intros u[Empty|(s&nodes&order&root&current&cap&live&tag& <- &Linked)]Need.
- rewrite Empty;apply Yd1u.
- pose proof Linked as(T&Parents&Entries);pose proof T as(_&_& [_ Bytes] & [_ Count] & [_ Nodes] &_& [_ Root] & (Order&L&_) &_).
assert(B:load_table(memory s)tab 0=bytes)by(unfold load_table,Yl in*;rewrite Bytes;reflexivity).
assert(C:load_table(memory s)tab 24=current)by(unfold load_table,Yl in*;rewrite Count;reflexivity).
assert(N:load_table(memory s)tab 40=nodes)by(unfold load_table,Yl in*;rewrite Nodes;reflexivity).
assert(R:load_table(memory s)tab 56=root)by(unfold load_table,Yl in*;rewrite Root;reflexivity).
rewrite B,N,R,C;rewrite C in Need;assert(Pos:0<w2n current)by lia.
eapply(Ycz4 s nodes(bytes*n2w 8)%w live tag _ Order);[|exact L|lia].
intros i V Tag;split.
+destruct(classical_dec(i=root))as[Eq|D].
*left;subst i;exact(Yd1q s tab nodes order root bytes current cap live tag T Tag Pos).
*right;set(after:=YJ8(memory s)tab i);exists(set_memory after s),nodes,order,(load_table after tab 56),(current-n2w 1)%w,cap,(YYq live(YgE(memory s)nodes i 0)i),tag.
split;[reflexivity|exact(Yd0m s tab nodes order root bytes current cap live tag i Linked Pos V Tag D)].
+rewrite(Ycys s tab nodes order root bytes current cap live tag i T V Tag Pos);exact(Ycyk current Pos).
Qed.
End Qaaj.
Module Qaak.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH.
Import asm.
Import QmZ QaP Qf0 QpE Qbv QaK4 QaQ Qaa1 QJ.
Lemma Yd1w depth m tab saved:load_table m tab 56=n2w 0 ->exists n,rollback_pass_bound 1 depth m tab saved=Some n/\(n<=1)%nat.
Proof.
intro Empty;cbn[rollback_pass_bound];destruct(w2n(load_table m tab 24)<=?w2n saved);[exists O;split;[reflexivity|lia]|].
rewrite Empty;destruct depth;exists 1%nat;split;[reflexivity|lia|reflexivity|lia].
Qed.
End Qaak.
Module QHc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QaN6 Q5Y Qaai Qbv QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yd1x(F:Type) (tab bytes nodes order:word 64) (cap:N):heap_assertion.
Proof.
refine {|cells:=Yd1r tab nodes order cap;holds:=@journal_region F tab bytes nodes order cap|}.
intros m other Same[Empty|(s&root&count&live&tag& <- &T)].
- left;unfold load_table in*;rewrite Same;[exact Empty|left;exists 56;split;[lia|reflexivity]].
- right;exists(set_memory other s),root,count,live,tag;split;[reflexivity|].
exact(Yd1s s other tab nodes order root bytes count cap live tag T Same).
Defined.
End QHc.
Module Qaal.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy Qdr Qh1 QFG QiP Qae.
Import alignment.
Import QxU.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qo8 QaaX Qox QaEj Qfg QHc Qaai QaQ Qm8 Qbv.
Lemma Yd1y tab nodes order cap a:Ynf tab nodes order cap ->Yd1r tab nodes order cap a ->w2n tab<=w2n a/\w2n a+8<=w2n order+(cap+1)*8.
Proof.
intros(H&N&O) [(off&Small& ->)|[(i&off&I&Small& ->)|(i&I& ->)]].
- rewrite Yq by(pose proof(w2n_lt nodes);lia);lia.
- assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(YsI nodes i(n2w off)cap ltac:(pose proof(w2n_lt order);lia)I ltac:(lia)),Off;lia.
- rewrite(YPT order i cap O I);lia.
Qed.
Theorem Yd1z {F}(s t:state 64 F)aa hp ret:mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->Yd1Q s aa ->Ya s(strlit "key_len")(n2w 52) ->Ya s(strlit "cap")(n2w 16) ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\exists an ao ac sk sn so,fresh_layout t hp sk sn so(n2w 0)52 56 16(n2w 1) /\YeB t hp/\ YbdU t sk sn so 16/\owned_below(Yd1x F aa(n2w 20)an ao ac)hp/\ holds(YbCM(Yd1x F aa(n2w 20)an ao ac)(Yd1x F hp(n2w 52)sn so 16))(memory t).
Proof.
intros M Hp0 Base Limit Al(ac&ak&an&ao&pos&next& ((Lay&Head) &root&live&tag& [Route Journal] &Before) &Back&Rest)K C Run.
apply aligned_iff in Al.
change(w2n hp mod 8=0)in Al.
destruct(YbXC s t hp 52 56 16 ret M Hp0 Base Limit Al K C ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Run)as(-> &sk&sn&so&Storage&H&Empty).
destruct Back as(_&_&_&h&Hp&End&_);change(Yn s h)in Hp;unfold Yn in Hp;rewrite Hp0 in Hp;injection Hp as<-.
pose proof(proj1 Lay)as Range;pose proof(proj1 Storage)as Range2.
assert(Below:owned_below(Yd1x F aa(n2w 20)an ao ac)hp).
{ intros a Read;pose proof(Yd1y _ _ _ _ _ Range Read);lia. }
split;[reflexivity|exists an,ao,ac,sk,sn,so;split;[exact(conj Storage H)|split;[exact Empty|]]].
assert(Init:YaJ 0(globals s))by(exists hp;split;[exact Hp0|lia]).
pose proof(Y4D s t _ _ 0 YbdZ M Init Run(or_intror(ex_intro _ _ eq_refl)))as Top.
pose proof(YbdR s t hp(n2w 52)(n2w 16)_(proj1 M)Hp0 Limit K C ltac:(reflexivity)Run)as Arrays.
split;[exact(YbdV t hp sk sn so(n2w 0)52 56 16 Storage Arrays Top)|split;[exact Below|split]].
- intros a A B;pose proof(Below a A);pose proof(Yd1y _ _ _ _ _ Range2 B);lia.
- split.
+apply(YbCO _ hp(memory s));[|exact Below|right;exists s,root,pos,live,tag;auto].
exact(Ybo2 s t hp(ValWord hp)M Hp0 Limit Run).
+left;unfold load_table;change(memory t(hp+n2w 56)%w=Word(n2w 0))in Empty;rewrite Empty;reflexivity.
Qed.
End Qaal.
Module Qaam.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy Qbg Qdr QFG QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QCT Qo8 QaaX QHc QaQ Qaal.
Definition Yd20:=match Ybeq with Seq _(DecCall _ _ _ _ b)=>b|_=>panLang.Skip end.
Lemma Yd21:Ybeq=Seq panLang.Skip(DecCall(strlit "ak")One(strlit "htab_new") [Const(n2w 52);Const(n2w 16)]Yd20).
Proof. reflexivity. Qed.
Theorem Yd22 {F}(s t:state 64 F)aa hp:mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->Yd1Q s aa ->Ya s(strlit "aa")aa ->follows_route[seq_second;binding_tail]Ybeq s Yd20 t ->Ya t(strlit "aa")aa/\Ya t(strlit "ak")hp/\exists an ao ac sk sn so,fresh_layout t hp sk sn so(n2w 0)52 56 16(n2w 1) /\YeB t hp/\ YbdU t sk sn so 16/\owned_below(Yd1x F aa(n2w 20)an ao ac)hp/\ holds(YbCM(Yd1x F aa(n2w 20)an ao ac)(Yd1x F hp(n2w 52)sn so 16))(memory t).
Proof.
intros M Hp Base Lim Al Table Aa Path;rewrite Yd21 in Path;destruct Path as(q&v& [= <-] &Skip&b&z& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Call;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Tick)end;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;try discriminate Look.
injection Look as BP LS RT;subst.
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?u) |- _=>destruct(Yd1z entry u aa hp v M Hp Base Lim Al Table eq_refl eq_refl E)as(-> &an&ao&ac&sk&sn&so&Ready&Empty&Back&Below&Pair)end.
split;[apply Yat;[discriminate|exact Aa]|split;[apply YaS|exists an,ao,ac,sk,sn,so;exact(conj Ready(conj Empty(conj Back(conj Below Pair))))]].
Qed.
End Qaam.
Module Qaan.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QaA Qdr Qv1 QFG QfT QiP.
Import alignment.
Import QxU.
Local Opaque Yi guestAst evaluate.
Import Qf0 QAG Qo8 QaQ QaaV QaCD Qaam QaaN QaCE QaCF.
Definition Yd23:=match Yd20 with Seq _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition Yu9:=match Yd23 with Seq(Call _ _[_;k;_])_=>k|_=>Const(n2w 0)end.
Definition storage_set:=Call(Some(None,None))(strlit "htab_set")[loc "ak";Yu9;Const(n2w 1)].
Example storage_iteration_syntax:Yd23=Seq storage_set Ybdh.
Proof. reflexivity. Qed.
Definition Yd24 {F}(s:state 64 F)tab cap keys nodes order pos next:=Y71 s tab keys nodes order 52 56 cap pos next/\YbdU s keys nodes order cap/\2<=cap/\0<w2n next<=cap+1/\w2n pos<=cap/\w2n next=2*w2n pos/\exists half,cap=2*half.
Definition storage_layout {F}(s:state 64 F)tab:=exists cap keys nodes order pos next,Yd24 s tab cap keys nodes order pos next.
Local Opaque Yu9.
Theorem Yd25 {F}(s t:state 64 F)tab keys nodes order:mapped s ->Ya s(strlit "ak")tab ->fresh_layout s tab keys nodes order(n2w 0)52 56 16(n2w 1) ->YeB s tab ->YbdU s keys nodes order 16 ->evaluate(storage_set,s)=(None,t) ->storage_layout t tab/\ forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Ak(Lay&H)Empty Back E.
pose proof(YbdW s t storage_set None keys nodes order 16(Ybda _)M Back E(or_introl eq_refl))as Bt.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "ak";Yu9;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval loc]in Args;rewrite Ak in Args;destruct(eval s Yu9);[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite(proj1 M)in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look.
2:discriminate Look.
injection Look as BP LS RT.
subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YbXP en mid tab(n2w 1)52 56 keys nodes order(n2w 0)16(panSem.Word(n2w 1))ret M eq_refl eq_refl Empty H ltac:(change(1<=16);lia)ltac:(change(0<16);lia)Lay Body)as(_&Ready).
pose proof(Yd1B en mid tab(n2w 1)52 56 keys nodes order(n2w 0)16(panSem.Word(n2w 1))ret M eq_refl eq_refl Empty H ltac:(change(1<=16);lia)ltac:(change(0<16);lia)Lay Body)as Parent.
split.
- exists 16,keys,nodes,order,(n2w 1),(n2w 2);split.
+split;[exact(proj1(YbdM mid tab keys nodes order 52 56 16 ltac:(lia)Ready))|].
exists(n2w 1),(fun i=>i=n2w 1),(fun _:word 64=>n2w 416);split;[split|intros i ->;change(0<1<2);lia].
*split;[exact(YbcD mid tab keys nodes order 52 56 16 ltac:(lia)Ready)|split;[apply YbcF|apply YbcG]].
*exact(Yd1C mid tab keys nodes order 52 56 16 ltac:(lia)Ready Parent).
+split;[exact Bt|change(2<=16/\0<2<=17/\1<=16/\2=2*1/\exists half,16=2*half);repeat split;try lia;exists 8;reflexivity].
- intros cell Low;apply(YbdC en mid tab(n2w 1)52 56 keys nodes order(n2w 0)16 _ ret M eq_refl eq_refl Empty H ltac:(change(1<=16);lia)ltac:(change(0<16);lia)Lay Body);left;exact Low.
Qed.
End Qaan.
Module Qaao.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QaA Qjz QvN Qho QiP.
Import alignment.
Import QxU Qhg.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qjz QvN QaaL QaaK QaaW Qo8 Qaan.
Local Opaque Yu9.
Lemma Yd26 {F}(s t:state 64 F)tab cap keys nodes order pos next key:mapped s ->Ya s(strlit "ak")tab ->Yd24 s tab cap keys nodes order pos next ->w2n next+1<=cap ->w2n pos<cap ->eval s Yu9=Some(ValWord key) ->YBZ tab order cap key 52 ->w2n key+52<=dimword 64 ->evaluate(storage_set,s)=(None,t) ->storage_layout t tab/\forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Aa(Fused&Back&Min&Nonzero&Count&Occupancy&Even)Room Pos K Sep Fit E.
destruct Fused as(Fresh&root&live&tag& [Route Link] &Before).
assert(Ready:Yxu s tab keys nodes order 52 56 cap pos next)by(split;[exact Fresh|exists root,live,tag;auto]).
pose proof(YbdW s t(storage_set)None keys nodes order cap(Ybda _)M Back E(or_introl eq_refl))as Bt.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "ak";Yu9;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(Ybd6 en mid tab keys nodes order pos 52 56 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)Room Pos Sep Fit M eq_refl eq_refl eq_refl(or_intror eq_refl)Body)as Out.
pose proof(Yd1O en mid tab keys nodes order pos 52 56 cap root next live tag _ key ret(proj1 Fresh)Route(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Sep Fit Before M eq_refl eq_refl eq_refl(or_intror eq_refl)Body)as Routed.
pose proof(Yd11 en mid tab keys nodes order pos 52 56 cap root next live tag _ key ret(proj1 Fresh)Route Link(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Before M eq_refl eq_refl eq_refl(or_intror eq_refl)Body)as Linked.
pose proof(proj1(proj1 Fresh))as(_&_&Lim);change(w2n Yy)with 2952790016 in Lim.
assert(One:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Next:w2n(next+n2w 1)%w=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Two:w2n((next+n2w 1)+n2w 1)%w=w2n next+2)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Ne:pos<>(pos+n2w 1)%w)by(intro Eq;rewrite<-Eq in One;lia).
pose proof(Yd14 mid tab keys nodes order root 52 56 pos next cap live tag Ne Routed Linked)as Aligned.
split.
- destruct Out as[(F0&r&l&g&I&B)|(F1&r&l&g&I&B)];destruct Aligned as[Old|(p&d&New)].
+exists cap,keys,nodes,order,pos,next;split;[split;[exact F0|exists root,live,tag;auto]|exact(conj Bt(conj Min(conj Nonzero(conj Count(conj Occupancy Even)))))].
+destruct(Yd12 mid tab nodes order _ _ _ _ _ cap _ _ _ _(proj1 I)(proj1(proj1 New)))as[Eq _];contradiction.
+destruct(Yd12 mid tab nodes order _ _ _ _ _ cap _ _ _ _(proj1(proj1 Old))(proj1 I))as[Eq _];contradiction.
+exists cap,keys,nodes,order,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split.
*split;[exact F1|];eexists _,_,_;split;[exact New|];intros i[Live|[Eq|Eq]];try subst i;[specialize(Before i Live)| |];lia.
*split;[exact Bt|repeat split;try exact Even;lia].
- intros cell Low;apply(YbdL en mid tab keys nodes order pos 52 56 cap next _ key ret Ready ltac:(lia)Room Pos Sep Fit M eq_refl eq_refl eq_refl(or_intror eq_refl)Body).
left;exact Low.
Qed.
End Qaao.
Module Qaap.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QaA Qho QiP Qae.
Import alignment.
Import QxU Qhg.
Local Opaque Yi guestAst evaluate.
Import Qf0 Q5h QaS Qo8 QaaZ Qaan.
Local Opaque Yu9.
Lemma Yd27 {F}(s t:state 64 F)tab cap keys nodes order pos next key heap:mapped s ->Ya s(strlit "ak")tab ->Yd24 s tab cap keys nodes order pos next ->(cap<w2n next+1 \/cap<=w2n pos) ->eval s Yu9=Some(ValWord key) ->w2n key+59<=w2n tab ->sourceBase<=w2n tab ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->aligned 3 heap ->evaluate(storage_set,s)=(None,t) ->storage_layout t tab/\forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Aa Table Full K KeyLow Base Hp Floor Lim Ah E.
assert(Ready:Yxu s tab keys nodes order 52 56 cap pos next).
{ destruct Table as((F0&r&l&g& [Route Link] &Before) &_);split;[exact F0|exists r,l,g;auto]. }
destruct Table as(Both&Back&Min&Bounds&Count&Occupancy& (half&Even)).
pose proof(YbdW s t(storage_set)None keys nodes order cap(Ybda _)M Back E(or_introl eq_refl))as Bt.
destruct Back as(Ak&An&Ao&h&Hh&End&Limit);unfold Yn in Hp;rewrite Hp in Hh;injection Hh as<-.
assert(Init:YaJ 0(globals s))by(exists heap;split;[exact Hp|lia]).
pose proof(Y4D s t _ _ 0(Ybda _)M Init E(or_introl eq_refl))as Top.
assert(KB:sourceBase<=w2n keys)by(pose proof Ready as(((_&L&_) &_) &_);lia).
assert(Edge:w2n next=cap)by lia;assert(Pos:w2n pos<cap)by lia.
assert(Sep:YBZ tab order cap key 52)by(right;lia).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "ak";Yu9;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
split.
- destruct(Yd1X en mid tab heap keys nodes order pos 52 56 7 cap next(panSem.Word(n2w 1))key ret Both ltac:(lia)Edge Pos Hp Lim KB Ak An Ao Ah End eq_refl Min ltac:(lia)M eq_refl eq_refl eq_refl(or_introl(or_intror(or_introl eq_refl)))Body)as[Hit|(ns&ord&Insert&Storage)].
+exists cap,keys,nodes,order,pos,next;unfold Yd24;split;[exact Hit|];split;[exact Bt|repeat split;try lia;exists half;exact Even].
+exists(2*cap),heap,ns,ord,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;unfold Yd24;split;[exact Insert|];split;[exact(YbdV mid tab heap ns ord _ 52 56(2*cap) (proj1(proj1 Insert))Storage Top)|].
pose proof Ready as((((_&_&High) &_) &_) &_);change(w2n Yy)with 2952790016 in High.
assert(N1:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite !Yq by(change(dimword 64)with 18446744073709551616;lia);repeat split;try lia;exists cap;reflexivity.
- intros cell Low;apply(YbwK en mid tab heap keys nodes order pos 52 56 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Min Hp Floor Lim Sep Fit M eq_refl eq_refl eq_refl(or_intror eq_refl)Body).
exact Low.
Qed.
End Qaap.
Module Qaaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qmo QG QcW Qlc QaI Qci QhB Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaI Qav QQm.
Import alignment.
Definition Yd28(p:prog 64):=match p with|Seq panLang.Skip(DecCall k _ f _ _)=>bool_decide(k=strlit "ak") &&bool_decide(f=strlit "htab_new") |panLang.Call _ f(Var Local k::_)=>bool_decide(k=strlit "ak") &&bool_decide(f=strlit "htab_set") |_=>false end.
Example storage_writers_exclusion:forallb(YaD Yd28 writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example storage_init_exclusion:forallb(YaD Yd28 Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd29 {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Yd28 p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR Yd28 Ykd storage_init_exclusion YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgZ a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YXK Ypq a 0)by(apply(Yb2p Ypq a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLe Ypq a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybdm Ypq a 0 C B Rel Yd28 storage_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End Qaaq.
Module Qaar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy Qbg Qdr QFG QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QAG Qo8 QaQ QaY Qaan Qaao Qaap Qaaq QhC.
Definition storage_table_state {F}(s:state 64 F)tab:= (exists keys nodes order,fresh_layout s tab keys nodes order(n2w 0)52 56 16(n2w 1) /\YeB s tab/\YbdU s keys nodes order 16) \/storage_layout s tab.
Lemma Yd2A {F}(start s t:state 64 F)tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start storage_set s ->mapped s ->Ya s(strlit "ak")tab ->sourceBase<=w2n tab ->storage_table_state s tab ->eval s Yu9=Some(ValWord key) ->w2n key+59<=w2n tab ->evaluate(storage_set,s)=(None,t) ->storage_layout t tab/\ forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros Map Base At M Ak Below[(keys&nodes&order&Fresh&Empty&Back)|(cap&keys&nodes&order&pos&next&Table)]Key Fit Run.
- exact(Yd25 s t tab keys nodes order M Ak Fresh Empty Back Run).
- destruct(N.le_gt_cases(w2n next+1)cap)as[Room|Full].
+destruct(N.lt_ge_cases(w2n pos)cap)as[Pos|Over].
*apply(Yd26 s t tab cap keys nodes order pos next key M Ak Table Room Pos Key);[right;lia|pose proof(w2n_lt tab);lia|exact Run].
*destruct Table as(_&_&Min&Front&Pos&Occ&Even);lia.
+destruct(Yd29 start s storage_set Map Base eq_refl At)as(hp&Hp&_&Lim&Al).
assert(Floor:w2n tab+88<=w2n hp).
{ destruct Table as(((((H&N&O) &_) &_) &_) & (_&_&_&h&Hh&End&_) &_);unfold Yn in Hp;rewrite Hp in Hh;injection Hh as<-;lia. }
exact(Yd27 s t tab cap keys nodes order pos next key hp M Ak Table(or_introl Full)Key Fit Below Hp Floor Lim Al Run).
Qed.
Lemma Yd2B {F}(start s t:state 64 F)tab array count j:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yd23 s ->mapped s ->Ya s(strlit "ak")tab ->sourceBase<=w2n tab ->storage_table_state s tab ->Ya s(strlit "al_keys")array ->Ya s Ywy(n2w j) ->j<count ->w2n array+52*count+7<=w2n tab ->evaluate(Yd23,s)=(None,t) ->Ya t(strlit "ak")tab/\Ya t Ywy(n2w(j+1)) /\storage_layout t tab/\ forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros Map Base Site M Ak Low Table A I J Bound Run;rewrite storage_iteration_syntax in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_set,s))as[[r|]u]eqn:Call in Run;[discriminate|].
assert(Key:eval s Yu9=Some(ValWord(Yg1 array(n2w j)52)))by(exact(Yvy s(strlit "al_keys")Ywy array(n2w j)52 A I)).
assert(Fit:w2n(Yg1 array(n2w j)52)+59<=w2n tab).
{ unfold Yg1;rewrite word_mul_n2w,Yq by(pose proof(w2n_lt tab);lia);lia. }
destruct(Yd2A start s u tab _ Map Base(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))M Ak Low Table Key Fit Call)as(Layout&Keep).
pose proof(Yil _ _ _ _ Call)as Loc.
assert(Iu:Ya u Ywy(n2w j))by(unfold Ya;rewrite Loc;exact I).
rewrite evaluate_eqn in Run;cbn[Ybdh evaluate_body]in Run;rewrite(Ybj u Ywy _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate].
rewrite word_add_n2w;split;[apply Yat;[discriminate|unfold Ya;rewrite Loc;exact Ak]|split;[apply YaS|split;assumption]].
Qed.
End Qaar.
Module Qaas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB Qda QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QAG QaQ Qaam Qaan.
Definition storage_guard:=Cmp Less(Var Local Ywy)(loc "nkeys"):exp 64.
Definition storage_loop:=While storage_guard Yd23.
Definition Yd2C:=match Yd20 with Seq _(Seq _ b)=>b|_=>panLang.Skip end.
End Qaas.
Module Qaat.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Definition Yd2D(hp:word 64) (old:YxU):heap_assertion.
Proof.
refine {|cells:=fun a=>w2n a+8<=w2n hp;holds:=fun m=>forall a,w2n a+8<=w2n hp ->m a=old a|}.
intros m other Same Old a Low;exact(eq_trans(Same a Low)(Old a Low)).
Defined.
End Qaat.
Module QI6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaaX QaQ QHc.
Definition Yd2E {F}(s:state 64 F) (aa ak hp:word 64):=exists ks ns ord cap pos next sn so sc,Yd1P s aa cap ks ns ord pos next/\w2n ord+(cap+1)*8<=w2n ak/\ Ynf ak sn so sc/\w2n so+(sc+1)*8<=w2n hp/\holds(Yd1x F ak(n2w 52)sn so sc)(memory s).
End QI6.
Module Qj1.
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
Import QoT Qa1 Qax Qa7 QmZ.
Local Opaque evaluate.
Import Qar QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import Qc8 QQ QIY Qch QbQ Qax QaZq Qa9v Qco Qae QaZt QHM Qag Qbv.
Definition Yd2F(name:funname):=existsb(fun f=>bool_decide(name=f)) [strlit "compute_jumpdests";strlit "frame_mem_alloc";strlit "frame_mem_mark";strlit "frame_new";strlit "frame_open";strlit "htab_count";strlit "htab_new_scratch";strlit "lst_new_scratch";strlit "memzero";strlit "scratch_alloc";strlit "scratch_mark";strlit "trap_with"].
Example opening_heap_table:List.forallb(entry_ok(strlit "heap_ptr")Yd2F)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_heap_check:keeps_key(strlit "heap_ptr")Yd2F(Yh guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YXu {F}(s t:state 64 F)parent kind msg hp fp sp ret:mapped s ->empty_word s ->YaH s hp fp sp ->YbD hp fp sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->w2n(load_table(memory s)msg 120)+63<dimword 64 ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Yn t hp/\(forall a,w2n a<scratchStart ->memory t a=memory s a) /\ exists child,ret=ValWord child/\scratchStart<=w2n child/\Yer child.
Proof.
intros Map Empty Ptr Order Sep Room Fit Ev Cont K Msg E.
assert(Arenas:YZ s)by(exists hp,fp,sp;auto).
pose proof(Yao _ _ opening_heap_table(Yh guestFn_frame_open,s) (proj1 Map)opening_heap_check _ t E)as Heap.
destruct Ptr as(Hp&Fp&Sp);destruct Order as(_&Limit&InitialFloor&Ord&_).
assert(Ht:Yn t hp)by(unfold Yn;rewrite Heap;exact Hp).
assert(Post:(forall a,w2n a<scratchStart ->memory t a=memory s a) /\exists child,ret=ValWord child/\scratchStart<=w2n child/\Yer child).
{
destruct(YaXU s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YczR entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y2k _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:YZ v)by exact(YbRR entry u _ Map Arenas New Logic.I).
destruct(YbRS v z child parent kind msg ret Cv Av Arena(YaXS _ _ _ _(Cont:Yrz entry)New))as(ptr&Cur&Floor);try exact Ch;try exact Tail;try solve[unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity].
destruct(Yd08 v z child parent kind msg ret Cv Arena(YaXS _ _ _ _(Cont:Yrz entry)New))as(ptr2&Cur2&Gap&Written);try exact Ch;try exact Tail;try solve[unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity].
rewrite Cur in Cur2;injection Cur2 as<-.
split;[|exists child;split;[exact Result|split;[lia|exact Cells]]].
intros a Below;change(memory z a=memory s a);rewrite Written by(left;lia);change(memory u a=memory entry a).
exact(Yd03 entry u msg fp sp(load_table(memory s)msg 120)(load_table(memory s)msg 40)(load_table(memory s)msg 48) (ValWord child)Map Arenas Empty eq_refl Fp Sp Ord Sep Room(Ybx s msg 120)Fit(Ybx s msg 40) (Ybx s msg 48)New a Below).
}
exact(conj Ht Post).
Qed.
End Qj1.
Module Qof.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qac QQ Qah Qaw QbP QgE Qai QzZ QfF QjY QZ QBz QU Qaa QaH QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qg5 Qgk Qbv Qj1 Qco.
Definition YhR {F}(s:state 64 F)msg te:=w2n msg+176<=scratchStart/\w2n te+200<=w2n msg/\ Yl s msg 8=panSem.Word te/\Yl s te 152=panSem.Word(n2w 0).
Theorem YRZ input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall msg,Ya x(strlit "msg")msg ->w2n msg+176<=scratchStart ->Yl t child 112=panSem.Word msg/\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg Mx Sized.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yf3 en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YY6 en t _ Run)as Strict.
pose proof(Y8d start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ Site),Ybqp in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(YfI v(eq_sym Shape))as[other ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&m&Arg&Msg);unfold Ya in Arg,Mx;rewrite Mx in Arg;injection Arg as<-.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(Ybx en msg 120)as L.
pose proof(YH7 en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Fit.
destruct(YVJ en t parent(n2w 0)msg fp sp len _ _ _ Me Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Fit(Ybx en msg 40)(Ybx en msg 48)Run)as(ch&_&Ret&_&_&Field&_).
injection Ret as<-.
destruct(YXu en t parent(n2w 0)msg hp fp sp _ Me Empty(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Fit Ev Cur Kind Msg Run)as(_&Keep&_).
exact(conj Field Keep).
Qed.
Theorem Yd2G input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall msg te,Ya x(strlit "msg")msg ->YhR x msg te ->Yl t child 112=panSem.Word msg/\YhR t msg te/\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg te Named(Sized&OrderEnv&Link&Zero).
destruct(YRZ input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg Named Sized)as(Field&Keep).
split;[exact Field|split;[|exact Keep]].
split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yl;rewrite Keep;[exact Link|rewrite Yq by(pose proof(w2n_lt msg);unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yq by(pose proof(w2n_lt msg);lia);lia].
Qed.
Theorem Yd2H input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall msg te,Ya x(strlit "msg")msg ->YhR x msg te ->Yl t child 112=panSem.Word msg/\YhR t msg te.
Proof.
intros D start U P Site Enter Run Time msg te Mx Empty.
destruct(Yd2G input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg te Mx Empty)as(Field&Env&_);auto.
Qed.
End Qof.
Module QPY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL QbB QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QcZ Qgk QaH QgE QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qof QyH Qpm QaX QZ.
Definition empty_root {F}(s:state 64 F)child:=exists msg te,Yl s child 112=panSem.Word msg/\YhR s msg te.
Lemma Yd2I {F}(s b:state 64 F)msg:caller_path(Ypy(strlit "frame_open"))root_open b Ycq s ->Ya s(strlit "msg")msg ->Ya b(strlit "msg")msg/\memory b=memory s.
Proof.
intros Path Msg;pose proof(Y9w _ _ _ _ _ Path)as Steps.
change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail] (Seq YbR1 YbQz)s root_open b)in Steps.
destruct Steps as(x&u& [= <-] &Guard&x1&v& [= <-] &Skip&x2&w& [= <-] &Parent&x3&z& [= <-] &Cont&_& <-).
inversion Guard;subst;match goal with E:evaluate(YbR1,_)=(None,_) |- _=>apply YbR5 in E;subst end.
unfold YbQz in Skip;inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbQy in Parent;inversion Parent;subst;unfold YbQx in Cont;inversion Cont;subst.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg|reflexivity].
Qed.
End QPY.
Module QLa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qkf Qdy QaI QtN QtT QkI QbN Qzr Qai Qac Qbw Qae QaNg QaNh QAU Qaw Qah.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Theorem Yd2J input ctxt s0 k last msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yh5 last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->exists te,sourceBase<=w2n te/\w2n te+200<=w2n msg/\w2n msg+176<=scratchStart/\ Yl last msg 8=panSem.Word te/\Yl last te 152=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YcRu start last C Site)as(sys&mid&ex&ef&ptr&ev&mark&after&Root&Route&_&_&_&Target&_).
assert(Last:Ya last(strlit "target")ptr).
{ unfold Ya;rewrite(YnB _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YN _ _ C _ _ Root)Route);exact Target. }
destruct(YeX _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdD _ _ _ _ _ Steps)as Reach.
pose proof(Yas _ _ _ _ Reach)as Order.
pose proof(YNg start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(YnB _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
destruct(YcSh input ctxt s0 k en ptr D At T)as(te&Te&Low&Top&Al&Zero&Next&Gap).
rewrite(proj1 YbT9),(proj2 YbT9)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YI _ _ _ _ B Map)as Mu;destruct(Ybwl st _ _(proj1 Map)B)as(base&Old&Ret&Keep);change(Yn en base)in Old;unfold Yn in Old,Next;rewrite Next in Old;injection Old as<-;destruct(YbSn st _ _(proj1 Map)Arena B)as(m&Eqm&Region);rewrite Ret in Eqm;injection Eqm as<-;subst end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")(Yac te(n2w 200)))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(m:=Yac te(n2w 200))in*.
assert(Tb:Ya entry(strlit "te")te)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Te).
assert(Range:w2n m+176<=scratchStart)by(destruct Region as(hp&fp&sp&Ptr&Order' &Bound);destruct Order' as(_&Hi&_);change(w2n hp<=scratchStart)in Hi;lia).
assert(Room:w2n m+176<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n m+176<=2952790016)in Range;lia).
set(slot:=(te+n2w 152)%w).
assert(A:w2n slot=w2n te+152)by(unfold slot;rewrite Yq by lia;reflexivity).
assert(Z:memory entry slot=panSem.Word(n2w 0)).
{ unfold entry;cbn[set_var set_locals memory];rewrite Keep by lia;exact Zero. }
assert(Fact:YcSt te slot(panSem.Word(n2w 0))false entry m).
{ split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|split;[discriminate|split;[lia|exact Z]]]]]]. }
destruct(YcT4 te slot(panSem.Word(n2w 0))entry last m Fact Rest)as(_&Ml&_&_&Field&_&Clean).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exists te;auto 6.
Qed.
End QLa.
Module QCX.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QAw.
Open Scope N_scope.
Import QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiB Qdx Qap Qdg Qav Qbs.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QPj QaEp QTP Qep.
Definition Yd2K(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "set_delegation")|_=>false end.
Definition Yd2L:=Cmp NotEqual(YjY(strlit "te")152)(Const(n2w 0)).
Definition Yd2M:=match depth_authorizations with If _ yes _=>yes|_=>Skip end.
Example authorization_shape:depth_authorizations=If Yd2L Yd2M Skip.
Proof. reflexivity. Qed.
Example nested_delegation_excluded:forallb(YaD Yd2K YbpN)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd2N {F}(s:state 64 F)te w:Ya s(strlit "te")te ->Yl s te 152=panSem.Word(n2w 0) ->eval s Yd2L=Some(ValWord w) ->w=n2w 0.
Proof.
intros Te V Test;unfold Yd2L in Test;cbn[eval]in Test.
destruct(eval s(YjY(strlit "te")152))as[[[val]| |]|]eqn:R;try discriminate Test.
destruct(YMg s _ _ val R)as(p&P&Read);unfold Ya in P,Te;rewrite Te in P;injection P as<-.
rewrite V in Read;injection Read as<-;now injection Test.
Qed.
Lemma Yd2O {F}(s t:state 64 F)te site:code s=Yi ->Ya s(strlit "te")te ->Yl s te 152=panSem.Word(n2w 0) ->reached depth_authorizations s site t ->Yd2K site=false.
Proof.
intros C Te V R;rewrite authorization_shape in R;destruct(Ya3 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[reflexivity|].
inversion Edge;subst;match goal with H:eval _ Yd2L=Some(ValWord ?w) |- _=>rewrite(Yd2N _ te w Te V H)in Tail end.
exact(YaR _ _ nested_delegation_excluded Skip _ site t C eq_refl Tail).
Qed.
Definition Yd2P:=match YbpO with Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Example depth_environment_shape:YbpO=Dec(strlit "te")One(YjY(strlit "msg")8) (Seq depth_authorizations Yd2P).
Proof. reflexivity. Qed.
Example dispatch_suffix_excludes:excludes_site Yd2K YbpN Yd2P=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd2Q {F}(en t:state 64 F)ev msg te site:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word(n2w 0) ->reached Ya4 en site t ->Yd2K site=false.
Proof.
intros C Ev De Msg Te Zero R;rewrite depth_message_origin in R.
destruct(Ya3 _ _ _ _ R)as[(<- &_)|(a&u&Edge&Tail)];[reflexivity|];inversion Edge;subst.
- exact(YaR _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail).
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&v&E&Path)];[reflexivity|];unfold YbpP in E;inversion E;subst.
match goal with H:eval en _=Some _|- _=>rewrite(Yfl en ev 112 msg Ev De Msg)in H;injection H as<- end.
rewrite depth_environment_shape in Path.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(Bind:Ya ms(strlit "msg")msg)by(unfold ms,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Read:forall v,eval ms(YjY(strlit "msg")8)=Some v ->v=ValWord te).
{ intros v H;unfold YjY in H;cbn[eval]in H;rewrite(Ybj ms _ _(n2w 8)Bind)in H;cbn[ValWord mem_load mem_load_f is_wf_shape]in H.
destruct(classical_dec _)in H;[change(memory ms(msg+n2w 8)%w)with(Yl en msg 8)in H;rewrite Te in H;now injection H|discriminate H]. }
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&v&Step&More)];[reflexivity|];inversion Step;subst.
match goal with H:eval ms _=Some _|- _=>pose proof(Read _ H)as ->end.
destruct(Ya3 _ _ _ _ More)as[(<- &_)|(q&v&Step' &Rest)];[reflexivity|];inversion Step';subst.
+refine(Yd2O(set_var(strlit "te")(ValWord te)ms)t te site C _ Zero Rest);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YaR _ _ nested_delegation_excluded _ _ _ _ _ dispatch_suffix_excludes Rest).
match goal with E:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)end.
Qed.
End QCX.
Module QPB.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbU Qaf QU Qai Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb QY.
Import SourceSemantics.
Import Qkd QzZ QaH Qab Qah Qaw Qap QPG Qqs QBI QtA Qkf QfF.
Local Opaque guestAst.
Theorem Yd2R input ctxt s0 k before out lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YcTp start lower ->reached QG.entry_call start Yec before ->Ya before(strlit "out")out ->lower<=clock before ->YcTG before out.
Proof.
intros D start U P Process Parent Out Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
destruct(YczE start before out C Parent Out)as(call&en&ret&msg&Site&Msg&Enter&In&Run&Frame&Mem&T&Strict).
pose proof(evaluate_clock _ _ _ _ Run)as EndTime.
destruct(YKb start call msg(lower+1)M B Site U P ltac:(lia)Msg)as(ptr&Low&Region&Value).
assert(R:Yqk en msg/\ Yl en msg 24=panSem.Word ptr).
{ change(Yqk(Yj en)msg/\Yl(Yj en)msg 24=panSem.Word ptr);rewrite Frame;auto. }
destruct R as(R&V).
assert(Packet:YcTG ret out).
{ refine(YczG en ret msg ptr out(YN _ _ C _ _ Enter)In R V Low Run _).
intros x mid frame At Call Cut;pose proof(reached_trans _ _ _ _ _ _ Enter At)as Root.
destruct(YcTM start x mid Ycq frame lower M B U P(or_introl eq_refl)Root Call ltac:(lia))as(Floor&Fit&_).
destruct(YcTq input ctxt s0 k lower D U P Process x mid frame Root Call ltac:(lia))as(sp&fp&X&Y&Bound&Al&Ord).
split;[exact Floor|split;[change(w2n frame+280<=18446744073709551616);change(w2n frame+280<=2965299200)in Fit;lia|]].
exists sp,fp;auto. }
destruct Packet as(sp&fp&H&Ord);exists sp,fp;rewrite Mem;auto.
Qed.
End QPB.
Module Q6f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgk Qab QaQ QN QT QJ.
Open Scope N_scope.
Definition Yd2S:=Yh guestFn_state_restore.
Local Opaque evaluate Yi Yd2S.
End Q6f.
Module Qvl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB Qda QaM QaX Qa2 Qax Qa7 Qg6 Qar Qad Qiw Qre Qbe QbB QbX.
Import Parameters.
Import lemmas.
Import QqE.
Local Opaque Yd9 evaluate guestAst Yi.
Lemma YN5 {F}(s t:state 64 F)q hp fp sp:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->follows_route YpR YhO s q t ->let next:=Yac hp(n2w 96)in YaH t next fp sp/\YbD next fp sp/\w2n hp+96<=w2n next/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C P O H next;unfold next;rewrite YbSj in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbSi in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;destruct(YAE _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yac hp(n2w 96)))in Room.
unfold YbSh in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbSf,?st)=(None,?u) |- _=>assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);pose proof(YRw st u(loc "out")(Const(n2w 96))hp 96 Cu AtOut eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt(Yac hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbSg in Decl;inversion Decl;subst;split;[unfold YaH;cbn[set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[exact Room|]]].
intros cell Below;cbn[set_var set_locals memory];rewrite Clean.
+cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+left;lia.
Qed.
End Qvl.
Module QUk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qar Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO Qkf Qdy QdV QmJ QaI QtN QtV QbN Qzr Qai Qac Qbw Qae QaNg QAU QbP Qaw Qah.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaNi QaNj Qhy Q5q QdT.
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Context(slot:N)(slot_range:56<=slot<=80).
Definition Yd2T(early:bool)(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\Yqk s msg/\ Yl s msg slot=Yl entry msg slot/\(early=true ->locals s=locals entry/\globals s=globals entry).
Definition Yd2U early ds p:=forall s last,Yd2T early s ->follows_route ds p s Yh5 last ->Yl last msg slot=Yl entry msg slot.
Lemma value_store early off e ds b: (early=true/\ off+8<=slot/\List.In e YcT6 \/slot<off<176) ->Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs entry ->Yd2U early ds b ->Yd2U early(seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last(Map&M&Region&Old&Eq) (q&u& [= <-] &Edge&Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybr _ _ _ _ W)as(L&G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply YI;eassumption|split;[unfold Ya;now rewrite L|split;[eapply Y38;eassumption|split]]].
- destruct Region as(hp&fp&sp&Ptr&Ord&End);pose proof(w2n_lt hp)as Top;rewrite<-Old;unfold Yl.
destruct Bound as[(-> &Small&Member)|Large].
+destruct(Eq eq_refl)as(Le&Ge).
destruct(YMV _ _ s u None _ 8(Ybj s _ msg(n2w off)M)ltac:(rewrite Yq by lia;lia)ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia)Run)as(_&Keep).
apply Keep;right;rewrite !Yq by lia;lia.
+apply(YtE s u _ _(msg+n2w off)%w(w2n msg+off)Map(Ybj _ _ _ _ M)ltac:(rewrite Yq by lia;lia)Run);rewrite Yq by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma Yd2V early key args b ds:key<>strlit "m" ->b<>Yh guestFn_htab_new ->Yd2U false ds b ->Yd2U early(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last(Map&M& (hp&fp&sp&Ptr&Ord&End) &Old&Eq) (q&u& [= <-] &Edge&Tail).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);exfalso;apply Dist;exact(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(proj1(YbDo _ _ _ _ _ _ _(msg+n2w slot)%w L Map B))as Frame;pose proof(YI _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next&P&O&Grow&Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold Yl;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma Yd2W early ds b:Skip<>b ->Yd2U early ds b ->Yd2U early(seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end;eapply More;eassumption.
Qed.
Theorem Yd2X:scalar_inputs entry ->Yd2U true system_field_steps system_fields.
Proof.
intro Width;repeat first[apply value_store;[first[right;split;lia|left;split;[reflexivity|split;[lia|cbn[YcT6 List.In];tauto]]]|discriminate|exact Width|]|apply Yd2V;[discriminate|discriminate|]|apply Yd2W;[discriminate|]].
intros s last(_&_&_&Old&_) (_& <-);exact Old.
Qed.
End Flag.
Theorem Yd2Y {F}(entry last:state 64 F)slot(slot_range:56<=slot<=80)msg te target data len be sender c n:mapped entry ->Ya entry(strlit "m")msg ->Yqk entry msg ->Ya entry(strlit "te")te ->Ya entry(strlit "target")target ->Ya entry(strlit "data")data ->Ya entry(strlit "data_n")len ->FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->follows_route system_field_steps system_fields entry Yh5 last ->Yl last msg slot=Yl entry msg slot.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(Yd2X entry msg slot slot_range _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold Ya in*;cbn[YcT6 List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;injection V as<-;reflexivity.
Qed.
Lemma Yd2Z {F}(s t:state 64 F)ret j:j<22 ->code s=Yi ->YZ s ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\Yqk t m/\Yl t m(8*j)=panSem.Word(n2w 0).
Proof.
intros Small C Arena Run;destruct(YbSn s t ret C Arena Run)as(m& -> &R).
destruct(Ybwl s t _ C Run)as(p&Hp&V&_);injection V as<-.
destruct Arena as(hp&fp&sp& (H&_) &Ord);unfold Yn in Hp;rewrite H in Hp;injection Hp as<-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h&f&a&_&_&Bound);pose proof(w2n_lt h);lia).
destruct(YcT5 s t hp _ C H ltac:(unfold YbD in Ord;tauto)Fit Run)as(_&Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero j Small)]].
Qed.
Theorem Yd2a input ctxt s0 k last msg lower j:7<=j<=10 ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yh5 last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->Yl last msg(8*j)=panSem.Word(n2w 0).
Proof.
intros Small D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YeX _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Steps))as Order.
pose proof(YNg start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(YcSj _ _ C At)as(ptr&d&n&c&len&T&Data&Len&Code).
destruct(YcSh input ctxt s0 k en ptr D At T)as(te&Te&_).
rewrite(proj1 YbT9),(proj2 YbT9)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached QG.entry_call start QtN.system_fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,YiN s0 key ->YiN u key).
{ intros key H;apply(Yse _ _ _ _ _ Ru);exact H. }
assert(Be:YiN u(strlit "be"))by(apply Glob;eapply(Y5x _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:YiN u(strlit "vm_system_address"))by(apply Glob;eapply(Y5x _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be&Be);destruct Send as(sender&Send).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YI _ _ _ _ B Map)as Mu;destruct(Yd2Z st _ _ j ltac:(lia) (proj1 Map)Arena B)as(m& -> &Region&Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in*end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(YnB _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as<-.
rewrite(Yd2Y entry last(8*j)ltac:(lia)m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End QUk.
Module QUr.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk.
Definition Yd2b {F}(s:state 64 F)msg:= (exists ptr,sourceBase<=w2n ptr/\Yl s msg 24=panSem.Word ptr/\Yl s msg 32=panSem.Word ptr) /\ forall j,7<=j<=10 ->Yl s msg(8*j)=panSem.Word(n2w 0).
End QUr.
Module QIA.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QAw.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import Qdk QaH QG.
Import SourceSemantics.
Import Qaq Qdk QiB Qdx Qap Qdg Qav Qbs QbN.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import SourceSemantics Parameters.
Import QPj QaEp QCX.
Lemma Yd2c {F}(en s t:state 64 F)ev msg te:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word(n2w 0) ->reached Ya4 en depth_authorizations s ->evaluate(depth_authorizations,s)=(None,t) ->t=s.
Proof.
intros C Ev Dom Msg Env Zero At Run;rewrite authorization_shape in At,Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s Yd2L)as[[[w]| |]|]eqn:V;try discriminate Run.
pose proof(branch_run Yd2L Yd2M Skip s w V)as Step.
destruct(negb(bool_decide(w=n2w 0)))eqn:Branch.
- assert(R:reached Ya4 en Yd2M s)by(eapply reached_child;[exact At|exact Step]).
set(site:=Call(Some(None,None))(strlit "set_delegation")[]:prog 64).
assert(Here:reached Ya4 en site s)by(eapply reached_child;[exact R|apply seq_left_run]).
pose proof(Yd2Q en s ev msg te site C Ev Dom Msg Env Zero Here)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as<-;reflexivity.
Qed.
Import Qab.
Section Paths.
Context {F:Type}(en:state 64 F).
Definition Yd2d p:=forall s t,reached Ya4 en p s ->evaluate(p,s)=(None,t) ->Yj t=Yj s.
Fixpoint frame_path(p:prog 64):Prop:=if excludes_site YbpS YbpN p then True else match p with|Dec _ _ _ b=>frame_path b|Seq a b=>frame_path a/\frame_path b/\ (excludes_site YbpS YbpN b=false ->Yd2d a) |Call(Some(None,None))f _=>YbpN f=true|_=>False end.
Local Opaque Yi evaluate.
Lemma Yd2e p:frame_path p ->forall s site t,code s=Yi ->reached Ya4 en p s ->reached p s site t ->YbpS site=true ->Yj t=Yj s.
Proof.
induction p;intros Check st site fin C At R Mark;cbn[frame_path]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaR _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];try contradiction;destruct(Ya3 _ _ _ _ R)as[(_& ->)|(x&u&E&Tail)];try reflexivity;pose proof(YfE _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L&Right&Fr);inversion E;subst.
+eapply IHp1;eassumption.
+rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with|- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(YaR _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check)as Off end.
pose proof(YaR _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Lemma Yd2f:Yd2d Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as<-;reflexivity. Qed.
Lemma Yd2g:Yd2d depth_authorizations ->frame_path Ya4.
Proof.
intro Auth;change(True/\ (True/\ (True/\ ((YbpN(strlit "prepare_dispatch")=true) /\ True/\ (true=false ->Yd2d(Call(Some(None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->Yd2d Skip)) /\ (false=false ->Yd2d depth_authorizations)) /\ (false=false ->Yd2d Skip)).
repeat split;intros;try discriminate;try exact Auth;apply Yd2f.
Qed.
End Paths.
Theorem Yd2h {F}(en st:state 64 F)ev msg te site args:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word(n2w 0) ->reached Ya4 en site st ->YJ site(strlit "prepare_dispatch")args ->Yj st=Yj en.
Proof.
intros C Ev Dom Msg Env Zero At Here.
assert(Mark:YbpS site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(Auth:Yd2d en depth_authorizations).
{ intros s t P E;rewrite(Yd2c en s t ev msg te C Ev Dom Msg Env Zero P E);reflexivity. }
exact(Yd2e en Ya4(Yd2g en Auth)en site st C(reached_root _ _)At Mark).
Qed.
Import QcT.
Definition Yd2i(p:prog 64):=match p with|Dec k One _(Seq(If _(DecCall _ _ f _ _)_)_)=>bool_decide(k=strlit "msg") &&bool_decide(f=strlit "get_pre_state_account") |_=>false end.
Definition Yd2j(f:funname):=bool_decide(f=strlit "prepare_dispatch").
Example dispatch_call_origin:YBi Yd2i Ymx Yd2j.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_body_marked:Yd2i YaN=true.
Proof. reflexivity. Qed.
Theorem Yd2k {F}(en st:state 64 F)ev msg te:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word(n2w 0) ->reached Ya4 en YaN st ->Yj st=Yj en.
Proof.
intros C Ev Dom Msg Env Zero At;destruct dispatch_call_origin as(D&Parents).
destruct(Ygm _ _ _ D Parents Ya4 en st YaN C eq_refl eq_refl At dispatch_body_marked)as(site&s&R&_& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold Yd2j in Name;apply bool_decide_spec in Name;subst f.
exact(Yd2h en s ev msg te site args C Ev Dom Msg Env Zero R Here).
Qed.
End QIA.
Module Qaau.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QbB QU Qow QlD QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QBI QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QUr QBI Q3M QgM.
Import lemmas.
Import asm.
Import panLang.
Definition Yd2l:exp 64:=panLang.Load(Comb[One;One;One;One])(increment(strlit "msg")(n2w 56)).
Lemma Yd2m {F}(s:state 64 F)msg w:Ya s(strlit "msg")msg ->Yd2b s msg ->eval s YOi=Some(ValWord w) ->w=n2w 0.
Proof.
intros Msg((ptr&Low&Cell&Recipient) &_)G.
change(eval s(Cmp Equal Y3G(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s Y3G)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YKx s _ 24 v V)as(m&Ptr&Read);unfold Ya in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as<-;rewrite Cell in Read;injection Read as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Lemma Yd2n {F}(s:state 64 F)msg v:Ya s(strlit "msg")msg ->Yd2b s msg ->eval s Yd2l=Some v ->v=zero256.
Proof.
intros Msg(_&Values)Read;unfold Yd2l in Read;cbn[eval]in Read;rewrite(Ybj _ _ _ _ Msg)in Read.
change(mem_load(Comb[One;One;One;One])(msg+n2w 56)%w(memaddrs s)(memory s)(structs s)=Some v)in Read.
cbn[mem_load mem_load_f]in Read.
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs s)One))%w with(n2w 8:word 64)in Read.
repeat rewrite<-WORD_ADD_ASSOC in Read;repeat rewrite word_add_n2w in Read.
change(56+8)with 64 in Read;change(56+(8+8))with 72 in Read;change(56+(8+(8+8)))with 80 in Read.
repeat match type of Read with context[classical_dec ?R]=>destruct(classical_dec R);try discriminate Read end.
pose proof(Values 7 ltac:(lia))as A;pose proof(Values 8 ltac:(lia))as B;pose proof(Values 9 ltac:(lia))as C;pose proof(Values 10 ltac:(lia))as D.
unfold Yl in A,B,C,D;change(8*7)with 56 in A;change(8*8)with 64 in B;change(8*9)with 72 in C;change(8*10)with 80 in D.
rewrite A,B,C,D in Read;now injection Read as<-.
Qed.
Theorem Yd2o {F}(s t:state 64 F)msg pc ls sh vs ret:code s=Yi ->Ya s(strlit "msg")msg ->Yd2b s msg ->extra.OPT_MMAP(eval s)[Yd2l]=Some vs ->lookup_code Yi(strlit "u256_is_zero")vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 1).
Proof.
intros C M V A L Run;cbn[extra.OPT_MMAP]in A;destruct(eval s Yd2l)as[x|]eqn:E;try discriminate A.
rewrite(Yd2n s msg x M V E)in A;injection A as<-;exact(YaJc pc ls sh(dec_clock s)t ret C L Run).
Qed.
End Qaau.
Module QOm.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QbB QU Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import Qaq FrameIterationWork Qgk Qab Qig.
Import QaT.
Import alignment.
Import QUk Qig QgM.
Import lemmas.
Import asm.
Import panLang.
Import Qaau QbX Qbs Qaq.
Definition YIF:=match YbRk with Seq _(Dec _ _ _(DecCall _ _ _ _(Seq _ r)))=>r|_=>Skip end.
Definition Yd2p:exp 64:=panLang.Load One(increment(strlit "msg")(n2w 32)).
Definition create_arm:=match YbRk with Seq(If _ a _)_=>a|_=>Skip end.
Definition Yd2q:=match YbRk with Seq _(Dec _ _ _(DecCall _ _ _ _(Seq(If _ a _)_)))=>a|_=>Skip end.
Definition Yd2r:exp 64:=Cmp Equal(Var Local(strlit "vz"))(Const(n2w 0)).
Example recipient_prefix:YbRk=Seq(If YOi create_arm Skip) (Dec(strlit "recipient")One Yd2p(DecCall(strlit "vz")One(strlit "u256_is_zero")[Yd2l] (Seq(If Yd2r Yd2q Skip)YIF))).
Proof. reflexivity. Qed.
Local Opaque YIF Yd2q create_arm YOi YbRk.
Local Lemma Yd2s {F}(s u:state 64 F)g arm rest q f args: (forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->YJ q f args ->reached(Seq(If g arm Skip)rest)s q u ->reached rest s q u/\ reached(Seq(If g arm Skip)rest)s rest s.
Proof.
intros Zero Here Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- &_)|(p&st&Edge&Tail)];[contradiction|].
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(b&t&Branch&Sub)];[contradiction|].
inversion Branch;subst;match goal with E:eval _ _=Some(ValWord ?w) |- _=>rewrite(Zero w E)in Sub end.
lazymatch type of Sub with reached _ ?src _ _=>change(reached Skip src q u)in Sub end;destruct(Ya3 _ _ _ _ Sub)as[(<- &_)|(? & ? &Bad&_)];[contradiction|inversion Bad].
- match goal with E:evaluate(If _ _ _,_)=(None,_) |- _=>pose proof E as Run end.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:W;try discriminate Run.
specialize(Zero w eq_refl);subst w;cbn in Run.
rewrite(evaluate_eqn Skip)in Run;injection Run as<-.
split;[exact Tail|eapply reached_child;[apply reached_root|apply seq_right_run;assumption]].
Qed.
End QOm.
Module QMR.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QU Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX Qak Qa1 QOm Qq9 QkI.
Local Opaque guestAst Yi evaluate.
Import Qic QaM QMo Qab.
Definition Yd2t:=local_tail YIF.
Definition Yf1:=match Yd2t with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ rest))=>rest|_=>Skip end.
Definition Yd2u i:=RField i(Var Local(strlit "rcode")):exp 64.
Example code_resume_shape:Yd2t=Dec(strlit "code")One(Yd2u 0)(Dec(strlit "code_n")One(Yd2u 1) (DecCall(strlit "da")One(strlit "get_delegated_code_address")[Yd2u 0;Yd2u 1]Yf1)).
Proof. reflexivity. Qed.
Lemma Yd2v {F} name sh e p root(start s t:state 64 F)ret:reached root start(Dec name sh e p)s ->evaluate(Dec name sh e p,s)=(Some(panSem.Return ret),t) ->exists v last,reached root start p(set_var name v s) /\evaluate(p,set_var name v s)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros Site Run;destruct(YDA _ _ _ _ _ _ _ _ _ Site Run)as(v&last&Read&_&At&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final);rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
exists v,last;split;[exact At|split;[exact Tail|rewrite Final;reflexivity]].
Qed.
Lemma Yd2w {F} : @Qab.Ya8c F _(fun x=>x)(Yh guestFn_get_delegated_code_address).
Proof.
apply(YCM(fun x:state 64 F=>x)(fun f=>bool_decide(f=strlit "is_valid_delegation")));[|vm_compute;reflexivity].
intros f H;apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yi(strlit "is_valid_delegation")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_is_valid_delegation,One)))by(vm_compute;reflexivity).
refine(@YaIB F(strlit "is_valid_delegation") [(strlit "code",One);(strlit "n",One)] (Yh guestFn_is_valid_delegation)One Fn _).
exact(@Qab.YCM F _(fun x=>x)(fun _=>false)YaIC(Yh guestFn_is_valid_delegation)eq_refl).
Qed.
Theorem YMx {F} root(start s t:state 64 F)msg ret:code s=Yi ->reached root start Yd2t s ->Ya s(strlit "msg")msg ->evaluate(Yd2t,s)=(Some(panSem.Return ret),t) ->exists u z,reached root start Yf1 u/\Ya u(strlit "msg")msg/\Yj u=Yj s/\evaluate(Yf1,u)=(Some(panSem.Return ret),z) /\Yj t=Yj z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(Yd2v _ _ _ _ _ _ _ _ _ At Run)as(v&l&A&Body&Exit).
destruct(Yd2v _ _ _ _ _ _ _ _ _ A Body)as(n&l' &A' &Next&Exit').
destruct(YMU _ _ _ _ _ _ _ _ _ _ A' Next)as(vs&pc&ls&rt&val&z&last&Args&Look&_&Test&Post&Tail&Final).
assert(Fn:FLOOKUP Yi(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(Yd2w callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End QMR.
Module QEi.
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
Import Qaa QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaZp QaM QaB QaX Qvz QaQ Qaa.
Definition Yd2x(off:N):exp 64:=if off=?0 then Var Local(strlit "r")else increment(strlit "r")(n2w off).
Definition Yd2y(fields:list(N*exp 64))(tail:prog 64):=fold_right(fun '(off,e)q=>Seq(Store(Yd2x off)e)q)tail fields.
Definition Yd2z:list(N*exp 64):=[ (0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,RField 0(Var Local(strlit "old")));(24,RField 1(Var Local(strlit "old")))].
Definition Yd30(slot:word 64):footprint:=fun a=>w2n slot<=w2n a<w2n slot+32.
Lemma Yd31 {F}(s:state 64 F)slot off:Ya s(strlit "r")slot ->eval s(Yd2x off)=Some(ValWord(slot+n2w off)%w).
Proof. intro W;unfold Yd2x;destruct(off=?0)eqn:E;[apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact W|exact(Ybj _ _ _ _ W)]. Qed.
Lemma Yd32 {F} root(start s t:state 64 F)fields tail slot ret: (forall off e,List.In(off,e)fields ->off+8<=32) ->w2n slot+32<=dimword 64 ->Ya s(strlit "r")slot -> (forall(u:state 64 F)off e,locals u=locals s ->List.In(off,e)fields ->exists w,eval u e=Some(Val w)) ->reached root start(Yd2y fields tail)s ->evaluate(Yd2y fields tail,s)=(Some(panSem.Return ret),t) ->exists z,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),t) /\locals z=locals s/\globals z=globals s/\memaddrs z=memaddrs s/\be z=be s/\Ywz(Yd30 slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e]fs IH];intros s Sizes Bound R Types At Run.
- exists s;repeat split;assumption||reflexivity.
- cbn[Yd2y fold_right]in Run,At.
destruct(YaG(Store(Yd2x off)e)_ s t ret eq_refl Run)as(u&Write&Tail).
destruct(Types s off e eq_refl(or_introl eq_refl))as(w&Scalar).
pose proof(Yd31 s slot off R)as Addr.
pose proof(Ybmi _ _ _ _ _ _ Addr Scalar Write)as(_&_&Away).
assert(Same:locals u=locals s/\ globals u=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as<-;auto|discriminate Write]. }
destruct Same as(L&G);destruct(evaluate_invariants _ _ _ _ Write)as(D&_&B&_).
destruct(IH u(fun k x H=>Sizes k x(or_intror H))Bound ltac:(unfold Ya;rewrite L;exact R) (fun v k x Lv H=>Types v k x(eq_trans Lv L)(or_intror H)) (reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))Tail)as(z&Next&Ev&Lz&Gz&Dz&Bz&Wz).
exists z;split;[exact Next|split;[exact Ev|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold Yd30;specialize(Sizes off e(or_introl eq_refl));rewrite Yq by lia;lia.
Qed.
End QEi.
Module Qx2.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaM QaX QaE QaQ Qqb QEi.
Definition journal_guard:prog 64:=If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap"))) (Call(Some(None,None))(strlit "trap_with")[Const(n2w 4)])Skip.
Definition YH1:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])) (Seq(Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")])(panLang.Return(Const(n2w 0)))).
Definition YhU(log n:word 64):word 64:=(log+n*n2w 32)%w.
Definition Yd33:exp 64:=Op asm.Add[Var Global(strlit "journal");Panop panLang.Mul[Var Global(strlit "journal_n");Const(n2w 32)]].
Lemma Yd34 {F}(s t:state 64 F)cap:code s=Yi ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(journal_guard,s)=(None,t) ->t=s/\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;unfold journal_guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(Ya8B s t _ None C E).
Qed.
Lemma YzS(log n:word 64):w2n n<YbQ ->w2n log+YP<=dimword 64 ->w2n(YhU log n)=w2n log+w2n n*32/\ w2n(YhU log n)+32<=w2n log+YP.
Proof.
intros N Fit;unfold YhU,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32||idtac;change(YbQ)with 524288 in*;change(YP)with 16777216 in*;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma Yd35 {F}(s:state 64 F)log n:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->eval s Yd33=Some(ValWord(YhU log n)).
Proof. intros G N;cbn[Yd33 eval extra.OPT_MMAP];rewrite G,N;change(Some(ValWord(log+(n*n2w 32+n2w 0))%w)=Some(ValWord(YhU log n)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Yd36 {F}(s:state 64 F)t kc x y:FLOOKUP(locals s)(strlit "t")=Some(Val t) ->FLOOKUP(locals s)(strlit "kc")=Some(Val kc) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->forall(u:state 64 F)off e,locals u=locals s ->List.In(off,e)Yd2z ->exists w,eval u e=Some(Val w).
Proof.
intros T K O u off e L[E|[E|[E|[E|[]]]]];injection E as<- <-;cbn[eval];rewrite L;first[exists t;exact T|exists kc;exact K|rewrite O;first[exists x;reflexivity|exists y;reflexivity]].
Qed.
End Qx2.
Module Qaav.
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
Import QT Qbg QaQ QaE QEi Qx2 QaM QJ Qab QN Qa1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation append_record:=(Dec(strlit "r")One Yd33(Yd2y Yd2z YH1)).
Theorem Yd37 {F} root(start s t:state 64 F)log n table copy x y ret:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->w2n log+YP<=dimword 64 ->FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start append_record s ->evaluate(append_record,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start YH1 z/\evaluate(YH1,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\globals z=globals s/\memaddrs z=memaddrs s/\be z=be s/\ locals z=locals s|+(strlit "r",ValWord(YhU log n)) /\ Ywz(fun a=>w2n log<=w2n a<w2n log+YP)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(Yd35 s log n J N)as Addr.
destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(slot&last&Read&Shape&In&Ev);rewrite Addr in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&fin&E&Body& ->);rewrite Addr in E;injection E as<-;rewrite Ev in Body;injection Body as<-.
set(en:=set_var(strlit "r")(ValWord(YhU log n))s)in*.
destruct(YzS log n Room Fit)as(Pos&End).
assert(Sizes:forall off e,List.In(off,e)Yd2z ->off+8<=32)by(intros off e[Q|[Q|[Q|[Q|[]]]]];injection Q as<- <-;lia).
assert(Types:forall(u:state 64 F)off e,locals u=locals en ->List.In(off,e)Yd2z ->exists v,eval u e=Some(Val v)).
{ eapply(Yd36 en table copy x y);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
destruct(Yd32 root start en last Yd2z YH1(YhU log n)ret Sizes ltac:(lia)ltac:(apply YaS)Types In Ev)as(z&Next&Final&L&G&D&B&W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold Yd30;intro Inside;apply Away;lia.
Qed.
End Qaav.
Module QiN.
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
Import QU Qbg QaE QaZo Qaav Qx2 QEi QaM QQ QJ Qab QN Qa1 Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yd38:exp 64:=panLang.Load One(increment(strlit "t")(n2w 0)).
Definition Y7X:=Dec(strlit "klen")One Yd38(YczB(Dec(strlit "r")One Yd33(Yd2y Yd2z YH1))).
Definition Yy8 {F}(s t:state 64 F)(hp log:word 64):=forall a,w2n a+8<=w2n hp -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Definition YUo {F}(s t:state 64 F)(hp next log:word 64):=forall a,w2n a+8<=w2n hp \/w2n next<=w2n a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Lemma Yd39 {F} root(start s t:state 64 F)hp log n tab x y ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->w2n log+YP<=dimword 64 ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start Y7X s ->evaluate(Y7X,s)=(Some(panSem.Return ret),t) ->exists z fin next,reached root start YH1 z/\evaluate(YH1,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\ YUo s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit J N Room Bound T O At Run.
destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(YczD _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Yd37 root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
exists z,fin,(Yac hp bytes);split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QiN.
Module Qaaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qad Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QcM QaE QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN.
Lemma Yd3A {F}(s t:state 64 F)bo arr idx w hp next:withdrawal_tables s bo arr idx w ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->Y6N s t ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp(w_log w) ->withdrawal_tables t bo arr idx w.
Proof.
intros State Hp Ht Al Span Gl D B W.
pose proof State as(old&a&d&e&P&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_&Bgap&Bt&Lr&Lw&Ls&End&_&_&_&_&_&_&Sep&Gr).
unfold Yn in Hp,P;rewrite Hp in P;injection P as<-.
assert(H:YcyY s t w bo).
{ intros b n cell Header[Lo Hi];apply W.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];try lia.
destruct(Sep(w_log w)YP(or_intror(conj eq_refl eq_refl)));lia. }
refine(Ycyb s t bo arr idx w hp next State Hp Ht Al Span Gl D H _);exists a,d,e.
apply(Ycy0 s t hp next(Y0Y w bo arr)(Ycya w a d e)Gr(proj1 Span)D B).
intros x Old Away;apply(W x Old);apply(Away(w_log w)YP);unfold Y0Y,YcyU,journal_output_regions;auto 8.
Qed.
End Qaaw.
Module Qaax.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import QcH.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaE QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QcH.
Lemma Yd3B {F}(s:state 64 F)bo arr idx w hp:withdrawal_tables s bo arr idx w ->Yn s hp ->forall b n,Y0Y w bo arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Proof.
intros(old&a&d&e&P&_&_&_&_&_&_&_&Low&Key&Past&Gap&Fit&Floor&BGap&Bt&Lr&Lw&Ls&End&_)H.
unfold Yn in H,P;rewrite H in P;injection P as<-;change(w2n YG)with 2701132496 in Floor.
intros b n[[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];change(w2n(n2w sourceBase:word 64))with 2701131776 in*;change sourceBase with 2701131776 in*;change YP with 16777216 in*;lia.
Qed.
Lemma Yd3C w bo arr(key:word 64):sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->forall cell,YcI key 20 cell ->exists b n,Y0Y w bo arr b n/\YD b n cell.
Proof.
intros Lo Hi cell(j&J& ->);exists(n2w sourceBase),(w2n(w_bs w)-sourceBase);split;[unfold Y0Y,YcyU;auto 8|].
unfold YD;rewrite(YoW key 20 j)by(pose proof(w2n_lt(w_bs w));lia).
change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in*;lia.
Qed.
Theorem Yd3D {F}(s t:state 64 F)bo arr idx w dest key val ret:mapped s ->withdrawal_tables s bo arr idx w -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Select Low Before T K V Run.
pose proof State as(hp&a&d&e&Hp&Al&Fit&_&_&_&_&_&_&_&_&_&_&_&Bgap&Bt&Lr&Lw&Ls&_&_&_&_&_&_&_&_&Group).
pose proof(Yd3B s bo arr idx w hp State Hp)as Bounds;pose proof(Yd3C w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=YnT dest a \/target=YnT dest d \/target=YnT dest e -> (forall q,List.In q others ->Yo target<>Yo q) -> (forall q,List.In q(target::others) ->List.In q(Ycya w a d e)) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yeq t stop(Y0Y w bo arr)(Yd7 target new::others) /\YcyY s t w bo).
{ intros target others Which Diff Included.
assert(Group':Yeq s hp(Y0Y w bo arr)(target::others))by(exact(Ycxz _ _ _ _ _ Included Group)).
assert(Addr:Yo target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:Yaw target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(YcUd s t hp(Y0Y w bo arr)target others key val ret Group' Diff Bounds ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b&n&O&C);exists b,n;split;[left;exact O|exact C])ltac:(rewrite Bytes;exact Span)Hp Al Fit M ltac:(rewrite Addr;exact T)K V Run)as(stop&new&H&A&R&Gr&Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Head C;apply(Frame b n cell);[left;exact(YcyZ _ _ _ _ _ Head)|exact C]. }
assert(Final:forall stop a' d' e',Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->Yeq t stop(Y0Y w bo arr)(Ycya w a' d' e') ->YcyY s t w bo ->withdrawal_tables t bo arr idx w).
{ intros stop a' d' e' P A Sz G W;eapply(Ycyb s t bo arr idx w hp stop State Hp P A Sz(YcyX s t ret(proj1 M)Run)(proj1(evaluate_invariants _ _ _ _ Run))W);exists a',d',e';exact G. }
Ltac instance_diff:=intros q[<-|[<-|[]]]Eq;apply(f_equal w2n)in Eq;cbn[YnT Yo]in Eq;lia.
Ltac members:=intros q;cbn[Ycya List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work(YnT(w_bt w)a)[YnT(w_rd w)d;YnT(w_wr w)e](or_introl eq_refl)ltac:(instance_diff)ltac:(members))as(stop&new&H&A&Span' &G&W).
exact(Final stop new d e H A Span' G W).
- destruct(Work(YnT(w_rd w)d)[YnT(w_bt w)a;YnT(w_wr w)e](or_intror(or_introl eq_refl))ltac:(instance_diff)ltac:(members))as(stop&new&H&A&Span' &G&W).
refine(Final stop a new e H A Span' _ W);eapply Ycxz;[|exact G];members.
- destruct(Work(YnT(w_wr w)e)[YnT(w_bt w)a;YnT(w_rd w)d](or_intror(or_intror eq_refl))ltac:(instance_diff)ltac:(members))as(stop&new&H&A&Span' &G&W).
refine(Final stop a d new H A Span' _ W);eapply Ycxz;[|exact G];members.
Qed.
End Qaax.
Module Qaay.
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
Import QN QT QU Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qad Qae QaZ QU QaYw QJ QoV QaO0 QaZc Qaa QZ QPX.
Definition Yd3E {F}(root s:state 64 F)(floor hp:word 64):=globals s=globals root|+(strlit "heap_ptr",ValWord hp) /\ forall a,w2n a+8<=w2n floor ->memory s a=memory root a.
Definition Yd3F {F}(root s:state 64 F)floor:=exists base used cap hp,Ya s(strlit "dep")base/\Ya s(strlit "dep_n")used/\Ya s(strlit "dep_cap")cap/\ deposit_buffer_bounds floor base used cap hp/\Yd3E root s floor hp.
Lemma Yd3G {F}(s t:state 64 F)bo arr idx floor hp:Yn s floor ->YLu s bo arr idx ->Yd3E s t floor hp ->w2n floor<=w2n hp<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->YLu t bo arr idx.
Proof.
intros Q(old&buf&bs&tab&H&Sk&Low&Gap& (Bo&Bound& (cap&Pc&Fits&Hi) &Cells) &Rows) (G&W)Size D B.
unfold Yn in Q,H;rewrite Q in H,Pc;injection H as<-;injection Pc as<-.
exists hp,buf,bs,tab;split;[unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- split;[rewrite G,FLOOKUP_UPDATE;exact Bo|split;[exact Bound|split;[exists hp;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]|]]].
intros off v Member;destruct(Cells _ _ Member)as(Sz&Dom&V);split;[exact Sz|split;[rewrite D;exact Dom|unfold Yl;rewrite W;[exact V|rewrite Yq by(pose proof(w2n_lt floor);lia);lia]]].
- apply(Ycub t floor hp bs tab _);[|lia].
apply(YcUO s t floor bs tab _ Rows);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact D|exact B|intros;apply W;assumption].
Qed.
Lemma Yd3H {F}(root s t:state 64 F)floor hp next:Yd3E root s floor hp ->globals t=globals s|+(strlit "heap_ptr",ValWord next) ->memory t=memory s ->Yd3E root t floor next.
Proof.
intros(G&W)New Mem;split;[rewrite New,G;apply fmap_ext;intro x;rewrite !FLOOKUP_UPDATE;destruct(decide _);reflexivity|intros a A;rewrite Mem;exact(W a A)].
Qed.
Lemma Yd3I {F}(root s t:state 64 F)floor hp low len:Yd3E root s floor hp ->globals t=globals s ->w2n floor<=low ->Yeh s t low len ->Yd3E root t floor hp.
Proof. intros(G&W)New Order Write;split;[congruence|intros a A;rewrite Write by(left;lia);exact(W a A)]. Qed.
End Qaay.
Module Qaaz.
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
Import QT QU Qaa QdT QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yd3J:=match Yh guestFn_create_ether with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YZJ:=match Yd3J with Seq _ q=>q|_=>Skip end.
Definition Y03:=match Yd3J with Seq p _=>p|_=>Skip end.
Definition Yd3K:=match YZJ with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Ywk:=match Yd3K with Seq _ q=>q|_=>Skip end.
Lemma YUQ {F} key sh f args q(s t:state 64 F)rv vs pc ls rt val z:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return rv),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->shape_of val=sh.
Proof. intros Run A L B;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,L in Run;destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,B in Run;destruct(_&&_)%bool eqn:Check;[apply andb_true_iff in Check as(X&_);apply bool_decide_spec in X;exact X|discriminate Run]. Qed.
Lemma Yd3L {F}(s t:state 64 F)hp v:Ya s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->w2n hp+56<dimword 64 ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros A V Shape Room Run;set(dst:=(hp+n2w 8)%w).
assert(E:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])=Some(ValWord dst)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in A;rewrite A;change(Some(ValWord(hp+(n2w 8+n2w 0))%w)=Some(ValWord dst));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Off:w2n dst=w2n hp+8)by(apply Yq;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Ev;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Ev;rewrite V in Ev;injection Ev as<-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]). rewrite Len,Size,Shape;reflexivity. }
destruct(YMV _(Var Local(strlit "nb"))s t None dst 32 E ltac:(lia)Width Run)as(G&W);split;[exact G|intros a Old;apply W;left;lia].
Qed.
End Qaaz.
Module Qab0.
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
Import Qbf QaB QT Qaaz QU QaE QiN Qx2 QQ QbX QJ Qab Qfv QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yd3M:=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "key")](Seq journal_guard Y7X).
Example journal_set_shape:Yh guestFn_jset=Yd3M.
Proof. reflexivity. Qed.
Lemma Yd3N {F} root(start s t:state 64 F)hp log tab ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")tab ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists z fin next n,reached root start YH1 z/\evaluate(YH1,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\aligned 3 next/\ w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbQ/\globals z=globals s|+(strlit "heap_ptr",ValWord next) /\ memaddrs z=memaddrs s/\be z=be s/\YUo s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIa v(YUQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaG journal_guard Y7X b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd34 b u(n2w YbQ)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
change(w2n n<YbQ)in Room.
assert(V:reached root start Y7X b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yd39 root start b last hp log n tab(Word x)(Word y)ret Mb ltac:(unfold Yn;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)as(z&fin&h&Site&Pub&Last&Clock&Al&Size&Gz&Dz&Bz&OldMem&Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm&_&Bm&_).
exists z,fin,h,n;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite<-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qab0.
Module QlH.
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
Import QQ QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaA QaZp QaM QaB QaX QaE QaQ Qad Qqb Qr7 Qae Qbe.
Import QiN QbX Qab0 Qdi.
Import alignment.
Definition journal_increment:prog 64:=Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]).
Definition Yd3O:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]:prog 64.
Theorem YEM {F} root(start s t:state 64 F)hp log tab key val ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists en fin rv next n,reached root start(Yh guestFn_htab_set)en/\ evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\ aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\w2n n<YbQ/\ globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\ memaddrs en=memaddrs s/\be en=be s/\YUo s en hp next log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(Yd3N root start s t hp log tab ret M H Fit Bound J Cap T At Run)as(z&last&next&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L).
destruct(YaG journal_increment(Seq Yd3O(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yd3O u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaG Yd3O _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached root start(Yh guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
Theorem Y2i {F} root(start s t:state 64 F)hp log tab key val ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists en fin rv next n,reached root start(Yh guestFn_htab_set)en/\ evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\ aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\w2n n<YbQ/\ globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\ memaddrs en=memaddrs s/\be en=be s/\Yy8 s en hp log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(YEM root start s t hp log tab key val ret M H Fit Bound J Cap T K V At Run)as(en&fin&rv&next&n&Visit&Tail&Frame&Clock&T' &K' &V' &Align&Span&Count&Names&Domain&Byte&Write).
exists en,fin,rv,next,n;repeat first[assumption|split].
intros a Low Away;exact(Write a(or_introl Low)Away).
Qed.
End QlH.
Module Qab1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax QlH Qac.
Theorem Yd3P {F}(s t:state 64 F)bo arr idx w dest key val ret:mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y2i(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y6N s en).
{ intros k Mem;rewrite G;cbn[Yys List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd3A s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(Yd3D en fin bo arr idx w dest key val rv(path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call)as Out.
change(withdrawal_tables(Yj t)bo arr idx w);rewrite Frame;exact Out.
Qed.
End Qab1.
Module Qab2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QaZg Qa9 Qat QED QdY QhX QiN QbV Q3u.
Lemma Yd3Q {F}(s:state 64 F)bo arr idx w:withdrawal_tables s bo arr idx w ->Y5g s.
Proof.
intros(hp&a&d&e&_&_&_&_&_&_&_&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Slot& (Root&Count) &_).
exists(w_ts w),(w_storage w);auto.
Qed.
End Qab2.
Module Qab3.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab QaZp QaM QaX.
Section ReturnPost.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=QG.entry_call.
Definition Yd3R(P:state 64 F->Prop):=forall s t,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
End ReturnPost.
End Qab3.
Module QEC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QaL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 Qab2 Qab3 QaA QZ.
Lemma Yd3S {F} bo arr idx w:@Yd3R F(fun s=>withdrawal_tables s bo arr idx w).
Proof.
intros s t Mem G D B St;pose proof St as(hp&a&d&e&H&Al&Hi&Rest).
apply(Yd3A s t bo arr idx w hp hp St H);[unfold Yn;rewrite G;exact H|exact Al|lia|intros k _;now rewrite G|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Definition Yd3T name off:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit name);Const(n2w off)]).
Lemma YEi {F}(s:state 64 F)name base off tab:FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->Yan s base off tab ->eval s(Yd3T name off)=Some(ValWord tab).
Proof.
intros G(D&V);cbn[Yd3T eval extra.OPT_MMAP];rewrite G.
change(mem_load One(base+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold Yl in V;now rewrite V|contradiction].
Qed.
Inductive withdrawal_writer:=BlockRead|TransactionRead|TransactionWrite.
Definition YGo f:=match f with BlockRead=>Yd3T "bs" 72|TransactionRead=>Yd3T "ts" 8|TransactionWrite=>Yd3T "ts" 16 end.
Definition YLO w f:=match f with BlockRead=>w_bt w|TransactionRead=>w_rd w|TransactionWrite=>w_wr w end.
Definition Yd3U f:=match f with TransactionWrite=>strlit "jset"|_=>strlit "htab_set" end.
Definition writer_body f:=match f with TransactionWrite=>Yh guestFn_jset|_=>Yh guestFn_htab_set end.
Definition YGm f key v:=Call(Some(None,None))(Yd3U f)[YGo f;key;v].
Example withdrawal_writer_lookup:forall f,FLOOKUP Yi(Yd3U f)=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(writer_body f,One)).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma Yd3V {F}(s t:state 64 F)bo arr idx w f key v addr val:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YGo f)=Some(ValWord(YLO w f)))by(destruct f;first[eapply YEi;[exact Bs|exact Bslot]|eapply YEi;[exact Ts|exact Rd]|eapply YEi;[exact Ts|exact Wr]]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YLO w f=w_bt w \/YLO w f=w_rd w \/YLO w f=w_wr w)by(destruct f;cbn;auto).
change(withdrawal_tables z bo arr idx w);destruct f;first[exact(Yd3D en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)|exact(Yd3P en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QEC.
Module QRR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 Qab2 QaA.
Import alist.
Import QEC Qic.
Definition YBA f args:=Call(Some(None,None))f args:prog 64.
Lemma Yd3W {F}(s t:state 64 F)f e name body arg:code s=Yi ->FLOOKUP Yi f=Some([(name,One)],(body,One)) ->eval s e=Some(ValWord arg) ->evaluate(YBA f[e],s)=(None,t) ->exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\Ya en name arg/\ Yj en=Yj s/\Yj t=Yj fin.
Proof.
intros C Fn V Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&A&L&E&_& ->).
change(extra.OPT_MMAP(eval s)[e]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;split;[exact E|split;[|auto]];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;destruct(decide _);congruence.
Qed.
Lemma Yd3X {F}(s t:state 64 F)f e1 e2 body addr val:code s=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One);(strlit "a",One)],(body,One)) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YBA f[e1;e2],s)=(None,t) ->exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\Ya en(strlit "addr")addr/\Ya en(strlit "a")val/\ Yj en=Yj s/\Yj t=Yj fin.
Proof.
intros C Fn V1 V2 Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&A&L&E&_& ->).
change(extra.OPT_MMAP(eval s)[e1;e2]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V1,V2 in A;injection A as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;exact(conj E(conj eq_refl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma YCq {F}(s t:state 64 F)bo arr idx w:Yj t=Yj s ->withdrawal_tables s bo arr idx w ->withdrawal_tables t bo arr idx w.
Proof. intros E S;change(withdrawal_tables(Yj t)bo arr idx w);rewrite E;exact S. Qed.
Lemma Yd3Y {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(YaG(YGm TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(YCq u t _ _ _ _(Ykz _ _ _ _ End));exact(Yd3V s u bo arr idx w TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma Yd3Z {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YBA(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(Yd3X s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exact(YCq fin t _ _ _ _ Exit(Yd3Y en fin bo arr idx w addr val rv Me(YCq s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
End QRR.
Module QHD.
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
Import QN QT QU QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk QZ4 QZI Q43.
Import Qnl Qde.
Import QpZ QeO QaB Qq9 Qvg.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import Qak.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qc7 QBM Qic.
Local Abbreviation opttail:=(Yoe(Yh guestFn_get_account_optional)).
Theorem Yd3a {F} root(start s t:state 64 F)addr val:reached root start opttail s ->code s=Yi ->Ya s(strlit "addr")addr ->evaluate(opttail,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/exists mark done_ fin rv,Yj mark=Yj s/\Ya mark(strlit "addr")addr/\evaluate(Yep 8 "addr",mark)=(None,done_) /\ reached root start block_lookup_tail done_/\evaluate(block_lookup_tail,done_)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin.
Proof.
intros At C Key Run.
destruct(YMU _ _ _ _ _ _ _ _ _ _ At Run)as(vs&p&ls&rt&v&mid&last&A&L&_&Get&Post&Tail&Final).
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Ysl st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a")))),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Test in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;left;rewrite Final;exact Frame.
- change(evaluate(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),after)=(Some(panSem.Return val),last))in Tail.
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
assert(Go:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Test;reflexivity]. }
assert(Fn:FLOOKUP Yi(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(YcVV root start after last _ _ _ _ _ addr _ val Go ltac:(rewrite Ca;exact Fn)K Tail)as(m&f&v' &Pre&A' &Entry&Body&Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaG(Yep 8 "addr")_ _ _ _ eq_refl Body)as(z&Mark&Rest).
right;exists m,z,f,v';split;[rewrite Entry;exact Frame|split;[exact A'|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QHD.
Module QmK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai Qaf QG Qaw Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qab1 QEC QRR Qab2 Qc7 QhB Qaq Qci Qex Qcw QhW Qh9.
Import SourceSemantics.
Import Qc1.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k Yr6)(functions guestAst)&&keeps_key k Yr6 after_block_read)Yys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qah.
Local Opaque guestAst Yi.
Theorem Yd3b input ctxt s0 k en last bo arr idx w nib lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->withdrawal_tables last bo arr idx w.
Proof.
intros D start At St Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&Out&Bslot&Rd&Wr&Sto&Root&Sep&Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Ycyb en last bo arr idx w hp next St Hp H Align Span).
- intros key In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK&Check);exact(Yao _ _ OK(_,en)C Check _ _ Run).
- exact Dom.
- intros b n x Header[Lo Hx];apply Old;destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- exists a,d,e;apply(YyO en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros row b n x In Seg[Lo Hx];destruct(Ydw en hp row b n(proj1(proj1 Gr row In))Seg)as(L&R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[Yo YnT]in L;lia.
Qed.
End QmK.
Module QiI.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS QbV Qa0 QdY Qa9 Qau.
Import alignment.
Import QbO QbE Qcx Qdq.
Import alignment.
Lemma Yd3c {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:Ya6 en bs pl rows n bo arr tx log builder ->Yn en hp ->Yn last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->Ya6 last bs pl rows n bo arr tx log builder.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old.
unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(YyO en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Ydw en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold YbE;right;right;right;right;right;auto|exact Sg]. }
unfold YU in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia.
Qed.
End QiI.
Module QDS.
Import Qdq Qbm.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qbi Qat QfS QbV Qa0 QdY Qeg Qa9.
Lemma tx_row_compatible r:List.In r tx_rows ->YP3 r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YP3,YlI;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import Qc2 QbE Qb3 Qbi QaD Qdw.
Lemma YJ2 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:YaV s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YaV t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YyO s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
pose proof(proj2(Ydw s hp r b len(proj1(proj1 Gr r I))Seg));apply Keep;lia.
Qed.
Lemma Yd3d {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ydg t bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(YJ2 s t bs tx msg fence first _ hp stop). Qed.
End QDS.
Module Qby.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qbi Qat QfS Qa0 Qeg Qa9.
Lemma tx_row_compatible r:List.In r tx_rows ->YP3 r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YP3,YlI;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import Qc2 Qb3 Qbi Qcx QaD QiI QDS.
Record table_heap_frame {F}(s t:state 64 F)(hp stop:word 64):Prop:={
table_heap_before:Yn s hp;table_heap_after:Yn t stop;table_heap_aligned:aligned 3 stop;table_heap_span:w2n hp<=w2n stop<=w2n Yy;table_block_pointer:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs");table_transaction_pointer:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts");table_memory_domain:memaddrs t=memaddrs s;table_byte_order:be t=be s;table_older_words:forall a,w2n a+8<=w2n hp ->memory t a=memory s a }.
Lemma YEs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Ydg s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->Ydg t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G[H E A Span B T D By W];exact(Yd3d s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
Lemma Y92 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:Ya6 s bs pl rows n bo arr tx log builder ->table_heap_frame s t hp stop ->Ya6 t bs pl rows n bo arr tx log builder.
Proof. intros G[H E A Span B T D By W];exact(Yd3c s t bs pl rows n bo arr tx log builder hp stop G H E A Span B T D By(fun a _=>W a)). Qed.
Lemma Yd3e {F}(s t u:state 64 F)hp stop:Yj u=Yj t ->table_heap_frame s t hp stop ->table_heap_frame s u hp stop.
Proof.
intros Eq[Ptr Stop Al Span B T Dom Byte Words].
assert(G:globals u=globals t)by exact(f_equal(@globals _ _)Eq).
assert(M:memory u=memory t)by exact(f_equal(@memory _ _)Eq).
assert(D:memaddrs u=memaddrs t)by exact(f_equal(@memaddrs _ _)Eq).
assert(E:be u=be t)by exact(f_equal(@be _ _)Eq).
constructor;unfold Yn in*;rewrite ?G,?D,?E;try assumption.
intros a Below;rewrite M;exact(Words a Below).
Qed.
End Qby.
Module Qbh.
Import Qdq Qbm.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qbi Qat QfS Qa0 Qeg Qa9.
Lemma tx_row_compatible r:List.In r tx_rows ->YP3 r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YP3,YlI;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import Qc2 QbE Qb3 Qbi QaD Qdw Qau QaJ QgR Qpl.
Lemma YcE {F}(s:state 64 F)hp tab size stride a:Y0I s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->forall b n,YIi tab stride a b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Proof.
intros(Min&Ak&An&Ao&End& (pos&next&live&slots&Layout&_))Low Str.
destruct Layout as((F0&N0&O0) &K0&K1&_).
change(2701131776<=w2n tab)in Low;intros b n[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yde in*;repeat split;nia.
Qed.
Lemma YlZ {F}(s t:state 64 F)hp stop owns rows:Ydn s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall r b n a,List.In r rows ->YV r b n ->YD b n a ->memory t a=memory s a) ->Ydn t stop owns rows.
Proof.
intros(Items&Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Ymt s t hp stop _ _ _(table_lanes r)_ Rep Grow Width eq_refl Dom Byte(fun b n a=>W r b n a In)).
Qed.
Lemma YXQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Limit);apply Keep;lia.
Qed.
Import Qby.
Lemma YIP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yak s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G[H E A Span B T D By W];exact(YXQ s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
End Qbh.
Module Qm5.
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
Import QsX QdH.
Import asm.
Import QmZ Qfg QaP Qf0 QpE QJ Qm8 QlW Qaa QaQ Q1b QaZn QaJ Qa9 Qat Qau QdQ QsX.
Definition YE8 r a:=exists b n,YV r b n/\YD b n a.
Lemma Yd3f {F}(s:state 64 F)r hp a:let tab:=Yo r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=Yde arr in Ybl s hp r ->Ycyx tab ns ord cap a ->YE8 r a.
Proof.
intros tab arr ns ord cap(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_).
change(YdN s tab(array_keys arr)ns ord pos(Yaw r)(table_stride r)cap)in Layout.
destruct Layout as((Floor&NR&OR) &KF&KN&_).
intros[(off&Off& ->)|[(i&off&B&Off& ->)|(i&B& ->)]].
- exists tab,88;split;[left;auto|unfold YD;destruct Off as[->|[->| ->]];rewrite Yq by(pose proof(w2n_lt ns);lia);lia].
- exists ns,((cap+1)*32);split;[right;right;left;auto|unfold YD].
assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(YsI ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)B ltac:(lia)),Of;lia.
- exists ord,((cap+1)*8);split;[right;right;right;auto|unfold YD;rewrite(YPT ord i cap OR B);lia].
Qed.
Theorem Yd3g {F}(s t:state 64 F)r hp root pos live tag ret:let tab:=Yo r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=Yde arr in Ybl s hp r ->YE5 s tab ns ord root(n2w(Yaw r))pos cap live tag ->0<w2n pos ->code s=Yi ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->Ywz(YE8 r)(memory s)(memory t).
Proof.
intros tab arr ns ord cap Ready Index Pos Code T Run a Outside.
destruct(classical_dec(ret=ValWord(n2w 1)))as[->|Miss].
- change(holds(Yjx a(memory s a))(memory t)).
apply(Ycz7 s t tab ns ord root(n2w(Yaw r))pos cap live tag _ Index Pos Code T Run);[|reflexivity].
intros x Eq J;change(x=a)in Eq;subst x;apply Outside;exact(Yd3f s r hp a Ready J).
- pose proof(YaXm s t ret Code Run Miss)as E;rewrite(f_equal(@memory 64 F)E:memory t=memory s);reflexivity.
Qed.
Import QaJg.
Theorem Ywu {F}(s t:state 64 F)r hp ret:Ybl s hp r ->code s=Yi ->Ya s(strlit "t")(Yo r) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->Ywz(YE8 r)(memory s)(memory t).
Proof.
intros Ready Code T Run;pose proof Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots&_&_&_&_&_&_&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Index&_)].
- pose proof(YcBb s t _ ret Code T Empty Run)as ->.
pose proof(YaXm s t _ Code Run ltac:(discriminate))as Eq.
intros a _;rewrite(f_equal(@memory 64 F)Eq:memory t=memory s);reflexivity.
- exact(Yd3g s t r hp root pos live tag ret Ready Index Pos Code T Run).
Qed.
End Qm5.
Module QJw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import Qm5 QaJ Qpl QgR QaQ.
Lemma Yd3h r b n a:Yau(fun c k=>c=b/\k=n)r ->YD b n a ->~YE8 r a.
Proof. intros Sep[Lo Hi](c&k&Seg&L&H);destruct(Sep b n c k(conj eq_refl eq_refl)Seg);lia. Qed.
Theorem Yd3i {F}(s t:state 64 F)hp owns prefix r suffix:let members:=prefix++r::suffix in Ydn s hp owns members ->List.NoDup(map Yo members) ->memaddrs t=memaddrs s ->be t=be s ->Ywz(YE8 r)(memory s)(memory t) ->Y0I t hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r) ->Ydn t hp owns members/\ forall b n a,owns b n ->YD b n a ->memory t a=memory s a.
Proof.
intros members(Items&Pairs)Unique Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:Yo r<>Yo q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yo prefix)(map Yo suffix)(Yo r)Unique);rewrite<-map_app,Eq;apply in_map;exact InRest. }
apply(Ymt s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg Cell;apply Writes;apply(Yd3h r b n a);[|exact Cell].
intros c k d l[-> ->]S;exact(Pairs r q R Q Diff b n d l Seg S).
- intros b n a O Cell;apply Writes;apply(Yd3h r b n a);[|exact Cell].
intros c k d l[-> ->]S;exact(proj2(Items r R)b n d l O S).
Qed.
End QJw.
Module Qhl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qbi Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import QhP QbE QhX Qdq Qzz QaD.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[YaL]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import Qdw.
Theorem Yd3j {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->(forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros BsR TxR MsgR(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yo item))by(congruence).
destruct(Ycy7 s t hp owns pre item post key value ret Group Unique Bounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YD b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyX s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yys;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yys;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Ypp s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(Ycyd pre item post a)as Same;rewrite<-ListEq in Same.
destruct(Ycye(old++fresh)warm _ Same)as(both&warm' &NewList&BothSame&WarmSame).
destruct(Ycye old fresh _ BothSame)as(old' &fresh' &MidList&OldSame&TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(Ycyf t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(Ycyf t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*refine(Ycyf t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r[<-|[<-|[]]];vm_compute;discriminate.
*rewrite<-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qhl.
Module QqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI Qag QbY Qab Qbi Qat QfS Qa0 Qa9 Qau.
Import alignment.
Import QbE Qdq QaD.
Import QsX Qpl QJw Qm5 QaJ Qbh QgR Qcf Qhl ProtectedGlobal Qag.
Definition delete_family:=Ydz(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Theorem Yd3k {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) -> (ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaU s(owner_record o bs tx msg)row r ->Ybl s hp r ->Y0I t hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r)) ->Yak t bs pl rows n bo arr tx log builder msg fence first/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T Run Post.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&r&post&ListEq&Bind);pose proof Bind as((_&Field) &Size&Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:Ya s(strlit "t")(Yo r))by(congruence).
pose proof(Ywu s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:Y0I t hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(YaXm s t ret(proj1 M)Run Miss)as Eq.
destruct Ready as(Base&Width&Wide&Rep);apply(Ymt s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal(@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(Yd3i s t hp owns pre r post Group Unique Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Writes Contents)as(Kept&W).
split;[|split;[exact W|intros a High;apply Writes;intros(b&len&Seg&Lo&Hi);destruct Ready as(Base&Width&Wide&Rep);destruct(YcE s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&End);lia]];rewrite<-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Ypp s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t(strlit "bs")ret ltac:(cbn;auto)(proj1 M)Run);exact Bs|split;[rewrite(delete_global_read s t(strlit "ts")ret ltac:(cbn;auto)(proj1 M)Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*exact(conj Kept(conj Unique Bounds)).
Qed.
End QqV.
Module QnO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf Qa4 QbI Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Definition Yd3l:list N:=[0;64;104;184].
Definition Yd3m:=List.map strlit["charge_gas";"pc_add";"op_stop";"op_jumpdest"].
Example mark_slot_programs:forallb(Yaxa(Ydz Yd3m)Yd3l)Yd3m=true/\ forallb(preserves_key(strlit "ev")5)Yd3m=true.
Proof. vm_compute;auto. Qed.
Definition Yd3n op:=match Ygr op dispatcher with|Some(_,Some p)=>frame_writes(Ydz Yd3m)Yd3l p&&YqZ p|_=>false end.
Local Opaque dispatcher evaluate Yi.
End QnO.
Module Qqz.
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
Import QT QN QU Qa1 Qam Qax QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QmZ Qap Qa7 QCI QfR.
Import MessageFields Qaa.
Import alignment.
Import QRG Qly.
Lemma Yd3o {F}(s t:state 64 F)m parent gas bank ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->YapJ s gas bank ->evaluate(YaeB,s)=(Some(panSem.Return ret),t) ->forall addr,(forall off,off<176 ->addr<>(m+n2w off)%w) ->memory t addr=memory s addr.
Proof.
intros M P(Sc&G&B& (a&b&c&d&Quad) &tr&st&dis&Tr&St&Dis).
rewrite checked_message_program;intro E.
destruct(YapE YapA _ _ _ _ _ M Sc YapH E)as(v&Lv&Fv&T).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact M).
assert(Gv:Ya v(strlit "gas")gas)by(unfold Ya;rewrite Lv;exact G).
destruct(Yc4 _ _ _ _ _ _ T)as(w&Put&T1).
destruct(local_store_frame _ _ _ _ _ 40 Mv Gv Put)as(Lw&Gas&Fw).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Bw:Ya w(strlit "reservoir")bank)by(unfold Ya;rewrite Lw,Lv;exact B).
destruct(Yc4 _ _ _ _ _ _ T1)as(x&Put1&T2).
destruct(local_store_frame _ _ _ _ _ 48 Mw Bw Put1)as(Lx&Bank&Fx).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite Lx;exact Mw).
assert(Qx:FLOOKUP(locals x)(strlit "value")=Some(quad a b c d))by(rewrite Lx,Lw,Lv;exact Quad).
destruct(Yc4 _ _ _ _ _ _ T2)as(y&Put2&T3).
pose proof(YapI x y m a b c d Mx Qx Put2)as Fy.
destruct(Ybr _ _ _ _ Put2)as(Ly&_).
assert(My:Ya y(strlit "m")m)by(unfold Ya;rewrite Ly;exact Mx).
assert(LS:locals y=locals s)by congruence.
assert(Sy:scalar_inputs y)by(unfold scalar_inputs,Ya;rewrite LS;exact Sc).
destruct(YapE YapB _ _ _ _ _ My Sy YapG T3)as(z&Lz&Fz&T4).
assert(L:locals z=locals s)by congruence.
destruct(YaeH z t m parent tr st dis ret)as(actual&Read& -> &Depth&Ft);try solve[unfold Ya;rewrite L;assumption];try exact T4.
intros addr Safe;rewrite Ft,Fz,Fy,Fx,Fw,Fv;try reflexivity;try(apply Safe;lia).
all:intros off In;apply Safe;cbn[YapA YapB List.map fst List.In]in In;intuition lia.
Qed.
Theorem YTT {F}(s t:state 64 F)fp sp gas bank ret:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->YapJ s gas bank ->evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,w2n fp<=w2n m/\w2n m+176<=w2n sp/\ forall a,Yym m 176 a ->memory t a=memory s a.
Proof.
intros C Sp Fp Ordered Args E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(eval s(Ybc(strlit "ev")112)=Some pv)in Read.
destruct(YTk _ _ _ Read)as([parent] & ->).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(YapK alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).
exists m;split;[exact Low|split;[exact Room|intros addr Out]].
assert(Apart:forall off,off<176 ->addr<>(m+n2w off)%w).
{ intros off Hi Eq;unfold Yym in Out;subst addr;rewrite Yq in Out by(pose proof(w2n_lt sp);lia);lia. }
change(memory z addr=memory s addr);rewrite(Yd3o entry z m parent gas bank ret M P(YapL s u parent m gas bank Args)Fields addr Apart).
exact(Clean addr Out).
Qed.
End Qqz.
Module Qos.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qir.
Definition Yd3p:list(varname*shape):=[(strlit "caller",One);(strlit "target",One);(strlit "current_target",One);(strlit "gas",One);(strlit "reservoir",One);(strlit "value",Comb[One;One;One;One]);(strlit "data",One);(strlit "data_n",One);(strlit "code_address",One);(strlit "code",One);(strlit "code_n",One);(strlit "transfer",One);(strlit "is_static",One);(strlit "disable_pre",One)].
Example child_message_lookup:FLOOKUP Yi(strlit "child_message")=Some(Yd3p,(Yh guestFn_child_message,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YI3 {F}(s:state 64 F)vs p ls rt:lookup_code Yi(strlit "child_message")vs=Some(p,(ls,rt)) ->p=Yh guestFn_child_message/\exists gas bank,YapJ(set_locals ls s)gas bank.
Proof.
unfold lookup_code;rewrite child_message_lookup;destruct(_&&_)%bool eqn:T;[|discriminate].
apply Bool.andb_true_iff in T as(_&Types);apply bool_decide_spec in Types;unfold Yd3p in Types.
inversion Types as[|? scaller ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? starget ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? scurrent ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? sgas ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? sbank ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? svalue ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? sdata ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? slen ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? saddress ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? scode ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? scodelen ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? stransfer ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? sstatic ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? sdisable ? ? ty13 tail13];subst;clear tail12.
inversion tail13;subst.
intros[= <- <- <-];split;[reflexivity|].
destruct scaller as[[w0]| |];try discriminate ty0.
destruct starget as[[w1]| |];try discriminate ty1.
destruct scurrent as[[w2]| |];try discriminate ty2.
destruct sgas as[[w3]| |];try discriminate ty3.
destruct sbank as[[w4]| |];try discriminate ty4.
destruct(YGR svalue(eq_sym ty5))as(a&b&c&d& ->).
destruct sdata as[[w6]| |];try discriminate ty6.
destruct slen as[[w7]| |];try discriminate ty7.
destruct saddress as[[w8]| |];try discriminate ty8.
destruct scode as[[w9]| |];try discriminate ty9.
destruct scodelen as[[w10]| |];try discriminate ty10.
destruct stransfer as[[w11]| |];try discriminate ty11.
destruct sstatic as[[w12]| |];try discriminate ty12.
destruct sdisable as[[w13]| |];try discriminate ty13.
exists w3,w4;split.
- intros k In;cbn[scalar_args List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;eexists;reflexivity.
- split;[reflexivity|split;[reflexivity|split;[exists a,b,c,d|exists w11,w12,w13;repeat split];reflexivity]].
Qed.
End Qos.
Module Qlt.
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
Import QT QN QU Qa1 Qax QkO QbX QeM QdS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qlg Qap Qa7 QCI.
Import MessageFields QkU.
Import alignment.
Import Ql3 QfF.
Lemma Yd3q {F}(s t:state 64 F)fp sp ret:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->evaluate(Yh guestFn_msg_new_scratch,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\ globals t=globals s|+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&sh&value&u&v&A&L&Alloc&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,YAx in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YzG(n2w 176)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&S&F0&Above&Room& -> &Mem&Globals).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in S;rewrite Sp in S;injection S as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(m:=Yp9(n2w 176)sp)in*;specialize(Room Ordered);change(w2n m+176<=w2n sp)in Room.
assert(Al:aligned 3 m=true)by(unfold m,Yp9;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Body)as(vs&p&lc&rt&rv&z&Args&Look&Clear&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite M in Args;injection Args as<-.
destruct(YaGi entry z m _ _ _ _(eq_trans Cu C)Look Al ltac:(pose proof(w2n_lt sp);lia)Clear)as(Restored&Clean).
pose proof(Yvs _ _ _ _ End)as V;change(FLOOKUP(locals entry) (strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YOg in End;subst v;exists m;split;[reflexivity|split;[exact Above|split;[exact Room|]]].
change(globals z=globals s|+ (strlit "scratch_ptr",ValWord m));rewrite Restored;exact Globals.
Qed.
Example child_field_effects:globals_check(fun _=>false)YaeB=true/\checked_return 48(strlit "m")YaeB=true.
Proof. vm_compute;auto. Qed.
Theorem YPx {F}(s t:state 64 F)fp sp ret:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\ globals t=globals s|+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yd3q alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&G).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQs 48 _ _(proj2 child_field_effects)entry z _ m M Fields)as Ret.
assert(Code:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C)).
pose proof(globals_check_sound(fun _=>false)ltac:(intros f H;discriminate H)YaeB(proj1 child_field_effects)entry z _ Code Fields)as Stable.
exists m;split;[exact Ret|split;[exact Low|split;[exact Room|]]].
change(globals z=globals s|+ (strlit "scratch_ptr",ValWord m));rewrite Stable;exact G.
Qed.
End Qlt.
Module Qt9.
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
Import QT.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QsU QJ Qlk Qtj QaM Qbl Qaj Qdb QcZ.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=Qtj.Ypy Ybn.
Example child_binding_cut:prefix_target child_msg_mark[] (snd YxW)=Some child_msg_site.
Proof. reflexivity. Qed.
Definition Yd3r:=grant(strlit "scratch_mark")(grant(strlit "frame_mem_mark")no_reads).
Lemma Yd3s {F}:@read_env F Yd3r.
Proof.
apply Ya8i;[apply Ya8i;[apply Yh3|]|].
- apply(Ya8h no_reads _[] (Yh guestFn_frame_mem_mark)One);[vm_compute;reflexivity|apply Yh3|reflexivity].
- apply(Ya8h no_reads _[] (Yh guestFn_scratch_mark)One);[vm_compute;reflexivity|apply Yh3|reflexivity].
Qed.
Example child_prefix_is_read_only:YmY Yd3r(before_mark child_msg_mark(snd YxW))=true.
Proof. vm_compute;reflexivity. Qed.
End Qt9.
Module Qvh.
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
Import QT QN QU Qa1 Qam Qax QkO QbX QeM QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QaK QmZ Qlg Qap Qa7 QCI.
Import MessageFields Qaa.
Import alignment.
Import QRG Qly.
Import Qqz QaM QJ Qji Qaf Qdt Qs5 Qa4 QwL Qab ProtectedGlobal.
Definition Yd3t:=match YaeD with Seq _ tail=>tail|_=>Skip end.
Definition Yd3u(p:prog 64):=match p with Seq(Store a _)_=>match YAp(strlit "m")a with Some n=>n=?152|None=>false end|_=>false end.
Example handle_copy_path:prefix_target Yd3u[strlit "m";strlit "disable_pre"]YaeB=Some Yd3t.
Proof. vm_compute;reflexivity. Qed.
Example child_ev_check:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_child_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd3v {F}(s t:state 64 F)m ev dst src:Ya s(strlit "m")m ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(Store(message_slot dst)(Ybc(strlit "ev")src),s)=(None,t) ->Yl t m dst=Yl s ev src/\(forall a,a<>(m+n2w dst)%w ->memory t a=memory s a).
Proof.
intros M Ev Run;destruct(Yvb _ _ _ _ Run)as(v&R).
destruct(YcOa s _ _ _ R)as(h&tab&G&_&C& ->);rewrite Ev in G;injection G as<-.
destruct(YbT _ _ _ _ _ _(Ybj _ _ _ _ M)R Run)as(_&Value&Other);rewrite C;auto.
Qed.
Lemma Yd3w {F}(s t:state 64 F)m ev disable ret:Ya s(strlit "m")m ->Ya s(strlit "disable_pre")disable ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) -> (forall off,off=168 \/off=176 ->YaeE m(ev+n2w off)%w[152;160;168]) ->evaluate(Yd3t,s)=(Some(panSem.Return ret),t) ->ret=ValWord m/\Yl t m 152=Yl t ev 168/\Yl t m 160=Yl t ev 176.
Proof.
intros M D Ev Sep Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&P&Tail).
destruct(Yc4 _ _ _ _ _ _ Tail)as(v&Q&Next).
destruct(Yc4 _ _ _ _ _ _ Next)as(z&W&End).
destruct(Ybr _ _ _ _ P)as(L&G);destruct(Ybr _ _ _ _ Q)as(L' &G').
destruct(Yd3v s u m ev 152 168 M Ev P)as(A&K1).
destruct(Yd3v u v m ev 160 176 ltac:(unfold Ya;rewrite L;exact M)ltac:(rewrite G;exact Ev)Q)as(B&K2).
destruct(local_store_frame v z m _ disable 168 ltac:(unfold Ya;rewrite L',L;exact M)ltac:(unfold Ya;rewrite L',L;exact D)W)as(Lz&_&K3).
pose proof(Yvs _ _ _ _ End)as R;change(FLOOKUP(locals z)(strlit "m")=Some ret)in R;rewrite Lz,L',L,M in R;injection R as<-.
apply YOg in End;subst t;split;[reflexivity|].
change(Yl z m 152=Yl z ev 168/\ Yl z m 160=Yl z ev 176).
unfold Yl in*;split.
- rewrite K3,K2 by frame_offsets;rewrite A;rewrite K3,K2,K1 by(apply Sep;cbn;auto).
reflexivity.
- rewrite K3 by frame_offsets;rewrite B;rewrite K3,K2 by(apply Sep;cbn;auto);reflexivity.
Qed.
Theorem Yd3x {F}(s t:state 64 F)ev fp sp gas bank ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->YapJ s gas bank ->evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\memaddrs s m/\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\ Yl t m 152=Yl s ev 168/\Yl t m 160=Yl s ev 176.
Proof.
intros C Ev Sp Fp Ordered ParentHi ParentRoom Args E;pose proof E as Whole.
pose proof(YbU(strlit "ev")_(YbM(strlit "ev")8)_ child_ev_check s t _ C Whole)as EndEv.
destruct(YTT s t fp sp gas bank ret C Sp Fp Ordered Args Whole)as(other&_&Bound&Outside).
assert(Parent:forall off,off<280 ->Yl t ev off=Yl s ev off).
{ intros off I;unfold Yl;apply Outside;right;rewrite Yq by lia;lia. }
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(eval s(Ybc(strlit "ev")112)=Some pv)in Read.
destruct(YTk _ _ _ Read)as([parent] & ->).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(YapK alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).
change(evaluate(YaeB,entry)=(Some(panSem.Return ret),z))in Fields.
destruct(Yhh _ _ _ _ handle_copy_path _ _ _ _ _(reached_root YaeB entry)Fields)as(copy&lastCopy&Path&At&Slots&BodyCopy).
destruct(Ykq _ _ _ _ _ Path _ _ BodyCopy)as(end_&End&Data);rewrite Fields in End;injection End as<-.
assert(Mc:Ya copy(strlit "m")m)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact M).
destruct(YapL s u parent m gas bank Args)as(_&_&_&_&tr&st&dis&_&_&Dis).
assert(Dc:Ya copy(strlit "disable_pre")dis)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Dis).
assert(CopyG:globals z=globals lastCopy)by exact(f_equal(@globals 64 _)Data).
assert(CopyM:memory z=memory lastCopy)by exact(f_equal(@memory 64 _)Data).
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C).
assert(Gc:FLOOKUP(globals copy)(strlit "ev")=Some(ValWord ev)).
{ rewrite<-Ev,<-EndEv;change(FLOOKUP(globals copy)(strlit "ev")=FLOOKUP(globals z)(strlit "ev"));rewrite CopyG.
symmetry;exact(YazZ(strlit "ev")Yd3t eq_refl copy lastCopy _(YN _ _ Ce _ _ At)BodyCopy). }
destruct(Yd3w copy lastCopy m ev dis ret Mc Dc Gc ltac:(intros off O j J Eq;apply(f_equal w2n)in Eq;assert(j<=168)by(cbn in J;intuition lia);rewrite !Yq in Eq by(pose proof(w2n_lt sp);lia);lia)BodyCopy)as(Ret&First&Second).
assert(Dom:memaddrs s m).
{ destruct(Yc4 _ _ _ _ _ _ Fields)as(a&Put&_).
destruct(Yvb _ _ _ _ Put)as(x&X).
destruct(YTk _ _ _ X)as([n] & ->).
destruct(YbT _ _ _ _ _ _(Ybj entry _ _(n2w 0)M)X Put)as(Valid&_).
rewrite(proj1 WORD_ADD_0)in Valid;change(memaddrs u m)in Valid;rewrite(proj1(evaluate_invariants _ _ _ _ New))in Valid;exact Valid. }
exists m;split;[exact Ret|split;[exact Dom|split;[exact Low|split;[exact Room|]]]].
split.
- rewrite<-(Parent 168 ltac:(lia));change(Yl z m 152=Yl z ev 168);unfold Yl;rewrite CopyM;exact First.
- rewrite<-(Parent 176 ltac:(lia));change(Yl z m 160=Yl z ev 176);unfold Yl;rewrite CopyM;exact Second.
Qed.
End Qvh.
Module QHb.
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
Import QT.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QsU QJ Qlk Qtj QaM QcZ.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=Qtj.Ypy Ybn.
Example child_binding_cut:prefix_target child_msg_mark[] (snd YxW)=Some child_msg_site.
Proof. reflexivity. Qed.
Import Qt9.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
End QHb.
Module Qab4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QIY Q3Q Qco Qjj QQ QaM QJ Qab Qap QbP QG Qac QaQ Qbv Qah Qs5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition access_publication_mark(p:prog 64):=match p with|Seq(Store a _)_=>match YAp(strlit "e")a with Some n=>n=?168|None=>false end|_=>false end.
Example frame_new_publication_path:prefix_target access_publication_mark[strlit "msg"](Yh guestFn_frame_new)=Some YczZ.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QIY Q3Q Qco Qjj QQ QaM QJ Qab Qap QbP QG Qac QaQ Qbv Qah Qs5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import QIx Qax Qa1 Qaa Qap QkO Qar QmZ QbX Qa7 Qa9v Qaf QcS QdR QbP Qc8.
Local Transparent Yi.
Import QaZt Qco QIx QHM.
Theorem Yd3y input ctxt s0 k s t msg ret hp fp sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_new)s ->Ya s(strlit "msg")msg ->YaH s hp fp sp ->YbD hp fp sp ->w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->w2n(load_table(memory s)msg 120)+63<dimword 64 -> (forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->exists child,ret=ValWord child/\Yczo s msg t child/\YTv t child 168 264/\YTv t child 176 272.
Proof.
intros D start At Msg Pointers Arenas Older Room Run FitCode Tables.
pose proof Pointers as(_&Fp&Sp);pose proof Arenas as(_&_&Floor&Order&Upper&_).
destruct(Yd05 input ctxt s0 k s t msg ret D At Msg Run)as(u&e&Site&R&_&_&Suffix&Publish).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=Yi)by exact(YN _ _ C _ _ At).
destruct(YaMX s t fp sp ret Cs Fp Sp Floor Order Upper Run)as(child&R' & (Low&Fit&_) &Gap);rewrite R in R';injection R' as<-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(Ye8 input ctxt s0 k _ _ s(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
assert(Old:w2n msg+176<=w2n fp)by lia.
pose proof(Yd03 s t msg fp sp _ _ _ ret(path_mapped _ _ _ _ Map At) (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Arenas))))Empty Msg Fp Sp Order(or_introl Old)Room(Ybx s msg 120)FitCode(Ybx s msg 40)(Ybx s msg 48)Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate||reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n(msg+n2w i)%w<w2n e)by(intros i I;rewrite Yq by lia;lia).
assert(Stable:forall i,i<=160 ->load_table(memory u)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;rewrite<-(Suffix _(Yd06 e(msg+n2w i)%w ltac:(lia) (or_introl(MsgAbove i I)))).
rewrite Preserved by(rewrite Yq by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->Yczm e(msg+n2w i)%w/\Yczm e(load_table(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply Yd06;try lia.
- left;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite Yq by(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_&Handles&Pair);split;[unfold Yczo in*;destruct Handles as(A&B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
Theorem Yd3z input ctxt s0 k s t msg kind ret hp fp sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->YaH s hp fp sp ->YbD hp fp sp ->w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->w2n(load_table(memory s)msg 120)+63<dimword 64 -> (forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ Yczo s msg t child/\YTv t child 168 264/\YTv t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(Ye8 input ctxt s0 k _ _ _(strlit "ev")D Site ltac:(cbn;auto))as(parent&Ev).
assert(Prev:Yrz s)by exact(Ye8 input ctxt s0 k _ _ _(strlit "cur_cont")D Site ltac:(cbn;auto)).
destruct(YaXU s t parent kind msg ret Ev Prev Kind Msg Run)as(active&record&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
assert(Tick:=Y2h _ _ _ _ _ _ _ _ Body).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Look&New&Tail& ->).
assert(Arg:vs=[ValWord msg])by(cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity).
subst vs.
assert(NewSite:reached QG.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists[ValWord msg];split;[exact Args|split;[exact Look|cbn[set_var set_locals clock]in*;lia]]. }
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(Yd3y input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)as(e& -> &Handles&A&B).
destruct(YbQH entry u _ Ms New)as(e' & [= <-] &Arena&Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:Ya v(strlit "child")e)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=Y2k _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:YZ v)by exact(YbRR entry u _ Ms(ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered))))New Logic.I).
assert(Pv:Yrz v)by exact(YaXS _ entry u _ Prev New).
assert(P:Ya v(strlit "parent")parent/\Ya v(strlit "kind")kind/\Ya v(strlit "msg")msg)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P&K&M).
destruct(Yd08 v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec&Cur&Gap&Keep).
destruct(YbRS v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' &Cur' &Floor);rewrite Cur in Cur';injection Cur' as<-.
destruct Handles as(Addr&Stor).
change(load_table(memory v)e 168=load_table(memory s)msg 152)in Addr.
change(load_table(memory v)e 176=load_table(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(Yd09 v z e rec _ 168 264(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_introl eq_refl))Addr A Dom Keep)as(Addr' &A').
destruct(Yd09 v z e rec _ 176 272(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_intror eq_refl))Stor B Dom Keep)as(Stor' &B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.
End Qab4.
Module QJY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QIY Q3Q QaM QJ Qab Qap QaQ Qs5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition access_publication_mark(p:prog 64):=match p with|Seq(Store a _)_=>match YAp(strlit "e")a with Some n=>n=?168|None=>false end|_=>false end.
Example frame_new_publication_path:prefix_target access_publication_mark[strlit "msg"](Yh guestFn_frame_new)=Some YczZ.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QIY Q3Q QaM QJ Qab Qap QaQ Qs5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import QIx Qap QkO QmZ QbX Qa7.
Local Transparent Yi.
Import QIx Qab4.
End QJY.
Module Qbk.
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
Import QT.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intro R;induction R;[reflexivity|];rewrite<-IHR;destruct H;try reflexivity;match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
End Qbk.
Module Qio.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qaz Qat QfS Qa0 QdY Qa9 Qau.
Import alignment.
Import Qc2 QbO QbE Qcx Qdq.
Import alignment.
Import Qbe.
Lemma active_key_region bs pl rows n bo arr tx log builder:YdP(YbE bs pl rows n log bo arr builder tx)tx(YE bs)64.
Proof. left;right;right;right;left;left;left;split;reflexivity. Qed.
Lemma Y9m {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:let buf:=YE bs in Ya6 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->Ya6 t bs pl rows n bo arr tx log builder.
Proof.
intros buf(hp&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Lo End Gl Dom Byte W.
exists hp,old,fresh;split;[unfold Yn;rewrite Gl;exact Ptr|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L E];apply W;left;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L E];apply W;right;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact Unique|split;[|exact Bounds]].
apply(YyO s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away buf 64 b len(active_key_region bs pl rows n bo arr tx log builder)Sg).
unfold YU in Away;apply W;lia.
Qed.
End Qio.
Module Qwo.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import Qc2 QbO QbE Qcx QkW Qrz.
Lemma Yd40 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ya6 t bs pl rows n bo arr tx log builder/\ forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M G Low High Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en bs(record_offset row)=Word(Yo item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Ycz8 en fin bs pl rows n bo arr tx log builder true row(Yo item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+20<=dimword 64);lia) (Yzg bs pl rows n log bo arr builder tx addr 20 Low High Fit)Body)as(Done&Words).
split;[change(Ya6(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qwo.
Module Qab5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qbi Qat QfS Qa9.
Import alignment.
Import QbE QaNE Qv1 Q9T Qat Qa9 Qdw Qhl.
Lemma Yd41 {F}(s:state 64 F)hp r:Yn s hp ->w2n hp<=w2n Yy ->YaB s hp r ->YcQN s(Yo r).
Proof.
intros H Hi R;destruct R as(Base&Width&Str&Shape).
pose proof(proj2(Yh1 _ _ _ _ _ _ Shape Base Str(Yo r)88 ltac:(left;auto)))as Fit.
destruct Shape as(Min&Ak&An&Ao&End& [(Lay&Head&Nil)|(pos&next&Ready&Range&Count)]).
- exists hp,hp,(Yaw r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|left]]]]].
eexists _,_,_,_;split;[exact Lay|split;[exact Head|split;[exact Nil|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n False;contradiction.
- exists hp,hp,(Yaw r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|right]]]]].
eexists _,_,_,_,pos,next;exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End))))))).
Qed.
Lemma Yd42 {F}(s t:state 64 F)tab key value rv:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YcQN s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M T K V(hp&limit&size&stride&H&Fit&Floor&Hi&W&Shape)E a High.
destruct Shape as[(ks&ns&ord&half&Lay&Head&Empty&Min&_&_&_&End&_)|(ks&ns&ord&half&pos&next&R&Range&Count&Min&_)].
- apply(YbdC s t tab(n2w 1)size stride ks ns ord(n2w 0)(2*half)_ rv M T V Empty Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay E);right;lia.
- exact(YcQM s t tab hp ks ns ord pos size stride(2*half)next _ key rv R(proj1 Range)(proj2 Range)ltac:(lia)ltac:(lia)H ltac:(lia)Hi M T V K W E a High).
Qed.
Lemma Yd43 {F}(s:state 64 F)bs tx msg fence first owns o row tab:YaV s bs tx msg fence first owns ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->YcQN s tab.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)In Slot.
assert(Sel:exists item,List.In item((old++fresh)++warm) /\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in In;cbn[owner_record].
- destruct(Ybv _ _ _ _ _ Block In)as(pre&item&post& -> &B);exists item;split;[apply in_or_app;left;apply in_or_app;left;apply in_elt|exact B].
- destruct(Ybv _ _ _ _ _ Tx In)as(pre&item&post& -> &B);exists item;split;[apply in_or_app;left;apply in_or_app;right;apply in_elt|exact B].
- destruct(Ybv _ _ _ _ _ Warm In)as(pre&item&post& -> &B);exists item;split;[apply in_or_app;right;apply in_elt|exact B]. }
destruct Sel as(item&I& ((_&Field) &_));rewrite Slot in Field;injection Field as ->.
exact(Yd41 s hp item H Limit(proj1(proj1 Group item I))).
Qed.
End Qab5.
Module QR2.
Import Qrz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qad.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import QeO QaD Qhl QbE Qdw Qab5.
Definition YJQ(owns:word 64->N->Prop)(a:word 64):=(exists b len,owns b len/\YD b len a) \/w2n Yy<=w2n a.
Lemma Yd44 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)row key name:mapped s ->YaV s bs tx msg fence first owns ->List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a) ->evaluate(Yep(record_offset row)name,s)=(None,t) ->YaV t bs tx msg fence first owns/\ forall a,YJQ owns a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Query Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t(record_offset row)name tx(Yo item)key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(Yd3j en fin bs tx msg fence first owns transaction_fields row(Yo item)key(n2w 1)rv ltac:(apply Cover;left;left;left;auto)ltac:(apply Cover;left;right;auto)ltac:(apply Cover;right;auto)Ge Member Se Me T K V Fit Query Body)as(Done&Words).
pose proof(Yd43 en bs tx msg fence first owns transaction_fields row(Yo item)Ge Member Se)as Live.
pose proof(Yd42 en fin(Yo item)key(n2w 1)rv Me T K V Live Body)as High.
split;[change(YaV(Yj t)bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;destruct Obs as[(b&len&O&C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma Yd45 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)row key name:mapped s ->YaV s bs tx msg fence first owns ->List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a) ->evaluate(Yep(record_offset row)name,s)=(None,t) ->YaV t bs tx msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Q R;destruct(Yd44 s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G Member Key Fit Q R)as(Keep&Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.
Lemma Yd46 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)addr ret:mapped s ->YaV s bs tx msg fence first owns ->w2n addr+20<=dimword 64 -> (forall a,YcI addr 20 a ->exists b len,owns b len/\YD b len a) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\ forall a,YJQ owns a ->memory t a=memory s a.
Proof.
intros M G Fit Query Addr Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yl en bs(record_offset row)=Word(Yo item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(Yd3j en fin bs tx msg fence first owns block_fields row(Yo item)addr(n2w 1)rv ltac:(apply Cover;left;left;left;auto)ltac:(apply Cover;left;right;auto)ltac:(apply Cover;right;auto)Ge Member Se Me T K V Fit Query Body)as(Done&Words).
pose proof(Yd43 en bs tx msg fence first owns block_fields row(Yo item)Ge Member Se)as Live.
pose proof(Yd42 en fin(Yo item)addr(n2w 1)rv Me T K V Live Body)as High.
split;[change(YaV(Yj t)bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;destruct Obs as[(b&len&O&C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma Yd47 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)addr ret:mapped s ->YaV s bs tx msg fence first owns ->w2n addr+20<=dimword 64 -> (forall a,YcI addr 20 a ->exists b len,owns b len/\YD b len a) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M G Fit Q Key R;destruct(Yd46 s t bs pl rows n bo arr tx log builder msg fence first owns Cover addr ret M G Fit Q Key R)as(Keep&Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.
End QR2.
Module Qab6.
Import Qau Qdq Qbm.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qbi Qat QfS QbV Qa0 QdY Qeg Qa9.
Lemma tx_row_compatible r:List.In r tx_rows ->YP3 r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YP3,YlI;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import Qc2 QbE Qb3 Qbi QaD Qdw.
Lemma Yd48 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)hp stop buf size protected len:YaV s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->owns protected len ->w2n protected<=w2n buf ->w2n buf+size<=w2n protected+len ->YU buf size bs 80 ->YU buf size tx 72 ->YU buf size msg 176 -> (forall a,88<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+size<=w2n a) ->memory t a=memory s a) ->YaV t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Owned Begin End Ab At Am Keep.
assert(BsLo:88<=w2n bs)by(exact(proj1(Bounds bs 80(Cover _ _(or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
unfold YU in Ab,At,Am.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b l O;specialize(Bounds b l O);lia]].
apply(YyO s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len0 a I Seg[Low E].
destruct(proj1 Gr r I)as(Ready&Apart);pose proof(Ydw s hp r b len0 Ready Seg)as(Slo&Shi).
specialize(Apart protected len b len0 Owned Seg);unfold YU in Apart.
destruct Ready as(Rlo&_);unfold sourceBase in Rlo;apply Keep;lia.
Qed.
End Qab6.
Module Qba.
Import Qbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaj QhI QbY Qab Qaz Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import QeO Qio Qaz.
Import alignment.
Import QaD QR2 Qab6 QDS.
Definition Yaj(bs tx:word 64):=w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n tx.
Import Qdw.
Lemma Yd49 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):let buf:=YE bs in YaV s bs tx msg fence first owns ->Yaj bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->YaV t bs tx msg fence first owns.
Proof.
intros buf G(Lo&High)Gl Dom Byte W;pose proof G as(hp&old&fresh&warm&H&Al&Hi&Bf&Tf&Mf&_).
assert(Ht:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
change(w2n bs+80<=w2n buf)in Lo;change(w2n buf+64<=w2n tx)in High.
refine(Yd48 s t bs pl rows n bo arr tx log builder msg fence first owns Cover hp hp buf 52 buf 64 G H Ht Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _(N.le_refl _)_ _ _ _ _).
- apply Cover;left;apply active_key_region.
- lia.
- right;exact Lo.
- left;lia.
- left;lia.
- intros a _ _;exact(W a).
Qed.
Lemma Yd4A {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):YaV s bs tx msg fence first owns ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YaV t bs tx msg fence first owns.
Proof.
intros G Data Dom Byte;pose proof G as(hp&old&fresh&warm&H&Al&Hi&_).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(YJ2 s t bs tx msg fence first owns hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact H.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Lemma Yd4B {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):mapped s ->YaV s bs tx msg fence first owns ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->YaV t bs tx msg fence first owns/\forall a,YJQ owns a ->memory t a=memory s a.
Proof.
intros M G addr Fit Key Run;set(row:=Build_record_table 40 52 56 8).
refine(Yd44 s t bs pl rows n bo arr tx log builder msg fence first owns Cover row addr "k" M G ltac:(unfold row,tx_rows;cbn[List.In];tauto)Key ltac:(change(w2n addr+52<=dimword 64);lia)_ Run).
intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold YD;rewrite(YoW addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
End Qba.
Module Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qbf Qaj Qdx QbK Qbk Qaq Qac Qaf.
Definition YFY allow f:=arithmetic_reader 5 f||allow f.
Definition Yeo allow:=Yfm(arithmetic_read_only(arithmetic_reader 5))(YFY allow).
Local Opaque arithmetic_reader arithmetic_read_only Yfm Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YcR root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YvW p:Yeo allow p=true ->Yez root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YI q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:Yez root start Lift p).
{ refine(YAr root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(Same x t);[exact(YdJ _(Yb3 5)q Pass x t r(YN _ _(proj1 mapped_start)_ _ At)E)|exact L].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(Yb3 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qgu.
Module QQ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qbf Qaj Qdx QbK Qbk Qaq Qac Qgu.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Hypothesis Yd4C:forall p,leaf p=true ->Yez root start P p.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YcR root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma Yd4D p:Yfm leaf(YFY allow)p=true ->Yez root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YI q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:Yez root start Lift p).
{ refine(YAr root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;split;[exact(Yd4C q Pass x r t At Px E Flow)|].
destruct(Run q x r t At E)as(D&B);auto.
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(Yb3 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End QQ5.
Module QH4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaM QcZ Q9S QN QT Qdg QaH Qgk QG Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YCo {F}(s:state 64 F):=FLOOKUP(locals s)(strlit "prep_snapshot")=FLOOKUP(globals s)(strlit "journal_n").
Lemma Yd4E {F}(s t:state 64 F)ret:code s=Yi ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->exists caller last,reached preparation s YLZ caller/\Yj caller=Yj s/\YCo caller/\ evaluate(YLZ,caller)=(Some(panSem.Return ret),last) /\ memory t=memory last.
Proof.
intros C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YbAY)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run YbAY YbAc panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s YbAc s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&_&Snap&R&E).
assert(M:memory t=memory last)by(eapply YbSM;[exact Run|exact A|exact L|exact Snap|exact E]).
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAV,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as<- <-|discriminate Snap].
destruct(YbO9 _ _ _ _ _ _ _ _ _ R E)as(loaded&u&_&R1&B&Mu).
destruct(YbO9 _ _ _ _ _ _ _ _ _ R1 B)as(v1&z&_&R2&H&Mz).
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[exact H|congruence]]]].
unfold YCo;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;exact(eq_sym J).
Qed.
Lemma Yd4F {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YLZ,s)=(Some(panSem.Return ret),t) ->exists en failed exn handler,Yj en=Yj s/\ reached YLZ s Ya4 en/\ evaluate(Ya4,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\ Yj handler=Yj failed/\FLOOKUP(locals handler)(strlit "prep_snapshot")=FLOOKUP(locals s)(strlit "prep_snapshot") /\ reached YLZ s Yle handler/\ evaluate(Yle,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YLZ in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya4,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]Ya4 ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;destruct(evaluate(Ya4,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S&V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]].
Qed.
End QH4.
Module Qab7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaM QN QT Qdg QaH Qgk QG Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QH4 Qic QMR.
Lemma Yd4G {F}(s t:state 64 F)ret:code s=Yi ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->exists caller last,reached preparation s YLZ caller/\Yj caller=Yj s/\YCo caller/\FLOOKUP(locals caller)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\ evaluate(YLZ,caller)=(Some(panSem.Return ret),last) /\ Yj t=Yj last.
Proof.
intros C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YbAY)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run YbAY YbAc panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s YbAc s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(YMU _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&_&Snap&R&E&M).
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAV,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as<- <-|discriminate Snap].
destruct(Yd2v _ _ _ _ _ _ _ _ _ R E)as(loaded&u&R1&B&Mu).
destruct(Yd2v _ _ _ _ _ _ _ _ _ R1 B)as(v1&z&R2&H&Mz).
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact H|congruence]]]]].
unfold YCo;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;exact(eq_sym J).
Qed.
Lemma Yd4H {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YLZ,s)=(Some(panSem.Return ret),t) ->exists en failed exn handler,Yj en=Yj s/\ reached YLZ s Ya4 en/\ evaluate(Ya4,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\ Yj handler=Yj failed/\FLOOKUP(locals handler)(strlit "prep_snapshot")=FLOOKUP(locals s)(strlit "prep_snapshot") /\FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\ reached YLZ s Yle handler/\ evaluate(Yle,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YLZ in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya4,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]Ya4 ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;destruct(evaluate(Ya4,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S&V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]]].
Qed.
End Qab7.
Module Qab8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qdx.
Definition Yd4I(p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.
Local Opaque Yi guestAst evaluate.
End Qab8.
Module QYL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa0 Qa9.
Import alignment.
Import QaD.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[YaL]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import Qhl ProtectedGlobal.
End QYL.
Module QZd.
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
Import QT QU QN Qax QBQ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qad QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE QaL QdQ QdH QUG QaB7 Qiy Q6U QaaM.
Theorem Yd4J {F} (s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab free next cap stride ->free<>n2w 0 ->YkV s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YfZ t nodes free 0(n2w 0).
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y1G in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbZA entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz&Changed).
destruct(YbWa entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply YdI in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydd pre tab successor next cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:YdN pre tab keys nodes order pos size stride cap).
{ unfold YdN;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(Y1N pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
exact(Yd17 pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail).
Qed.
End QZd.
Module QY2.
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
Import QT QU QN Qax QBQ QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qad QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE Qe6 QaL QtZ QdQ QdH QUG QaB7 Qiy Q6U QEB QXb QaAw.
Theorem Yd4K {F} (s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab free next cap stride ->free<>n2w 0 ->YkV s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YkV t nodes free 24(n2w(size*8)) /\ memory t(Yf8 order pos)=Word free/\ YfZ t nodes free 16 pos/\ (forall off w,off+8<=88 ->off<>24 ->off<>72 ->Yan s tab off w ->Yan t tab off w) /\ forall a,w2n nodes<=w2n a ->~YY0 nodes free a ->a<>Yf8 order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y1G in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbZA entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz&Changed).
destruct(YbWa entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply YdI in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydd pre tab successor next cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:YdN pre tab keys nodes order pos size stride cap).
{ unfold YdN;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(Y1N pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
destruct(YbX2 pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as(Tag&Entry&Back).
rewrite word_mul_n2w in Tag.
split;[exact Tag|split;[exact Entry|split;[exact Back|split]]].
- intros off w Limit CountOff FreeOff Slot.
destruct(YacQ pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as(_&Frame).
destruct(Post off w Limit FreeOff Slot)as(Dom&Cell).
split;[change(memaddrs fin(tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact Dom|change(Yl fin tab off=Word w);rewrite Frame by assumption;exact Cell].
- intros a Above Out E D A;transitivity(memory pre a);[|exact(Outside a A)].
exact(YbYU pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail a Above Out E D).
Qed.
End QY2.
Module Qab9.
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
Import QN QT QaQ QiF Qef Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qfg QZ Qkk QZ4 QZI Q43.
Import Qnl Qde QDj QwX QaJp QRh.
Lemma Yd4L nodes cap(i j:word 64):w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->i<>j ->Yb6 nodes i(n2w 0)<>Yb6 nodes j(n2w 0).
Proof.
intros Room I J Diff E;apply Diff;apply word_eq_w2n;apply(f_equal w2n)in E.
rewrite(YsI nodes i(n2w 0)cap Room I ltac:(reflexivity)),(YsI nodes j(n2w 0)cap Room J ltac:(reflexivity))in E;lia.
Qed.
Theorem Yd4M {F}(s:state 64 F)tab nodes frontier live slots i cap:Yw2 s tab nodes frontier live slots ->live i ->0<w2n i<w2n frontier ->Yw4 tab nodes cap ->w2n frontier<=cap+1 ->Yw2(set_memory(YZ3(memory s)tab nodes i)s)tab nodes frontier(fun j=>live j/\ j<>i)(i::slots).
Proof.
intros([Domain Head] &Unique&All&Links)Live I Sep Limit.
rewrite Forall_forall in All.
assert(Header:(tab+n2w 72)%w<>Yb6 nodes i(n2w 0)).
{ apply(YBb tab nodes cap i(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity)). }
assert(H:theWord(memory s(tab+n2w 72)%w)=YrD slots)by(unfold Yl in Head;rewrite Head;reflexivity).
assert(Fresh:~List.In i slots)by(intro In;exact(proj2(All i In)Live)).
split;[split;[exact Domain|unfold Yl,YZ3,YTi;cbn[set_memory memory YrD hd];unfold combin.UPDATE;destruct(decide _);congruence]|].
split;[now constructor|split].
- constructor;[split;[exact I|tauto]|rewrite Forall_forall;intros j In;destruct(All j In);split;tauto].
- split.
+unfold YfZ,YZ3,YTi;cbn[set_memory memory];unfold combin.UPDATE;repeat destruct(decide _);congruence.
+apply(YcUP s _ nodes slots Links);intros j J.
destruct(All j J)as(B&Dead);assert(D:j<>i)by(intro E;subst j;contradiction).
assert(Header2:(tab+n2w 72)%w<>Yb6 nodes j(n2w 0)).
{ apply(YBb tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity)). }
destruct Sep as(_&Room&_);pose proof(Yd4L nodes cap j i Room ltac:(lia)ltac:(lia)D)as Apart.
cbn[set_memory memory];unfold YZ3,YTi;unfold combin.UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qab9.
Module QYo.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qfg QZ Qkk QZ4 QZI Q43.
Import Qnl Qde QDj QwX QaJp QaJo QRh Qab9 Qa7.
Lemma Yd4N {F}(s:state 64 F)tab nodes frontier live slots a v:Yw2 s tab nodes frontier live slots ->(tab+n2w 72)%w<>a -> (forall j,List.In j slots ->Yb6 nodes j(n2w 0)<>a) ->Yw2(set_memory(YTi(memory s)a v)s)tab nodes frontier live slots.
Proof.
intros([D H] &U&Safe&Links)Head Cells;split;[split;[exact D|unfold Yl,YTi,combin.UPDATE in*;cbn[set_memory memory];destruct(decide _);congruence]|].
split;[exact U|split;[exact Safe|apply(YcUP s _ nodes slots Links)]].
intros j J;specialize(Cells j J);cbn[set_memory memory];unfold YTi,combin.UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yd4O nodes cap(i j:word 64)off:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->off=8 \/off=16 ->Yb6 nodes i(n2w 0)<>Yb6 nodes j(n2w off).
Proof.
intros Safe I J[->| ->]E;apply(f_equal w2n)in E;rewrite(YsI nodes i(n2w 0)cap Safe I ltac:(reflexivity))in E.
- rewrite(YsI nodes j(n2w 8)cap Safe J ltac:(reflexivity))in E;change(w2n nodes+w2n i*32+0=w2n nodes+w2n j*32+8)in E;lia.
- rewrite(YsI nodes j(n2w 16)cap Safe J ltac:(reflexivity))in E;change(w2n nodes+w2n i*32+0=w2n nodes+w2n j*32+16)in E;lia.
Qed.
Theorem Yd4P {F}(s:state 64 F)tab nodes frontier live slots parent grand sibling leaf cap:Yw2 s tab nodes frontier live slots ->Yw4 tab nodes cap ->w2n frontier<=cap+1 ->live parent ->live sibling ->live leaf ->leaf<>parent ->0<w2n parent<w2n frontier ->0<w2n leaf<w2n frontier ->w2n sibling<=cap ->w2n grand<=cap ->Yw2(set_memory(YZ3(YcBq(memory s)tab nodes parent grand sibling)tab nodes leaf)s)tab nodes frontier(fun i=>(live i/\i<>parent) /\i<>leaf)(leaf::parent::slots).
Proof.
intros Pool Sep Next P S L Diff PB LB SB GB.
pose proof Pool as(_&_&Valid&_);rewrite Forall_forall in Valid.
set(m1:=YTi(memory s)(Yb6 nodes sibling(n2w 0))grand).
set(s1:=set_memory m1 s).
assert(A:Yw2 s1 tab nodes frontier live slots).
{ apply(Yd4N s tab nodes frontier live slots _ grand Pool).
- apply(YBb tab nodes cap sibling(n2w 0)72 Sep SB ltac:(reflexivity)ltac:(reflexivity)).
- intros j In;destruct(Valid j In)as(B&Dead).
apply(Yd4L nodes cap j sibling(proj1(proj2 Sep))ltac:(lia)SB);intro Eq;subst j;contradiction. }
set(a:=YcBn m1 tab nodes parent grand).
set(s2:=set_memory(YTi m1 a sibling)s1).
assert(B:Yw2 s2 tab nodes frontier live slots).
{ apply(Yd4N s1 tab nodes frontier live slots a sibling A).
- unfold a,YcBn;destruct(bool_decide(grand=n2w 0));[intro E;apply YdI in E;[lia|reflexivity|reflexivity]|].
destruct(bool_decide _);[exact(YBb tab nodes cap grand(n2w 8)72 Sep GB ltac:(reflexivity)ltac:(reflexivity))|exact(YBb tab nodes cap grand(n2w 16)72 Sep GB ltac:(reflexivity)ltac:(reflexivity))].
- intros j In;pose proof(proj1(Valid j In))as Bound;unfold a,YcBn;destruct(bool_decide(grand=n2w 0)).
+intro E;exact(YBb tab nodes cap j(n2w 0)56 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity)(eq_sym E)).
+destruct(bool_decide _);[exact(Yd4O nodes cap j grand 8(proj1(proj2 Sep))ltac:(lia)GB(or_introl eq_refl))|exact(Yd4O nodes cap j grand 16(proj1(proj2 Sep))ltac:(lia)GB(or_intror eq_refl))]. }
pose proof(Yd4M s2 tab nodes frontier live slots parent cap B P PB Sep Next)as Released.
exact(Yd4M _ tab nodes frontier _(parent::slots)leaf cap Released(conj L Diff)LB Sep Next).
Qed.
End QYo.
Module QZh.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 QZ Qkk QZ4 QZI Q43.
Import Qnl Qde QwX Qab9 Qa7 QYo.
Lemma Yd4Q {F}(s t:state 64 F)tab nodes frontier live slots:memory t=memory s ->memaddrs t=memaddrs s ->Yw2 s tab nodes frontier live slots ->Yw2 t tab nodes frontier live slots.
Proof.
intros Mem Dom([D V] &U&All&Links);split;[split;[rewrite Dom;exact D|unfold Yl in*;rewrite Mem;exact V]|].
split;[exact U|split;[exact All|apply(YcUP s t nodes slots Links);intros;now rewrite Mem]].
Qed.
End QZh.
Module QabA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ Qfg QaP Qf0 QpE QJ QaJo QaJp QaJq QaJr Qe6 QaJw Qbv QaJy QaZh QaK1 QaJv QDj Qm8 Qae QVu QlW Qaa QaZj QaQ QaZu QaZy QaZw Qaa1 QaZx QYo QwX.
Lemma Yd4R m tab leaf cap:let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=YgE m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in Ynf tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(Yf8 order last)))<=cap ->load_table(YXA m tab leaf)tab 72=load_table m tab 72.
Proof.
intros nodes order pos last R P M.
set(moved:=theWord(m(Yf8 order last)))in*.
pose proof(YBb tab nodes cap moved(n2w 16)72(Ycyo _ _ _ _ R)M ltac:(reflexivity)ltac:(lia))as A.
destruct R as(T&N&O).
assert(B:(tab+n2w 72)%w<>Yf8 order pos).
{ intro E;apply(f_equal w2n)in E;rewrite(YPT _ _ _ O P),Yq in E;pose proof(w2n_lt order);lia. }
unfold YXA;fold nodes last;change(theWord(m(Yb6 nodes leaf(n2w 16))))with pos.
unfold load_table at 1;rewrite YzF by frame_offsets;unfold YcC1;fold order moved;unfold YcBz;destruct(bool_decide(pos=last));[reflexivity|rewrite YzF by exact A;rewrite YzF by exact B;reflexivity].
Qed.
Theorem Yd4S {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=YgE m nodes leaf 0 in let sib:=YcBx m nodes leaf p in YE5 s tab nodes order root bytes current cap live tag ->journal_parent_links m nodes root bits live tag ->Yd0L m nodes order current live tag bits ->0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->forall frontier slots,Yw2 s tab nodes frontier live slots ->w2n frontier<=cap+1 -> (forall i,live i ->0<w2n i<w2n frontier) ->Yw2(set_memory(YJ8 m tab leaf)s)tab nodes frontier(YYq live p leaf)(leaf::p::slots).
Proof.
intros m bits p sib Table Links Entries Pos L Leaf Nonroot.
pose proof Table as(R&Cap&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] &Tree&Slots).
pose proof Tree as(Order&RootLive&Idx&Leaves).
assert(N:load_table m tab 40=nodes)by(unfold m,load_table,Yl in*;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order)by(unfold m,load_table,Yl in*;rewrite Ord;reflexivity).
assert(K:load_table m tab 24=current)by(unfold m,load_table,Yl in*;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root)by(unfold m,load_table,Yl in*;rewrite Root;reflexivity).
destruct(Yd0T s nodes root bits live tag leaf Order Links L Nonroot)as(P&IP&Sib&Strict);fold m p sib in P,IP,Sib,Strict.
pose proof Links as LinksCopy;destruct LinksCopy as[NZ RootPar Back Dist Parent].
set(g:=YgE m nodes p 0).
set(ready:=YXA m tab leaf).
destruct(Leaves leaf L Leaf)as(PB&_);change(w2n(YgE m nodes leaf 16)<=cap)in PB.
destruct(Entries _(Ycyk current Pos))as(moved&Cell&ML&MT&MP).
assert(M:w2n(theWord(m(Yf8 order(current-n2w 1)%w)))<=cap)by(rewrite Cell;exact(Idx _ ML)).
assert(Head:load_table ready tab 56=root)by(rewrite<-H;apply(Ycyr _ _ _ cap);rewrite ?N,?O,?K;assumption).
assert(Pr:forall i,w2n i<=cap ->YgE ready nodes i 0=YgE m nodes i 0).
{ intros i I;rewrite<-N;apply(Yd0N _ _ _ cap);rewrite ?N,?O,?K;try assumption;[lia|right;discriminate]. }
assert(Kid:forall i off,live i ->tag i<>bits ->Yd0J off ->YgE ready nodes i off=YgE m nodes i off).
{ intros i off V Internal Lane;rewrite<-N;apply(Yd0O _ _ _ cap current bits live tag);rewrite ?N,?O,?K;first[assumption|reflexivity|apply Idx;assumption]. }
assert(SibReady:YcBx ready nodes leaf p=sib).
{ unfold sib,YcBx;change(theWord(ready(Yb6 nodes p(n2w 8))))with(YgE ready nodes p 8);change(theWord(ready(Yb6 nodes p(n2w 16))))with(YgE ready nodes p 16);rewrite(Kid _ 8 P IP(or_introl eq_refl)),(Kid _ 16 P IP(or_intror eq_refl));reflexivity. }
assert(Grole:g<>n2w 0 ->live g/\tag g<>bits/\(YgE m nodes g 8=p \/YgE m nodes g 16=p)).
{ intro G;apply(Parent p P);intro Eq;unfold g in G;rewrite Eq,RootPar in G;contradiction. }
assert(GB:w2n g<=cap)by(destruct(classical_dec(g=n2w 0))as[->|D];[apply N.le_0_l|exact(Idx _(proj1(Grole D)))]).
assert(Final:YJ8 m tab leaf=YZ3(YcBq ready tab nodes p g sib)tab nodes leaf).
{ lazymatch goal with|- _= ?rhs=>change(YcC4 ready tab(load_table m tab 40)leaf=rhs)end;rewrite N;unfold YcC4;rewrite Head.
destruct(bool_decide(leaf=root))eqn:E;[apply bool_decide_spec in E;contradiction|].
unfold YcBu;fold(YgE ready nodes leaf 0);rewrite(Pr leaf(Idx _ L));fold p;fold(YgE ready nodes p 0);rewrite(Pr p(Idx _ P));fold g.
lazymatch goal with|- _= ?rhs=>change(YZ3(YcBq ready tab nodes p g(YcBx ready nodes leaf p))tab nodes leaf=rhs)end;rewrite SibReady;reflexivity. }
intros frontier slots Pool Max Bound.
assert(Prepared:Yw2(set_memory ready s)tab nodes frontier live slots).
{ destruct Pool as([Domain Val] &Unique&All&PoolLinks);split.
- split;[exact Domain|change(ready(tab+n2w 72)%w=Word(YrD slots))].
rewrite(loaded_word ready(tab+n2w 72)%w);f_equal;change(load_table ready tab 72=YrD slots).
unfold ready;rewrite(Yd4R m tab leaf cap);[unfold load_table,Yl in*;unfold m;rewrite Val;reflexivity| | |];rewrite ?N,?O,?K;assumption.
- split;[exact Unique|split;[exact All|apply(YcUP s(set_memory ready s)nodes slots PoolLinks)]].
intros i In;rewrite Forall_forall in All;pose proof(proj1(All i In))as Range.
change(ready(Yb6 nodes i(n2w 0))=m(Yb6 nodes i(n2w 0))).
rewrite(loaded_word ready _),(loaded_word m _);f_equal;apply Pr;lia. }
rewrite Final.
assert(Ne:leaf<>p)by(intro Eq;apply IP;rewrite<-Eq;exact Leaf).
pose proof(Yd4P(set_memory ready s)tab nodes frontier live slots p g sib leaf cap Prepared(Ycyo _ _ _ _ R)Max P(proj1 Sib)L Ne(Bound _ P)(Bound _ L)(Idx _(proj1 Sib))GB)as Out.
destruct Out as(Header&U&Good&Q);split;[exact Header|split;[exact U|split;[|exact Q]]].
eapply Forall_impl;[|exact Good];intros i[B Dead];split;[exact B|unfold YYq;tauto].
Qed.
End QabA.
Module QabB.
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
Import QiF QN QT Qa7 QaZ Qap Qbe QgI QdH Qab QaBh QnW QlA QaBo Q8B.
Section Paths.
Context(old new:word 64->N->word 64)(tag:word 64->word 64)(bits:word 64)(survives:word 64->Prop).
Hypothesis edge:forall i(side:bool),survives i ->tag i<>bits ->let off:=if side then 16 else 8 in survives(new i off) /\child_path old tag bits(old i off)(new i off).
Lemma Yd4T a b c:child_path old tag bits a b ->child_path old tag bits b c ->child_path old tag bits a c.
Proof. intros Left Right;induction Left;[exact Right|eapply below_child;eauto]. Qed.
Lemma Yd4U a b:child_path new tag bits a b ->survives a ->survives b/\child_path old tag bits a b.
Proof.
intro Path;induction Path as[i|i side c leaf Internal Next Tail IH];intro At;[split;[exact At|constructor]|].
destruct(edge i side At Internal)as(C&Via);cbn zeta in C,Via;rewrite Next in C,Via;destruct(IH C)as(End&More).
split;[exact End|eapply below_child;[exact Internal|reflexivity|eapply Yd4T;[exact Via|exact More]]].
Qed.
End Paths.
Theorem Yd4V {F}(s t:state 64 F)nodes bits(live survives:word 64->Prop)tag stored: (forall i,survives i ->live i) -> (forall i(side:bool),survives i ->tag i<>bits ->let off:=if side then 16 else 8 in survives(Ylv t nodes i off) /\below s nodes tag bits(Ylv s nodes i off)(Ylv t nodes i off)) -> (forall i q,survives i ->tag i=bits ->w2n q<w2n bits ->Ydj t(stored i)q=Ydj s(stored i)q) -> (forall i,live i ->w2n(tag i)<=w2n bits) ->YNi s nodes live tag stored bits ->YSk s nodes live tag stored bits ->YNi t nodes survives tag stored bits/\YSk t nodes survives tag stored bits.
Proof.
intros Sub Edge Keys Bound Partition Prefix.
set(expand:=Yd4U(Ylv s nodes)(Ylv t nodes)tag bits survives Edge).
split.
- intros i side leaf At Int Leaf Path;destruct(Edge i side At Int)as(C&Via);destruct(expand _ _ Path C)as(L&Tail).
assert(Q:w2n(tag i)<w2n bits)by(pose proof(Bound i(Sub i At));assert(w2n(tag i)<>w2n bits)by(intro E;apply Int;rewrite<-(n2w_w2n(tag i)),<-(n2w_w2n bits),E;reflexivity);lia).
rewrite(Keys leaf _ L Leaf Q);apply(Partition i side leaf(Sub i At)Int Leaf).
exact(Yd4T _ _ _ _ _ _ Via Tail).
- intros i x y At X Y A B q Q;destruct(expand _ _ A At)as(L&P);destruct(expand _ _ B At)as(R&T).
assert(Small:w2n q<w2n bits)by(pose proof(Bound i(Sub i At));lia).
rewrite(Keys x _ L X Small),(Keys y _ R Y Small);exact(Prefix i x y(Sub i At)X Y P T q Q).
Qed.
End QabB.
Module QabC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH.
Import asm.
Import QmZ QaP Qf0 QpE QJ QlA QaJr QaJy QaK1 QaQ QaZu QaZw Qaa1 QQM QabB Q8B QaBo QnW Qaa5 Q1I.
Theorem Yd4W {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf stored:let bits:=(bytes*n2w 8)%w in let m:=memory s in let after:=set_memory(YJ8 m tab leaf)s in let p:=YgE m nodes leaf 0 in let new:=YYq live p leaf in YzU s tab nodes order root bytes current cap live tag ->0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root -> (forall i q,new i ->tag i=bits ->w2n q<w2n bits ->Ydj after(stored i)q=Ydj s(stored i)q) ->YNi s nodes live tag stored bits ->YSk s nodes live tag stored bits ->YNi after nodes new tag stored bits/\YSk after nodes new tag stored bits.
Proof.
intros bits m after p new Linked Pos L Tag Ne Keys.
pose proof Linked as(T&Links&Entries);pose proof T as(_&_&_&_&_&_&_& (Ord&_) &_).
pose proof(Yd0m s tab nodes order root bytes current cap live tag leaf Linked Pos L Tag Ne)as((_&_&_&_&_&_&_& (Ord' &_) &_) &_).
pose proof(Yd0e s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag Ne)as(_&_&_&Children).
set(sib:=YcBx m nodes leaf p);fold m bits after p new sib in Children,Ord'.
destruct(Yd0T s nodes root bits live tag leaf Ord Links L Ne)as(P&Internal&Surv&_);fold m p sib in P,Internal,Surv.
apply(Yd4V s after nodes bits live new tag stored);[intros i H;exact(proj1 H)| |exact Keys|intros i H;exact(proj1(proj2(Ord i H)))].
intros i side I Br;set(off:=if side then 16 else 8).
assert(Off:Yd0J off)by(destruct side;[right|left];reflexivity).
assert(N:Ylv after nodes i off=Yd0B p sib(Ylv s nodes i off))by(exact(Children i off I Br Off)).
split.
- destruct(proj2(proj2(Ord' i I))Br)as(l&h&LL&HH&VL&VH&_).
destruct side;unfold off;[rewrite(link_value _ _ _ _ _(proj1 HH));exact VH|rewrite(link_value _ _ _ _ _(proj1 LL));exact VL].
- rewrite N;unfold Yd0B;destruct(bool_decide(Ylv s nodes i off=p))eqn:E;[|apply below_self].
apply bool_decide_spec in E;rewrite E;unfold sib,YcBx.
destruct(bool_decide _);[apply(below_child _ _ _ p true _ _ Internal eq_refl)|apply(below_child _ _ _ p false _ _ Internal eq_refl)];apply below_self.
Qed.
End QabC.
Module QabD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH.
Import asm.
Import QmZ Qfg QaP Qf0 QpE QJ QaJy Qm8 Qae QlW Qaa QaQ Q1b Qa9 Qat Qau QdQ QcH Qp4 QnW QnD QlV.
Import alignment.
Lemma Yd4X tab keys ns ord cap stride a:Ynf tab ns ord cap ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n ns ->YD keys((cap+1)*stride)a ->~Ycyx tab ns ord cap a.
Proof.
intros(Floor&NR&OR)KF KN(L&H) [(off&Off&Eq)|[(i&off&B&Off&Eq)|(i&B&Eq)]];apply(f_equal w2n)in Eq.
- destruct Off as[->|[->| ->]];rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia.
- assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(YsI ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)B ltac:(lia)),Of in Eq;lia.
- rewrite(YPT ord i cap OR B)in Eq;lia.
Qed.
Theorem Yd4Y {F}(s:state 64 F)tab ks ns ord root size pos stride lanes cap live tag leaf i q:let capbits:=n2w(size*8):word 64 in let addr:=QnD.slot_address ks i stride in YE5 s tab ns ord root(n2w size)pos cap live tag ->YdN s tab ks ns ord pos size stride cap ->aligned 3 ks ->stride=8*lanes ->0<w2n pos ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->w2n i<=cap ->w2n q<w2n capbits ->Ydj(set_memory(YJ8(memory s)tab leaf)s)addr q=Ydj s addr q.
Proof.
intros bits addr T Layout Ak Step Pos L Tag I Q.
destruct Layout as(R&KF&KN&Pc&Small&_).
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(Ybme ks i size stride lanes cap Ak Step Small I Fit)as(_&Cells).
assert(A:addr=(ks+i*n2w stride)%w).
{ unfold addr,QnD.slot_address,byte_offset;rewrite<-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Q;rewrite w2n_n2w in Q;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
assert(Same:forall a,YcI addr size a ->YJ8(memory s)tab leaf a=memory s a).
{ intros a K;apply(Ycz1 s tab ns ord root(n2w size)pos cap live tag leaf(Yjx a(memory s a))T L Tag Pos);[|reflexivity].
intros x Eq Z;change(x=a)in Eq;subst x;eapply(Yd4X tab ks ns ord cap stride a R KF KN);[apply Cells;now rewrite<-A|exact Z]. }
unfold Ydj,Yio,mem_load_byte;cbn[memory be memaddrs set_memory];rewrite Same;[reflexivity|exists(w2n q/8);auto].
Qed.
End QabD.
Module QND.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ QaP Qf0 QpE QJ QaL Qbv QaJy QaK1 QaQ Qa9 Qat QdQ QZ QnD QaBo.
Import alignment.
Import Q8B QabA QabC QabD Q1I QwX Qaa6 Qaa1 QaZu QeE.
Definition YsP {F}(s:state 64 F)r pos next live tag slots root:=let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in YdN s tab ks ns ord pos size stride cap/\Ydd s tab(YrD slots)next cap stride/\ Yw2 s tab ns next live slots/\YuK pos next slots/\0<w2n next<=cap/\(forall i,live i ->0<w2n i<w2n next) /\ YzU s tab ns ord root(n2w size)pos cap live tag/\ YNi s ns live tag(fun i=>QnD.slot_address ks i stride)(n2w(size*8)) /\ YSk s ns live tag(fun i=>QnD.slot_address ks i stride)(n2w(size*8)).
Theorem Yd4Z {F}(s:state 64 F)r pos next live tag slots root leaf:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let after:=set_memory(YJ8(memory s)tab leaf)s in let p:=YgE(memory s)ns leaf 0 in aligned 3(array_keys a) ->1<w2n pos ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->leaf<>root ->YsP s r pos next live tag slots root ->YsP after r(pos-n2w 1)%w next(YYq live p leaf)tag(leaf::p::slots)(load_table(memory after)tab 56).
Proof.
intros a ns tab size after p Ak Count L Tag Ne(Layout&Head&Pool&Bal&Nx&Bound&Linked&Part&Pref).
set(ks:=array_keys a);set(ord:=array_order a);set(cap:=Yde a);set(stride:=table_stride r).
change(YdN s tab ks ns ord pos size stride cap)in Layout.
pose proof Layout as(R&KF&KN&C&Width&Len&Str&Keys&Nodes&OldCount&Ord).
pose proof Linked as(Index&Parents&Entries).
assert(Pos:0<w2n pos)by lia.
pose proof(Yd0m s tab ns ord root(n2w size)pos cap live tag leaf Linked Pos L Tag Ne)as Tree.
pose proof(Yd4S s tab ns ord root(n2w size)pos cap live tag leaf Index Parents Entries Pos L Tag Ne next slots Pool ltac:(change(w2n next<=cap+1);change(0<w2n next<=cap)in Nx;lia)Bound)as Free.
fold p after in Free,Tree.
assert(Pred:w2n(pos-n2w 1)%w=w2n pos-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n pos);lia);reflexivity).
assert(Keep:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yan s tab off v ->Yan after tab off v).
{ intros off v O A B D[Dom Word];split;[exact Dom|unfold Yl;change(YJ8(memory s)tab leaf(tab+n2w off)%w=panSem.Word v);rewrite(Yd0h s tab ns ord root(n2w size)pos cap live tag leaf off Index L Tag Pos O A B D);exact Word]. }
assert(Cnt:Yan after tab 24(pos-n2w 1)%w)by(exact(proj1(proj2(proj2(proj2(proj1 Tree)))))).
split.
- change(YdN after tab ks ns ord(pos-n2w 1)%w size stride cap).
unfold YdN;repeat first[assumption|solve[lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
- split.
+intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];first[exact(proj1 Free)|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply Head;auto 8]].
+split;[exact Free|split].
*unfold YuK in Bal|-*;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;rewrite Pred.
assert(E':(w2n pos-1=?0)=false)by(apply N.eqb_neq;lia);rewrite E';change(w2n next=2*(w2n pos-1)+N.of_nat(S(S(length slots))));rewrite !Nat2N.inj_succ;lia.
*split;[exact Nx|split;[intros i V;exact(Bound i(proj1 V))|split;[exact Tree|]]].
set(stored:=fun i=>QnD.slot_address ks i stride)in*.
change(YNi s ns live tag stored(n2w(size*8)))in Part.
change(YSk s ns live tag stored(n2w(size*8)))in Pref.
change(YNi after ns(YYq live p leaf)tag stored(n2w(size*8)) /\YSk after ns(YYq live p leaf)tag stored(n2w(size*8))).
replace(n2w(size*8):word 64)with((n2w size*n2w 8)%w:word 64)in Part,Pref|-*by(apply word_mul_n2w).
apply(Yd4W s tab ns ord root(n2w size)pos cap live tag leaf stored Linked Pos L Tag Ne);[|exact Part|exact Pref].
intros i q V _ Short;apply(Yd4Y s tab ks ns ord root size pos stride(table_lanes r)cap live tag leaf i q Index Layout Ak eq_refl Pos L Tag).
-- pose proof(Bound i(proj1 V));change(0<w2n next<=cap)in Nx;lia.
-- rewrite<-word_mul_n2w;exact Short.
Qed.
End QND.
Module Q1y.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qad QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE Qfg Qe6 QdQ Qab QDu.
Import Parameters.
Import Qiy QDj QwX Qa9.
Import alignment.
Import Qat QYL Qhl QVu QP7 Qm8 QZd QZb QY2 QwX QHE.
Theorem Yd4a {F}(s t:state 64 F)r next i rest value ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord(n2w 0)size stride cap ->Ydd s tab i next cap stride ->Yw2 s tab ns next(fun _=>False)(i::rest) ->YuK(n2w 0)next(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord i/\globals t=globals s/\YdN t tab ks ns ord(n2w 1)size stride cap/\ Ydd t tab(YrD rest)next cap stride/\Yw2 t tab ns next(fun j=>j=i)rest/\YuK(n2w 1)next rest/\ YkV t ns i 24(n2w(size*8)) /\memory t(Yf8 ord(n2w 0))=Word i/\YfZ t ns i 16(n2w 0) /\YfZ t ns i 0(n2w 0).
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head(Free&ND&All&Link&Tail)Balance Max M T V Run.
inversion All as[|? ? [Ix _]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
pose proof Layout as(R&KF&KN&P&W&Len&Str&Keys&Ns&Count&Ord).
pose proof(Ycyo _ _ _ _ R)as Sep;pose proof R as(Floor&NR&OR).
assert(Access:memaddrs s(Yb6 ns i(n2w 0))).
{ rewrite(proj2 M);apply Y7L.
- rewrite(YsI ns i(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)ltac:(reflexivity));lia.
- rewrite(YsI ns i(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)ltac:(reflexivity));change(w2n Yy)with scratchStart in OR;change(w2n(n2w 0:word 64))with 0;lia.
- apply aligned_iff in Align;apply aligned_iff;change(w2n ns mod 8=0)in Align;change(w2n(Yb6 ns i(n2w 0))mod 8=0).
rewrite(YsI ns i(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)ltac:(reflexivity));change(w2n(n2w 0:word 64))with 0;replace(w2n ns+w2n i*32+0)with(w2n ns+(w2n i*4)*8)by lia;rewrite N.Div0.mod_add;exact Align. }
assert(L:YkV s ns i 0(YrD rest))by(exact(conj Link Access)).
assert(B:w2n i<=cap)by lia;assert(Zero:w2n(n2w 0:word 64)<cap)by(change(0<cap);lia).
destruct(YbZB s t tab i(YrD rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as(Id&G&H&Lay).
destruct(Yd4K s t tab i(YrD rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as(Tag&Cell&Back&_&Keep).
pose proof(Yd4J s t tab i(YrD rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as Parent.
split;[exact Id|split;[exact G|split;[exact Lay|split;[exact H|split]]]].
- split;[apply H;left;reflexivity|split;[exact Unique|split]].
+rewrite Forall_forall in Others|-*;intros j J;split;[exact(proj1(Others j J))|intro E;subst j;contradiction].
+apply(YcUP s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB.
apply Keep.
*rewrite(YsI ns j(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)eq_refl);lia.
*intros(off&Off&Eq);assert(Small:off<32)by(destruct Off as[<-|[<-|[<-|[<-|[]]]]];lia);apply(YbYP ns ord cap j i 0 off NR ltac:(lia)B ltac:(reflexivity)Small)in Eq;destruct Eq as[Eq _];subst j;contradiction.
*intro Eq;apply(f_equal w2n)in Eq;rewrite(YsI ns j(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)eq_refl),(YPT ord(n2w 0)cap OR(N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
*intro Eq;exact(YBb tab ns cap j(n2w 0)24 Sep ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
*intro Eq;exact(YBb tab ns cap j(n2w 0)72 Sep ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
- split;[|exact(conj Tag(conj Cell(conj Back Parent)))];unfold YuK in Balance|-*.
change(w2n next=1+N.of_nat(S(length rest)))in Balance;change(w2n next=2+N.of_nat(length rest));rewrite Nat2N.inj_succ in Balance;lia.
Qed.
End Q1y.
Module QabE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH.
Import asm.
Import QmZ QaP Qf0 QpE QJ QaK1 Qiy QaQ QaZm Qaa1 QabB Q8B Q1I.
Lemma Yd4b {F}(s:state 64 F)ns root bits live tag:YpQ s ns bits live tag ->journal_parent_links(memory s)ns root bits live tag ->tag root=bits ->forall i,live i ->i=root.
Proof.
intros Ord Links Terminal;destruct Links as[Nz Root Children Dist Parent].
intros i;remember(w2n(tag i))as rank eqn:Size;revert i Size;induction rank as[n IH]using(well_founded_induction N.lt_wf_0).
intros i E Alive;destruct(classical_dec(i=root))as[Eq|Different];[exact Eq|].
destruct(Parent i Alive Different)as(P&Int&Edge);set(p:=YgE(memory s)ns i 0)in P,Int,Edge.
destruct(proj2(proj2(Ord p P))Int)as(l&h&LL&HH&VL&VH&SL&SH).
rewrite(Y6k _ _ _ _ _ LL),(Y6k _ _ _ _ _ HH)in Edge.
assert(Lt:w2n(tag p)<n)by(destruct Edge as[<-|<-];lia).
pose proof(IH _ Lt p eq_refl P)as Eq;rewrite Eq,Terminal in Int;contradiction.
Qed.
Lemma Yd4c {F}(s:state 64 F)tab ns ord root bytes pos cap live tag:YzU s tab ns ord root bytes pos cap live tag ->1<w2n pos ->tag root<>(bytes*n2w 8)%w.
Proof.
intros((Ranges&Count&Len&Pos&Nodes&Order&Root& (Tree&_) &_) &Parents&Entries)Many Terminal.
pose proof(Yd4b s ns root _ live tag Tree Parents Terminal)as Unique.
destruct(Entries(n2w 0)ltac:(change(0<w2n pos);lia))as(a&_&La&_&A).
destruct(Entries(n2w 1)ltac:(change(1<w2n pos);lia))as(b&_&Lb&_&B).
rewrite(Unique a La)in A;rewrite(Unique b Lb),A in B;discriminate.
Qed.
End QabE.
Module QabF.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qbg Qap Qbe QgI QeE QaL QdQ Qab QDu.
Import Parameters.
Import Qiy QgR QwX Qa9.
Import alignment.
Import Qat QYR QaJ QgR QYL Qhl.
Definition Yd4d {F}(s:state 64 F)r:=let arr:=table_arrays_at r in let tab:=Yo r in let ns:=array_nodes arr in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde arr in exists root next slots,YdN s tab(array_keys arr)ns(array_order arr)(n2w 1)size stride cap/\ Ydd s tab(YrD slots)next cap stride/\ Yw2 s tab ns next(fun i=>i=root)slots/\ YuK(n2w 1)next slots/\0<w2n root<w2n next/\w2n next<=cap/\Yan s tab 56 root/\ YpQ s ns(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) /\YfZ s ns root 16(n2w 0).
Lemma Yd4e {F}(s t:state 64 F)r hp:Ybl s hp r ->Yd4d s r ->code s=Yi ->Ya s(strlit "t")(Yo r) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Y0I t hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r).
Proof.
intros(_&_&_&Min&Ak&An&Ao&End&_) (root&next&slots&Layout&Head&Pool&Bal&R&Lim&Root&Tree&Back)C T Run.
exact(proj1(YcUe s t hp(Yo r)(table_arrays_at r)(Yaw r)(table_stride r)root next slots Min Ak An Ao End Layout Head Pool Bal R Lim Root Tree Back C T Run)).
Qed.
Import QaT Qap Qat.
End QabF.
Module QabG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH.
Import asm.
Import QmZ QaP Qf0 QpE QJ QaQ Qaa1 QwX QabB Q8B.
Lemma Yd4f {F}(s:state 64 F)tab nodes next(live:word 64->Prop)slots:Yw2 s tab nodes next live slots ->YuK(n2w 1)next slots -> (forall i,live i ->0<w2n i<w2n next) ->forall i j,live i ->live j ->i=j.
Proof.
intros(_&Unique&Valid&_)Bal Range i j I J;destruct(classical_dec(i=j))as[Eq|Diff];[exact Eq|exfalso].
rewrite Forall_forall in Valid;set(items:=i::j::slots).
assert(ND:List.NoDup items).
{ constructor;[intros[Eq|Hit];[congruence|exact(proj2(Valid i Hit)I)]|constructor;[intro Hit;exact(proj2(Valid j Hit)J)|exact Unique]]. }
set(num:=fun w:word 64=>N.to_nat(w2n w)).
assert(Inj:forall x y,num x=num y ->x=y).
{ intros x y Eq;unfold num in Eq;apply N2Nat.inj in Eq;rewrite<-(n2w_w2n x),<-(n2w_w2n y),Eq;reflexivity. }
assert(Mapped:List.NoDup(map num items)).
{ induction ND as[|x xs Sep ND IH];[constructor|constructor;[intro In;apply in_map_iff in In as(y&Eq&Y);apply Sep;rewrite<-(Inj y x Eq);exact Y|exact IH]]. }
assert(Sub:List.incl(map num items)(List.seq 1(N.to_nat(w2n next)-1))).
{ intros x X;apply in_map_iff in X as(y& <- &Y);apply in_seq.
assert(B:0<w2n y<w2n next).
{ destruct Y as[<-|[<-|Hit]];[exact(Range i I)|exact(Range j J)|exact(proj1(Valid y Hit))]. }
unfold num;lia. }
pose proof(NoDup_incl_length Mapped Sub)as Too;rewrite length_map,length_seq in Too;unfold items in Too;cbn[length]in Too.
unfold YuK in Bal;change(w2n next=2+N.of_nat(length slots))in Bal;lia.
Qed.
End QabG.
Module QEe.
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
Import QdH.
Import asm.
Import QmZ QaP Qf0 QpE QJ Qbv QaJy QaK1 QaQ QaZn QgR Qa9 Qat.
Import alignment.
Import Q8B Qaa1 QaZu QZh QND QabE.
Lemma YMe {F}(s t:state 64 F)r pos next live tag slots root:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YsP s r pos next live tag slots root ->YsP t r pos next live tag slots root.
Proof.
intros M D B(Layout&Head&Pool&Balance&Nx&Bound&Tree&Part&Pref).
pose proof(Yd4Q s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|split;[exact Tree|exact(conj Part Pref)]]]]]]].
Qed.
Theorem Yd4g {F}(s t:state 64 F)r pos next live tag slots root:let tab:=Yo r in let ns:=array_nodes(table_arrays_at r)in let size:=Yaw r in aligned 3(array_keys(table_arrays_at r)) ->1<w2n pos ->YsP s r pos next live tag slots root ->code s=Yi ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists leaf,live leaf/\tag leaf=(n2w size*n2w 8)%w/\leaf<>root/\ let p:=YgE(memory s)ns leaf 0 in YsP t r(pos-n2w 1)%w next(YYq live p leaf)tag(leaf::p::slots)(load_table(memory t)tab 56).
Proof.
intros tab ns size Ak Many Rep C T Run;pose proof Rep as(_&_&_&_&_&_&Linked&_).
pose proof Linked as(Index&_).
destruct(Ycz6 s t tab ns _ root(n2w size)pos _ live tag Index C T Run)as(leaf&L&Tag&_&M).
assert(D:leaf<>root)by(intro E;apply(Yd4c _ _ _ _ _ _ _ _ _ _ Linked Many);now rewrite<-E).
exists leaf;split;[exact L|split;[exact Tag|split;[exact D|]]].
pose proof(Yd4Z s r pos next live tag slots root leaf Ak Many L Tag D Rep)as Post.
set(after:=set_memory(YJ8(memory s)tab leaf)s).
rewrite M;apply(YMe after t);[exact M|exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|exact Post].
Qed.
Lemma Yd4h {F}(s:state 64 F)r hp pos next live tag slots root:let a:=table_arrays_at r in 1<=array_half a ->aligned 3(array_keys a) ->aligned 3(array_nodes a) ->aligned 3(array_order a) ->w2n(array_order a)+(Yde a+1)*8<=w2n hp ->0<w2n pos ->YsP s r pos next live tag slots root ->Y0I s hp(Yo r)(Yaw r)(table_stride r)a.
Proof.
intros a Min Ak An Ao End Pos(Layout&Head&Pool&Bal&Nx&Bound& (Index&_) &Part&Pref).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists pos,next,live,slots;split;[exact Layout|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|right;split;[exact Pos|exists root,tag;exact(conj Index(conj Part Pref))]]]]]]].
Qed.
End QEe.
Module Qsd.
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
Import QsX QdH QZ.
Import asm.
Import QmZ Qbg QaP Qf0 QpE QJ Qbv QVu QaQ QaJ QgR Qa9 Qat QZ QsX.
Import alignment.
Import Q8B Qaa1 Qdr Qpl QND QaJg QabF QabG QEe QX1.
Lemma Yd4i {F}(s:state 64 F)r next live tag slots root:YsP s r(n2w 1)next live tag slots root ->Yd4d s r.
Proof.
intros(Layout&Head&Pool&Bal&Nx&Bound& (Index&Links&Entries) &Part&Pref).
pose proof Index as(Ranges&P&Len&Count&Ns&O&Root& (Ord&Live&_) &Last).
pose proof(Yd4f s _ _ _ _ _ Pool Bal Bound)as Single.
destruct(Entries(n2w 0)ltac:(reflexivity))as(i&Cell&I&Bits&Back).
pose proof(Single i root I Live)as Eq;subst i.
exists root,next,slots;split;[exact Layout|split;[exact Head|split]].
- destruct Pool as(H&U&Valid&L);split;[exact H|split;[exact U|split;[|exact L]]].
eapply Forall_impl;[|exact Valid];intros i[B D];split;[exact B|intros ->;contradiction].
- split;[exact Bal|split;[exact(Bound root Live)|split;[exact(proj2 Nx)|split;[exact Root|split]]]].
+intros i ->;destruct(Ord root Live)as(Tag&_);rewrite Bits in Tag;split;[exact Tag|split;[lia|tauto]].
+unfold YfZ;rewrite(loaded_word _ _);f_equal;exact Back.
Qed.
Definition YEv {F}(s:state 64 F)r:=YeB s(Yo r) \/exists pos next live tag slots root,0<w2n pos/\YsP s r pos next live tag slots root.
Theorem Yd4j {F}(s t:state 64 F)hp r ret:Ybl s hp r ->YEv s r ->code s=Yi ->Ya s(strlit "t")(Yo r) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->Y0I t hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r) /\YEv t r.
Proof.
intros Ready Shape C T Run;destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
2:{ pose proof(YaXm s t ret C Run Miss)as Eq.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 F)Eq).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct Ready as(Base&Width&Wide&Rep);split.
- apply(Ymt s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte);intros;now rewrite Mem.
- destruct Shape as[Empty|(pos&next&live&tag&slots&root&P&Rep')].
+left;unfold YeB,Yl in*;now rewrite Mem.
+right;exists pos,next,live,tag,slots,root;split;[exact P|exact(YMe s t _ _ _ _ _ _ _ Mem Dom Byte Rep')]. }
subst ret;destruct Shape as[Empty|(pos&next&live&tag&slots&root&P&Rep)].
{ pose proof(YcBb s t _ _ C T Empty Run);discriminate. }
destruct(classical_dec(w2n pos=1))as[One|Many].
- assert(E:pos=n2w 1)by(rewrite<-(n2w_w2n pos),One;reflexivity);subst pos.
pose proof(Yd4i s r next live tag slots root Rep)as Single;split;[exact(Yd4e s t r hp Ready Single C T Run)|left].
destruct Single as(i&frontier&free&Layout&Head&Pool&Bal&I&Limit&Root&Order&Back).
destruct Layout as(Ranges&_&_&_&_&Len&_&_&Nodes&Count&_).
exact(proj2(proj1(proj2(YcUZ s t _ _ i _(Yde(table_arrays_at r))frontier free Pool Bal I ltac:(lia) (Ycyo _ _ _ _ Ranges)C T Len Nodes Root Count Order Back Run)))).
- destruct Ready as(_&_&_&Min&Ak&An&Ao&End&_).
destruct(Yd4g s t r pos next live tag slots root Ak ltac:(lia)Rep C T Run)as(i&L&Tag&D&Post).
assert(Pred:0<w2n(pos-n2w 1)%w)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n pos);lia);change(0<w2n pos-1);lia).
split;[eapply Yd4h;[exact Min|exact Ak|exact An|exact Ao|exact End|exact Pred|exact Post]|right;do 6 eexists;exact(conj Pred Post)].
Qed.
End Qsd.
Module QabH.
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
Import QiF QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE Qe6 QaL QdQ Qab QDu.
Import Parameters.
Import Qiy QwX Qa9.
Import alignment.
Import Qat Qhl QND Q8B QaT QYL QaCE QaCF Qa9 QiP QaK1 Q1I Qaa1 QlA.
Lemma Yd4k {F}(s:state 64 F)r idx next slots:let a:=table_arrays_at r in let tab:=Yo r in let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in 0<w2n idx<w2n next ->w2n next<=cap ->YdN s tab keys nodes order(n2w 1)size stride cap ->Ydd s tab(YrD slots)next cap stride ->Yw2 s tab nodes next(fun i=>i=idx)slots ->YuK(n2w 1)next slots ->Yan s tab 56 idx ->YpQ s nodes(n2w(size*8))(fun i=>i=idx)(fun _=>n2w(size*8)) ->memory s(Yf8 order(n2w 0))=Word idx ->YfZ s nodes idx 16(n2w 0) ->YfZ s nodes idx 0(n2w 0) ->YsP s r(n2w 1)next(fun i=>i=idx)(fun _=>n2w(size*8))slots idx.
Proof.
intros a tab keys nodes order size stride cap B Max Layout Head Pool Bal Root Tree Entry Back Parent.
split;[exact Layout|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[change(0<w2n next<=cap);lia|split;[intros i ->;exact B|]]]]]].
split;[|split;[apply YbcF|apply YbcG]].
change(YzU s tab nodes order idx(n2w size)(n2w 1)cap(fun j=>j=idx)(fun _=>n2w(size*8))).
destruct Layout as(R&_&_&P&_&Len&_&_&Ns&Count&Ord).
split.
- split;[exact R|split;[exact P|split;[exact Len|split;[exact Count|split;[exact Ns|split;[exact Ord|split;[exact Root|]]]]]]].
split.
+split;[rewrite word_mul_n2w;exact Tree|split;[reflexivity|split;[intros i ->;change(w2n idx<=cap);lia|]]].
intros i ->_;split;[unfold Ylv,YfZ in*;rewrite Back;apply N.le_0_l|contradiction].
+intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia;rewrite<-(n2w_w2n j),E;exists idx;auto.
- rewrite word_mul_n2w;split.
+constructor;[intros i ->Eq;rewrite Eq in B;change(0<0<w2n next)in B;lia|unfold YgE,YfZ in*;rewrite Parent;reflexivity|intros i off Alive Int;contradiction|intros i Alive Int;contradiction|intros i ->D;contradiction].
+intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia;rewrite<-(n2w_w2n j),E.
exists idx;split;[exact Entry|split;[reflexivity|split;[reflexivity|unfold YgE,YfZ in*;rewrite Back;reflexivity]]].
Qed.
End QabH.
Module Q1z.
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
Import QT QU QN QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QaK QaO Qam QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE Qe6 QaL QdQ Qab QXT QDu.
Import Parameters.
Import Qiy QDj QwX Qa9.
Import alignment.
Import Qat Qhl QND QEe QaaN Q8B QaT QYL Qa9 QiP Qaa1 QXT QabH QVu.
Theorem Yd4l {F}(s t:state 64 F)r idx next slots ret:let a:=table_arrays_at r in let tab:=Yo r in let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in 0<w2n idx<w2n next ->w2n next<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->YdN s tab keys nodes order(n2w 1)size stride cap ->Ydd s tab(YrD slots)next cap stride ->Yw2 s tab nodes next(fun j=>j=idx)slots ->YuK(n2w 1)next slots ->YkV s nodes idx 24(n2w(size*8)) ->memory s(Yf8 order(n2w 0))=Word idx ->YfZ s nodes idx 16(n2w 0) ->YfZ s nodes idx 0(n2w 0) ->evaluate(YaYj,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YsP t r(n2w 1)next(fun j=>j=idx)(fun _=>n2w(size*8))slots idx.
Proof.
intros a tab keys nodes order size stride cap Inside Max T I Layout Head Pool Bal Tag Entry Back Parent Run.
assert(Ix:w2n idx<=cap)by lia;set(pos:=n2w 0:word 64);assert(P:w2n pos<=cap)by apply N.le_0_l.
pose proof(Yd19 s t tab nodes order cap idx ret(proj1 Layout)Ix T I Parent Run)as Parent'.
destruct Layout as(R&KL&KR&PC&Width&L&S&K&N&C&O).
destruct(YbX7 s t tab idx nodes order pos size cap cap ret ltac:(lia)R Ix P T I C N O Tag Entry Run)as(ns&ord&capacity&_&_&_&_&_&NewN&NewO&Root&Order&Tree).
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Put&End).
destruct(YbT _ _ _(Var Local(strlit "nl"))_ _(Ybj _ _ _(n2w 56)T)I Put)as(_&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(Keep:forall off w,off<88 ->off<>56 ->Yan s tab off w ->Yan u tab off w).
{ intros off w B D[Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Valid|unfold Yl;rewrite Other;[exact Old|]].
intro Eq;apply YdI in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
pose proof(proj2(Keep 40 nodes ltac:(reflexivity)ltac:(discriminate)N))as CN.
pose proof(proj2(Keep 48 order ltac:(reflexivity)ltac:(discriminate)O))as CO.
change(Yan u tab 40 ns)in NewN;change(Yan u tab 48 ord)in NewO.
destruct NewN as[_ EN];destruct NewO as[_ EO];rewrite CN in EN;rewrite CO in EO;injection EN as<-;injection EO as<-.
split;[exact(proj2(Ybr _ _ _ _ Put))|].
apply(YMe u(empty_locals u)r(n2w 1)next(fun j=>j=idx)(fun _=>n2w(size*8))slots idx eq_refl eq_refl eq_refl).
apply(Yd4k u r idx next slots Inside Max).
- change(YdN u tab keys nodes order(n2w 1)size stride cap);unfold YdN;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split].
- intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- destruct Pool as(H&Unique&All&Links);split;[eapply Keep;[reflexivity|discriminate|exact H]|split;[exact Unique|split;[exact All|]]].
apply(YcUP s u nodes slots Links);intros j J;rewrite Forall_forall in All;pose proof(proj1(All j J))as JB;apply Other;intro Eq;exact(YBb tab nodes cap j(n2w 0)56(Ycyo _ _ _ _ R)ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
- exact Bal.
- exact Root.
- exact Tree.
- exact Order.
- unfold YfZ;rewrite Other;[exact Back|intro Eq;exact(YBb tab nodes cap idx(n2w 16)56(Ycyo _ _ _ _ R)Ix eq_refl eq_refl(eq_sym Eq))].
- exact Parent'.
Qed.
End Q1z.
Module Q1O.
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
Import QT QU QN Qax QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qbg Qap Qbe QgI QeE Qe6 QdQ Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QND Q1y Q1z QEe QZh.
Theorem Yd4m {F}(s t:state 64 F)r next i rest value ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord(n2w 0)size stride cap ->Ydd s tab i next cap stride ->Yw2 s tab ns next(fun _=>False)(i::rest) ->YuK(n2w 0)next(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yqr,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YsP t r(n2w 1)next(fun j=>j=i)(fun _=>n2w(size*8))rest i.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Run.
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Inside _]TailFree];subst.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(PoolEn:Yw2 entry tab ns next(fun _=>False)(i::rest))by(exact(Yd4Q s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(Yd4a entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)as(Id&G&Lay&H&New&B&Tag&Cell&Back&Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yw2 pre tab ns next(fun j=>j=i)rest)by(exact(Yd4Q z pre _ _ _ _ _ eq_refl eq_refl New)).
destruct(Yd4l pre u r i next rest ret Inside Max(Yat s(strlit "nl")(ValWord i)(strlit "t")tab ltac:(discriminate)T)(YaS _ _ _)Lay H PoolPre B Tag Cell Back Parent Tail)as(Glob&Linked).
split;[change(globals u=globals s);rewrite Glob;exact G|eapply(YMe u);[reflexivity|reflexivity|reflexivity|exact Linked]].
Qed.
End Q1O.
Module Q14.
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
Import QT QU QN Qax QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qa1 QN QT Qa7 Qap Qbe QgI QeE Qe6 QaL QdQ Qy1 Qdr QsX Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QND QEe QZh Q1O Qdr.
Theorem Yd4n {F}(s t:state 64 F)r next i rest value ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord(n2w 0)size stride cap ->Ydd s tab i next cap stride ->Yw2 s tab ns next(fun _=>False)(i::rest) ->YuK(n2w 0)next(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YeB s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YsP t r(n2w 1)next(fun j=>j=i)(fun _=>n2w(size*8))rest i.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZC entry z tab val eq_refl Empty Call)as ->.
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 YmZ=Some(ValWord(n2w 1)))by(cbn[YmZ eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If YmZ Yqr panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(Yqr,st0))as[[res|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaI st0 finish R))].
assert(Head0:Ydd st0 tab i next cap stride)by(unfold Ydd,Yl;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdN st0 tab ks ns ord(n2w 0)size stride cap)by(change(YdN z tab ks ns ord(n2w 0)size stride cap);unfold YdN,Yan,Yl;rewrite Dom,Mem;exact Layout).
assert(Pool0:Yw2 st0 tab ns next(fun _=>False)(i::rest))by(exact(Yd4Q s st0 _ _ _ _ _ Mem Dom Pool)).
destruct(Yd4m st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max(YI _ entry _ _ Call M)T0 V0 R)as(Globals&Linked).
split;[change(globals fin=globals s);rewrite Globals;exact Gl|apply(YMe fin);[reflexivity|reflexivity|reflexivity|exact Linked]].
Qed.
End Q14.
Module Q1V.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI QeE QdQ Qdr Qab QDu.
Import Parameters.
Import QfT QgR Qa9.
Import alignment.
Import Qat Qhl Qdr QND QaaN Q8B QaT QYL QaCE QaCF QfT Qa9 QiP QgR.
Theorem Yd4o {F}(s t:state 64 F)r hp value ret:let tab:=Yo r in let a:=table_arrays_at r in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in Y2z s hp tab size stride a ->YeB s tab ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YsP t r(n2w 1)(n2w 2)(fun i=>i=n2w 1)(fun _=>n2w(size*8))[](n2w 1).
Proof.
intros tab a size stride cap(Min&_&_&_&_&Shape)Empty M T V Run.
assert(Cap:2<=cap)by(unfold cap,Yde;lia).
assert(LayHead:YdN s tab(array_keys a)(array_nodes a)(array_order a)(n2w 0)size stride cap/\Ydd s tab(n2w 0)(n2w 1)cap stride).
{ destruct Shape as[(L&H&_)|(pos&next& (_&root&live&tag& (Index&_) &Bound) &_)];[exact(conj L H)|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Top&_) &_);unfold YeB in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite<-Eq in B;change(0<0<w2n next)in B;lia. }
destruct LayHead as(Layout&Head).
destruct(YbXP s t tab(n2w 1)size stride _ _ _(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Layout Run)as(G&Ready).
pose proof(Yd1B s t tab(n2w 1)size stride _ _ _(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Layout Run)as Parent.
split;[exact G|];pose proof Ready as(L&H&_).
split;[exact L|split;[exact H|split;[eapply YcUW;exact H|split;[reflexivity|split;[change(0<2<=cap);lia|split;[intros i ->;change(0<1<2);lia|]]]]]].
split;[exact(Yd1C t tab(array_keys a)(array_nodes a)(array_order a)size stride cap ltac:(lia)Ready Parent)|split;[apply YbcF|apply YbcG]].
Qed.
End Q1V.
Module QabI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QaN6 Qaaj Qaak Qbv QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QbM Qap QaK4 QpE QaAY.
Definition Yd4p(m:YxU)child ti ni:=w2n(load_table m(load_table m child ti)24)-w2n(load_table m child ni).
Lemma Yd4q {F} tab bytes saved m: @Yd1t F tab bytes m ->exists fuel n,rollback_pass_bound fuel(N.to_nat(w2n(bytes*n2w 8)%w))m tab saved=Some n/\ N.of_nat n<=YbX4/\ N.of_nat n<=w2n(load_table m tab 24)-w2n saved.
Proof.
intros Layout;destruct Layout as[Empty|(st&nodes&order&root&count&cap&live&tag& <- &Linked)].
- destruct(N.leb_spec(w2n(load_table m tab 24))(w2n saved))as[Idle|Active].
+exists O,O;split;[cbn[rollback_pass_bound];assert((w2n(load_table m tab 24)<=?w2n saved)=true)as A by(apply N.leb_le;exact Idle);rewrite A;reflexivity|cbn;lia].
+destruct(Yd1w(N.to_nat(w2n(bytes*n2w 8)%w))m tab saved Empty)as(n&R&B).
exists 1%nat,n;split;[exact R|rewrite reflected_heap_node_limit;lia].
- assert(L:@Yd1t F tab bytes(memory st))by(right;exists st,nodes,order,root,count,cap,live,tag;auto).
destruct(Yd1v tab bytes saved(memory st)L)as(n&R&B).
eexists;exists n;split;[exact R|split;[|exact B]].
pose proof Linked as((Range&Pos&_& [_ Count] &_) &_);unfold load_table,Yl in*;rewrite Count in B;change(N.of_nat n<=w2n count-w2n saved)in B.
pose proof(YbX5 _ _ _ _ Range).
lia.
Qed.
End QabI.
Module QabJ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QaN6 QJ Qbv QpE.
Open Scope N_scope.
Import Qsd Qaaj Qdr Qat Qa9 QZ.
Lemma Yd4r {F}(s:state 64 F)r:YEv s r ->@Yd1t F(Yo r)(n2w(Yaw r))(memory s).
Proof.
intros[Empty|(pos&next&live&tag&slots&root&P&_&_&_&_&_&_&Linked&_)].
- left;unfold load_table,YeB,Yl in*;rewrite Empty;reflexivity.
- right;exists s,(array_nodes(table_arrays_at r)),(array_order(table_arrays_at r)),root,pos,(Yde(table_arrays_at r)),live,tag;auto.
Qed.
End QabJ.
Module QcU.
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
Import QsX QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ QaQ QaJ Qa9 Qat QZ QsX.
Import alignment.
Import Q8B Qaa1 Qdr QEe Qsd Qpl QpE QsX.
Definition YaT {F}(s:state 64 F)hp r:=Ybl s hp r/\YEv s r.
Lemma Yh6 {F}(s t:state 64 F)hp r:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YaT s hp r ->YaT t hp r.
Proof.
intros M D B((Base&Width&Wide&Rep) &L);split.
- split;[exact Base|split;[exact Width|split;[exact Wide|]]];apply(Ymt s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl D B);intros;now rewrite M.
- destruct L as[Empty|(pos&next&live&tag&slots&root&Pos&Linked)];[left;unfold YeB,Yl in*;now rewrite M|right].
exists pos,next,live,tag,slots,root;split;[exact Pos|exact(YMe s t _ _ _ _ _ _ _ M D B Linked)].
Qed.
Lemma YiZ {F}(s t:state 64 F)hp r:Yj t=Yj s ->YaT s hp r ->YaT t hp r.
Proof. intro E;apply(Yh6 s t hp r(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)). Qed.
Theorem Yd4s {F}(s t:state 64 F)hp r:mapped s ->Ya s(strlit "t")(Yo r) ->YaT s hp r ->evaluate(truncate_body,s)=(None,t) ->locals t=locals s/\YaT t hp r.
Proof.
intros M T Live Run;destruct(YaXq s t(proj1 M)Run)as(Loc&ret& (args&ls&sh&en&last&Lookup&At&Vars&Del&End&Tab) &_).
split;[exact Loc|];destruct(YiZ s en hp r At Live)as(Ready&Links).
assert(Code:code en=Yi)by(rewrite(f_equal(@code 64 F)At:code en=code s);exact(proj1 M)).
destruct(Yd4j en last hp r ret Ready Links Code(Tab _ T)Del)as(Rep&Shape).
apply(YiZ last t hp r End);split;[destruct Ready as(Base&Width&Wide&_);exact(conj Base(conj Width(conj Wide Rep)))|exact Shape].
Qed.
Theorem Yd4t {F}(s t:state 64 F)hp r saved:mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "n")saved ->YaT s hp r ->truncate_reached s t ->mapped t/\Ya t(strlit "t")(Yo r) /\Ya t(strlit "n")saved/\YaT t hp r.
Proof.
intros M T N Live Reach;induction Reach as[|st u Path IH On Body];[auto|].
destruct IH as(Map&Tab&Cut&Row).
assert(Dec:YaT(dec_clock st)hp r)by(apply(YiZ st _ hp r);[unfold Yj,dec_clock;destruct st;reflexivity|exact Row]).
destruct(Yd4s(dec_clock st)u hp r Map Tab Dec Body)as(Loc&Kept).
split;[exact(YI _ _ _ _ Body Map)|split;[unfold Ya;rewrite Loc;exact Tab|split;[unfold Ya;rewrite Loc;exact Cut|exact Kept]]].
Qed.
End QcU.
Module QIc.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI Qdr Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QwX QND QEe Qdr Q14 Q1V QcU.
Theorem Yd4u {F}(s t:state 64 F)hp r value ret:Ybl s hp r ->YeB s(Yo r) ->mapped s ->Ya s(strlit "t")(Yo r) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YaT t hp r.
Proof.
intros(Base&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape)Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z&_)|(_&root&tag&Index&_)];[exact Z|].
destruct Index as(_&_&_&_&_&_& (_&Root) & (_&Top&_) &_);unfold YeB in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite<-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
assert(Post:globals t=globals s/\exists frontier idx rest,YsP t r(n2w 1)frontier(fun j=>j=idx)(fun _=>n2w(Yaw r*8))rest idx).
{ destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold YuK in Bal;change(w2n next=1)in Bal;rewrite<-(n2w_w2n next),Bal;reflexivity);subst next.
assert(Fresh:Y2z s hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r)).
{ split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;exact(conj Lay(conj Head Empty))]]]]]. }
destruct(Yd4o s t r hp value ret Fresh Empty M T V Run)as(G&L);split;[exact G|do 3 eexists;exact L].
- assert(Pool':Yw2 s(Yo r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H&U&A&Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j[B _];split;[exact B|tauto]. }
destruct(Yd4n s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx)M T V Empty Run)as(G&L);split;[exact G|do 3 eexists;exact L]. }
destruct Post as(G&frontier&idx&rest&L);split;[exact G|split].
- split;[exact Base|split;[exact Width|split;[exact Wide|eapply Yd4h;[exact Min|exact Ak|exact An|exact Ao|exact End| |exact L];reflexivity]]].
- right;do 6 eexists;split;[|exact L];reflexivity.
Qed.
End QIc.
Module Q2S.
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
Import QiF QN QT Qa7 Qap Qbe QgI Qab QDu.
Import Parameters.
Import QgR QwX Qa9.
Import alignment.
Import Qat QgR QYL Qhl QwX QND QaaV.
Lemma Yd4v {F}(s:state 64 F)r pos next live tag root:let a:=table_arrays_at r in YsP s r pos next live tag[]root ->Y71 s(Yo r)(array_keys a)(array_nodes a)(array_order a)(Yaw r)(table_stride r)(Yde a)pos next.
Proof.
intros a(Lay&Head&Pool&Balance&Nx&Bound&Journal&Part&Prefix).
split;[exact(conj Lay Head)|exists root,live,tag;split;[exact(conj(conj(proj1 Journal)(conj Part Prefix))Journal)|exact Bound]].
Qed.
Lemma Yd4w {F}(s:state 64 F)r pos next:let a:=table_arrays_at r in Y71 s(Yo r)(array_keys a)(array_nodes a)(array_order a)(Yaw r)(table_stride r)(Yde a)pos next ->YuK pos next[] ->0<w2n next<=Yde a ->exists live tag root,YsP s r pos next live tag[]root.
Proof.
intros a((Lay&Head) &root&live&tag& ((Index&Part&Prefix) &Journal) &Bounds)Balance Nx.
exists live,tag,root;split;[exact Lay|split;[exact Head|split;[apply(YcUW s _ _ _ _ _ live Head)|]]].
exact(conj Balance(conj Nx(conj Bounds(conj Journal(conj Part Prefix))))).
Qed.
End Q2S.
Module QuP.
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
Import QT QU QN QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QwX QND QEe QcU Q2S Qaaa Qox QpN.
Definition relocated_row r keys nodes order:=Build_table_instance(Yo r)(Yaw r)(table_lanes r) (Build_table_arrays keys nodes order(Yde(table_arrays_at r))).
Theorem Yd4x {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:let a:=table_arrays_at r in let tab:=Yo r in let cap:=Yde a in let size:=Yaw r in Ybl s hp r ->0<w2n pos ->YsP s r pos frontier live tag[]root ->w2n frontier=cap ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpU tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qat.table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order).
Proof.
intros a tab cap size(Base&Width&Wide&Min&Ak&An&Ao&End&Rep)Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(Yd4v s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold YuK in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,Yde,a;lia).
destruct(Yd1b s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qat.table_stride r)(table_lanes r)cap frontier value key ret Ready(proj1 Nx)AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)as[Same|(ns&ord&New&ks' &ns' &ord' &stop&KCell&NCell&OCell&Aks&Ans&Aord&Hp&Stop&Top)].
- left;destruct(Yd4w t r pos frontier Same Bal Nx)as(l&g&rt&Link).
split;[exact(conj Base(conj Width(conj Wide(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite Yq by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !Yq by(rewrite ?Yq by lia;lia);lia).
assert(Bal':YuK cnt next[])by(unfold YuK;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=Yde(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(Yd4w t q cnt next New Bal' Nx')as(l&g&rt&Link).
pose proof Link as(Lt&_);destruct Lt as(_&_&_&_&_&_&_& (_&Ks) & (_&Ns) &_& (_&Os)).
change(Yl t tab 32=Word hp)in Ks;change(Yl t tab 40=Word ns)in Ns;change(Yl t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as<-;rewrite Ns in NCell;injection NCell as<-;rewrite Os in OCell;injection OCell as<-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split]].
+split;[exact Base|split;[exact Width|split;[exact Wide|apply(Yd4h t q stop cnt next l g[]rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.
End QuP.
Module QabK.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 QaZ Qap Qbe QgI QeE Qfg Qe6 QdQ QdH QP7 Qm8 Qiy QY2.
Theorem Yd4y {F} (s t:state 64 F)tab next successor frontier size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab next frontier cap stride ->next<>n2w 0 ->YkV s nodes next 0 successor ->w2n next<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) -> (forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))) /\ (forall j,w2n j<w2n pos ->memory t(Yf8 order j)=memory s(Yf8 order j)).
Proof.
intros M T V H NZ Link B P Lay Run;destruct(Yd4K s t tab next successor frontier size stride keys nodes order pos cap value ret M T V H NZ Link B P Lay Run)as(_&_&_&_&Keep).
pose proof(proj1 Lay)as R;pose proof R as(Lo&NR&OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(O:forall off,off<32 ->w2n(n2w off:word 64)=off)by(intros off Small;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
assert(Below:forall f,f<88 ->w2n(tab+n2w f)%w<w2n nodes).
{ intros f Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt nodes);repeat rewrite N.mod_small by lia;lia. }
assert(Header:forall a,w2n nodes<=w2n a ->forall f,f<88 ->a<>(tab+n2w f)%w)by(intros a Above f Small ->;pose proof(Below f Small);lia).
split.
- intros i off I D Small;assert(A:w2n nodes<=w2n(Yb6 nodes i(n2w off)))by(rewrite(YsI nodes i(n2w off)cap Fit I ltac:(rewrite O by exact Small;exact Small));lia).
apply Keep;[exact A| |exact(proj1(YbXw tab nodes order cap i i pos off R I I ltac:(lia)Small))|apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
intros(k&In&Eq);apply D;exact(proj1(YbYP nodes order cap i next off k NR I B Small ltac:(cbn[List.In]in In;lia)Eq)).
- intros j Earlier;assert(J:w2n j<=cap)by lia.
assert(Adr:w2n(Yf8 order j)=w2n order+w2n j*8)by exact(YPT _ _ _ OR J).
assert(A:w2n nodes<=w2n(Yf8 order j))by lia.
apply Keep;[exact A| | |apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
+intros(k&In&Eq);apply(proj1(YbXw tab nodes order cap next next j k R B B J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
+intro Eq;apply(f_equal w2n)in Eq;rewrite Adr,(YPT _ pos _ OR ltac:(lia))in Eq;lia.
Qed.
End QabK.
Module QabL.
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
Import QT QU QN Qax QBQ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa Qad QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE QAI Qfg QaL QdH.
Import Q6R QlW Qiy QlA QQM Q6U QdQ QRn Q55 QoS Q4a Q30 QY2 QabK QZb QaaH Q1I QaaB Qaa1 QaK1.
Theorem Yd4z {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag value ret:let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in YdN s tab keys nodes order pos size stride cap ->YzU s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab next frontier cap stride ->YkV s nodes next 0 successor -> ((successor=n2w 0/\ ni=frontier) \/ (successor=ni/\ exists tail,YkV s nodes ni 0 tail)) ->w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 -> ~live ni ->~live next ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->YzU t tab nodes order(Yrn p ni root)(n2w size)count cap(Ylh live ni next)(YmI tag ni next d bits).
Proof.
intros count bits Lay((Ranges&_&_&_&_&_&Root&Tree&Index) &Links&Items)Head Link Mode B BI Dist IZ Pos LZ Fresh Free Sub Par Strict M T Bit V N P Run.
pose proof(journal_live_nonzero _ _ _ _ _ _ Links)as NZ.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(YbZB entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(Yd4K entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Tag&E1&Back&KeepHeader&_).
destruct(Yd4y entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YEg pre tab ni(n2w cap) \/ (Yan pre tab 72 ni/\ exists tail,YkV pre nodes ni 0 tail)).
{ destruct Mode as[(-> & ->)|(-> &tail&Val)].
- left;intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as(Read&D);split;[unfold YfZ;change(memory pre)with(memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(YzU fin tab nodes order(Yrn p ni root)(n2w size)count cap(Ylh live ni next)(YmI tag ni next d bits)).
apply(Yd0v pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret(Y1N pre tab keys nodes order count size stride cap ni Layout ltac:(lia))).
- exact(KeepHeader 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root).
- exact Tr.
- exact(Yd0o s(memory pre)nodes nodes root bits live tag Links(proj1 Tree) (proj1(proj2 Tree))Field).
- exact B.
- exact Dist.
- exact IZ.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- exact Alloc.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- apply Yat;[discriminate|exact Bit].
- rewrite word_mul_n2w;exact Tag.
- change(w2n(Ylv z nodes next 16)<=cap);rewrite(link_value _ _ _ _ _ Back);lia.
- intros j J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
+destruct(Items j Prior)as(i&E&Valid&Tag' &Position);exists i;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold YgE;rewrite(Field i 16 Valid eq_refl);exact Position].
+assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold YgE,YfZ in*;change(memory pre)with(memory z);rewrite Back;reflexivity.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.
End QabL.
Module QabM.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 Qap Qbe QgI QAI Qfg Qab QDu.
Import Parameters.
Import Qiy QwX Qa9.
Import alignment.
Import Qat QYL Qhl QVu QwX QHE QND Q4a Q30 QRn Q55 QAI QabL Q1I.
Definition YUU(frontier:word 64)(rest:list(word 64)):=match rest with[]=>frontier|j::_=>j end.
Definition YVd(frontier:word 64)(rest:list(word 64)):=match rest with[]=>(frontier+n2w 1)%w|_=>frontier end.
Lemma Yd50 {F}(s:state 64 F)r j:let a:=table_arrays_at r in let tab:=Yo r in let ns:=array_nodes a in let ord:=array_order a in let cap:=Yde a in mapped s ->sourceBase<=w2n tab ->aligned 3 ns ->Ynf tab ns ord cap ->w2n j<=cap ->memaddrs s(Yb6 ns j(n2w 0)).
Proof.
intros a tab ns ord cap M Low Align R B;pose proof(Ycyo _ _ _ _ R)as Sep;destruct R as(Floor&NR&OR).
rewrite(proj2 M);apply Y7L.
- rewrite(YsI ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);lia.
- rewrite(YsI ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);change(w2n Yy)with scratchStart in OR;change(w2n(n2w 0:word 64))with 0;lia.
- apply aligned_iff in Align;apply aligned_iff;change(w2n ns mod 8=0)in Align;change(w2n(Yb6 ns j(n2w 0))mod 8=0).
rewrite(YsI ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);change(w2n(n2w 0:word 64))with 0;replace(w2n ns+w2n j*32+0)with(w2n ns+(w2n j*4)*8)by lia;rewrite N.Div0.mod_add;exact Align.
Qed.
Theorem Yd51 {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let ni:=YUU frontier rest in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->YzU t tab ns ord(Yrn p ni root)(n2w size)(pos+n2w 1)%w cap(Ylh live ni i)(YmI tag ni i d bits) /\ YuK(pos+n2w 1)%w(YVd frontier rest)(tl rest) /\w2n(YVd frontier rest)<=cap.
Proof.
intros a ns tab size ord cap ni bits Low Al Pos(Lay&Head& (Free&ND&All&Link&More) &Bal&Nx&Bound&Linked&_)Sub Path Cut M T D V N P Run.
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead]Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:Ynf tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_&Nodes&End);change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:YkV s ns i 0(YrD rest))by(split;[exact Link|exact(Yd50 s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold YuK in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((YrD rest=n2w 0/\ni=frontier) \/ (YrD rest=ni/\exists tail,YkV s ns ni 0 tail)) /\ w2n ni<=cap/\ni<>i/\ni<>n2w 0/\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap/\frontier<>i/\frontier<>n2w 0/\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ]Later];subst;destruct More as(JLink&Links);unfold ni,YUU;split.
+right;split;[reflexivity|exists(YrD rest);split;[exact JLink|exact(Yd50 s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode&IB&Dist&IZ&NotLive).
split;[exact(Yd4z s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(YrD rest)frontier ni n p d live tag value ret Lay Linked Head L Mode ltac:(lia)IB Dist IZ Room Nz NotLive Dead Sub Path Cut M T D V N P Run)|].
assert(Inc:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
unfold YuK;rewrite Inc;assert(E:(w2n pos+1=?0)=false)by(apply N.eqb_neq;lia);rewrite E;destruct rest as[|j rest].
- change(w2n frontier=2*w2n pos+1)in Bal;unfold YVd;rewrite Yq by lia;unfold cap,Yde in*;cbn[tl length];lia.
- change(w2n frontier=2*w2n pos+N.of_nat(S(S(length rest))))in Bal;rewrite !Nat2N.inj_succ in Bal;change(w2n frontier=2*(w2n pos+1)+N.of_nat(length rest) /\w2n frontier<=cap);lia.
Qed.
End QabM.
Module QabN.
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
Import QT QU QN QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 QaZ Qap Qbe QgI QeE QaL QdQ Qab QDu.
Import Parameters.
Import Qiy QDj QwX Qa9.
Import alignment.
Import Qat QYL Qhl QVu QwX QEB QabM QaaG QaaF.
Theorem Yd52 {F}(s t:state 64 F)r pos next i rest live bit ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord pos size stride cap ->Ydd s tab i next cap stride ->Yw2 s tab ns next live(i::rest) ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord i/\YdN t tab ks ns ord pos size stride cap/\ Ydd t tab(YrD rest)next cap stride/\Yw2 t tab ns next(fun j=>live j \/j=i)rest.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head(Free&ND&All&Link&Tail)Max M T Bit Run.
inversion All as[|? ? [Ix Dead]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:YkV s ns i 0(YrD rest))by(split;[exact Link|exact(Yd50 s r i M Low Al(proj1 Layout)B)]).
pose proof Layout as(R&KF&KN&P&W&Len&Str&Key&Ns&Count&Ord).
destruct(Yd0u s t tab ns ord i(YrD rest)cap bit ret R B(proj1 M)T Bit Free Nz L Ns Run)as(Id&Mark&Fields&Old&Orders).
destruct(Yd0t s t tab ns i(YrD rest)bit ret(proj1 M)T Bit Free Nz L Ns Run)as(_&_&Mem).
pose proof(Ycyo _ _ _ _ R)as Sep.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(HMem:forall off,off<88 ->Yl t tab off=if decide((tab+n2w off)%w=(tab+n2w 72)%w)then Word(YrD rest)else Yl s tab off).
{ intros off Small;unfold Yl;rewrite Mem,YXg;[reflexivity|].
intros(k&In&Eq);exact(YBb tab ns cap i(n2w k)off Sep B ltac:(destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity)Small Eq). }
assert(Slot:forall off w,off<88 ->off<>72 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small Diff[D V];split;[rewrite Dom;exact D|rewrite HMem by lia;destruct(decide _)as[E|E];[apply YdI in E;[lia|change(off<18446744073709551616);lia|reflexivity]|exact V]]. }
assert(H:Ydd t tab(YrD rest)next cap stride).
{ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
- split;[rewrite Dom;exact(proj1 Free)|rewrite HMem by lia;destruct(decide _);congruence].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto]. }
split;[exact Id|split;[unfold YdN;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]]].
split;[apply H;left;reflexivity|split;[exact Unique|split]].
- rewrite Forall_forall in Others|-*;intros j J;destruct(Others j J)as(JB&JD);split;[exact JB|intros[Live|Eq];[contradiction|subst j;contradiction]].
- apply(YcUP s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB;apply Old;[lia|intro E;subst j;contradiction|lia].
Qed.
End QabN.
Module QabO.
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
Import QT QU QN QBQ QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qad QN QT Qa7 QaZ Qap Qbe QgI QeE QaL QdQ Qab QDu.
Import Parameters.
Import QDj QwX Qa9.
Import alignment.
Import Qat QYL Qhl QVu QwX QEB QaAc.
Lemma Yd53 {F}(s t:state 64 F)r pos next live bit ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in YdN s tab ks ns ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\YdN t tab ks ns ord pos size stride cap/\ Ydd t tab(n2w 0)(next+n2w 1)%w cap stride/\Yw2 t tab ns(next+n2w 1)%w live[].
Proof.
intros a tab ks ns ord size stride cap Layout Head B M T Bit Run.
pose proof Layout as(R&KF&KN&P&W&Len&Str&Key&Ns&Count&Ord).
assert(U:YEg s tab next(n2w cap))by(intros off v Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(C:w2n(n2w cap:word 64)=cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|destruct R as(_&N&End);change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YbXG s t tab ns next(n2w cap)bit ret(proj1 M)T Bit U ltac:(now rewrite C)Ns Run)as(Id&Mem).
pose proof(Ycyo _ _ _ _ R)as Sep.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(HMem:forall off,off<88 ->Yl t tab off=if decide((tab+n2w off)%w=(tab+n2w 64)%w)then Word(next+n2w 1)%w else Yl s tab off).
{ intros off Small;unfold Yl;rewrite Mem,YXg;[reflexivity|].
intros(k&In&Eq);exact(YBb tab ns cap next(n2w k)off Sep B ltac:(destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity)Small Eq). }
assert(Slot:forall off w,off<88 ->off<>64 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small Diff[D V];split;[rewrite Dom;exact D|rewrite HMem by lia;destruct(decide _)as[E|E];[apply YdI in E;[lia|change(off<18446744073709551616);lia|reflexivity]|exact V]]. }
assert(H:Ydd t tab(n2w 0)(next+n2w 1)%w cap stride).
{ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
- apply Slot;[lia|discriminate|apply Head;auto].
- split;[rewrite Dom;exact(proj1(Head 64 next ltac:(auto)))|rewrite HMem by lia;destruct(decide _);congruence].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto]. }
split;[exact Id|split;[unfold YdN;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]]].
split;[apply H;left;reflexivity|split;[constructor|split;constructor]].
Qed.
End QabO.
Module QabP.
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
Import QT QU QN Qjj QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa QN QT Qt2 Qa7 QaZ Qap Qbe QgI QeE QAI Qfg QaL QdQ Qab QDu.
Import Parameters.
Import QDj QwX Qa9.
Import alignment.
Import Qat QYL Qhl QVu QP7 QwX QaDs Q6I Q5a.
Theorem Yd54 {F}(s t:state 64 F)r count next live slots ni nl n p ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in YdN s tab ks ns ord count size stride cap ->Ydd s tab(YrD slots)next cap stride ->Yw2 s tab ns next live slots ->w2n next<=cap+1 ->live ni ->live nl ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yvo,s)=(Some(panSem.Return ret),t) ->YdN t tab ks ns ord count size stride cap/\Ydd t tab(YrD slots)next cap stride/\Yw2 t tab ns next live slots.
Proof.
intros a tab ks ns ord size stride cap Layout Head(Free&ND&All&Links)Max Li Ll Ln Bi Bl Bn Bp T I L N P Run.
pose proof Layout as(R&KF&KN&Pos&W&Len&Str&Key&Ns&Count&Ord);pose proof R as(HR&NR&OR).
assert(Read:eval s(Ye9 40)=Some(ValWord ns))by(exact(YdB s tab 40 ns T(proj1 Ns)(proj2 Ns))).
pose proof(Ycyo _ _ _ _ R)as Sep.
assert(Slot:forall off w,off+8<=88 ->off<>56 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small Diff[D V];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
assert(Dist:(tab+n2w off)%w<>(tab+n2w 56)%w)by(intro E;apply YdI in E;[lia|change(off<18446744073709551616);lia|reflexivity]).
assert(Away:QHF.Yxq(tab+n2w off)%w ns((cap+1)*32))by(left;rewrite Yq by(pose proof(w2n_lt ns);lia);lia).
unfold Yl;rewrite(YbkZ s t tab ns ord cap ni nl n p ret(tab+n2w off)%w R Dist Away Bi Bl Bn Bp T Read I L N P Run);exact V. }
assert(H:Ydd t tab(YrD slots)next cap stride).
{ intros off v Case;apply Slot;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|exact(Head off v Case)]. }
split;[unfold YdN;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]].
split;[apply H;left;reflexivity|split;[exact ND|split;[exact All|]]].
apply(YcUP s t ns slots Links);intros j J;rewrite Forall_forall in All;destruct(All j J)as(JB&Dead);assert(BJ:w2n j<=cap)by lia.
destruct(YbYW s t tab ns ni nl n p ret T Read I L N P Run(Yb6 ns j(n2w 0)))as[Same|(v&Val&In)];[exact Same|exfalso].
assert(Hdr:(tab+n2w 56)%w<>Yb6 ns j(n2w 0))by(exact(YBb tab ns cap j(n2w 0)56 Sep BJ eq_refl eq_refl)).
unfold YTo in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:try contradiction.
all:match type of Eq with Yb6 _ ?i(n2w ?k)=_=>destruct(YbYP ns ord cap i j k 0 NR ltac:(assumption)BJ ltac:(reflexivity)ltac:(reflexivity)Eq)as[EI EO];first[discriminate EO|subst j;contradiction]end.
Qed.
End QabP.
Module QabQ.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI QeE QdQ Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QRn QabM QabN QabO.
Lemma Yd55 {F}(s:state 64 F)tab ns next live more slots:Yw2 s tab ns next live slots ->(forall j,more j ->live j) ->Yw2 s tab ns next more slots.
Proof. intros(H&U&All&Links)Sub;split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros j(B&Dead);split;[exact B|auto]. Qed.
Theorem Yd56 {F}(s t:state 64 F)r count frontier live nl rest d ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in let ni:=YUU frontier rest in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord count size stride cap ->Ydd s tab(YrD rest)frontier cap stride ->Yw2 s tab ns frontier(fun j=>live j \/j=nl)rest ->w2n frontier<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord ni/\YdN t tab ks ns ord count size stride cap/\ Ydd t tab(YrD(tl rest))(YVd frontier rest)cap stride/\ Yw2 t tab ns(YVd frontier rest)(Ylh live ni nl)(tl rest).
Proof.
intros a tab ks ns ord size stride cap ni Low Al Layout Head Pool Max M T D Run;destruct rest as[|j tail].
- exact(Yd53 s t r count frontier(Ylh live ni nl)d ret Layout Head Max M T D Run).
- destruct(Yd52 s t r count frontier j tail(fun i=>live i \/i=nl)d ret Low Al Layout Head Pool Max M T D Run)as(Id&Lay&H&New).
split;[exact Id|split;[exact Lay|split;[exact H|]]];apply(Yd55 t tab ns frontier _ _ tail New).
unfold ni,YUU,Ylh;tauto.
Qed.
End QabQ.
Module QabR.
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
Import QT QU QN Qax QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QaC QN QT Qa7 Qbg Qap Qbe QgI QeE QAI QdQ Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QRn QAI QabM QZh QabP QabQ.
Theorem Yd57 {F}(s t:state 64 F)r count frontier live nl rest n p d ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in let ni:=YUU frontier rest in let next:=YVd frontier rest in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord count size stride cap ->Ydd s tab(YrD rest)frontier cap stride ->Yw2 s tab ns frontier(fun j=>live j \/j=nl)rest ->w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->YdN t tab ks ns ord count size stride cap/\Ydd t tab(YrD(tl rest))next cap stride/\ Yw2 t tab ns next(Ylh live ni nl)(tl rest).
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd56 entry z r count frontier live nl rest d id Low Al Layout Head(Yd4Q s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call)as(-> &Lay&H&New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yw2 pre tab ns next(Ylh live ni nl)(tl rest))by(exact(Yd4Q z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "ni")ni)by(apply YaS).
assert(Lp:Ya pre(strlit "nl")nl)by(apply Yat;[discriminate|exact L]).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
assert(Z:Ylh live ni nl ni)by(right;left;reflexivity).
assert(Y:Ylh live ni nl nl)by(right;right;reflexivity).
assert(X:Ylh live ni nl n)by(left;exact Ln).
destruct(Yd54 pre fin r count next(Ylh live ni nl)(tl rest)ni nl n p ret Lay H PoolPre Max' Z Y X BI BL BN BP Tp Ip Lp Np Pp Tail)as(Lt&Ht&End).
split;[exact Lt|split;[exact Ht|exact(Yd4Q fin(YcX s fin(strlit "ni"))tab ns next(Ylh live ni nl)(tl rest)eq_refl eq_refl End)]].
Qed.
End QabR.
Module QabS.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI QeE QdQ Qab QDu.
Import Parameters.
Import Qiy QwX Qa9.
Import alignment.
Import Qat QYL Qhl QZb QwX QabM QabK.
Theorem Yd58 {F}(s t:state 64 F)r pos next i rest live value ret:let a:=table_arrays_at r in let tab:=Yo r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let size:=Yaw r in let stride:=table_stride r in let cap:=Yde a in sourceBase<=w2n tab ->aligned 3 ns ->YdN s tab ks ns ord pos size stride cap ->Ydd s tab i next cap stride ->Yw2 s tab ns next live(i::rest) ->w2n next<=cap ->w2n pos<cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord i/\globals t=globals s/\YdN t tab ks ns ord(pos+n2w 1)%w size stride cap/\ Ydd t tab(YrD rest)next cap stride/\Yw2 t tab ns next(fun j=>live j \/j=i)rest.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head(Free&ND&All&Link&Tail)Max Pos M T V Run.
inversion All as[|? ? [Ix Dead]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:YkV s ns i 0(YrD rest))by(split;[exact Link|exact(Yd50 s r i M Low Al(proj1 Layout)B)]).
destruct(YbZB s t tab i(YrD rest)next size stride ks ns ord pos cap value ret M T V Head Nz L B Pos Layout Run)as(Id&G&H&Lay).
destruct(Yd4y s t tab i(YrD rest)next size stride ks ns ord pos cap value ret M T V Head Nz L B Pos Layout Run)as(Old&_).
split;[exact Id|split;[exact G|split;[exact Lay|split;[exact H|]]]].
split;[apply H;left;reflexivity|split;[exact Unique|split]].
- rewrite Forall_forall in Others|-*;intros j J;destruct(Others j J)as(JB&JD);split;[exact JB|intros[Live|Eq];[contradiction|subst j;contradiction]].
- apply(YcUP s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB;apply Old;[lia|intro E;subst j;contradiction|lia].
Qed.
End QabS.
Module QabT.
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
Import QT QU QN Qax QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QaC QN QT Qa7 Qbg Qap Qbe QgI QeE QAI QdQ Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QND Q4a Q30 QRn Q55 QAI Q1I QZh QabR QabS QabM.
Theorem Yd59 {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let ni:=YUU frontier rest in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->YdN t tab(array_keys a)ns ord(pos+n2w 1)%w size(table_stride r)cap/\ Ydd t tab(YrD(tl rest))(YVd frontier rest)cap(table_stride r) /\ Yw2 t tab ns(YVd frontier rest)(Ylh live ni i)(tl rest) /\ YzU t tab ns ord(Yrn p ni root)(n2w size)(pos+n2w 1)%w cap(Ylh live ni i)(YmI tag ni i d bits) /\ YuK(pos+n2w 1)%w(YVd frontier rest)(tl rest) /\w2n(YVd frontier rest)<=cap.
Proof.
intros a ns tab size ord cap ni bits Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(Yd51 s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal&Balance&NewMax).
destruct Row as(Lay&Head&Pool&Bal&Nx&Bound&Linked&_).
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YuK in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YUU;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> &_)|(Alive&_)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd58 entry z r pos frontier i rest live value id Low Al Lay Head(Yd4Q s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> &G&Lz&Hz&Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(PoolPre:Yw2 pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(Yd4Q z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YI _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yat;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaS).
assert(Np:Ya pre(strlit "n")n)by(apply Yat;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yat;[discriminate|exact P]).
change(w2n(YVd frontier rest)<=cap)in NewMax.
assert(Fit:w2n(YVd frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
destruct(Yd57 pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail)as(Lt&Ht&Pt).
split;[exact Lt|split;[exact Ht|split;[exact(Yd4Q fin(YcX s fin(strlit "nl"))tab ns(YVd frontier rest)(Ylh live ni i)(tl rest)eq_refl eq_refl Pt)|exact(conj Journal(conj Balance NewMax))]]].
Qed.
End QabT.
Module QabU.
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
Import QiF Qaa Qad QN QT Qa7 Qap Qbe QgI Qab.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QYL Qhl QND QRn QabM.
Lemma Yd5A {F}(s:state 64 F)r pos frontier live tag i rest root:let ni:=YUU frontier rest in let next:=YVd frontier rest in YsP s r pos frontier live tag(i::rest)root ->0<w2n next/\forall j,Ylh live ni i j ->0<w2n j<w2n next.
Proof.
intros ni next(Layout&Head&Pool&Bal&Nx&Bound&_).
destruct Pool as(_&_&All&_);inversion All as[|? ? [Ix _]Tail];subst.
pose proof Layout as((_&_&Lim) &_);change(w2n Yy)with 2952790016 in Lim.
set(cap:=Yde(table_arrays_at r))in*.
assert(Fit:w2n frontier+1<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct rest as[|k tail].
- unfold next,YVd;rewrite Yq by exact Fit;unfold ni,YUU.
split;[lia|intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia]].
- inversion Tail as[|? ? [K _]Rem];subst;unfold next,YVd,ni,YUU;split;[lia|intros j[J|[->| ->]];auto].
Qed.
End QabU.
Module QabV.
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
Import QT QU QN Qax QBQ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa Qad QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE QaL QdQ QdH.
Import alignment.
Import QaC2 Q6U Q7T QnD QlV QnW QUG.
Theorem Yd5B {F} (s t:state 64 F)tab next frontier size stride keys nodes order pos cap value key ret:Ya s(strlit "key")key ->w2n key+size<=dimword 64 -> (w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) -> (forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab next frontier cap stride ->next<>n2w 0 ->w2n next<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall bit,w2n bit<size*8 ->Ydj t(slot_address keys next stride)bit=Ydj s key bit/\ forall old,old<>next ->w2n old<=cap ->Ydj t(slot_address keys old stride)bit=Ydj s(slot_address keys old stride)bit.
Proof.
intros Key SR Sep NoAlias M T V Head NZ Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y1G in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Head 72 next(or_introl eq_refl))as(Fd&Fv).
destruct(YbWa entry z tab next id eq_refl Fd Fv NZ Node)as(-> &Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply YdI in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdN pre tab keys nodes order pos size stride cap).
{ unfold YdN;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:Ya pre(strlit "key")key)by(apply Yat;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 72)%w ->Yio pre a=Yio s a).
{ intros a Safe;change(Yio z a=Yio entry a);unfold Yio,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node)as(Dom&_&End&_);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros bit B;destruct(Ybbs pre fin tab next size stride keys nodes order pos cap value key ret Cp Tp(YaS _ _ _)Kp SR Sep Vp(Y1N _ _ _ _ _ _ _ _ _ _ LayoutP Ix)Width Tail bit B)as(New&Prior).
set(j:=w2n bit/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
split.
- change(Ydj fin(slot_address keys next stride)bit=Ydj s key bit);rewrite New;unfold Ydj;rewrite Same by(apply NoAlias;exact J);reflexivity.
- intros old Dist Bound;assert(Product:w2n old*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Bound).
assert(OldRoom:w2n keys+w2n old*stride+size<=w2n nodes)by nia.
change(Ydj fin(slot_address keys old stride)bit=Ydj s(slot_address keys old stride)bit).
rewrite(Prior old Dist OldRoom);unfold Ydj;fold j.
rewrite Same;[reflexivity|intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq].
set(a:=byte_offset(slot_address keys old stride)j).
assert(A:w2n a=w2n keys+w2n old*stride+j)by(unfold a;apply Ybbr;pose proof(w2n_lt nodes);lia).
change(w2n a/8*8=w2n(tab+n2w 72)%w)in Eq;rewrite(Yq tab 72 ltac:(pose proof(w2n_lt keys);lia))in Eq;lia.
Qed.
End QabV.
Module QabW.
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
Import QT QU QN Qax QBQ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qad QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE Qe6 QaL QdQ QdH QUG Q6U QEB QaDh.
Theorem Yd5C {F} (s t:state 64 F)tab free next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab free next cap stride ->free<>n2w 0 ->w2n free<=cap ->w2n pos<cap ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n keys+w2n free*stride \/w2n keys+w2n free*stride+size<=w2n a) ->~YY0 nodes free a ->a<>Yf8 order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros M T V Head Nonzero Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y1G in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Head 72 free(or_introl eq_refl))as(Fd&Fv).
destruct(YbWa entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> &Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply YdI in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdN pre tab keys nodes order pos size stride cap).
{ unfold YdN;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(Y1N pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
intros a Away Out E D A;transitivity(memory pre a);[|exact(Outside a A)].
exact(YbkD pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail a Away Out E D).
Qed.
End QabW.
Module QabX.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QgI QeE Qfg QdH.
Import Q6R QlW Qiy QlA QoS.
Import alignment.
Import QnW QaCI QpY QnD Q7T QaB0 Q6C Q8B QdQ Qhg QabV QabK QabW.
Theorem Yd5D {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl successor frontier n witness d key side live tag value ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->Ydd s tab nl frontier cap stride ->nl<>n2w 0 ->YkV s nodes nl 0 successor ->YLx s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YBZ tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YWu t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head NZ NextLink Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges&Low&Room&_&Width&_);pose proof Ranges as(_&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite YA7 by(pose proof(w2n_lt nodes);nia);unfold YBZ,YbZq in Above;nia. }
assert(H72:forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w).
{ intros j J Eq;pose proof(proj1(YbZu tab nodes order cap key size Ranges Above SR j J))as Where.
rewrite Eq,Yq in Where by(pose proof(w2n_lt keys);lia);destruct Ranges as(Floor&_);lia. }
pose proof(Yd5B s t tab nl frontier size stride keys nodes order pos cap value key ret K SR Sep H72 M T V Head NZ B Pos Lay Run)as Copy.
destruct(Yd4y s t tab nl successor frontier size stride keys nodes order pos cap value ret M T V Head NZ NextLink B Pos Lay Run)as(Keep&_).
pose proof Tree as(O&_&Bound&_).
assert(Field:forall i off,live i ->off<32 ->memory t(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite<-E;exact L|exact J]).
assert(Tr:YLx t nodes root bits cap live tag).
{ apply(Y4g s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold Ylv;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->Ydj t(stored i)q=Ydj s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite<-Eq;exact L|exact(Bound i L)]. }
split;[exact(YbcJ s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
assert(Qsame:Ydj t key d=Ydj s key d).
{ set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YbZu tab nodes order cap key size Ranges Above SR j J)as(Loc& (Hdr&Node) &Ord).
unfold Ydj;fold j;f_equal;apply(YbYn _ _ _ _ _ Run).
apply(Yd5C s t tab nl frontier size stride keys nodes order pos cap value ret M T V Head NZ B Pos Lay Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n nl*stride \/w2n keys+w2n nl*stride+size<=w2n(byte_align(byte_offset key j))).
rewrite N.mul_add_distr_r,N.mul_1_l in Room;destruct Loc as[Ge|Le];[right|left];clear -Ge Room Prod Width||clear -Le Low;lia.
- intros(off&In&Eq);apply(Node nl off B ltac:(cbn[List.In]in In;lia));exact Eq.
- apply Ord;lia.
- apply Hdr;lia.
- apply H72;exact J. }
split;[now rewrite Qsame|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path&Leaf&_);destruct(Ybbn s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid&_).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End QabX.
Module QabY.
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
Import QT QU QN Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa QN QT Qa7 QaZ Qap Qbe QgI QaL QdH.
Import Q6R Qiy QEB.
Import alignment.
Import Q7T QaB0 Q8B QlV QaaF.
Definition Yd5E tab nodes cap cell:=YbYl tab nodes cap cell/\cell<>(tab+n2w 72)%w.
Lemma Yd5F tab nodes order cap a:Ynf tab nodes order cap ->w2n tab+88<=w2n a ->w2n a<w2n nodes ->Yd5E tab nodes cap(byte_align a).
Proof.
intros R Lo Hi;split;[exact(YbYm _ _ _ _ _ R Lo Hi)|intro E;apply(f_equal w2n)in E].
assert(Lane:w2n(byte_align a)=w2n a/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
rewrite Lane,(Yq tab 72 ltac:(pose proof(w2n_lt a);lia))in E;lia.
Qed.
Lemma Yd5G tab nodes order cap key size j:Ynf tab nodes order cap ->YBZ tab order cap key size ->w2n key+size<=dimword 64 ->j<size ->Yd5E tab nodes cap(byte_align(byte_offset key j)).
Proof.
intros R S Fit J;destruct(YbZu tab nodes order cap key size R S Fit j J)as(Loc&Away&_).
split;[exact Away|intro E;rewrite E,Yq in Loc by(destruct R as(Floor&_);pose proof(w2n_lt nodes);lia);destruct R as(Floor&_);lia].
Qed.
Lemma Yd5H {F}(s t:state 64 F)tab nodes i successor cap bit ret:w2n i<=cap ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Yan s tab 72 i ->i<>n2w 0 ->YkV s nodes i 0 successor ->Yan s tab 40 nodes ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->forall a,Yd5E tab nodes cap(byte_align a) ->Yio t a=Yio s a.
Proof.
intros B Code T Bit Head NZ Link Ns Run a((_&Nodes) &No72).
destruct(Yd0t s t tab nodes i successor bit ret Code T Bit Head NZ Link Ns Run)as(_&_&Mem).
apply(YbYn _ _ _ _ _ Run);rewrite Mem,YXg.
- destruct(decide _);congruence.
- intros(off&In&Eq);apply(Nodes i off B ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
End QabY.
Module QabZ.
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
Import QT QU QN Qax QZ Qhg QaCW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qad QN QT Qa7 Qbg QaZ Qap Qbe QgI QAI Qfg QaL QtZ QdH.
Import Q6R QlW Qiy QlA QRn Q55 QoS Q4a Q30.
Import alignment.
Import QnW QaCI QpY QnD Q7T QaCL Q8N QQl Q8B QabY QaaF QaaG.
Theorem Yd5I {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side successor ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in Yy9 s tab ni size stride keys nodes order count cap ->YLD s tab nodes order root(n2w size)pos nl cap live tag -> (forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YWu s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YBZ tab order cap key size ->w2n key+size<=dimword 64 ->Yan s tab 72 ni ->YkV s nodes ni 0 successor ->code s=Yi ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->Ywt t tab nodes order(Yrn p ni root)size count cap(Ylh live ni nl)(YmI tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root&Tree&TL&Back&Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts&Query&NewBit&Earlier)Room Width Above SR Head Link Code Bit T L N P K Run.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&Low&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yy)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(Yb6 nodes ni(n2w off))).
{ intros off Test;destruct(Yd0t entry z tab nodes ni successor d id Code eq_refl eq_refl Head IZ Link Ns Call)as(_&Dom&_);apply Dom;cbn[List.In];intuition congruence. }
destruct(Yd0u entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl Head IZ Link Ns Call)as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yy9 pre tab ni size stride keys nodes order count cap)by exact(YacS s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YbcM pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yl z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val&DomL);split;[unfold YfZ;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold YfZ;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v&E&Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(Yd5H entry z tab nodes ni successor cap d _ BI Code eq_refl eq_refl Head IZ Link Ns Call)as Bytes.
pose proof Ranges as(_&NR&OR);change(w2n Yy)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->Ydj pre(stored i)q=Ydj s(stored i)q).
{ intros i q B Q;change(Ydj pre)with(Ydj z);unfold Ydj;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply YA7;pose proof(w2n_lt nodes);nia).
apply(Yd5F _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite YA7 by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold Ylv;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(YbcJ s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located&Leaf&Part&Prefix&Opp).
assert(Witness:live witness)by(exact(proj1(Ybbn pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(Ywt fin tab nodes order(Yrn p ni root)size count cap(Ylh live ni nl)(YmI tag ni nl d bits)stored).
apply(Ybcq pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(Ydj z key d=Some side);unfold Ydj;rewrite Bytes;[exact Query|apply(Yd5G tab nodes order cap key size(w2n d/8)Ranges Above SR ltac:(apply N.Div0.div_lt_upper_bound;lia))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(Ydj pre(stored nl)q=Ydj pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact K].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
Qed.
End QabZ.
Module Qaba.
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
Import QT QU QN QBQ Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI QAI QaL QtZ QdH.
Import Q6R Qiy QRn Q55 Q4a Q30.
Import alignment.
Import QaCI QnD Q8N QQl Q8B QaCX QabZ.
Theorem Yd5J {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in Yy9 s tab ni size stride keys nodes order count cap ->YLD s tab nodes order root(n2w size)pos nl cap live tag -> (forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YWu s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YBZ tab order cap key size ->w2n key+size<=dimword 64 -> (YEg s tab ni(n2w cap) \/(Yan s tab 72 ni/\exists successor,YkV s nodes ni 0 successor)) ->code s=Yi ->Ya s(strlit "d")d ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->Ywt t tab nodes order(Yrn p ni root)size count cap(Ylh live ni nl)(YmI tag ni nl d bits)stored.
Proof.
intros bits stored count Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Mode Code Bit T L N P K Run.
destruct Mode as[Head|(Head&succ&Next)].
- exact(Ybcs s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Code Bit T L N P K Run).
- exact(Yd5I s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side succ ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Next Code Bit T L N P K Run).
Qed.
End Qaba.
Module Qabb.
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
Import QT QU QN Qax QBQ QQ Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa Qad QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE QAI Qfg QaL QdH.
Import Q6R QlW Qiy Q6U QdQ QRn Q55 QoS Q4a Q30.
Import alignment.
Import Parameters.
Import Q8N QaCI QnD QnW QQl QabX Qaba QZb QabK QY2.
Theorem Yd5K {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag key witness side value ret:let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab next frontier cap stride ->YkV s nodes next 0 successor -> ((successor=n2w 0/\ni=frontier) \/(successor=ni/\exists tail,YkV s nodes ni 0 tail)) ->w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YBZ tab order cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->Ywt t tab nodes order(Yrn p ni root)size count cap(Ylh live ni next)(YmI tag ni next d bits)stored.
Proof.
intros count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Link Mode B BI Dist IZ Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(YbZB entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(Yd4K entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Tag&E1&Back&KeepHeader&_).
destruct(Yd4y entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YEg pre tab ni(n2w cap) \/ (Yan pre tab 72 ni/\ exists tail,YkV pre nodes ni 0 tail)).
{ destruct Mode as[(-> & ->)|(-> &tail&Val)].
- left;intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as(Read&D);split;[unfold YfZ;change(memory pre)with(memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YLD pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(KeepHeader 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Yd5D entry z tab keys nodes order pos size stride cap root next successor frontier n witness d key side live tag value(ValWord next)Lay Head LZ Link Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&_&KeyRoom&_&Width&_).
change(Ywt fin tab nodes order(Yrn p ni root)size count cap(Ylh live ni next)(YmI tag ni next d bits)stored).
exact(Yd5J pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret(Y1N pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)Dist IZ LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact Bit])ltac:(apply Yat;[discriminate|exact T]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])ltac:(apply Yat;[discriminate|exact K])Tail).
Qed.
End Qabb.
Module Qabc.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa Qad QN QT Qa7 Qap Qbe QgI QAI Qab QDu.
Import Parameters.
Import QgR QwX Qa9.
Import alignment.
Import Qat QgR QYL Qhl QwX QND Q4a Q30 QRn Q55 QAI QaCI Qhg QaCY QnW QnD QaCc QaaI.
Theorem Yd5L {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>QnD.slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag[]root ->w2n frontier+2<=cap ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->YEQ s ns bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YBZ tab ord cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->YsP t r(pos+n2w 1)%w((ni+n2w 1)%w)(Ylh live ni frontier)(YmI tag ni frontier d bits)[](Yrn p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix)Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_&NR&OR) &_);change(w2n Yy)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite Yq by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite Yq by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold YuK in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> &_)|(J&_)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(Ybd0 s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret(conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt&Ht).
pose proof(Yd0x s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(Ybct s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&Pt&St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(YcUW t tab ns(ni+n2w 1)%w cap(table_stride r)_ Ht)|split]]].
- unfold YuK;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
End Qabc.
Module Qabd.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qa7 Qap Qbe QgI QAI Qab QDu.
Import Parameters.
Import Qiy QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QND Q4a Q30 QRn Q55 QAI QaCI QabM QabT QabU Qabb Qhg QnW QnD.
Theorem Yd5M {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let ni:=YUU frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>QnD.slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag(i::rest)root ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->YEQ s ns bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YBZ tab ord cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->YsP t r(pos+n2w 1)%w(YVd frontier rest)(Ylh live ni i)(YmI tag ni i d bits)(tl rest)(Yrn p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct(Yd59 s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(LayT&HT&PoolT&LinkedT&BalanceT&MaxT).
destruct(Yd5A s r pos frontier live tag i rest root Row)as(NxT&BoundT).
destruct Row as(Lay&Head& (Free&ND&All&Link&More) &Bal&Nx&Bound&Linked&Part&Prefix).
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead]Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:Ynf tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_&Nodes&End);change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:YkV s ns i 0(YrD rest))by(split;[exact Link|exact(Yd50 s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold YuK in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((YrD rest=n2w 0/\ni=frontier) \/ (YrD rest=ni/\exists tail,YkV s ns ni 0 tail)) /\ w2n ni<=cap/\ni<>i/\ni<>n2w 0/\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap/\frontier<>i/\frontier<>n2w 0/\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ]Later];subst;destruct More as(JLink&Links);unfold ni,YUU;split.
+right;split;[reflexivity|exists(YrD rest);split;[exact JLink|exact(Yd50 s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode&IB&Dist&IZ&NotLive).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct(Yd5K s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(YrD rest)frontier ni n p d live tag key witness side value ret Lay(proj1 Linked)Head L Mode ltac:(lia)IB Dist IZ Room Nz NZ NotLive Dead Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&PT&ST).
split;[exact LayT|split;[exact HT|split;[exact PoolT|split;[exact BalanceT|split;[exact(conj NxT MaxT)|split;[exact BoundT|exact(conj LinkedT(conj PT ST))]]]]]].
Qed.
End Qabd.
