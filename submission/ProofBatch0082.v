From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0026 ProofBatch0032 ProofBatch0003 ProofBatch0039 ProofBatch0021 ProofBatch0011 ProofBatch0012 ProofBatch0007 ProofBatch0055 ProofBatch0018 ProofBatch0076 ProofBatch0057 ProofBatch0046 ProofBatch0066 ProofBatch0002 ProofBatch0006 ProofBatch0024 ProofBatch0063 ProofBatch0073 ProofBatch0040 ProofBatch0045 ProofBatch0065 ProofBatch0013 ProofBatch0059 ProofBatch0023 ProofBatch0038 ProofBatch0041 ProofBatch0025 ProofBatch0036 ProofBatch0081 ProofBatch0035 ProofBatch0064 ProofBatch0005 ProofBatch0010 ProofBatch0078 ProofBatch0009 ProofBatch0062 ProofBatch0051 ProofBatch0056 ProofBatch0014 ProofBatch0034 ProofBatch0072 ProofBatch0022 ProofBatch0049 ProofBatch0047 ProofBatch0054 ProofBatch0028 ProofBatch0037 ProofBatch0008 ProofBatch0058 ProofBatch0075 ProofBatch0074 ProofBatch0019 ProofBatch0077 ProofBatch0067 ProofBatch0071 ProofBatch0001 ProofBatch0060 ProofBatch0069 ProofBatch0052 ProofBatch0053 ProofBatch0061 ProofBatch0044 ProofBatch0050 ProofBatch0020 ProofBatch0029 ProofBatch0042 ProofBatch0043 ProofBatch0068 ProofBatch0070 ProofBatch0079 ProofBatch0080 ProofBatch0017 ProofBatch0015 ProofBatch0027 ProofBatch0030 ProofBatch0031 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.finite_maps Require finite_map alist.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib Require ZArith.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
Module QbAv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qbr Qda QaS Qfx Qad Qjq Qae QQ QJ.
Import alignment.
Import finite_map.
Open Scope N_scope.
Import ProtectedGlobal Qa2 QcB Qbs QiS.
Import Parameters.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Abbreviation append:=(Yh guestFn_log_append).
Local Definition helpers:=map strlit["memcpy";"memzero";"bswap64";"st_be32";"st_be64";"u256_to_be32";"u256_is_zero";"lst_push";"log_append"].
Local Definition table:=fold_left YqW helpers YNk.
Local Definition YfAN:=map strlit["bs";"ts";"bal_accounts";"bal_idx_accts"].
Local Example log_effects:forallb(fun p=>arena_check table p&&forallb(fun k=>call_global_check k(preserves_key k 8)p)YfAN)[emitter;append]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfAO {F}(s t:state 64 F)b hp ret:List.In b[emitter;append] ->mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(b,s)=(Some(panSem.Return ret),t) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->exists top,table_heap_frame s t hp top/\ FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts").
Proof.
intros In M Ptr Al Limit E Words;pose proof log_effects as Tests;apply forallb_forall with(x:=b)in Tests;[|exact In].
apply andb_true_iff in Tests as(Arena&Keys).
assert(Frontier:@Y7D(YaK(w2n hp))F b).
{ refine(Ypr _(YsV(w2n hp))_ _ _ Arena).
exact(Ypm YqW(@YsZ(YaK(w2n hp))F) (@YDq(YaK(w2n hp))(YsV(w2n hp))F)helpers YNk(YbJi(w2n hp))). }
assert(Alignment:@Y7D YzP F b).
{ refine(Ypr _ Y6W _ _ _ Arena).
exact(Ypm YqW(@YsZ YzP F) (@YDq YzP Y6W F)helpers YNk Ybkf). }
destruct(Frontier s t _ M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))E Logic.I)as(top&End&Span).
destruct(Alignment s t _ M(ex_intro _ hp(conj Ptr Al))E Logic.I)as(w&W&Alw);rewrite End in W;injection W as<-.
assert(Names:forall k,List.In k YfAN ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(YbN k _(YbK k 8)_(proj1(forallb_forall _ _)Keys k K)s t _(proj1 M)E). }
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exists top;split;[constructor|split];try assumption;apply Names;cbn;tauto.
Qed.
Import Qao.
Import lemmas.
End QbAv.
Module QbAw.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QaS QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YMw:=(Yh guestFn_emit_transfer_log).
Import Qc7 Qaq QbAs QbAr QJt QaW QqD Qbb Qrl Qaa QU Qq1 Qad.
Import finite_map.
Import lemmas.
Import QbJ Qdu QbAt QbAu QbAv QaEf QcB Qbs Qae QpM QfM QfO QdK QZ QiS QvY QfI Qaj Qab QQ.
Import Parameters.
Local Abbreviation append:=(Yh guestFn_log_append).
Local Definition names:=map strlit["u256_is_zero";"alloc";"memcpy";"memzero";"u256_to_be32";"log_append"].
Local Definition allows f:=existsb(fun k=>bool_decide(k=f))names.
Local Definition leaf q:=Yqd q||YfA4 q.
Local Example log_checked:Ye8 leaf allows YMw=true/\forallb YeY names=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example encode_decl:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example YbAG:collect_sites YfAD YMw=[Call(Some(None,None))(strlit "u256_to_be32")[Var Local(strlit "amount");Var Local(strlit "data")]].
Proof. reflexivity. Qed.
Definition YfAP {F}(en:state 64 F):=forall q x args b ls rt,lreach YMw en q x ->YN q(strlit "log_append")args ->entry_call x(strlit "log_append")args b ls rt ->let call:=set_locals ls(dec_clock x)in exists ev log l data,b=append/\Ya call(strlit "e")ev/\Ya call(strlit "log")log/\ Yl call ev 88=Word l/\Yl call l 0=Word data/\Yl call l 8=Word(n2w 0) /\Yl call l 16=Word(n2w 4) /\ scratchStart<=w2n data/\w2n data+32<=w2n l/\w2n l+24<=w2n ev.
Theorem YfAQ {F}(en t:state 64 F)hp ret:mapped en ->Yiq en(strlit "vm_system_address") ->Yn en hp ->w2n hp<=w2n Yy ->YfAP en ->evaluate(YMw,en)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros M Sys H Max Layout Run a Low.
assert(Floor:YaK(w2n hp)(globals en))by(exists hp;split;[exact H|lia]).
set(P:=fun x:state 64 F=>memory x a=memory en a).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y).
{ intros x y D Prev;unfold P in*;now rewrite(f_equal fst D:memory y=memory x). }
refine(YetV YMw en P Same leaf allows _ _ YMw(proj1 log_checked)en _ t(lr0 _ _)eq_refl Run Logic.I).
- intros q L;apply orb_true_iff in L as[Pure|Put].
+exact(ProofBatch0063.QfM.YdgO YMw en P Same(proj1 M)q Pure).
+intros x r y At Prior Ex Flow;unfold P in*;rewrite(YfAH en x y(w2n hp)q r a(proj1 M)Sys Floor At Put Ex Flow Low);exact Prior.
- intros q f args Good Here x b ls rt r y At Prior Enter Ex Flow.
apply existsb_exists in Good as(k&K&Eq);apply bool_decide_spec in Eq;subst k.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
destruct(YcN x y f args b ls rt r C(proj1(forallb_forall _ _)(proj2 log_checked)f K)Enter Ex Flow)as(value& ->).
unfold P in*;transitivity(memory x a);[|exact Prior].
destruct K as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+destruct Enter as(vs&_&L&_);rewrite C in L.
exact(f_equal(fun z=>fst z a)(@YtZ F 2(strlit "u256_is_zero")eq_refl vs b ls rt L(set_locals ls(dec_clock x))y _ C Ex)).
+destruct Enter as(vs&_&L&_);rewrite C in L;exact(f_equal(fun m=>m a)(YbnX vs b ls rt(dec_clock x)y value L C Ex)).
+refine(YfAM en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
+refine(YfAM en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
+assert(Mark:YfAD q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(proj2(proj2(YfAE en x(w2n hp)q(proj1 M)Floor At))Mark)as(data&D&B&High).
pose proof(ProofBatch0073.QJt.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite YbAG in Places;destruct Places as[<-|[]].
destruct Here as(_&Args);subst args.
destruct(Ydv x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter encode_decl eq_refl eq_refl)as(out& -> &Ep&Out).
change(Ya x(strlit "data")out)in Ep;unfold Ya in Ep,D;rewrite D in Ep;injection Ep as<-.
apply(proj2(YdNg(set_locals ls(dec_clock x))y data value C Out ltac:(pose proof(w2n_lt Yy);lia)Ex));left;lia.
+destruct(Layout q x args b ls rt At Here Enter)as(ev&log&l&data& -> &Ev&Lg&L&D&N&Cap&Above&Gap&Span).
apply(YcNF(set_locals ls(dec_clock x))y ev log l data(n2w 0)(n2w 4)value C Ev Lg L D N Cap ltac:(vm_compute;reflexivity)Ex a).
*intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(w2n_lt ev);lia);change(w2n Yy)with scratchStart in Max;lia.
*rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst a;change(w2n Yy)with scratchStart in Max;lia.
Qed.
Import QcB.
Theorem YfAR {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word64->Prop)ret:let reg:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in mapped en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->Yiq en(strlit "vm_system_address") ->YfAP en ->evaluate(YMw,en)=(Some(panSem.Return ret),t) ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg M Init Owned Room Before Sys Layout Run.
pose proof(proj1 Init)as(h&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(YfAQ en t h ret M Sys Ptr Max Layout Run)as Words.
destruct(YfAO en t YMw h ret(or_introl eq_refl)M Ptr Al Max Run Words)as(top&Frame&Names&Ix).
split;[exact(Yhr en t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M Init Owned Room Frame Names Ix)|].
intros a A;apply Words;pose proof(Before a A);pose proof(Fits _ _ Owned);lia.
Qed.
End QbAw.
Module QbAx.
Import Base.
Import words.
Import mlstring.
Import panLang.
Import panSem.
Import QaM QJ SiteTracker QT.
Open Scope N_scope.
Section LinearPrefix.
Variables(mark atom:prog 64->bool) (binding:funname->bool).
Fixpoint lexical_spine_frame_check(p:prog 64):bool:=if mark p then true else match p with|Seq a b=>atom a&&lexical_spine_frame_check b|Dec _ _ _ b=>lexical_spine_frame_check b|DecCall _ _ f _ b=>binding f&&lexical_spine_frame_check b|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(cell:word 64).
Hypothesis atoms:forall p s t,lreach root start p s ->atom p=true ->evaluate(p,s)=(None,t) ->memory t cell=memory s cell.
Hypothesis calls:forall k sh f args tail s b ls rt value mid,lreach root start(DecCall k sh f args tail)s ->binding f=true ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->memory mid cell=memory s cell.
Theorem YfAS p(s finish:state 64 F)target:lexical_spine_frame_check p=true ->lreach root start p s ->caller_path mark target finish p s ->memory finish cell=memory s cell.
Proof.
intros Check Visit Path;induction Path as[ |key sh e body st val Unmarked Eval Shape Tail IH|left right st mid Unmarked Eval Tail IH|key sh f args body st pc ls rt val mid Unmarked Entry Eval Shape Ret Tail IH].
- reflexivity.
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
assert(At:lreach root start body(set_var key val st)).
{ exact(lrs _ _ _ _ _ _ Visit(l_dec _ _ _ _ _ _ Eval Shape)). }
exact(IH Check At).
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
apply andb_true_iff in Check as(Left&Right).
pose proof(atoms left st mid(lrs _ _ _ _ _ _ Visit(l_seql _ _ _))Left Eval)as Before.
exact(eq_trans(IH Right(lrs _ _ _ _ _ _ Visit(l_seqr _ _ _ _ Eval)))Before).
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
apply andb_true_iff in Check as(Call&Rest).
pose proof(calls key sh f args body st pc ls rt val mid Visit Call Entry Eval)as Before.
exact(eq_trans(IH Rest(lrs _ _ _ _ _ _ Visit(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Eval Shape Ret)))Before).
Qed.
End LinearPrefix.
End QbAx.
Module QbAy.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY Qaj9 Qfn Qbk Qaan Qa2b Qft QaA QfI Qak Qab QJ Qaq Qaf QN QT QU QG QcV.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition YfAT:=Yh guestFn_move_ether.
Local Definition YfAU key:list(exp 64):= [panLang.Load Yht(Op asm.Add[Var Local key;Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition YfAV key addr tail:prog 64:=DecCall key One(strlit "get_account")[Var Local addr]tail.
Local Definition YfAW key addr:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local addr;Var Local key].
Local Definition YfAX:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition YfAY:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")(YfAU(strlit "r")).
Local Definition YfAZ:prog 64:=YfAV(strlit "r")(strlit "recipient") (Seq(YdbA(strlit "r"))(Seq YfAY(Seq(Ydb8(strlit "r"))(Seq(YfAW(strlit "r")(strlit "recipient"))YfAX)))).
Local Definition YfAa:prog 64:=DecCall(strlit "nb")Yht(strlit "u256_sub")(YfAU(strlit "s")) (Seq(Ydb8(strlit "s"))(Seq(YfAW(strlit "s")(strlit "sender"))YfAZ)).
Local Definition YfAb:prog 64:=If(Cmp asm.NotEqual(Var Local(strlit "lt"))(Const(n2w 0))) (Raise(strlit "StateErr")(Const(n2w 4)))panLang.Skip.
Local Definition YfAc:prog 64:=DecCall(strlit "lt")One(strlit "u256_lt")(YfAU(strlit "s")) (Seq YfAb(Seq(YdbA(strlit "s"))YfAa)).
Local Example move_ether_shape:YfAT=YfAV(strlit "s")(strlit "sender")YfAc.
Proof. reflexivity. Qed.
Local Example get_account_decl:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example commit_decl:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example add_decl:FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",Yht);(strlit "b",Yht)],(Yh guestFn_u256_add,Yht)).
Proof. vm_compute;reflexivity. Qed.
Local Example move_decl:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Yht)],(YfAT,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi YfAT.
Definition YfAd {F} root(start:state 64 F)a:Prop:=forall body s t value, (body=Yh guestFn_get_account \/body=Yh guestFn_modify_state_commit) ->reached root start body s ->evaluate(body,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Local Lemma YfAe {F} root(start s t:state 64 F)key addr tail ret a:code s=Yi ->YfAd root start a ->reached root start(YfAV key addr tail)s ->evaluate(YfAV key addr tail,s)=(Some(panSem.Return ret),t) ->exists en last:state 64 F,reached root start tail en/\ evaluate(tail,en)=(Some(panSem.Return ret),last) /\memory en a=memory s a/\ memory t a=memory last a.
Proof.
intros Code Summary At Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof(Yak s _ _ _ _ _ _ _ _ Code get_account_decl Lookup)as ->.
lazymatch type of Tail with evaluate(_,?u)=_=>exists u,last end.
split;[exact Post|split;[exact Tail|split;[|exact(f_equal(fun x=>memory x a)Frame)]]].
exact(Summary _ _ mid value(or_introl eq_refl)Read Get).
Qed.
Local Lemma YfAf {F} root(start s t:state 64 F)key addr a:code s=Yi ->YfAd root start a ->reached root start(YfAW key addr)s ->evaluate(YfAW key addr,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Code Summary At Run.
destruct(Ydi s t None(strlit "modify_state_commit")[Var Local addr;Var Local key]Run)as(body&ls&rt&value&out&Enter&Body&Frame&_).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak s _ _ _ _ _ _ _ _ Code commit_decl Lookup)as ->.
assert(Visit:reached root start(Yh guestFn_modify_state_commit) (set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter)). }
change(memory(Yj t)a=memory s a);rewrite Frame.
exact(Summary _ _ out value(or_intror eq_refl)Visit Body).
Qed.
Local Lemma YfAg {F} root(start s t:state 64 F)p q ret:no_return p=true ->reached root start(Seq p q)s ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(panSem.Return ret),t) /\ reached root start p s/\reached root start q mid.
Proof.
intros No At Run.
destruct(YdA _ _ _ _ _(fun s t value E=>no_return_sound(p,s)No _ _ E value eq_refl)Run)as(mid&First&Rest).
exists mid;split;[exact First|split;[exact Rest|split]].
- exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)).
- exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First)).
Qed.
Local Lemma YfAh {F}(s t:state 64 F):evaluate(YfAb,s)=(None,t) ->memory t=memory s.
Proof.
unfold YfAb;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body].
- repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
- intros[= <-];reflexivity.
Qed.
Local Lemma YfAi input ctxt initial k root scope s t ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in code start=Yi ->reached QG.entry_call start root scope ->YfAd root scope a ->scratchStart<=w2n a ->reached root scope YfAZ s ->evaluate(YfAZ,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros D start Code Root Summary Above At Run.
pose proof(YJ QG.entry_call start Code _ _ Root)as ScopeCode.
destruct(YfAe root scope s t _ _ _ ret a(YJ root scope ScopeCode _ _ At)Summary At Run)as(en&final&En&Tail&Before&Exit).
destruct(YfAg _ _ _ _(YdbA(strlit "r"))_ ret eq_refl En Tail)as(mid&Copy&Next&AtCopy&AtNext).
destruct(YdbB input ctxt initial k(strlit "r")en mid a D(reached_trans _ _ _ _ _ _ Root AtCopy) (YJ root scope ScopeCode _ _ AtCopy)Above Copy)as(base&Bound&Fit&Copied).
destruct(YfAg _ _ _ _ YfAY _ ret eq_refl AtNext Next)as(sum&Add&StoreTail&AtAdd&AtStore).
pose proof(YJ root scope ScopeCode _ _ AtAdd)as Cm.
destruct(Ydi mid sum(Some(strlit "nb"))(strlit "u256_add")(YfAU(strlit "r"))Add)as(body&ls&rt&value&out& (vs&Args&Lookup&Clock) &Pure&Frame&Bind).
rewrite Cm in Lookup.
pose proof(@YtZ _ 8(strlit "u256_add")eq_refl vs body ls rt Lookup(set_locals ls(dec_clock mid))out _ Cm Pure)as Same.
assert(SumMemory:memory sum=memory mid).
{ change(memory(Yj sum)=memory mid);rewrite Frame;exact(f_equal fst Same). }
assert(Ptr:Ya sum(strlit "r")base).
{ unfold Ya in*;rewrite Bind;cbn[YE8];rewrite FLOOKUP_UPDATE;exact Bound. }
destruct(YaUL mid sum(strlit "nb")(strlit "u256_add")(YfAU(strlit "r"))_ _ _ ltac:(rewrite Cm;exact add_decl)Add)as(word&Value&Shape).
destruct(YfAg _ _ _ _(Ydb8(strlit "r"))_ ret eq_refl AtStore StoreTail)as(updated&Write&CommitTail&_&CommitAt).
pose proof(Ydb9 sum updated(strlit "r")base word a Ptr Value Shape Fit Above Write)as Record.
destruct(YfAg _ _ _ _(YfAW(strlit "r")(strlit "recipient"))_ ret eq_refl CommitAt CommitTail)as(committed&Commit&Return&Reached&_).
pose proof(YfAf root scope updated committed(strlit "r")(strlit "recipient")a(YJ root scope ScopeCode _ _ Reached)Summary Reached Commit)as Cmtd.
change(evaluate(panLang.Return(Const(n2w 0)),committed)=(Some(panSem.Return ret),final))in Return.
apply Yp4 in Return;subst final.
rewrite Exit;change(memory committed a=memory s a).
rewrite Cmtd,Record,SumMemory,Copied,Before;reflexivity.
Qed.
Theorem YfAj input ctxt initial k root scope s t ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in code start=Yi ->reached QG.entry_call start root scope ->YfAd root scope a ->scratchStart<=w2n a ->reached root scope YfAT s ->evaluate(YfAT,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros D start Code Root Summary Above At Run;rewrite move_ether_shape in At,Run.
pose proof(YJ QG.entry_call start Code _ _ Root)as ScopeCode.
destruct(YfAe root scope s t _ _ _ ret a(YJ root scope ScopeCode _ _ At)Summary At Run)as(en&final&En&Tail&Before&Exit).
destruct(Yff _ _ _ _ _ _ _ _ _ _ En Tail)as(vs&body&ls&rt&flag&out&last&A&L&_&Pure&AtTest&TestTail&Last&_).
pose proof(YJ root scope ScopeCode _ _ En)as Ce.
rewrite Ce in L.
pose proof(@YtZ _ 8(strlit "u256_lt")eq_refl vs body ls rt L(set_locals ls(dec_clock en))out _ Ce Pure)as TestMem.
lazymatch type of TestTail with evaluate(_,?state)=_=>set(tested:=state)in*end.
destruct(YfAg _ _ _ _ YfAb _ ret eq_refl AtTest TestTail)as(passed&Test&Continue&_&Passed).
destruct(YfAg _ _ _ _(YdbA(strlit "s"))_ ret eq_refl Passed Continue)as(copied&Copy&Sub&AtCopy&AtSub).
destruct(YdbB input ctxt initial k(strlit "s")passed copied a D(reached_trans _ _ _ _ _ _ Root AtCopy) (YJ root scope ScopeCode _ _ AtCopy)Above Copy)as(base&Bound&Fit&CopyMem).
destruct(Yff _ _ _ _ _ _ _ _ _ _ AtSub Sub)as(vs1&b1&ls1&rt1&word&result&post&A1&L1&_&Pure1&AtStore&StoreTail&End&_).
pose proof(YUH(strlit "nb")Yht(strlit "u256_sub") (YfAU(strlit "s"))_ copied last ret vs1 b1 ls1 rt1 word result Sub A1 L1 Pure1)as Shape.
pose proof(YJ root scope ScopeCode _ _ AtSub)as Cs.
rewrite Cs in L1.
pose proof(@YtZ _ 8(strlit "u256_sub")eq_refl vs1 b1 ls1 rt1 L1(set_locals ls1(dec_clock copied))result _ Cs Pure1)as SubMem.
lazymatch type of StoreTail with evaluate(_,?state)=_=>set(bound:=state)in*end.
assert(Ptr:Ya bound(strlit "s")base).
{ unfold bound,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bound. }
assert(Value:FLOOKUP(locals bound)(strlit "nb")=Some word).
{ unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YfAg _ _ _ _(Ydb8(strlit "s"))_ ret eq_refl AtStore StoreTail)as(updated&Write&CommitTail&_&CommitAt).
pose proof(Ydb9 bound updated(strlit "s")base word a Ptr Value Shape Fit Above Write)as StoreMem.
destruct(YfAg _ _ _ _(YfAW(strlit "s")(strlit "sender"))_ ret eq_refl CommitAt CommitTail)as(committed&Commit&Recip&Reached&R).
pose proof(YfAf root scope updated committed(strlit "s")(strlit "sender")a(YJ root scope ScopeCode _ _ Reached)Summary Reached Commit)as CommitMem.
rewrite Exit;change(memory(Yj final)a=memory s a);rewrite Last.
change(memory(Yj last)a=memory s a);rewrite End.
change(memory post a=memory s a).
rewrite(YfAi input ctxt initial k root scope committed post ret a D Code Root Summary Above R Recip),CommitMem,StoreMem.
change(memory result a=memory s a).
pose proof(f_equal fst SubMem)as SubSame.
change(memory result=memory copied)in SubSame.
rewrite SubSame,CopyMem,(YfAh _ _ Test).
pose proof(f_equal fst TestMem)as TestSame.
change(memory out=memory en)in TestSame.
change(memory out a=memory s a);rewrite TestSame;exact Before.
Qed.
Import QfO QaU QY.
Local Example move_ether_quiet:YeY(strlit "move_ether")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfAk input ctxt initial k site caller args body ls rt a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in code start=Yi ->reached QG.entry_call start site caller ->YN site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt -> (reached QG.entry_call start YfAT(set_locals ls(dec_clock caller)) ->YfAd YfAT(set_locals ls(dec_clock caller))a) ->scratchStart<=w2n a ->forall outcome t,evaluate(body,set_locals ls(dec_clock caller))=(outcome,t) ->Yah outcome ->memory t a=memory caller a.
Proof.
intros D start Code Visit Called Entry Summary Above outcome t Run Flow.
pose proof(YJ _ _ Code _ _ Visit)as CallerCode.
destruct outcome as[[| | | |ret|tag payload|event]|];cbn[Yah]in Flow;try contradiction.
2:{ subst tag;exfalso.
pose proof(Ysy caller(strlit "move_ether")args body ls rt CallerCode Entry move_ether_quiet)as Quiet.
exact(Yj1(body,set_locals ls(dec_clock caller))CallerCode Quiet _ _ Run payload eq_refl). }
pose proof Entry as(vs&Args&Lookup&Tick).
pose proof(Yak caller _ _ _ _ _ _ _ _ CallerCode move_decl Lookup)as ->.
assert(Edge:child_run site caller YfAT(set_locals ls(dec_clock caller))).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_child _ _ _ _ _ _ Visit Edge)as Actual.
exact(YfAj input ctxt initial k YfAT(set_locals ls(dec_clock caller))(set_locals ls(dec_clock caller))t ret a D Code Actual(Summary Actual)Above(reached_root _ _)Run).
Qed.
End QbAy.
Module Qjz.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QzE QdC QbAy Qje QiS Qao QacV QWM Qbc QaU QJ Qaq Qaf QY QG QN QT Qav Qd2.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfAl(p:prog 64):bool:=match p with Call _ f _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.
Local Definition YfAm:=let fs:=call_closure 5000[](Qd2.callees prologue)in fun f=>existsb(fun g=>bool_decide(g=f))fs.
Local Definition YfAn f:=prologue_reads f||bool_decide(f=strlit "move_ether").
Local Example transfer_prefix_checked:forallb(YaF YfAl YfAm)(functions guestAst)=true/\ reached_prefix_check YfAl YfAm(arithmetic_read_only prologue_reads)YfAn prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YfAo {F}(start en:state 64 F)a:Prop:=forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->reached QG.entry_call start(Yh guestFn_move_ether)(set_locals ls(dec_clock s)) ->YfAd(Yh guestFn_move_ether)(set_locals ls(dec_clock s))a.
Definition YxF {F}(en:state 64 F)a:=forall site caller args body ls rt,reached prologue en site caller ->YN site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock caller))=(outcome,t) ->Yah outcome ->memory t a=memory caller a.
Lemma YfAp input ctxt initial k en a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start prologue en ->scratchStart<=w2n a ->YfAo start en a ->YxF en a.
Proof.
intros D start Pro High Sites p s args b ls sh At Here Enter.
exact(YfAk input ctxt initial k p s args b ls sh a D(evaluate_decls_functions _ guestAst initial D)(reached_trans _ _ _ _ _ _ Pro At)Here Enter(Sites p s args b ls sh At Here Enter)High).
Qed.
Theorem YfAq input ctxt initial k en s site a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start prologue en ->YxF en a ->scratchStart<=w2n a ->reached prologue en site s ->YfAl site=true ->memory s a=memory en a.
Proof.
intros D start Root Transfer Above Visit Here.
assert(C0:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(YJ _ _ C0 _ _ Root)as C.
pose proof(transfer_prefix_checked)as(Closed&Prefix).
refine(reached_prefix_sound YfAl YfAm(arithmetic_read_only prologue_reads)YfAn prologue en(Ynp a(memory en a))(Yx2 a(memory en a))_ _ Closed prologue Prefix en site s C(reached_root _ _)eq_refl Visit Here).
- intros p Pure u outcome t At Prior Run Flow.
apply(Yx2 _ _ u t);[|exact Prior].
exact(YdD prologue_reads YbNF p Pure u t outcome(YJ _ _ C _ _ At)Run).
- intros p f args Summary Called u body ls rt outcome t At Prior Enter Run Flow.
unfold YfAn in Summary;apply orb_true_iff in Summary as[Pure|Move].
+pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(YJ _ _ C _ _ At)as Cu;rewrite Cu in Lookup.
apply(Yx2 _ _ u t);[|exact Prior].
exact(YbNF f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
+apply bool_decide_spec in Move;subst f;unfold Ynp in*.
rewrite(Transfer p u args body ls rt At Called Enter outcome t Run Flow).
exact Prior.
Qed.
Theorem YfAr input ctxt initial k en site s ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start prologue en ->YH ev ->Yhw en ev a -> (forall cell,w2n a<w2n cell ->YxF en cell) ->scratchStart<=w2n a ->reached prologue en site s ->YfAl site=true ->Yhw s ev a.
Proof.
intros D start Root Record Logs Transfer Above Visit Here.
apply(Yuy en s ev a Record Logs).
intros cell Later;assert(High:scratchStart<=w2n cell)by lia.
exact(YfAq input ctxt initial k en s site cell D Root(Transfer cell Later)High Visit Here).
Qed.
End Qjz.
Module QbAz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav QaW QcC Qbg Qd2 Qjz QdC Qaq QJ QN.
Open Scope N_scope.
Local Definition emit_name:=strlit "emit_transfer_log".
Local Definition emit_body:=Yh guestFn_emit_transfer_log.
Local Definition emitting f:=bool_decide(f=emit_name).
Local Definition emit_mark(p:prog 64):bool:=match p with|DecCall k One f[Var Local amount] (Seq(If _(panLang.Return _)Skip) (DecCall log One alloc[Const bytes]_)) =>bool_decide(k=strlit "z")&&bool_decide(f=strlit "u256_is_zero")&&bool_decide(amount=strlit "amount")&&bool_decide(log=strlit "log")&&bool_decide(alloc=strlit "alloc")&&bool_decide(bytes=n2w 40) |_=>false end.
Local Definition append_mark(p:prog 64):bool:=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append") |_=>false end.
Local Definition YfAs(p:prog 64):bool:=match p with DecCall _ _ f _ _=>emitting f|_=>false end.
Local Definition YfAt:=Eval vm_compute in call_closure 5000[](Qd2.callees prologue).
Local Definition YfAu f:=existsb(fun n=>bool_decide(n=f))YfAt.
Local Example append_needs_emit:forallb(cut_entry emit_mark append_mark YfAu)(functions guestAst)=true/\ Yfu emit_mark append_mark YfAu prologue=true/\ YeM emit_mark prologue=[emit_body].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example append_emit_incoming:forallb(Yrn emit_mark emitting)(functions guestAst)=true/\ forallb(YaF(Yip emit_mark(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip emit_mark(fun _=>false))(fun _=>true)prologue=true/\ emit_mark prologue=false/\ forallb(YaF YfAs YfAu)(functions guestAst)=true/\ excludes_site YfAs YfAu prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem YfAv {F}(en s:state 64 F)site xs:code en=Yi ->reached prologue en site s ->YN site(strlit "log_append")xs ->exists p caller args ls rt,reached prologue en p caller/\YfAl p=true/\ YN p emit_name args/\QJ.entry_call caller emit_name args emit_body ls rt/\ reached emit_body(set_locals ls(dec_clock caller))site s.
Proof.
intros Code Visit Called.
assert(Target:append_mark site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct append_needs_emit as(Closed&Start&Sites).
assert(Past:Yfu emit_mark append_mark YfAu site=false).
{ destruct site;cbn[append_mark Yfu]in*;try discriminate Target;rewrite Target;cbn[negb andb];try reflexivity.
rewrite orb_false_r;apply bool_decide_spec in Target;subst m0.
unfold emit_mark;repeat match goal with|-context[match ?x with _=>_ end]=>is_var x;destruct x;try reflexivity end;rewrite ?Bool.andb_false_r;reflexivity. }
destruct(Yfz _ _ _ Closed _ _ _ _ Code Start Past Visit)as(q&inner&Mark&Prefix&Suffix).
pose proof(Yc3 _ _ _ _ _ Code Prefix Mark)as Member.
rewrite Sites in Member;destruct Member as[<-|[]].
destruct append_emit_incoming as(Decl&Parents&Root&Off&NoBound&Clean).
destruct(Ygi emit_mark(fun _=>false)emitting Decl Parents prologue en inner _ Code Root Off Prefix Mark)as(p&caller&Path&_& [No|(f&args&ls&rt&Name&Here&Entry& ->)]); [discriminate No|].
apply bool_decide_spec in Name;subst f.
exists p,caller,args,ls,rt;split;[exact Path|split;[|auto]].
pose proof(YaU _ _ NoBound prologue en p caller Code Clean Path)as Ordinary.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_]; [reflexivity|discriminate Ordinary].
Qed.
Definition YfAw(p:prog 64):bool:=match p with Seq head tail=>append_mark head&&negb(append_mark tail)|_=>false end.
Local Example append_parent_checked:forallb(Yrn append_mark(fun _=>false))(functions guestAst)=true/\ forallb(YaF(Yip append_mark YfAw)(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip append_mark YfAw)(fun _=>true)emit_body=true/\ append_mark emit_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfAx {F}(en s:state 64 F)site xs:code en=Yi ->reached emit_body en site s ->YN site(strlit "log_append")xs ->exists p,reached emit_body en p s/\YfAw p=true.
Proof.
intros Code Visit Called.
assert(Mark:append_mark site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct append_parent_checked as(Decl&Parents&Root&Off).
destruct(Ygi append_mark YfAw(fun _=>false)Decl Parents emit_body en s site Code Root Off Visit Mark)as(p&u&Path&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[YfAw]in Good;apply andb_true_iff in Good as(Left&Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold YfAw;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
End QbAz.
Module QbB0.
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
Import Qbw QfI QT QU Qav QaN QaI Qbp QbJ Qax QbAz Qaf Qaq QJ Qab QY QN QRt QG Qad.
Open Scope N_scope.
Local Definition YMw:=Yh guestFn_emit_transfer_log.
Definition YfAy:=match YMw with|DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ suffix)))=>suffix|_=>Skip end.
Local Definition YfAz:prog 64:=Store(increment(strlit "log")(n2w 0)) (Var Global(strlit "vm_system_address")).
Local Definition YfB0:prog 64:=DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)] (Seq YfAz YfAy).
Local Definition YfB1:prog 64:=If(Cmp asm.NotEqual(Var Local(strlit "z"))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))Skip.
Local Example emitter_prefix_shape:YMw=DecCall(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")] (Seq YfB1 YfB0).
Proof. reflexivity. Qed.
Local Definition YfB2 f:=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "u256_is_zero") ||bool_decide(f=strlit "trap_with").
Local Example before_payload_closed:forallb(YaF YfAw YfB2)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YMw YfAy evaluate.
Local Lemma YfB3 {F} key sh f args tail(en s:state 64 F)q:code en=Yi ->YfB2 f=true ->YfAw(DecCall key sh f args tail)=false ->reached(DecCall key sh f args tail)en q s ->YfAw q=true ->exists b ls rt value done_,QJ.entry_call en f args b ls rt/\ evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return value),done_) /\ child_run(DecCall key sh f args tail)en tail(set_var key value(set_locals(locals en)done_)) /\ reached tail(set_var key value(set_locals(locals en)done_))q s.
Proof.
intros Code Allowed Off Visit Mark.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeP _ _ before_payload_closed _ _ _ _ _ _ Code Enter Allowed)as Safe end.
pose proof(YaU _ _ before_payload_closed body(set_locals ls(dec_clock en))_ _ Code Safe Rest)as No;congruence.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Step|exact Rest]]].
Qed.
Local Lemma YfB4 {F} first tail(en s:state 64 F)q:code en=Yi ->YfAw(Seq first tail)=false ->excludes_site YfAw YfB2 first=true ->reached(Seq first tail)en q s ->YfAw q=true ->exists mid,evaluate(first,en)=(None,mid) /\reached tail mid q s.
Proof.
intros Code Off Before Visit Mark.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- pose proof(YaU _ _ before_payload_closed _ _ _ _ Code Before Rest)as No;congruence.
- eexists;split;eassumption.
Qed.
Local Lemma YfB5 {F}(s t:state 64 F):evaluate(YfB1,s)=(None,t) ->t=s.
Proof.
intro Run;unfold YfB1 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[test]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;try(destruct(_<=?_)in Run);congruence.
Qed.
Theorem YfB6 input ctxt initial k en q s a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in code start=Yi ->reached QG.entry_call start YMw en ->scratchStart<=w2n a ->reached YMw en q s ->YfAw q=true ->exists entry log,reached QG.entry_call start YfAy entry/\ reached YfAy entry q s/\ Ya entry(strlit "log")log/\w2n log+40<=scratchStart/\ memory entry a=memory en a.
Proof.
intros D start Code Visit High Within Mark.
pose proof(YJ _ _ Code _ _ Visit)as Ce.
rewrite emitter_prefix_shape in Visit,Within.
destruct(YfB3(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")] (Seq YfB1 YfB0)en s q Ce eq_refl eq_refl Within Mark)as(b&ls&rt&value&tested&TestEntry&Test&Step&Rest).
pose proof TestEntry as(vs&Args&Lookup&Tick);rewrite Ce in Lookup.
pose proof(@YtZ _ 2(strlit "u256_is_zero")eq_refl vs b ls rt Lookup(set_locals ls(dec_clock en))tested _ Ce Test)as Pure.
assert(TestMem:memory tested=memory en)by exact(f_equal fst Pure).
lazymatch type of Rest with reached _ ?st _ _=>set(guard_entry:=st)in*end.
assert(Cguard:code guard_entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Test)Ce).
destruct(YfB4 YfB1 YfB0 guard_entry s q Cguard eq_refl eq_refl Rest Mark)as(mid&Guard&Reserve).
assert(AtReserve:reached QG.entry_call start YfB0 mid).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit Step)(seq_right_run _ _ _ _ Guard)). }
pose proof(YJ _ _ Code _ _ AtReserve)as Cm.
destruct(Ydb3 input ctxt initial k(strlit "log")One[Const(n2w 40)] (Seq YfAz YfAy)mid D AtReserve)as(hp&Ptr&_&Upper&_).
destruct(YfB3(strlit "log")One(strlit "alloc")[Const(n2w 40)] (Seq YfAz YfAy)mid s q Cm eq_refl eq_refl Reserve Mark)as(body&sl&sh&v&allocated&AllocEntry&Allocation&AllocStep&Body).
pose proof AllocEntry as(values&Operands&L&Clock);injection Operands as<-.
rewrite Cm in L;destruct(Yeb _ _ _ _ _ _ _ _ Yez L)as(n&Eq&Narg& ->).
injection Eq as<-.
destruct(YdX(set_locals sl(dec_clock mid))allocated(n2w 40)v Cm Narg Allocation)as(base&Base&Room&Fit& -> &Same&_).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as<-;specialize(Room Upper).
change(w2n hp+40<=w2n(Yab hp(n2w 40)))in Room.
change(w2n(Yab hp(n2w 40))<=scratchStart)in Fit.
lazymatch type of Body with reached _ ?st _ _=>set(first_store:=st)in*end.
assert(Cstore:code first_store=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocation)Cm).
destruct(YfB4 YfAz YfAy first_store s q Cstore eq_refl eq_refl Body Mark)as(entry&StoreRun&Suffix).
pose proof(reached_child _ _ _ _ _ _ AtReserve AllocStep)as AtStore.
assert(AtWord:reached QG.entry_call start YfAz first_store)by exact(reached_child _ _ _ _ _ _ AtStore(seq_left_run _ _ _)).
assert(Owner:Yiq first_store(strlit "vm_system_address")).
{ apply(YrR _ _ _ _ _ AtWord).
change(Yiq initial(strlit "vm_system_address")).
refine(Y3K _ guestAst _ initial false _ D _);[discriminate|vm_compute;reflexivity]. }
destruct Owner as(address&Address).
assert(Destination:Ya first_store(strlit "log")hp).
{ unfold first_store,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YbQ first_store entry(increment(strlit "log")(n2w 0)) (Var Global(strlit "vm_system_address"))(hp+n2w 0)%w address(Ybg first_store _ hp(n2w 0)Destination)Address StoreRun)as(_&_&Keep).
assert(Outside:a<>hp)by(intro Eq0;apply(f_equal w2n)in Eq0;lia).
exists entry,hp;split;[exact(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ StoreRun))|].
split;[exact Suffix|split;[|split;[lia|]]].
- unfold Ya in*;rewrite(proj1(Ybm _ _ _ _ StoreRun));exact Destination.
- rewrite Keep by(rewrite(proj1 WORD_ADD_0);exact Outside).
change(memory allocated a=memory en a);rewrite Same.
change(memory mid a=memory en a);rewrite(YfB5 _ _ Guard).
exact(f_equal(fun m=>m a)TestMem).
Qed.
Import QiS Qje Qao Qjz QdC.
Theorem YfB7 input ctxt initial k en ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in code start=Yi ->reached QG.entry_call start prologue en ->YH ev ->Yhw en ev a ->scratchStart<=w2n a -> (forall cell,w2n a<w2n cell ->YxF en cell) -> (forall entry log p s cell,reached QG.entry_call start YfAy entry ->Ya entry(strlit "log")log ->w2n log+40<=scratchStart ->scratchStart<=w2n cell ->reached YfAy entry p s ->YfAw p=true ->memory s cell=memory entry cell) ->forall site s xs,reached prologue en site s ->YN site(strlit "log_append")xs ->Yhw s ev a.
Proof.
intros D start Code Root Record Fresh Above Transfer Payload site s xs Visit Append.
pose proof(YJ _ _ Code _ _ Root)as Ce.
destruct(YfAv en s site xs Ce Visit Append)as(p&caller&args&ls&rt&AtCall&MarkCall&Here&Enter&Inside).
pose proof(YfAr input ctxt initial k en p caller ev a D Root Record Fresh Transfer Above AtCall MarkCall)as Initial.
apply(Yuy caller s ev a Record Initial).
intros cell Later.
set(entered:=set_locals ls(dec_clock caller))in*.
assert(Centered:code entered=Yi)by exact(YJ prologue en Ce _ _ AtCall).
assert(Invoke:child_run p caller YMw entered).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root AtCall)Invoke)as Actual.
destruct(YfAx entered s site xs Centered Inside Append)as(q&Before&Mark).
assert(High:scratchStart<=w2n cell)by lia.
destruct(YfB6 input ctxt initial k entered q s cell D Code Actual High Before Mark)as(t&log&Start&Path&Log&Fit&Prefix).
rewrite(Payload t log q s cell Start Log Fit High Path Mark),Prefix;reflexivity.
Qed.
Import QaD.
Local Definition YfB8 p:=YfAw p&&negb(YkY "log_append" p).
Local Example emitter_append_form_checked:forallb(YaF YfB8(fun _=>true))(functions guestAst)=true/\ excludes_site YfB8(fun _=>true)YfAy=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfB9 {F}(en s:state 64 F)p:code en=Yi ->reached YfAy en p s ->YfAw p=true ->YkY "log_append" p=true.
Proof.
intros Code Visit Mark;destruct emitter_append_form_checked as(Closed&Safe).
pose proof(YaU _ _ Closed _ _ _ _ Code Safe Visit)as Form.
unfold YfB8 in Form;rewrite Mark in Form;apply Bool.negb_false_iff;exact Form.
Qed.
End QbB0.
Module QbB1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qko QAy QqD QJy QKG QFT Qys QDK Qaye QfO Qd2 QdK Qab QfI QRt QJ Qaq Qaf QY QG QN QT QbA Qav Qr0 Qp8 SiteTracker Qcf QpC SiteEm QbJ Qax Qfn QaA QaN QaI QU Qad Qbw QcV.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition emit_name:=strlit "emit_transfer_log".
Local Definition emit_body:=Yh guestFn_emit_transfer_log.
Local Definition YfBA:prog 64:=If(Cmp asm.NotEqual(Var Local(strlit "z"))(Const(n2w 0))) (panLang.Return(Const(n2w 0)))panLang.Skip.
Local Definition YfBB:prog 64:=Store(Op asm.Add[Var Local(strlit "log");Const(n2w 0)])(Var Global(strlit "vm_system_address")).
Local Definition YRy:=match emit_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Local Definition YfBC:=DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)] (Seq YfBB YRy).
Local Example emit_lexical_path:emit_body=DecCall(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")] (Seq YfBA YfBC).
Proof. reflexivity. Qed.
Local Definition summarized(_:funname):bool:=true.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition ordinary(_:funname):bool:=false.
Local Definition YfBD f args:=if bool_decide(f=strlit "log_append")then Some[]else wreq1 f args.
Local Definition emit_calls:=map strlit["alloc";"memcpy";"memzero";"u256_to_be32";"log_append"].
Local Definition YfBE:senv:=[(strlit "log",One)].
Local Definition YfBF:renv:=[(strlit "log",40)].
Local Definition YfBG:=let fs:=call_closure 5000[] [emit_name]in fun f=>memb f fs.
Local Definition YfBH p:=negb(YeQb p).
Local Definition YfBI(p:prog 64):bool:=match p with Store dst _=>match Yj6 dst with Some _=>true|_=>false end|_=>false end.
Local Example emit_checked:chk summarized YfBD no_span ordinary[]YfBE YfBF[]YRy=true/\ forallb(fun f=>memb f emit_calls)(Qcf.callees YRy)=true/\ forallb(fun p=>negb(YfBI p))(Qcf.subs YRy)=true/\ excludes_site YfBH YfBG YRy=true/\ Yqn YRy=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example emit_handlers_checked:forallb(YaF YfBH YfBG)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example emit_quiet:YeY emit_name=true.
Proof. vm_compute;reflexivity. Qed.
Local Example Yqp:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example emit_decl:FLOOKUP Yi emit_name=Some([(strlit "sender",One);(strlit "recipient",One); (strlit "amount",Comb[One;One;One;One])],(emit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[YfBG].
Local Opaque Yi emit_body YRy.
Local Lemma YfBJ {F}(en:state 64 F)b entry p s:act summarized YRy en b entry p s ->lreach YRy en p s.
Proof. destruct 1;[assumption|discriminate]. Qed.
Local Lemma YfBK input ctxt initial k scope origin en base a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)scope origin ->reached scope origin YRy en ->code en=Yi ->Ya en(strlit "log")base ->w2n base+40<=scratchStart ->scratchStart<=w2n a -> (forall p s,reached YRy en p s ->YeQb p=true) /\ (forall p s,lreach YRy en p s ->local_store_frame a p s) /\ (forall p s f actual bd als art,lreach YRy en p s ->YN p f actual ->f<>strlit "log_append" ->QJ.entry_call s f actual bd als art ->Ypf a s bd als).
Proof.
intros Decls Parent Actual Code Base Span Above.
assert(Alloc:forall key sh es tail s,lreach YRy en(DecCall key sh(strlit "alloc")es tail)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros key sh es tail s At.
destruct(Ydb3 input ctxt initial k key sh es tail s Decls(reached_trans _ _ _ _ _ _ Parent(reached_trans _ _ _ _ _ _ Actual(Yaa _ _ _ _ At))))as(hp&Ptr&_&Upper&_);exists hp;auto. }
destruct emit_checked as(Syntax&Names&NoActive&Handlers&Safe).
assert(Hd:scratchStart<dimword 64)by(pose proof Yqp;lia).
assert(Globals:forall p s,lreach YRy en p s ->okG scratchStart[]s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Checked:forall p s,lreach YRy en p s ->exists se env ix,chk summarized YfBD no_span ordinary[]se env ix p=true/\ okH scratchStart env s/\okIx ix s/\sok se s).
{ intros p s At.
exact(YdhU summarized YfBD no_span ordinary[]scratchStart YRy en Code Hd(N.le_refl _)Alloc Globals YfBE YfBF[]p s Syntax ltac:(intros key size ptr[Eq|Bad]Read;[|contradiction];injection Eq as<- <-;unfold Ya in Base;rewrite Base in Read;injection Read as<-;exact Span)(okIx_nil en)ltac:(intros key shape Eq;unfold YfBE in Eq;cbn[sget]in Eq;destruct(bool_decide _)eqn:Hit;[|discriminate Eq];apply bool_decide_spec in Hit;subst key;injection Eq as<-;exists(ValWord base);exact(conj Base eq_refl))At). }
split.
{ intros p s At.
pose proof(YaU _ _ emit_handlers_checked _ _ _ _ Code Handlers At)as No.
apply Bool.negb_false_iff;exact No. }
split.
- intros p s Lex.
destruct(Checked p s Lex)as(se&env&ix&Valid&Room&Indices&Shapes).
destruct p;try exact Logic.I.
+intros dst v Address Value.
pose proof(proj1(forallb_forall _ _)NoActive _(lreach_sub _ _ _ _ Lex))as Off.
apply Bool.negb_true_iff in Off.
assert(No:Yj6 e=None).
{ cbn[YfBI]in Off;destruct(Yj6 e);congruence. }
apply YZ3;exact(N.le_trans _ _ _(YdhV summarized YfBD no_span ordinary[]scratchStart se env ix e e0 s dst v Hd Valid No Room Indices(Globals _ _ Lex)Shapes Address Value)Above).
+intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(YdhW summarized YfBD no_span ordinary[]scratchStart se env ix e e0 s dst Hd Valid Room Indices(Globals _ _ Lex)Address);lia.
- intros p s f actual bd als art Lex Called Apart Enter.
pose proof(Ydb YRy en p s Code Lex)as Cs.
pose proof(Yso _ _(proj1(forallb_forall _ _)Names f(YKG _ _ _ _(lreach_sub _ _ _ _ Lex)Called)))as Known.
destruct(Checked p s Lex)as(se&env&ix&Valid&Room&Indices&Shapes).
destruct(YdhY summarized YfBD no_span ordinary[]scratchStart env ix f actual s Hd(YdhX summarized YfBD no_span ordinary[]se env ix p f actual Valid Called)eq_refl Room Indices(Globals _ _ Lex))as(rs&Need&Fits).
cbn[emit_calls map In]in Known;destruct Known as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+intros outcome last Eval _;exact(YeQv s last(strlit "alloc")actual bd als art outcome Cs eq_refl Enter Eval a).
+apply(YGI s _ actual bd als art a Cs Enter).
exact(YdiW s actual bd als art scratchStart rs Cs Enter Need Fits Yqp a Above).
+apply(YGI s _ actual bd als art a Cs Enter).
exact(YdiV s actual bd als art scratchStart rs Cs Enter Need Fits Yqp a Above).
+apply(YGI s _ actual bd als art a Cs Enter).
exact(YeR5 s(strlit "u256_to_be32")actual bd als art scratchStart rs ltac:(cbn[YeQx map In];auto)Cs Enter Need Fits(N.le_refl _)Hd a Above).
+contradiction Apart;reflexivity.
Qed.
Local Lemma YfBL input ctxt initial k scope origin en t base ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)scope origin ->reached scope origin YRy en ->code en=Yi ->Ya en(strlit "log")base ->w2n base+40<=scratchStart ->scratchStart<=w2n a -> (forall p s actual bd als art,reached scope origin p s ->YN p(strlit "log_append")actual ->code s=Yi ->QJ.entry_call s(strlit "log_append")actual bd als art ->Ypf a s bd als) ->evaluate(YRy,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Decls Parent Actual Code Base Span Above Log Run.
destruct(YfBK input ctxt initial k scope origin en base a Decls Parent Actual Code Base Span Above)as(Handlers&Stores&Calls).
refine(YeQf summarized YRy en a Code(proj2(proj2(proj2(proj2 emit_checked))))Handlers _ _(Some(panSem.Return ret))t Run Logic.I).
- intros b entry p s At;exact(Stores p s(YfBJ en b entry p s At)).
- intros b entry p s f actual bd als art At Called Sum Enter.
pose proof(YfBJ en b entry p s At)as Lex.
destruct(decide(f=strlit "log_append"))as[->|Apart].
+exact(Log p s actual bd als art(reached_trans _ _ _ _ _ _ Actual(Yaa _ _ _ _ Lex))Called(Ydb YRy en p s Code Lex)Enter).
+exact(Calls p s f actual bd als art Lex Called Apart Enter).
Qed.
Local Lemma YfBM {F}(s t:state 64 F)r:evaluate(YfBA,s)=(r,t) ->memory t=memory s.
Proof.
unfold YfBA;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[=_<-];reflexivity].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];try destruct(_<=?_);intros[=_<-];reflexivity.
Qed.
Theorem YfBN input ctxt initial k scope origin site caller args body ls rt a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)scope origin ->reached scope origin site caller ->YN site emit_name args ->code caller=Yi ->QJ.entry_call caller emit_name args body ls rt ->scratchStart<=w2n a -> (forall p s actual bd als art,reached scope origin p s ->YN p(strlit "log_append")actual ->code s=Yi ->QJ.entry_call s(strlit "log_append")actual bd als art ->Ypf a s bd als) ->Ypf a caller body ls.
Proof.
intros Decls Parent Visit Here Code Entry Above Log r t Run Flow.
destruct(YcN caller t emit_name args body ls rt r Code emit_quiet Entry Run Flow)as(ret& ->).
pose proof Entry as(vs&Operands&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code,emit_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
set(en:=set_locals ls(dec_clock caller)).
set(start:=set_clock k initial)in*.
assert(Actual:reached scope origin emit_body en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller emit_name args _ ls rt Here Entry)). }
rewrite emit_lexical_path in Actual,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Actual Run)as(values&body&als&art&test&z&finish&Args&Look&_&Pure&Rest&Tail&LastFrame&_).
change(memory(Yj t)a=memory caller a);rewrite LastFrame.
change(code en=Yi)in Code.
rewrite Code in Look.
pose proof(@YtZ _ 2(strlit "u256_is_zero")eq_refl values body als art Look(set_locals als(dec_clock en))z _ Code Pure)as Arithmetic.
assert(Before:memory z=memory caller)by exact(f_equal fst Arithmetic).
lazymatch type of Tail with evaluate(_,?st)=_=>set(guard_entry:=st)in*end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YfBA,guard_entry))as[[outcome|]mid]eqn:Guard.
{ injection Tail as _<-;change(memory mid a=memory caller a).
rewrite(YfBM guard_entry mid _ Guard);exact(f_equal(fun m=>m a)Before). }
assert(AtAlloc:reached scope origin YfBC mid).
{ exact(reached_child _ _ _ _ _ _ Rest(seq_right_run _ _ _ _ Guard)). }
assert(Cm:code mid=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard) (eq_trans(evaluate_code_invariant _ _ _ _ Pure)Code)). }
change(reached scope origin(DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)](Seq YfBB YRy))mid)in AtAlloc.
destruct(Ydb3 input ctxt initial k(strlit "log")One[Const(n2w 40)] (Seq YfBB YRy)mid Decls(reached_trans _ _ _ _ _ _ Parent AtAlloc))as(hp&Ptr&_&Upper&_).
destruct(Yff _ _ _ _ _ _ _ _ _ _ AtAlloc Tail)as(xs&b&sl&sh&value&alloc&after&Aa&Ll&_&Allocation&AtStore&Body&AfterFrame&_).
change(memory(Yj finish)a=memory caller a);rewrite AfterFrame.
injection Aa as<-.
rewrite Cm in Ll.
destruct(Yeb _ _ _ _ _ _ _ _ Yez Ll)as(n&Eq&Narg& ->).
injection Eq as<-.
destruct(YdX(set_locals sl(dec_clock mid))alloc(n2w 40)value Cm Narg Allocation)as(base&Base&Room&Fit& -> &Same&_).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as<-;specialize(Room Upper).
change(w2n hp+40<=w2n(Yab hp(n2w 40)))in Room.
change(w2n(Yab hp(n2w 40))<=scratchStart)in Fit.
lazymatch type of Body with evaluate(_,?st)=_=>set(allocated:=st)in*end.
destruct(YdA _ _ _ _ _(fun s t value E=>QcV.no_return_sound(YfBB,s)eq_refl _ _ E value eq_refl)Body)as(next&StoreRun&End).
assert(AtWord:reached scope origin YfBB allocated)by exact(reached_child _ _ _ _ _ _ AtStore(seq_left_run _ _ _)).
assert(Owner:Yiq allocated(strlit "vm_system_address")).
{ apply(YrR _ _ _ _ _(reached_trans _ _ _ _ _ _ Parent AtWord));change(Yiq initial(strlit "vm_system_address")).
refine(Y3K _ guestAst _ initial false _ Decls _);[discriminate|vm_compute;reflexivity]. }
destruct Owner as(address&Address).
assert(Destination:Ya allocated(strlit "log")hp).
{ unfold allocated,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(AtNext:reached scope origin YRy next)by exact(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ StoreRun)).
destruct(YbQ allocated next(Op asm.Add[Var Local(strlit "log");Const(n2w 0)]) (Var Global(strlit "vm_system_address")) (hp+n2w 0)%w address(Ybg allocated _ hp(n2w 0)Destination)Address StoreRun)as(_&_&Keep).
assert(Outside:a<>hp).
{ intro Eq0;apply(f_equal w2n)in Eq0;lia. }
assert(DestinationNext:Ya next(strlit "log")hp).
{ unfold Ya in*;rewrite(proj1(Ybm _ _ _ _ StoreRun));exact Destination. }
assert(CodeNext:code next=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun) (eq_trans(evaluate_code_invariant _ _ _ _ Allocation)Cm)). }
change(memory after a=memory caller a).
rewrite(YfBL input ctxt initial k scope origin next after hp ret a Decls Parent AtNext CodeNext DestinationNext ltac:(lia)Above Log End).
rewrite Keep by(rewrite(proj1 WORD_ADD_0);exact Outside).
change(memory alloc a=memory caller a);rewrite Same.
change(memory mid a=memory caller a).
rewrite(YfBM guard_entry mid None Guard).
exact(f_equal(fun m=>m a)Before).
Qed.
Import Qhf QbAx QaD.
Local Definition append_mark:=YkY "log_append".
Local Definition YfBO f:=bool_decide(f=strlit "alloc").
Local Definition YfBP(p:prog 64):bool:=match p with|Store _ _=>true|Call(Some(None,None))f _=>negb(bool_decide(f=strlit "log_append")) |_=>false end.
Local Definition YfBQ:=let fs:=call_closure 5000[](Qcf.callees YRy)in fun f=>memb f fs.
Local Example emit_append_prefix_checked:forallb(YaF append_mark YfBQ)(functions guestAst)=true/\ checked_spine append_mark YfBQ YRy=true/\ lexical_spine_frame_check append_mark YfBP YfBO YRy=true.
Proof.
Local Transparent YRy.
vm_compute;repeat split;reflexivity.
Qed.
Local Lemma YfBR input ctxt initial k scope origin en base a p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)scope origin ->reached scope origin YRy en ->code en=Yi ->Ya en(strlit "log")base ->w2n base+40<=scratchStart ->scratchStart<=w2n a ->reached YRy en p s ->append_mark p=true ->memory s a=memory en a.
Proof.
intros D Parent Actual Code Base Span Above At Mark.
destruct emit_append_prefix_checked as(Closed&Path&Checked).
destruct(YfBK input ctxt initial k scope origin en base a D Parent Actual Code Base Span Above)as(Handlers&Stores&Calls).
pose proof(YWj append_mark YfBQ Closed YRy Path en s p Code At Mark)as Steps.
refine(YfAS append_mark YfBP YfBO YRy en a _ _ YRy en s p Checked(lr0 _ _)Steps).
- intros atom u t Visit Atomic Run.
destruct atom;cbn[YfBP]in Atomic;try discriminate Atomic.
+exact(YeQd a(Store e e0)u eq_refl eq_refl(Stores _ _ Visit)ltac:(intros q v Edge;inversion Edge)ltac:(intros f args bd ls rt Here;contradiction)None t Run Logic.I).
+destruct o as[[dst handler]|];try discriminate Atomic.
destruct dst,handler;try discriminate Atomic.
apply Bool.negb_true_iff in Atomic.
refine(YeQd a(Call(Some(None,None))m l)u eq_refl eq_refl(Stores _ _ Visit)_ _ None t Run Logic.I).
*intros q v Edge;inversion Edge.
*intros f args bd ls rt Here Entry.
exact(Calls _ _ f args bd ls rt Visit Here ltac:(destruct Here as[->_];intro Eq;rewrite(proj2(bool_decide_spec _)Eq)in Atomic;discriminate Atomic)Entry).
- intros key sh f args tail u bd ls rt value mid Visit Alloc Entry Run.
apply bool_decide_spec in Alloc;subst f.
exact(Calls _ _(strlit "alloc")args bd ls rt Visit(conj eq_refl eq_refl)ltac:(discriminate)Entry _ _ Run Logic.I).
Qed.
Import QbB0 Qjz Qje QdC Qao QiS.
Theorem YfBS input ctxt initial k en ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in code start=Yi ->reached QG.entry_call start prologue en ->YH ev ->Yhw en ev a ->scratchStart<=w2n a -> (forall cell,w2n a<w2n cell ->YxF en cell) ->forall site s xs,reached prologue en site s ->YN site(strlit "log_append")xs ->Yhw s ev a.
Proof.
intros D start Code Root Record Fresh Above Transfer.
refine(YfB7 input ctxt initial k en ev a D Code Root Record Fresh Above Transfer _).
intros entry log p s cell Visit Log Fits High Path Mark.
pose proof(YJ _ _ Code _ _ Visit)as Ce.
pose proof(YfB9 entry s p Ce Path Mark)as Append.
assert(Suffix:YfAy=YRy)by reflexivity.
rewrite Suffix in Visit,Path.
exact(YfBR input ctxt initial k QG.entry_call start entry log cell p s D(reached_root _ _)Visit Ce Log Fits High Path Append).
Qed.
End QbB1.
Module QIO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae.
Import QZ Qaa.
Import Qa2 RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qad SiteTracker Qi7 QvK QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qa1 QaD Qut Qey Qcs.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QnA Qb0i Qaek Qut Qey Qi7 QaD Qa2 QD8.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma dcall_ret {F} k sh f args p(s t:state 64 F)r:evaluate(DecCall k sh f args p,s)=(r,t) ->(r=None \/exists v0,r=Some(panSem.Return v0)) ->exists b ls rt v u z,QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\ evaluate(p,set_var k v(set_locals(locals s)u))=(r,z) /\memory t=memory z/\globals t=globals z/\code t=code z/\ (forall x,x<>k ->FLOOKUP(locals t)x=FLOOKUP(locals z)x).
Proof.
intros E Rr;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q].
lazymatch type of E with context[evaluate(p,?st)]=>destruct(evaluate(p,st))as[o z]eqn:P in E end;injection E as<- <-.
exists b,ls,rt,v,u,z;repeat split;try assumption;try reflexivity.
intros x Nx;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)k); [rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide(k=x));congruence.
Qed.
Lemma YfBT {F}(s:state 64 F)k p off:FLOOKUP(locals s)k=Some(ValWord p) ->eval s(Op asm.Add[Var Local k;Const(n2w off)])=Some(ValWord(p+n2w off)%w).
Proof. intro P;cbn[eval extra.OPT_MMAP];rewrite P;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YfBU {F}(s:state 64 F)k p off v c:FLOOKUP(locals s)k=Some(ValWord p) ->eval s(panLang.Load One(Op asm.Add[Var Local k;Const(n2w off)]))=Some v ->Yl s p off=panSem.Word c ->v=ValWord c.
Proof.
intros P E Cell;destruct(YZ0 _ _ _ _(YfBT s k p off P)E)as(x& -> &M).
change(Yl s p off=panSem.Word x)in M;rewrite Cell in M;injection M as ->;reflexivity.
Qed.
  Lemma YfBV {F} k off ve(s t:state 64 F)r(p a:word 64):evaluate(panLang.Store(Op asm.Add[Var Local k;Const(n2w off)])ve,s)=(r,t) ->FLOOKUP(locals s)k=Some(ValWord p) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->a<>(p+n2w off)%w -> (r=Some Error \/r=None) /\memory t a=memory s a/\locals t=locals s/\globals t=globals s/\code t=code s.
Proof.
intros E P Vw Ne;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> &dst&v&m&D&V&M& ->)]; [split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(YfBT s k p off P)in D;injection D as<-.
destruct(Vw v V)as(w& ->).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
assert(Mi:misses_words a(p+n2w off)%w(flatten(ValWord w)))by(cbn;split;[exact Ne|exact I]).
exact(YDz _ _ _ _ _ _ Mi M).
Qed.
  Theorem YfBW {F}(s t:state 64 F)(lw ew bw nw cw hp a:word 64)ret:code s=Yi ->FLOOKUP(locals s)(strlit "l")=Some(ValWord lw) ->FLOOKUP(locals s)(strlit "esz")=Some(ValWord ew) ->Yl s lw 0=panSem.Word bw ->Yl s lw 8=panSem.Word nw ->Yl s lw 16=panSem.Word cw ->w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->w2n ew*(2*w2n cw)+32<dimword 64 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->w2n a+8<=w2n hp ->(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C Ll Le C0 C8 C16 Lfit Ncap Sfit Hp Hpl Ha Away E.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Ne:forall off,off<24 ->a<>(lw+n2w off)%w).
{ intros off O Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia. }
unfold Yh in E;cbn[guestFn_lst_push body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(nv&u1&Env&E3& ->).
pose proof(YfBU _ _ lw 8 nv nw Ll Env C8)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(cv&u2&Ecv&E4& ->).
assert(Ll1:FLOOKUP(locals(set_var(strlit "n")(ValWord nw)s))(strlit "l")=Some(ValWord lw))by(rewrite Yua by discriminate;exact Ll).
pose proof(YfBU _ _ lw 16 cv cw Ll1 Ecv C16)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "cap")(ValWord cw)(set_var(strlit "n")(ValWord nw)s))in E4.
assert(Ll2:FLOOKUP(locals x2)(strlit "l")=Some(ValWord lw))by(unfold x2;rewrite !Yua by discriminate;exact Ll).
assert(Le2:FLOOKUP(locals x2)(strlit "esz")=Some(ValWord ew))by(unfold x2;rewrite !Yua by discriminate;exact Le).
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nw))by(unfold x2;rewrite Yua by discriminate;exact(YoU _ _ _)).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cw))by exact(YoU _ _ _).
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaE in E4;[|vm_compute;reflexivity];destruct E4 as(w&E5&E6).
assert(Inv:memory w a=memory s a/\code w=Yi/\FLOOKUP(locals w)(strlit "l")=Some(ValWord lw) /\ FLOOKUP(locals w)(strlit "n")=Some(ValWord nw) /\FLOOKUP(locals w)(strlit "esz")=Some(ValWord ew)).
{ destruct(YdO2 _ _ _ _ E5)as(g2&G2& [(Nz2&Et)|(Z2& ->)]);[|repeat split;assumption].
destruct(dcall_ret _ _ _ _ _ _ _ _ Et(or_introl eq_refl))as(ba&lsa&rta&va&za&z1&Ena&Eba&Ecn&Mw&Gw&Cw&Lw).
set(bytes:=(ew*cw*n2w 2)%w).
assert(Ar:extra.OPT_MMAP(eval x2)[Panop Mul[Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")];Const(n2w 2)]]=Some[ValWord bytes]).
{ cbn[extra.OPT_MMAP eval];rewrite Le2,Lc2;reflexivity. }
destruct(YdNn x2 za _ ba lsa rta bytes va(w2n hp)C2 Ena Ar(ex_intro _ hp(conj Hp2(conj(N.le_refl _)Hpl)))Eba)as(pp& -> &Fl&Bd).
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yoy x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>destruct(YdX en za bytes(ValWord pp)(C2:code en=Yi)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)as(hq&_&_&_&_&Mza&Gza)end.
set(m1:=set_var(strlit "np")(ValWord pp)(set_locals(locals x2)za))in Ecn.
assert(Lm:forall k,k<>strlit "np" ->FLOOKUP(locals m1)k=FLOOKUP(locals x2)k)by(intros k Nk;unfold m1;rewrite Yua by(intro Q;apply Nk;exact(eq_sym Q));reflexivity).
assert(Ldm:FLOOKUP(locals m1)(strlit "np")=Some(ValWord pp))by exact(YoU _ _ _).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Ecn)as(m2&Emc&Est).
destruct(call_none _ _ _ _ Emc)as(bm&lsm&rtm&vm&zm&Enm&Ebm& ->).
assert(Bfit:w2n(ew*nw)%w=w2n ew*w2n nw/\w2n bytes=w2n ew*w2n cw*2).
{ unfold bytes;split;rewrite ?word_mul_n2w_w2n||idtac;unfold word_mul;rewrite ?w2n_n2w;rewrite ?N.mod_small;try lia;change(w2n(n2w 2:word 64))with 2;rewrite ?w2n_n2w,?N.mod_small;nia. }
assert(Av:YdMr m1[Var Local(strlit "np");panLang.Load One(Op asm.Add[Var Local(strlit "l");Const(n2w 0)]);Panop Mul[Var Local(strlit "esz");Var Local(strlit "n")]]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
cbn[eval extra.OPT_MMAP]in A1,A3;rewrite Ldm in A1;rewrite(Lm(strlit "esz")),(Lm(strlit "n"))in A3 by discriminate;rewrite Le2,Ln2 in A3;injection A1 as<-;cbn in A3;injection A3 as<-.
destruct Bfit as(B1&B2);rewrite B1;rewrite B2 in Bd;change scratchStart with 2952790016 in*;rewrite Dw in*.
assert(Mle:w2n ew*w2n nw<=w2n ew*w2n cw)by(apply N.mul_le_mono_l;exact Ncap).
split;[lia|split;[lia|left;lia]]. }
pose proof(YdO5 m1 zm _ bm lsm rtm _ a Cm1 Enm Av Ebm)as Mz.
set(m3:=set_locals(locals m1)zm)in Est.
assert(Lm3:forall k,FLOOKUP(locals m3)k=FLOOKUP(locals m1)k)by(intros;reflexivity).
destruct(seq_none _ _ _ _ Est)as(m4&Es1&Es2).
destruct(YfBV _ 0 _ _ _ _ lw a Es1 ltac:(rewrite Lm3,Lm by discriminate;exact Ll2)(Ydh1 _ _ _ ltac:(rewrite Lm3;exact Ldm))(Ne 0 ltac:(lia)))as(_&M4&L4&G4&C4).
destruct(YfBV _ 16 _ _ _ _ lw a Es2 ltac:(rewrite L4,Lm3,Lm by discriminate;exact Ll2)ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite L4,Lm3,(Lm(strlit "cap"))in V by discriminate;rewrite Lc2 in V;cbn in V;injection V as<-;eexists;reflexivity)(Ne 16 ltac:(lia)))as(_&M5&L5&G5&C5).
split;[rewrite Mw,M5,M4;unfold m3;cbn[memory set_locals];rewrite Mz,Mm1;reflexivity|].
split;[rewrite Cw,C5,C4;unfold m3;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Ebm);exact Cm1|].
repeat split;rewrite Lw by discriminate;rewrite L5,L4,Lm3,Lm by discriminate;assumption. }
destruct Inv as(Mw&Cw&Llw&Lnw&Lew).
destruct(YM5 _ _ _ _ _ E6)as[Es|(m4&Es&Er)]; [destruct(YfBV _ 8 _ _ _ _ lw a Es Llw ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite Lnw in V;cbn in V;injection V as<-;eexists;reflexivity)(Ne 8 ltac:(lia)))as[[Q|Q]_];discriminate Q|].
destruct(YfBV _ 8 _ _ _ _ lw a Es Llw ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite Lnw in V;cbn in V;injection V as<-;eexists;reflexivity)(Ne 8 ltac:(lia)))as(_&M4&_).
destruct(Ydh0 _ _ _ _ Er)as(Mt&_);rewrite Mt,M4;exact Mw.
Qed.
Lemma YfBX(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
Lemma YfBY(ew cw:word 64):w2n ew*(2*w2n cw)+32<dimword 64 ->w2n(ew*cw*n2w 2)%w=w2n ew*w2n cw*2.
Proof.
intro Fit;assert(P1:w2n ew*w2n cw<dimword 64)by nia.
rewrite YfBX;rewrite(YfBX ew cw P1);[change(w2n(n2w 2:word 64))with 2;reflexivity|change(w2n(n2w 2:word 64))with 2;nia].
Qed.
Lemma YfBZ {F}(s:state 64 F)e1 e2 v:eval s(Op asm.Add[e1;e2])=Some v ->exists w1 w2,eval s e1=Some(ValWord w1) /\eval s e2=Some(ValWord w2) /\v=ValWord(w1+w2)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e1)as[[[w1]| |]|];destruct(eval s e2)as[[[w2]| |]|];cbn;intro H;try discriminate H.
injection H as<-;exists w1,w2;repeat split;rewrite ?(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma return_value {F} ex(s t:state 64 F)v:evaluate(panLang.Return ex,s)=(Some(panSem.Return v),t) ->eval s ex=Some v/\globals t=globals s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[w|]eqn:W;[|discriminate E].
repeat(match type of E with context[if ?c then _ else _]=>destruct c end);try discriminate E;injection E as<- <-;split;reflexivity.
Qed.
  Theorem YfBa {F}(s t:state 64 F)(lw ew bw nw cw hp:word 64)ret:code s=Yi ->FLOOKUP(locals s)(strlit "l")=Some(ValWord lw) ->FLOOKUP(locals s)(strlit "esz")=Some(ValWord ew) ->Yl s lw 0=panSem.Word bw ->Yl s lw 8=panSem.Word nw ->Yl s lw 16=panSem.Word cw ->w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->w2n ew*(2*w2n cw)+32<dimword 64 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return ret),t) ->Yebi t hp/\exists base,ret=ValWord(base+nw*ew)%w/\ ((base=bw/\w2n nw<w2n cw) \/(w2n hp<=w2n base/\w2n base+w2n ew*w2n cw*2<=w2n Yy)).
Proof.
intros C Ll Le C0 C8 C16 Lfit Ncap Sfit Hp Al Hl E.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Here:forall x:state 64 F,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) ->Yebi x hp)by(intros x Hx;exists hp;repeat split;[exact Hx|exact Al|lia|exact Hl]).
assert(St:forall de ve(x y:state 64 F)r,evaluate(panLang.Store de ve,x)=(r,y) ->globals y=globals x)by(intros de ve x y r Es;destruct(store_step _ _ _ _ _ Es)as[(_& ->)|(_&d0&v0&m0&_&_&_& ->)];reflexivity).
assert(Ne:forall off,off<24 ->forall o2,o2<24 ->off<>o2 ->(lw+n2w off)%w<>(lw+n2w o2)%w).
{ intros off O o2 O2 D Eq;apply(f_equal w2n)in Eq;rewrite!Yo in Eq by lia;lia. }
unfold Yh in E;cbn[guestFn_lst_push body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(nv&u1&Env&E3& ->).
pose proof(YfBU _ _ lw 8 nv nw Ll Env C8)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(cv&u2&Ecv&E4& ->).
assert(Ll1:FLOOKUP(locals(set_var(strlit "n")(ValWord nw)s))(strlit "l")=Some(ValWord lw))by(rewrite Yua by discriminate;exact Ll).
pose proof(YfBU _ _ lw 16 cv cw Ll1 Ecv C16)as ->.
cbn[globals set_locals].
set(x2:=set_var(strlit "cap")(ValWord cw)(set_var(strlit "n")(ValWord nw)s))in E4.
assert(Ll2:FLOOKUP(locals x2)(strlit "l")=Some(ValWord lw))by(unfold x2;rewrite !Yua by discriminate;exact Ll).
assert(Le2:FLOOKUP(locals x2)(strlit "esz")=Some(ValWord ew))by(unfold x2;rewrite !Yua by discriminate;exact Le).
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nw))by(unfold x2;rewrite Yua by discriminate;exact(YoU _ _ _)).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cw))by exact(YoU _ _ _).
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaE in E4;[|vm_compute;reflexivity];destruct E4 as(w&E5&E6).
assert(Inv:Yebi w hp/\code w=Yi/\FLOOKUP(locals w)(strlit "l")=Some(ValWord lw) /\ FLOOKUP(locals w)(strlit "n")=Some(ValWord nw) /\FLOOKUP(locals w)(strlit "esz")=Some(ValWord ew) /\ exists base,Yl w lw 0=panSem.Word base/\((base=bw/\w2n nw<w2n cw) \/(w2n hp<=w2n base/\w2n base+w2n ew*w2n cw*2<=w2n Yy))).
{ destruct(YdO2 _ _ _ _ E5)as(g2&G2& [(Nz2&Et)|(Z2& ->)]);rewrite(cmp_eval _ _ _ _ nw cw Ln2 Lc2)in G2;injection G2 as G2.
2:{ assert(Lt:w2n nw<w2n cw).
{ destruct(nw<+cw)%w eqn:Q;[exact(proj1(WORD_LO nw cw)Q)|exfalso].
cbn in G2;rewrite Z2 in G2;apply(f_equal w2n)in G2;vm_compute in G2;discriminate G2. }
split;[exact(Here x2 Hp2)|repeat split;try assumption].
exists bw;split;[exact C0|left;split;[reflexivity|exact Lt]]. }
destruct(dcall_ret _ _ _ _ _ _ _ _ Et(or_introl eq_refl))as(ba&lsa&rta&va&za&z1&Ena&Eba&Ecn&Mw&Gw&Cw&Lw).
set(bytes:=(ew*cw*n2w 2)%w).
assert(Ar:extra.OPT_MMAP(eval x2)[Panop Mul[Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")];Const(n2w 2)]]=Some[ValWord bytes]).
{ cbn[extra.OPT_MMAP eval];rewrite Le2,Lc2;reflexivity. }
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(YdNn x2 za _ ba lsa rta bytes va(w2n hp)C2 Ena Ar(ex_intro _ hp(conj Hp2(conj(N.le_refl _)Hl)))Eba)as(pp& -> &Fl&Bd).
destruct(Yoy x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>destruct(YdX en za bytes(ValWord pp)(C2:code en=Yi)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)as(hq&Pq&Room&Upper&_&Mza&Gza)end.
change(FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hq))in Pq;rewrite Hp2 in Pq;injection Pq as<-.
set(m1:=set_var(strlit "np")(ValWord pp)(set_locals(locals x2)za))in Ecn.
assert(Lm:forall k,k<>strlit "np" ->FLOOKUP(locals m1)k=FLOOKUP(locals x2)k)by(intros k Nk;unfold m1;rewrite Yua by(intro Q;apply Nk;exact(eq_sym Q));reflexivity).
assert(Ldm:FLOOKUP(locals m1)(strlit "np")=Some(ValWord pp))by exact(YoU _ _ _).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Ecn)as(m2&Emc&Est).
destruct(call_none _ _ _ _ Emc)as(bm&lsm&rtm&vm&zm&Enm&Ebm& ->).
assert(Pk:preserves_key(strlit "heap_ptr")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
pose proof Enm as(vsm&_&Lkm&_);rewrite Cm1 in Lkm.
pose proof(YbK(strlit "heap_ptr")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock m1))zm _ Cm1 Ebm)as Kz.
set(m3:=set_locals(locals m1)zm)in Est.
destruct(seq_none _ _ _ _ Est)as(m4&Es1&Es2).
assert(Ll3:FLOOKUP(locals m3)(strlit "l")=Some(ValWord lw))by(unfold m3;cbn[locals set_locals];rewrite Lm by discriminate;exact Ll2).
destruct(store_step _ _ _ _ _ Es1)as[(Q&_)|(_&d1&v1&mm1&D1&V1&M1& ->)];[discriminate Q|].
rewrite(YfBT m3 _ lw 0 Ll3)in D1;injection D1 as<-.
cbn[eval]in V1;unfold m3 in V1;cbn[locals set_locals]in V1;rewrite Ldm in V1;injection V1 as<-.
destruct(store_step _ _ _ _ _ Es2)as[(Q&_)|(_&d2&v2&mm2&D2&V2&M2& ->)];[discriminate Q|].
rewrite(YfBT(set_memory mm1 m3)_ lw 16 Ll3)in D2;injection D2 as<-.
split.
- exists(Yab hp bytes);split;[|split;[unfold Yab;apply aligned_align|split;[pose proof(Room Hl);lia|exact Upper]]].
rewrite Gw;cbn[globals set_memory];unfold m3;cbn[globals set_locals];rewrite Kz;unfold m1;cbn[globals set_var set_locals];change(FLOOKUP(globals(set_locals(locals x2)za))(strlit "heap_ptr")=Some(ValWord(Yab hp bytes)));cbn[globals set_locals];rewrite Gza,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|exfalso;exact(Nq eq_refl)].
- split;[rewrite Cw;cbn[code set_memory];exact Cm1|| (unfold m3;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Ebm);exact Cm1)|].
repeat split;try(rewrite Lw by discriminate;cbn[locals set_memory];unfold m3;cbn[locals set_locals];rewrite Lm by discriminate;assumption).
exists pp;split.
+unfold Yl;rewrite Mw;cbn[memory set_memory].
assert(Mi:misses_words(lw+n2w 0)%w(lw+n2w 16)%w(flatten v2)).
{ destruct(store_step _ _ _ _ _ Es2)as[(Q&_)|_];[discriminate Q|].
cbn[eval extra.OPT_MMAP]in V2;unfold m3 in V2;cbn[locals set_locals set_memory]in V2;rewrite(Lm(strlit "cap"))in V2 by discriminate;rewrite Lc2 in V2;cbn in V2;injection V2 as<-.
cbn;split;[apply(Ne 0 ltac:(lia)16 ltac:(lia));discriminate|exact I]. }
rewrite(YDz _ _ _ _ _ _ Mi M2).
exact(YdHn _ _ _ _ _ M1).
+right;split;[exact Fl|].
assert(Bw:w2n bytes=w2n ew*w2n cw*2)by exact(YfBY ew cw Sfit).
change scratchStart with(w2n Yy)in Bd;lia. }
destruct Inv as((h1&H1&A1&L1&U1) &Cw&Llw&Lnw&Lew&base&Cb&Base).
destruct(YM5 _ _ _ _ _ E6)as[Es|(m4&Es&Er)];[destruct(store_step _ _ _ _ _ Es)as[(Q&_)|(Q&_)];discriminate Q|].
destruct(store_step _ _ _ _ _ Es)as[(Q&_)|(_&d1&v1&mm1&D1&V1&M1& ->)];[discriminate Q|].
rewrite(YfBT w _ lw 8 Llw)in D1;injection D1 as<-.
destruct(return_value _ _ _ _ Er)as(Rv&Gr).
split.
- exists h1;split;[|exact(conj A1(conj L1 U1))].
cbn[globals set_locals];rewrite Gr;cbn[globals set_memory];exact H1.
- exists base;split;[|exact Base].
destruct(YfBZ _ _ _ _ Rv)as(w1&w2&E1&E2& ->).
destruct(YZ0 _ _ _ _(YfBT(set_memory mm1 w)_ lw 0 Llw)E1)as(x&Ex&Mx);injection Ex as<-.
cbn[memory set_memory]in Mx.
assert(Mi:misses_words(lw+n2w 0)%w(lw+n2w 8)%w(flatten v1)).
{ cbn[eval extra.OPT_MMAP]in V1;rewrite Lnw in V1;cbn in V1;injection V1 as<-.
cbn;split;[apply(Ne 0 ltac:(lia)8 ltac:(lia));discriminate|exact I]. }
rewrite(YDz _ _ _ _ _ _ Mi M1)in Mx.
change(Yl w lw 0=panSem.Word w1)in Mx;rewrite Cb in Mx;injection Mx as<-.
cbn[eval extra.OPT_MMAP locals set_memory]in E2;rewrite Lnw,Lew in E2;cbn in E2;injection E2 as<-.
reflexivity.
Qed.
Import Q9P QeL Qae.
Definition YfBb f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["lst_push";"alloc";"memcpy";"trap_with"]).
Theorem YfBc {F}(s t:state 64 F)(ew lw bw nw cw lg hp:word 64)ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "e")=Some(ValWord ew) ->FLOOKUP(locals s)(strlit "log")=Some(ValWord lg) ->Yl s ew 88=panSem.Word lw ->Yl s lw 0=panSem.Word bw ->Yl s lw 8=panSem.Word nw ->Yl s lw 16=panSem.Word cw ->w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->8*(2*w2n cw)+32<dimword 64 ->w2n bw+8*w2n cw<dimword 64 ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) -> (w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a) ->memory t a=memory s a.
Proof.
intros M Hp Al Lim Le Lg C88 C0 C8 C16 Lfit Ncap Sfit Bfit Run.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold Yh in Run;cbn[guestFn_log_append body]in Run.
destruct(dcall_ret _ _ _ _ _ _ _ _ Run(or_intror(ex_intro _ ret eq_refl)))as(bp&lsp&rtp&v&u&z&Enp&Ebp&Ecn&Mt&Gt&Ct&_).
assert(Ar:extra.OPT_MMAP(eval s)[panLang.Load One(Op asm.Add[Var Local(strlit "e");Const(n2w 88)]);Const(n2w 8)]=Some[ValWord lw;ValWord(n2w 8)]).
{ pose proof Enp as(vs&A&_).
cbn[extra.OPT_MMAP]in A|-*.
destruct(eval s(panLang.Load One(Op asm.Add[Var Local(strlit "e");Const(n2w 88)])))as[x|]eqn:X;[|discriminate A].
rewrite(YfBU s _ ew 88 x lw Le X C88);reflexivity. }
assert(Dl:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
destruct(Yoy s _ _ bp lsp rtp _ _ _ _(proj1 M)Dl Enp Ar)as(-> & ->).
lazymatch type of Ebp with evaluate(_,?en0)=_=>set(en:=en0)in Ebp end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Lle:FLOOKUP(locals en)(strlit "l")=Some(ValWord lw))by(unfold en;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lee:FLOOKUP(locals en)(strlit "esz")=Some(ValWord(n2w 8)))by(unfold en;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Sf8:w2n(n2w 8:word 64)*(2*w2n cw)+32<dimword 64)by(change(w2n(n2w 8:word 64))with 8;exact Sfit).
assert(Hpe:FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
destruct(YfBa en u lw(n2w 8)bw nw cw hp v Cen Lle Lee C0 C8 C16 Lfit Ncap Sf8 Hpe Al Lim Ebp)as((stop&Pu&As&Lo&Hi) &base& -> &Base).
set(m:=set_var(strlit "slot")(ValWord(base+nw*n2w 8)%w)(set_locals(locals s)u))in Ecn.
destruct(YM5 _ _ _ _ _ Ecn)as[Es|(m4&Es&Er)];[destruct(store_step _ _ _ _ _ Es)as[(Q&_)|(Q&_)];discriminate Q|].
destruct(store_step _ _ _ _ _ Es)as[(Q&_)|(_&dst&vv&mm&D&V&Mm& ->)];[discriminate Q|].
cbn[eval]in D;unfold m in D;rewrite YoU in D;injection D as<-.
cbn[eval]in V;unfold m in V;rewrite Yua in V by discriminate;cbn[locals set_locals]in V;rewrite Lg in V;injection V as<-.
destruct(return_value _ _ _ _ Er)as(_&Gr).
assert(Pt:Yn t stop).
{ unfold Yn;rewrite Gt,Gr;cbn[globals set_memory];unfold m;cbn[globals set_var set_locals];exact Pu. }
exists stop;split;[exact Pt|split;[exact As|split;[lia|]]];intros a Ba Ah Ab.
assert(Mu:memory u a=memory en a)by exact(YfBW en u lw(n2w 8)bw nw cw hp a _ Cen Lle Lee C0 C8 C16 Lfit Ncap Sf8 Hpe ltac:(change(w2n hp<=scratchStart)in Lim;exact Lim)Ba Ah Ebp).
assert(Slot:a<>(base+nw*n2w 8)%w).
{ intro Eq;apply(f_equal w2n)in Eq.
assert(Wm:w2n(nw*n2w 8)%w=w2n nw*8)by(rewrite YfBX;change(w2n(n2w 8:word 64))with 8;[reflexivity|lia]).
destruct Base as[(-> &Lt)|(Lb&Ub)].
- rewrite wadd in Eq by(rewrite Wm;lia);rewrite Wm in Eq;lia.
- change(w2n Yy)with scratchStart in Ub;change scratchStart with 2952790016 in*.
rewrite wadd in Eq by(rewrite Wm;lia);rewrite Wm in Eq;lia. }
assert(Mi:misses_words a(base+nw*n2w 8)%w(flatten(ValWord lg)))by(cbn;split;[exact Slot|exact I]).
destruct(Ydh0 _ _ _ _ Er)as(Mr&_);rewrite Mt,Mr;cbn[memory set_memory].
rewrite(YDz _ _ _ _ _ _ Mi Mm);unfold m;cbn[memory set_var set_locals];rewrite Mu;reflexivity.
Qed.
  End QIO.
Module QbB2.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QIO Qb4a QcB Qag Qb2 Qad Qae QQ QT QZ Qao.
Open Scope N_scope.
Definition YfBd:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Example checked_log_registered_keys:forallb(fun key=>forallb(Qag.entry_ok key YfBb)(functions guestAst) &&Qag.keeps_key key YfBb(Yh guestFn_log_append))YfBd=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfBe {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word 64->Prop)(ew lw bw nw cw lg hp:word 64)ret:mapped s ->YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "e")=Some(ValWord ew) ->FLOOKUP(locals s)(strlit "log")=Some(ValWord lg) ->Yl s ew 88=panSem.Word lw ->Yl s lw 0=panSem.Word bw ->Yl s lw 8=panSem.Word nw ->Yl s lw 16=panSem.Word cw ->w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->8*(2*w2n cw)+32<dimword 64 ->w2n bw+8*w2n cw<dimword 64 -> (forall a,watch a ->w2n a+8<=w2n hp) -> (forall a,Yer7 s bs tx msg dir hp owns a \/watch a -> (w2n a+8<=w2n lw \/w2n lw+24<=w2n a) /\(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a)) ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return ret),t) ->YbE t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Reg H Al Lim E L C88 C0 C8 C16 Fit Ncap Sfit Bfit Below Apart Run.
destruct(YfBc s t ew lw bw nw cw lg hp ret M H Al Lim E L C88 C0 C8 C16 Fit Ncap Sfit Bfit Run)as(stop&P&A&Grow&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- refine(Yer9 s bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes stop M Reg H P A Grow _ Dom Byte _).
+intros key In;pose proof(proj1(forallb_forall _ _)checked_log_registered_keys key In)as OK.
apply andb_true_iff in OK as(Closed&Check).
exact(Qag.Yap key YfBb Closed(_,s)(proj1 M)Check _ _ Run).
+intros a R;destruct(Apart a(or_introl R))as(X&Y);exact(Keep a(Yer8 s bs tx msg dir hp owns a R)X Y).
- intros a W;destruct(Apart a(or_intror W))as(X&Y);exact(Keep a(Below a W)X Y).
Qed.
End QbB2.
Module QbB3.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QFO QAq Qau QaK Qat QJ Qab Qac QU Qae QaP Qb4a QcB Qag Qb2 Qad QQ QG QT Qao.
Open Scope N_scope.
Definition YfBf:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Example checked_union_registered_keys:forallb(fun key=>forallb(Qag.entry_ok key YeFw)(functions guestAst) &&Qag.keeps_key key YeFw(Yh guestFn_htab_union_into))YfBf=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfBg {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word 64->Prop)(hp:word 64)regions pre dst post src rv:mapped initial ->reached QG.entry_call initial(Yh guestFn_htab_union_into)s ->YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "src")(Yq src) ->Ya s(strlit "dst")(Yq dst) ->List.In src(pre++post) ->Yau src=Yau dst ->List.NoDup(map Yq(pre++dst::post)) -> (forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YaD s hp dst ->Ydd s hp regions(pre++dst::post) -> (forall a,Yer7 s bs tx msg dir hp owns a \/watch a ->exists b len,YnU regions(pre++post)b len/\YC b len a) ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->YbE t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M R Reg H A Lim S D In Width ND Fit Ready Group Cover Run.
destruct(YeG6 initial s t hp regions pre dst post src rv M R S D In Width ND Fit H A Lim Ready Group Run)as(stop&arrays&P&Al&Grow&_&_&_&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(path_mapped _ _ _ _ M R)as Ms.
assert(Keep:forall a,Yer7 s bs tx msg dir hp owns a \/watch a ->memory t a=memory s a).
{ intros a C;destruct(Cover a C)as(b&len&Seg&Word);exact(Frame b len a Seg Word). }
split.
- refine(Yer9 s bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes stop Ms Reg H P Al Grow _ Dom Byte(fun a X=>Keep a(or_introl X))).
intros key I;pose proof(proj1(forallb_forall _ _)checked_union_registered_keys key I)as OK.
apply andb_true_iff in OK as(Closed&Check).
exact(Qag.Yap key YeFw Closed(_,s)(proj1 Ms)Check _ _ Run).
- intros a W;exact(Keep a(or_intror W)).
Qed.
End QbB3.
Module Q91.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QaG QJ QN QT Qao QQ ProtectedGlobal Qag QfO QdK QcF QdP QeX Qko QyK Qp8 QSm Qd2 Qck SiteTracker Qaq Qcs QnA QaU.
Open Scope N_scope.
Import QQ2 Qkq QcB Q6I Q9o Qab Qac QaV.
Local Abbreviation success:= (Yh guestFn_incorporate_child_on_success).
Definition YfBh f:=bool_decide(f=strlit "log_append") ||bool_decide(f=strlit "htab_union_into").
Definition YfBi f:=bool_decide(f=strlit "incorporate_child_on_error") ||YfBh f.
Local Example success_layout_checked:YoE(strlit "incorporate_child_on_success")=success/\ YeY(strlit "incorporate_child_on_success")=true/\Ynj(strlit "incorporate_child_on_success")=true/\ ev_stores_fit(params(strlit "incorporate_child_on_success"))success=true/\ checked_frame_control YetI YfBi success=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbE F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yer0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YfBj(en:state 64 F)lower:=forall q x f args p ls rt fin rv,lreach success en q x ->YN q f args ->YfBh f=true ->QJ.entry_call x f args p ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(p,call)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->step call fin.
Theorem YfBk(x z:state 64 F)args p ls rt r ev lower:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YF x ev ->YH ev ->QJ.entry_call x(strlit "incorporate_child_on_success")args p ls rt ->let call:=set_locals ls(dec_clock x)in YfBj call lower ->evaluate(p,call)=(r,z) ->Yah r ->lower<=clock z ->step call z.
Proof.
intros M Owned Room Before Ev Fr Enter en Children Run Flow Time Init.
destruct success_layout_checked as(Name&Quiet&Active&Fits&Checked).
pose proof(YEV x _ args p ls rt(proj1 M)Enter)as Name';rewrite Name in Name';subst p.
destruct(YcN x z _ args success ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
set(P:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory en a).
assert(Move:forall a b:state 64 F,Yj b=Yj a ->P a ->P b).
{ intros a b E(R&W);split;[exact(Ygz a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros addr A;exact(eq_trans(f_equal(fun z=>memory z addr)E)(W addr A)). }
assert(EvAt:forall q u,lreach success en q u ->YF u ev).
{ intros q u At;pose proof(proj1 active_writer_table)as Closed.
pose proof(YBv _ _ Closed _ _ _ _ _ _(proj1 M)Enter Active)as Keep.
exact(eq_trans(proj2(Yai _ _ Closed success en _ _(proj1 M)Keep(Yaa _ _ _ _ At)))Ev). }
assert(Carry:forall u v,step u v ->P(Yj u) ->P(Yj v)).
{ intros u v Change At;destruct(Move(Yj u)u eq_refl At)as(R&W).
destruct(Change R)as(Post&Words);apply(Move v(Yj v)eq_refl);exact(conj Post(fun a A=>eq_trans(Words a A)(W a A))). }
apply(Move(Yj z)z eq_refl).
refine(Y1a success en P(proj1 M)YetI YfBi _ _ success Checked en z _(lr0 _ _)Run Logic.I _).
- intros q u f actual body locals sh At Here Good E t v Body.
pose proof(Yaa _ _ _ _ At)as Visit;pose proof(path_mapped success en _ _ M Visit)as Mu.
change(P(Yj(set_locals locals(dec_clock u))) ->P(Yj t)).
apply Carry. apply orb_true_iff in Good as[Error|Other].
+apply bool_decide_spec in Error;subst f.
refine(YetN body(set_locals locals(dec_clock u))t(Some(panSem.Return v))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu Owned Room Before _ Body).
exact(YetJ u t(strlit "incorporate_child_on_error")actual body locals sh _ ev eq_refl Mu(EvAt q u At)Fr E Body Logic.I).
+refine(Children q u f actual body locals sh t v At Here Other E Body _).
pose proof(YaP _ _ _ _(YbD _ _ _ _ _ _ _ _ _ Visit Here E))as T;rewrite Run,Body in T;cbn[snd]in T;lia.
- intros q Good u t o At E End;apply Carry.
destruct q;cbn[YetI]in Good;try discriminate Good.
destruct(Yj6 e)as[k|]eqn:Off in Good;[|discriminate Good].
pose proof(path_mapped success en _ _ M(Yaa _ _ _ _ At))as Mu.
refine(YetN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu Owned Room Before _ E).
split.
+intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
+intros a Low;destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&mem&Dst&Val&Write& ->)];[reflexivity|].
refine(YDz _ _ _ _ _ _ _ Write).
rewrite(Yd9H u e k ev dst Off(EvAt _ u At)Dst).
apply(YcMM ev a(w2n k)(flatten val)Fr).
*rewrite<-LENGTH_length;exact(YeQa success en u(params(strlit "incorporate_child_on_success"))e e0 k val Fits(QyK.entry_sok x _ args success ls rt(proj1 M)Enter)At Off Val).
*left;destruct Fr;lia.
- apply(Move en(Yj en)eq_refl);exact(conj Init(fun _ _=>eq_refl)).
Qed.
End Merge.
End Q91.
Module Q92.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qb5Y QbB2 QbB3 Qb4a Q91 QcB QaK Qau Qat QQ QG QN QJ QY Qac Qaq SiteTracker QU QcF QZ Qao QaP Qae QT.
Open Scope N_scope.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Section Sites.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbE F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YfBl(s:state 64 F)hp:=exists ew lw bw nw cw lg,Ya s(strlit "e")ew/\Ya s(strlit "log")lg/\Yl s ew 88=panSem.Word lw/\ Yl s lw 0=panSem.Word bw/\Yl s lw 8=panSem.Word nw/\Yl s lw 16=panSem.Word cw/\ w2n lw+24<dimword 64/\w2n nw<=w2n cw/\8*(2*w2n cw)+32<dimword 64/\w2n bw+8*w2n cw<dimword 64/\ (forall a,watch a ->w2n a+8<=w2n hp) /\ forall a,Yer7 s bs tx msg dir hp owns a \/watch a -> (w2n a+8<=w2n lw \/w2n lw+24<=w2n a) /\(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a).
Definition YfBm(s:state 64 F):=exists src,Ya s(strlit "src")src/\Yl s src 24=panSem.Word(n2w 0).
Definition YfBn(s:state 64 F)hp:=exists regions pre dst post src,Ya s(strlit "src")(Yq src) /\Ya s(strlit "dst")(Yq dst) /\ List.In src(pre++post) /\Yau src=Yau dst/\List.NoDup(map Yq(pre++dst::post)) /\ (forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ YaD s hp dst/\Ydd s hp regions(pre++dst::post) /\ forall a,Yer7 s bs tx msg dir hp owns a \/watch a ->exists b len,YnU regions(pre++post)b len/\YC b len a.
Definition YfBo(en:state 64 F)lower:=forall q x f args p ls rt fin rv,lreach success en q x ->YN q f args ->YfBh f=true ->QJ.entry_call x f args p ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(p,call)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->reg call ->forall hp,Yn call hp ->if bool_decide(f=strlit "log_append")then YfBl call hp else(~YfBm call ->YfBn call hp).
Local Example collection_bodies:YoE(strlit "log_append")=Yh guestFn_log_append/\ YoE(strlit "htab_union_into")=Yh guestFn_htab_union_into.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YfBp initial en lower:mapped initial ->reached QG.entry_call initial success en ->YfBo en lower ->YfBj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower.
Proof.
intros M R Layout q x f args p ls rt fin rv At Here Good Entry call Run Time Reg.
pose proof(Yaa _ _ _ _ At)as Visit.
pose proof(YbD _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inside.
pose proof(reached_trans _ _ _ _ _ _ R Visit)as Rx.
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
pose proof(YEV x f args p ls rt(proj1 Mx)Entry)as Body.
destruct(proj1 Reg)as(hp&os&fs&warm&H&A&Lim&_).
pose proof(Layout q x f args p ls rt fin rv At Here Good Entry Run Time Reg hp H)as L.
unfold YfBh in Good;apply orb_true_iff in Good as[Log|Union].
- rewrite Log in L;apply bool_decide_spec in Log;subst f;rewrite(proj1 collection_bodies)in Body;subst p.
destruct L as(ew&lw&bw&nw&cw&lg&E&G&C88&C0&C8&C16&Fit&Ncap&Sfit&Bfit&Below&Apart).
exact(YfBe call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch ew lw bw nw cw lg hp rv Mx Reg H A Lim E G C88 C0 C8 C16 Fit Ncap Sfit Bfit Below Apart Run).
- apply bool_decide_spec in Union;subst f;cbn in L;rewrite(proj2 collection_bodies)in Body;subst p.
destruct(classic(YfBm call))as[(src&Name&Count)|Nonempty].
+destruct(YetZ call fin src rv Name Count Run)as(Mem&Gl).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|intros;now rewrite Mem].
refine(Yer9 call bs tx msg fence first dir hp owns fin pl rows n bo arr log buf ws floor packet bytes hp Mx Reg H _ A(conj(N.le_refl _)Lim)_ Dom Byte _).
*unfold Yn;now rewrite Gl.
*intros;now rewrite Gl.
*intros;now rewrite Mem.
+specialize(L Nonempty);destruct L as(regions&pre&dst&post&src&S&D&In&Width&ND&Fit&Ready&Group&Cover).
refine(YfBg initial call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch hp regions pre dst post src rv M _ Reg H A Lim S D In Width ND Fit Ready Group Cover Run).
exact(reached_trans _ _ _ _ _ _ R Inside).
Qed.
End Sites.
End Q92.
Module QbB4.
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
Import QN QT QZ QaI QaN Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QvY QQ.
Import Qgi QSl QQV Qae Qad Qaa QaP Qbe.
Import alignment.
Import Parameters.
Definition YHm {F}(s:state 64 F) (ev l hp:word 64) (P:footprint):=exists data n cap,Yn s hp/\w2n hp<=scratchStart/\Yfa s l data n cap/\ 0<cap/\n<=cap/\scratchStart<=w2n l/\w2n l+24<=w2n ev/\w2n data+8*cap<=w2n l/\ (forall a,P a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a)).
Theorem YfBq {F}(s z t:state 64 F)ev l hp P key e rv value:mapped s ->w2n ev<=scratchEnd ->YHm s ev l hp P ->evaluate(Yh guestFn_lst_push,YMK s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->exists stop,YHm t ev l stop P/\w2n hp<=w2n stop/\(aligned 3 hp ->aligned 3 stop) /\ forall a,P a \/w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros M EvBound(data&n&cap&Heap&Limit& (B&Len&K) &Pos&Size&Lower&Header&End&Sep)Run.
change scratchStart with(w2n Yy)in Limit,Lower.
assert(Fit:16*cap<dimword 64)by(change scratchEnd with 2965299200 in EvBound;change(dimword 64)with 18446744073709551616;lia).
set(R:=fun a=>P a \/w2n ev<=w2n a).
assert(Protected:YcNG s l R).
{ apply(YdUR s l data hp n cap R M Heap Limit Fit Size B Len K).
- intros Spare a[Old|High] [Eq|Eq];try specialize(Sep a Old);apply(f_equal w2n)in Eq;first[rewrite word_mul_n2w,Yo in Eq by(pose proof(w2n_lt ev);lia)|rewrite Yo in Eq by(pose proof(w2n_lt ev);lia)];lia.
- intros Full Span a Side[(off&In&Eq)|(Over&Before)].
+destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt ev);lia);destruct Side as[Old|High];try specialize(Sep a Old);lia.
+destruct Side as[Old|High];try specialize(Sep a Old);lia. }
destruct(Protected z rv Run)as(slot&Value&Other).
destruct(Ye8v(YMK s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdUS s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
set(stop:=if n<?cap then hp else Yab hp(n2w(8*cap*2)))in*;injection Value as<-.
intros writer Val Write;destruct(YbQ writer t(Var Local key)e _ value(YaT _ _ _)Val Write)as(_&_&Keep).
assert(Shape:0<capacity/\n<capacity/\w2n base+8*capacity<=w2n l/\w2n hp<=w2n stop<=w2n Yy).
{ unfold base,capacity,stop in*;destruct(n<?cap)eqn:Test;[apply N.ltb_lt in Test|apply N.ltb_ge in Test];lia. }
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yo by(pose proof(w2n_lt l);lia);reflexivity).
exists stop;split.
- exists base,(n+1),capacity;split;[unfold Yn;rewrite(proj2(Ybm _ _ _ _ Write));exact Frontier|].
split;[unfold scratchStart;change(w2n stop<=2952790016);change(w2n Yy)with 2952790016 in*;lia|split].
+destruct New as(B' &N' &K');unfold Yfa,Yl in*;split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yo in Clash by(pose proof(w2n_lt ev);lia);lia.
+split;[lia|split;[lia|split;[exact Lower|split;[exact Header|split;[lia|]]]]].
intros a Old;specialize(Sep a Old);unfold base,capacity;destruct(n<?cap);lia.
- split;[lia|split;[unfold stop;destruct(n<?cap);[auto|intros;apply aligned_align]|]].
intros a A;destruct(Other a A)as(Away&Before);rewrite(Keep a Away);exact Before.
Qed.
End QbB4.
Module QbB5.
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
Import QN QT QU Qam QZ Qnc Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaA QQ Qax QbB4 Qaa.
Import Parameters.
Import alignment.
Theorem YfBr {F}(s t:state 64 F)ev log l hp rv P:mapped s ->w2n ev+280<=scratchEnd ->Ya s(strlit "e")ev ->Ya s(strlit "log")log ->Yl s ev 88=panSem.Word l ->YHm s ev l hp P ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->exists stop,YHm t ev l stop P/\Yl t ev 88=panSem.Word l/\w2n hp<=w2n stop/\(aligned 3 hp ->aligned 3 stop) /\forall a,P a \/w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros M EvBound E Lg List Layout Run;pose proof(proj1 M:code s=Yi)as C.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&slot&z&last&Args&Look&Call&Body& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YtB s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YcV _ _ _ _ _ _ Body)as(u&Put&End);apply Yp4 in End;subst last.
assert(Val:eval(set_var(strlit "slot")slot(set_locals(locals s)z))(Var Local(strlit "log"))=Some(ValWord log)).
{ cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg. }
destruct(YfBq s z u ev l hp P(strlit "slot")(Var Local(strlit "log"))slot log M ltac:(lia)Layout Call Val Put)as(stop&Next&Span&Align&Keep).
exists stop;split;[exact Next|split;[|exact(conj Span(conj Align Keep))]].
change(Yl u ev 88=panSem.Word l);unfold Yl;rewrite Keep;[exact List|right;rewrite Yo by(change scratchEnd with 2965299200 in EvBound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QbB5.
Module QbB6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QbB4 Qaa Qao QZ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QB6 QRn QaP.
Definition merge_protected(parent:word 64)(P:footprint):footprint:=fun a=>P a \/a=(parent+n2w 88)%w.
Theorem YfBs {F}(s:state 64 F)parent l hp(P X:footprint): (forall a,X a ->w2n parent<=w2n a) ->YH parent ->Yl s parent 88=panSem.Word l ->YHm s parent l hp P ->Yjl s parent(fun a=>P a \/X a).
Proof.
intros Extra(_&Roof&_)Slot(data&n&cap&Heap&Limit&Words&Pos&Fit&Floor&Head&End&Sep).
assert(Room:w2n parent+280<dimword 64)by(change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia).
exists l,data,n,cap;split;[exact Slot|split;[exact Words|split;[exact Floor|split;[exact Head|split;[exact Pos|split;[exact Fit|split;[exact End|]]]]]]].
intros a Own Vector;assert(Band:(w2n a+8<=w2n hp/\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a)) \/w2n parent<=w2n a).
{ destruct Own as[A|High];[left;exact(Sep a A)|right;exact(Extra a High)]. }
destruct Vector as[(i& [<-|[<-|[<-|[]]]] & ->)|(Lo&Hi)];rewrite ?Yo in Band by lia;lia.
Qed.
End QbB6.
Module Q8m.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbB2 Qb4a Q91 QcB Qau QQ QG QJ Qac Qaq SiteTracker QU QcF QZ Qao QaP Qae QT.
Open Scope N_scope.
Import Qb4a QbAC Qbr QaG Qmo Qag QbB6 QbAL QRn QPy Qaa Qav Q92.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++Yf6S).
Local Example YfBt:arena_check Yf6T success=true/\ forallb(fun key=>forallb(Qag.entry_ok key merge_allow)(functions guestAst) &&Qag.keeps_key key merge_allow success)YfBd=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition YfBu(xs:list(exp 64)):=match xs with[Var Local k]=>bool_decide(k=strlit "child")|_=>false end.
Local Definition YfBv(p:prog 64):=match p with|Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "incorporate_child_on_success") &&negb(YfBu xs) |_=>false end.
Local Example child_arguments_checked:forallb(YaF YfBv(fun _=>true))(functions guestAst)=true/\ excludes_site YfBv(fun _=>true)QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfBw {F}(initial x:state 64 F)site args p ls rt:mapped initial ->reached QG.entry_call initial site x ->YN site(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args p ls rt ->reached Ydm x p(set_locals ls(dec_clock x)).
Proof.
intros M R Here E.
pose proof(YaU _ _(proj1 child_arguments_checked)_ _ _ _(proj1 M)(proj2 child_arguments_checked)R)as Check.
assert(Yes:YfBu args=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YfBv]in Check;destruct(YfBu args);[reflexivity|discriminate Check|reflexivity|discriminate Check]. }
assert(Args:args=[Var Local(strlit "child")]).
{ destruct args as[|e[|u tl]];try discriminate Yes;destruct e;try discriminate Yes;destruct v;try discriminate Yes;cbn[YfBu]in Yes;apply bool_decide_spec in Yes;now subst. }
subst args;exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ E)).
Qed.
Section Merge.
Context {F:Type}(s en:state 64 F)(bs tx msg dir hp parent:word 64)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Definition reads a:=Yer7 en bs tx msg dir hp owns a \/watch a.
Local Definition fields(a:word 64):=a=(parent+n2w 88)%w \/a=(parent+n2w 216)%w.
Definition YfBx:=(exists l,Yl en parent 88=panSem.Word l/\QbB4.YHm en parent l hp reads) /\YvC s(fun a=>reads a \/fields a).
Theorem YfBy t child rv pl rows n bo arr log buf ws floor fence first packet bytes:mapped s ->reached Ydm s success en ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->YF en parent ->Ya en(strlit "child")child ->Yn s hp ->Yn en hp ->YfBx ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->evaluate(success,en)=(Some(panSem.Return rv),t) ->YbE t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ (forall a,watch a ->memory t a=memory en a) /\Yl t parent 216=Yl en parent 216.
Proof.
intros M R Fr Gap Ev Evc Ch Ps H((l&Field&Storage) &Union)Reg Run.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Roof.
change(w2n parent+280<=2965299200)in Roof.
assert(Room:w2n parent+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,fields a ->w2n parent<=w2n a).
{ intros a[->| ->];rewrite Yo by lia;lia. }
pose proof(YfBs en parent l hp reads fields High Fr Field Storage)as Own.
pose proof Storage as(data&count&cap&_&Lim&_&_&_&_&_&_&Sep).
assert(Bound:forall a,reads a ->w2n a+8<=w2n hp)by(intros;apply Sep;assumption).
assert(Away:forall a,reads a \/fields a ->YB8 parent a/\a<>(parent+n2w 96)%w).
{ intros a Held;assert(Off:forall i,List.In i[64;72;184;192;96] ->a<>(parent+n2w i)%w).
{ intros i I Eq;destruct Held as[Old|[F1|F2]].
- specialize(Bound a Old);rewrite Eq,Yo in Bound by(cbn in I;lia);cbn in I;lia.
- rewrite F1 in Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by lia;lia.
- rewrite F2 in Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by lia;lia. }
split;[intros i I;apply Off;cbn in*;tauto|apply Off;cbn;tauto]. }
pose proof(Yf70 s en t parent child hp rv(fun a=>reads a \/fields a)M R Fr Gap Ev Evc Ch Ps Lim(fun a I=>match I with or_introl A=>or_introl(Bound a A)|or_intror B=>or_intror(High a B)end) (or_intror(or_introl eq_refl))Away Own Union Run)as Keep.
destruct(proj1 Reg)as(h&os&fs&ws0&Ptr&A&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yf6U success en t hp _(proj1 YfBt)Me H A Lim Run Logic.I)as(top&End&Al&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|exact(conj(fun a W=>Keep a(or_introl(or_intror W)))(Keep _(or_intror(or_intror eq_refl))))].
refine(Yer9 en bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes top Me Reg H End Al Grow _ Dom Byte(fun a X=>Keep a(or_introl(or_introl X)))).
intros key I;pose proof(proj1(forallb_forall _ _)(proj2 YfBt)key I)as OK.
apply andb_true_iff in OK as(Closed&Check);exact(Qag.Yap key merge_allow Closed(_,en)(proj1 Me)Check _ _ Run).
Qed.
End Merge.
End Q8m.
Module QbB7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcB Qau QQ QJ SiteTracker QU QcF QZ Qao Qad QaP Qae QT.
Open Scope N_scope.
Import lemmas.
Import QbB4 Qgi QiS QbB5 QbAD QRn Q2C.
Lemma YfBz {F}(s:state 64 F)parent cursor:scratchStart<=w2n cursor ->Yhw s parent cursor ->Y2G s parent(w2n cursor+1).
Proof.
intros Low(l&data&Start&Span&End&Slot&D&N&C).
exists l,data,0,4;refine(conj Slot(conj(conj D(conj N C))_));repeat split;lia.
Qed.
Lemma YfC0 {F}(s:state 64 F)parent l data count cap hp(P:word 64->Prop):Yn s hp ->w2n hp<=scratchStart ->(forall a,P a ->w2n a+8<=w2n hp) ->Yfa s l data count cap ->0<cap ->count<=cap ->scratchStart<=w2n data ->w2n data+8*cap<=w2n l ->w2n l+24<=w2n parent ->YHm s parent l hp P.
Proof.
intros H High Below Vec Pos Size Low Span End.
exists data,count,cap;refine(conj H(conj High(conj Vec(conj Pos(conj Size _))))).
split;[lia|split;[exact End|split;[exact Span|]]];intros a W;specialize(Below a W);split;[exact Below|left;lia].
Qed.
Theorem YfC1 {F}(s t:state 64 F)parent l data count cap hp entry rv:mapped s ->YH parent ->Yn s hp ->w2n hp<=scratchStart ->Yl s parent 88=panSem.Word l ->Yfa s l data count cap ->count<cap ->scratchStart<=w2n data ->w2n data+8*cap<=w2n l ->w2n l+24<=w2n parent ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->Yl t data(count*8)=panSem.Word entry/\Y2G t parent(w2n data).
Proof.
intros M Fr H Lim Field Vec Fit Low Span End E L Run.
pose proof(proj1(proj2 Fr))as Roof.
assert(Store:YHm s parent l hp(fun _=>False)).
{ exact(YfC0 s parent l data count cap hp _ H Lim(fun _ Abs=>False_rect _ Abs)Vec ltac:(lia)ltac:(lia)Low Span End). }
destruct(YfBr s t parent entry l hp rv _ M Roof E L Field Store Run)as(top&_&Field' &_).
change scratchEnd with 2965299200 in Roof.
destruct(Yf6Y s t parent entry l data hp count cap rv M H Lim ltac:(change(w2n Yy)with scratchStart;lia)ltac:(lia)ltac:(lia)Span ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)E L Field Vec Run)as(Next&Size&Bounds&Cell&_).
assert(Spare:(count<?cap)=true)by(now apply N.ltb_lt).
rewrite Spare in Next,Size,Bounds,Cell;split;[exact Cell|].
exists l,data,(count+1),cap;refine(conj Field'(conj Next _));repeat split;lia.
Qed.
End QbB7.
Module QbB8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbY Qaq QeL QN SiteTracker QJ QSc.
Open Scope N_scope.
Import extra.
Import Qag3 Qad QT Qax Qey.
Lemma YfC2 {F}(s caller:state 64 F)key actual tail site args:code s=Yi ->lreach(YdRx key 32(Seq(YdRy actual)tail))s site caller ->YN site(strlit "build_mpt_indexed")args ->~In args(allcalls(strlit "build_mpt_indexed")tail) ->memory caller=memory s.
Proof.
intros C Path Here Absent.
destruct(Yl9 _ _ _ _ _ _ _ _ Path)as[(-> &_)|(body&ls&rt&val&z&Entry&Run&Shape&Rest)]; [destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(Yoy s _ _ _ _ _ _ _ _ _ C Yez Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdX en z _ val C eq_refl Run)as(ptr&_&_&_& -> &Mem&_)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Left|(u&_&Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& ->)|(p&st&Edge&_)];[exact Mem|inversion Edge].
- pose proof(Yf2 _ _ _ _ _ _ Right Here)as Bad;exact(False_rect _(Absent Bad)).
Qed.
Theorem YfC3 {F}(s caller:state 64 F)site args:code s=Yi ->lreach tx_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y3x 0 ->memory caller=memory s.
Proof.
intros C Path Here Which;rewrite(proj1 final_execution_builder_shapes)in Path.
eapply YfC2;[exact C|exact Path|exact Here|].
injection Which as ->;cbn;intros[Eq|[Eq|[]]];discriminate Eq.
Qed.
Theorem YfC4 {F}(s caller:state 64 F)site args:code s=Yi ->lreach YdRw s site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y3x 1 ->memory caller=memory s.
Proof.
intros C Path Here Which;rewrite(proj1(proj2 final_execution_builder_shapes))in Path.
eapply YfC2;[exact C|exact Path|exact Here|].
injection Which as ->;cbn;intros[Eq|[]];discriminate Eq.
Qed.
End QbB8.
Module QbB9.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qag3 QagD QbY QSc QSs QaP Qae Qaf QN QT QJ SiteTracker Qaq Qad QeL QG Qb7 Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbB8 Qdc Qag4.
Theorem YfC5 input ctxt s0 k s site caller args hp frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start tx_root_allocation s ->lreach tx_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args -> (Some args=List.nth_error Y3x 0 \/Some args=List.nth_error Y3x 1) ->Yn s hp ->w2n hp<=w2n Yy -> (forall a,cells frame a ->w2n YG<=w2n a/\Y0L start a/\w2n a+8<=w2n hp) -> (Some args=List.nth_error Y3x 1 ->forall u ls,let actual:=[loc "txs";loc "ntx";loc "txroot"]in lreach tx_root_allocation s(YdRy actual)u ->QJ.entry_call u(strlit "build_mpt_indexed")actual(Yh guestFn_build_mpt_indexed)ls One ->YdQ9 start(set_locals ls(dec_clock u))) ->holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites At Trail Here[First|Second]H Cap Cells Inputs Held.
- rewrite(YfC3 s caller site args(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)Trail Here First);exact Held.
- pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
pose proof(proj1 final_execution_builder_shapes)as Shape;rewrite Shape in Trail.
destruct(YdS2 s caller "txroot" [loc "txs";loc "ntx";loc "txroot"]site args YdRw hp frame C Trail Here ltac:(injection Second as ->;cbn;intros[Eq|[]];discriminate Eq)H Cap Held)as(z&Step&Rest&Fz&_).
{ intros u z Visit Out Mark Room Limit Fu Run.
rewrite<-Shape in Visit;pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Visit))as Call.
apply(YdSJ input ctxt s0 k u z(loc "txs")(loc "ntx")(strlit "txroot")hp(Yab hp(n2w 32))frame D Sites Call).
- intros ls Enter;exact(Inputs Second u ls Visit Enter).
- exact Out.
- exact Mark.
- pose proof(w2n_lt(Yab hp(n2w 32)));lia.
- intros a Own;destruct(Cells a Own)as(Front&Key&Old);repeat first[assumption|split|left;lia|lia].
- exact Fu.
- exact Run. }
rewrite(YfC4 z caller site args(Ydb _ _ _ _ C Step)Rest Here Second);exact Fz.
Qed.
End QbB9.
Module QbBA.
Import SiteTracker.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaM QJ QN Qab QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbY.
Definition YfC6(f:mlstring):=existsb(fun k=>bool_decide(f=k))(List.map strlit["process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"compute_state_root"]).
End QbBA.
Module QbBB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaey Qaf Qaq QG SiteTracker QJ QN QT Qey.
Open Scope N_scope.
Import QeL QhW QSc QbY.
Local Transparent Yi.
Local Opaque guestAst.
Import Qahc Qah0 Qagy Qagz Qb7 QSs Qaf.
Import SourceSemantics.
Import panProps.
Definition YfC7:list(exp 64) := [Var Local(strlit "txs");Var Local(strlit "ntx");Var Local(strlit "txroot")].
Definition YfC8(args:list(exp 64)) :=args=YfC7.
Local Lemma YfC9 {F}(start caller:state 64 F)site:code start=Yi ->reached QG.entry_call start site caller ->YN site(strlit "build_mpt_indexed")YfC7 ->exists block,reached QG.entry_call start Yi8 block/\lreach Yi8 block site caller.
Proof.
intros C Path Here.
destruct(YPj _ _ _ _ Path)as[Local|(p&initial&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(Yf2 _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(Yf2 _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdOy(functions guestAst)name params pc r(strlit "build_mpt_indexed")YfC7 DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite(proj1 ProofBatch0060.QSc.lists_checked)in M.
destruct ProofBatch0060.QSc.declarations as(B&S);destruct ProofBatch0060.QSc.lists_checked as(_&BA&_).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=Yi8)by(unfold Yi8;congruence);subst pc;eauto.
Qed.
Theorem YfCA input ctxt s0 k site caller ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->YdXw YfC8 start ->reached QG.entry_call start site caller ->YN site(strlit "build_mpt_indexed")YfC7 ->QJ.entry_call caller(strlit "build_mpt_indexed")YfC7(Yh guestFn_build_mpt_indexed)ls One ->YdQ9 start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values At Here Enter.
pose proof(evaluate_decls_functions _ guestAst s0 D)as C0.
destruct(YfC9 start caller site C0 At Here)as(block&En&Path).
destruct(YdVY input ctxt s0 k block site caller YfC7 D Sites En Path Here)as(source&rows&tx&rc&n&top&_&Tail&Tx&Rc&N&Order&_&Bound&Left&Right&Fit&Hp).
pose proof(YJ _ start C0 _ _ At)as C.
destruct(YdVl rows caller site YfC7 top C Tail Here Hp Fit)as(mark&Mark&High&Cap).
assert(Room:w2n tx+16*n<=w2n mark)by lia.
pose proof(Values block site caller(strlit "txs")(strlit "txroot")tx n mark En Path(or_introl(conj eq_refl eq_refl))eq_refl Here Tx N Bound Mark Room)as V.
pose proof Enter as(vs&Args&Lookup&Tick).
destruct(ProofBatch0061.Qah0.YdVm(eval caller) (Var Local(strlit "txs"))(Var Local(strlit "ntx"))(Var Local(strlit "txroot"))_ _ _ Tx N Args)as(out&A).
destruct(Yoy caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_& ->).
exists mark,tx,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold Y5I;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]].
Qed.
End QbBB.
Module QWo.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbY QSs QaP Qae QN QT QJ SiteTracker Qaq QU Qey QeL QG Qb7 QQ Qaw Qah Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc7 QaM QnM Qcb Qvj QVA QUV QPK QUB.
Local Lemma YfCB input ctxt s0 k block caller site args tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Yi8 block ->lreach Yi8 block site caller ->YN site(strlit "build_mpt_indexed")args ->Ya caller(strlit "txs")tx ->w2n YG<=w2n tx/\Y0L start tx.
Proof.
intros D start Sites Block Path Here Tx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(YdRv _ _ _ _ block caller _ _ receipt_binding_before_builders Path Here)as(u&At&To).
destruct(YcpO start u M Base Sites(reached_trans _ _ _ _ _ _ Block At))as(bo&arr&w&hp& (init&Seen&Heap) &A&_&_&_&_&Gap&_).
pose proof(Yjq(strlit "txs")Yul u site caller eq_refl To)as Same.
unfold Ya in Tx,A;rewrite Same,A in Tx;injection Tx as<-.
destruct(YdIt start init Yas M Base eq_refl Seen)as(ptr&H&Low&_).
unfold Yn in Heap;rewrite Heap in H;injection H as<-.
pose proof(YdVV input ctxt s0 k init bo D M Seen Heap)as Keys.
split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Definition YfCC tx rc mark n:=YbCH(Y9U tx mark n)(Y9U rc mark n).
End QWo.
Module QbBC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaP QbY QeX QTQ QxV Qc7.
Definition YfCD(f:mlstring):=existsb(fun k=>bool_decide(f=k)) (map strlit["lst_push";"clear_account_preserving_balance";"incorporate_tx_into_block"]).
Definition YfCE(p:prog 64):=match p with|Store(Var Local x)_=>bool_decide(x=strlit "slot") ||bool_decide(x=strlit "rl") |Store(Op asm.Add[Var Local x;_])_=>bool_decide(x=strlit "stable_logs") ||bool_decide(x=strlit "stable_lp") |_=>false end.
Local Definition YfCF p:=YfCE p||YdVz p.
Local Definition log_calls f:=YfCD f||bool_decide(f=strlit "lst_new") ||returning_memory_reader 8 f.
Local Example receipt_suffix_checked:checked_frame_control YfCF log_calls Yum=true.
Proof. vm_compute;reflexivity. Qed.
End QbBC.
Module QbBD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf QeL QnM QJ SiteTracker QU QG QQ QN QT QY Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QMB Qav QZ QbF Qaa QaP QbY Qak Qac QeX Qdo QxV Qc7 Qdr QTl Qc9 QcC QmM Qea Qdz Qbe.
Definition YfCG mark parent:=YAU mark parent Ymt/\ excludes_site(Yip mark parent) (fun _=>true)YjN=true/\ mark YjN=false.
Example array_tail_stable_origins:YfCG YdJc YdJd/\ YfCG YdJd YdJe.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfCH {F} mark parent(s u:state 64 F)q:YfCG mark parent ->code s=Yi ->reached YjN s q u ->mark q=true ->exists p v,reached YjN s p v/\ child_run p v q u/\ parent p=true.
Proof.
intros((D&P) &Root&Off)C At Mark.
destruct(Ygi mark parent Ymt D P YjN s u q C Root Off At Mark)as(p&v&Seen&Edge& [Ok|(f&args&ls&rt&Bad&_)]);[eauto|discriminate Bad].
Qed.
Import QB0.
Lemma YfCI {F} (s u:state 64 F) (low:N) :mapped s ->Ykf(Ylf(low))s ->reached YjN s YdJb u ->exists hp data,Ya u(strlit "stable_logs")hp/\ low<=w2n hp/\ w2n hp+24<=w2n data<=w2n Yy/\ Yl u hp 0=panSem.Word data.
Proof.
intros M Floor At;destruct array_tail_stable_origins as(First&Second).
destruct(YfCH _ _ _ _ _ First(proj1 M)At eq_refl)as(q&v&Seen&Edge&Q).
destruct q;try discriminate Q.
cbn[YdJd]in Q;apply andb_true_iff in Q as(L&R).
apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Eq ->]|[Eq _]];subst;try discriminate R.
destruct(YfCH _ _ _ _ _ Second(proj1 M)Seen ltac:(cbn[YdJd];rewrite R;reflexivity))as(p&x&Prev&Link&B).
destruct p;try discriminate B;cbn[YdJe]in B.
apply andb_true_iff in B as(Names&_);apply andb_true_iff in Names as(K&N).
apply bool_decide_spec in K,N;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YJ _ _(proj1 M)_ _ Prev)as C.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Lookup)as Bad;discriminate Bad end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as(vs&_&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Lookup)as BodyEq;subst;assert(Inside:reached YjN s(Yh guestFn_lst_new)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Prev|eapply bound_run;exact H])end.
destruct(YpP Ybj6 YjN s _(Yh guestFn_lst_new)low factory_excludes_heap_primitives(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)Floor Inside eq_refl)as(hp&Heap&Old&Limit).
destruct(YdJa(set_locals ls(dec_clock x))u hp val C Heap Limit ltac:(assumption))as(cap&_& -> &Room&Ptr&_).
exists hp,(Yab hp(n2w 24));split;[apply YaT|auto].
Qed.
Theorem YfCJ {F}(rows s:state 64 F)top frame:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached YjN rows Yum s -> (forall a,cells frame a ->w2n a+8<=w2n top) ->YGP Yum s(fun st=>holds frame(memory st))YdJb.
Proof.
intros M H Cap Path Cells u t r At E Good Held.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
destruct(YfCI rows u(w2n top)M ltac:(exists top;split;[exact H|lia])Site)as(hp&data&Ptr&Bound&Room&_).
pose proof(Ybg _ _ _(n2w 8)Ptr)as Addr.
apply(holds_local frame(memory u)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
- unfold YdJb in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Addr in E;cbn[ValWord]in E.
destruct(eval u(Var Local(strlit "nl")));[|injection E as _<-;reflexivity].
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- apply(Ys6 u t _(Var Local(strlit "nl"))_(w2n top)(path_mapped _ _ _ _ M Site)Addr).
+rewrite Yo by(pose proof(w2n_lt data);lia);lia.
+exact E.
+lia.
Qed.
End QbBD.
Module QbBE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf QeL QnM QJ SiteTracker QU QQ QN QT QY Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qav QaN QZ QbF Qbp Qaa QaP QbY Qac QeX QxV Qc7 Qdr QUo QTl QWz QmM Qea Qdz Qbe QbBD QTb QaW Qbg Qnc QbB QbH.
Local Example stable_read_origin:YfCG YdJj YdJk.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Theorem YfCK {F}(s u:state 64 F)(low:N)q v:mapped s ->Ykf(Ylf(low))s ->reached YjN s(Dec(strlit "stable_lp")One YdJm q)u ->eval u YdJm=Some v ->exists data,v=ValWord data/\low<=w2n data<=w2n Yy.
Proof.
intros M Floor At V.
destruct(YfCH _ _ _ _ _ stable_read_origin(proj1 M)At eq_refl)as(p&x&Seen&Edge&Q).
destruct p;try discriminate Q;cbn[YdJk]in Q;apply andb_true_iff in Q as(A&B).
apply YdJl in A;subst p1.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[Eq Write]];[discriminate Bad|subst p2].
assert(Site:reached YjN s YdJb x)by(eapply reached_child;[exact Seen|apply seq_left_run]).
destruct(YfCI s x low M Floor Site)as(hp&data&H&Old&Room&Ptr).
assert(Pos:Ya u(strlit "stable_logs")hp).
{ unfold Ya;rewrite(proj1(Ybm _ _ _ _ Write));exact H. }
pose proof(Ybg _ _ _(n2w 8)H)as Addr.
assert(Cell:Yl u hp 0=panSem.Word data).
{ unfold Yl in*;rewrite(Ys6 x u _(Var Local(strlit "nl"))_(w2n hp+8) (path_mapped _ _ _ _ M Site)Addr ltac:(rewrite Yo by(pose proof(w2n_lt data);lia);lia)Write).
- exact Ptr.
- rewrite Yo by(pose proof(w2n_lt data);lia);lia.
}
exists data;split;[exact(YtB u _ _ _ _ _ Pos Cell V)|lia].
Qed.
Theorem YfCL {F}(s u:state 64 F) (low:N):mapped s ->Ykf(Ylf(low))s ->reached YjN s YdJp u ->exists dst,eval u(YdJo(strlit "stable_lp"))=Some(ValWord dst) /\low<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed&_&Bad&_&Ex).
assert(Root:Yfu YdJj YdTQ(fun _=>true)YjN=true)by reflexivity.
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p&x&Read&Seen&Path).
pose proof(Yc3 _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map YdTS _ _ Member)as Shape;change(In(YdTS p)[YdTT])in Shape.
assert(Eq:YdTS p=YdTT)by(destruct Shape as[<-|[]];reflexivity).
destruct(YdTU _ Eq)as(rest& -> &Off).
destruct(Ya5 _ _ _ _ Path)as[(E&_)|(q&y&E&Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x YdJm=Some ?val|- _=>destruct(YfCK s x low _ val M Floor Seen V)as(data& -> &Older&Hi)end.
destruct(Ya5 _ _ _ _ Next)as[(E0&_)|(q&z&E0&R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(YaU _ _ Ex YdTR(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(YJ _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(YdTR,_)=(None,?z) |- _=>destruct(YcZ _ _ _ _ Zero)as(v& [= <-] & ->)end.
destruct(Ya5 _ _ _ _ R0)as[(E1&_)|(q&w&E1&R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached YdJs ?st _ _=>assert(Init:YdJt st data)end.
{ exists 0;split;[apply Yat;[discriminate|apply YaT]|split;[apply YaT|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with YdJt ?st _=>destruct(YdJy st _ data _(path_mapped _ _ _ _ M Seen)Init R1)as(i&D&I&Fit)end.
exists(data+n2w(i*8))%w;split;[exact(YdJu u _ data i D I)|rewrite Yo by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _=>pose proof(YaU _ _ Ex tail st YdJp u ltac:(eapply YfB;[|exact E1];exact(YJ _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.
Import QbBC.
Definition YfCM p:=match p with Store(Var Local _)_=>YfCE p|_=>false end.
Definition YfCN p:=YfCE p&&negb(YfCM p).
Local Example two_stable_stores:YeM YfCN YjN=[YdJb;YdJp].
Proof. vm_compute;reflexivity. Qed.
Theorem YfCO {F}(rows s:state 64 F)top frame p:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached YjN rows Yum s -> (forall a,cells frame a ->w2n a+8<=w2n top) ->YfCN p=true ->YGP Yum s(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u t r At E Good Held.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(Yc3 _ _ _ _ _(proj1 M)Site Mark)as Member.
rewrite two_stable_stores in Member;destruct Member as[<-|[<-|[]]].
- exact(YfCJ rows s top frame M H Cap Path Cells u t r At E Good Held).
- destruct(YfCL rows u(w2n top)M ltac:(exists top;split;[exact H|lia])Site)as(dst&Addr&Old).
apply(holds_local frame(memory u)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
+unfold YdJp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Addr in E;cbn[ValWord]in E.
destruct(eval u(panLang.Load One(YdJo(strlit "lp"))));[|injection E as _<-;reflexivity].
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
+exact(Ys6 u t _ _ dst(w2n top)(path_mapped _ _ _ _ M Site)Addr Old E a ltac:(lia)).
Qed.
End QbBE.
Module QWF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QnM QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaP QbY Qak QxV Qc7 QaM Qsi Qfm Qab.
Definition YfCP {F}(en:state 64 F)tx rc mark i:=forall v u,reached Yaf en Yuf v ->caller_path(Yvt(strlit "rc"))YxT u Yuf v ->Yol v tx mark(i+1) ->Yol v rc mark i ->Yol u tx mark(i+1) /\Yol u rc mark i.
End QWF.
Module QXc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QnM QJ SiteTracker QQ QN QT QY Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QMB Qav QaP QbY Qak Qac QeX Qdo Qc7 Qgn QaM Qab QG0 Qzx Qhl Qyy.
Inductive descriptor_factory:=log_list|fresh_table|transaction_environment|fresh_message.
Definition YfCQ k:=match k with log_list=>strlit "lst_new"|fresh_table=>strlit "htab_new" |transaction_environment=>strlit "te_new"|fresh_message=>strlit "msg_new" end.
Definition YfCR k:=Yh(match k with log_list=>guestFn_lst_new|fresh_table=>guestFn_htab_new|transaction_environment=>guestFn_te_new|fresh_message=>guestFn_msg_new end).
Definition YfCS f:=existsb(fun k=>bool_decide(f=YfCQ k))[log_list;fresh_table;transaction_environment;fresh_message].
Local Definition YfCT(p:prog 64):=match p with DecCall k One f[Const _]_=>bool_decide(f=strlit "alloc") &&existsb(fun x=>bool_decide(k=x))(map strlit["l";"t";"te";"m"])|_=>false end.
Local Example factory_floor_check:forallb(YaF YfCT Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example factory_entries:forall k,YfCT(YfCR k)=true/\ exists ps,FLOOKUP Yi(YfCQ k)=Some(ps,(YfCR k,One)).
Proof. destruct k;split;first[reflexivity|eexists;vm_compute;reflexivity]. Qed.
Theorem YfCU {F}(rows s:state 64 F)root top frame:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached YjN rows root s -> (forall a,cells frame a ->w2n a+8<=w2n top) ->Yyg root s(fun st=>holds frame(memory st))YfCS.
Proof.
intros M H Cap Path Cells f vs p ls rt Factory Look u z v At Run Before.
apply existsb_exists in Factory as(k&_&Eq);apply bool_decide_spec in Eq;subst f.
destruct(factory_entries k)as(Mark&ps&Fn).
assert(Eq:p=YfCR k)by(eapply(Yak rows _ _ _ _ _ _ _ _(proj1 M)Fn);rewrite(proj1 M);exact Look);subst p.
pose proof(reached_trans _ _ _ _ _ _ Path At)as To.
destruct(YpP YfCT YjN rows u(YfCR k) (w2n top)factory_floor_check(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)ltac:(exists top;split;[exact H|lia])To Mark)as(hp&Heap&Old&Limit).
pose proof(path_mapped _ _ _ _ M To)as Mu.
apply(holds_local frame(memory u)(memory z));[|exact Before];intros a Own;specialize(Cells a Own).
destruct k;cbn[YfCR]in Run.
- exact(YdJY u z hp _ a Mu Heap Limit ltac:(lia)Run).
- exact(Ybjo u z hp _ a Mu Heap Limit ltac:(lia)Run).
- destruct(new_environment_heap_prefix u z v(proj1 Mu)Run)as(ptr&P&_&Keep).
unfold Yn in P,Heap;rewrite Heap in P;injection P as<-;apply Keep;[change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia|lia].
- destruct(YbwK u z v(proj1 Mu)Run)as(ptr&P&_&Keep).
unfold Yn in P,Heap;rewrite Heap in P;injection P as<-;apply Keep;[change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia|lia].
Qed.
End QXc.
Module QWG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QN QT Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaI Qam QgF Qag Qaa QaP QbY Qak QeX QTQ Qc7 Qgn QaM Qab.
Definition YfCV(p:prog 64):=match p with|Store(Op asm.Add[Var Global k;Const off])(Op _ _)=>bool_decide(k=strlit "bo") && (w2n off<=?80) |_=>false end.
Definition YfCW f:=existsb(fun k=>bool_decide(f=k))(map strlit["calculate_blob_gas_price";"check_transaction";"compute_contract_address";"create_ether";"get_account";"htab_new";"htab_set";
"increment_nonce";"keccak256";"lst_new";"memcpy";"msg_new";"process_message_call";"recover_sender_with_chain_id";
"set_account_balance";"te_new";"udiv_small5";"validate_transaction"]).
Local Definition middle_calls f:=if YfCW f then true else returning_memory_reader 8 f.
Lemma YfCX p:YfCV p=true ->exists off op xs,p=Store(Op asm.Add[Var Global(strlit "bo");Const off])(Op op xs) /\w2n off<=80.
Proof.
destruct p;try discriminate;unfold YfCV;repeat match goal with| |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply andb_true_iff in B as(K&N);apply bool_decide_spec in K;subst;apply N.leb_le in N;eauto 8.
Qed.
Lemma YfCY {F}(en:state 64 F)bo frame p:code en=Yi ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) -> (forall a,cells frame a ->w2n bo+88<=w2n a) ->YfCV p=true ->YGP Yaf en(fun st=>holds frame(memory st))p.
Proof.
intros C Bo Cells Mark;destruct(YfCX p Mark)as(off&op&xs& -> &Bound).
intros s t r At E Good Held.
pose proof(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)At))as K.
assert(A:eval s(Op asm.Add[Var Global(strlit "bo");Const off])=Some(ValWord(bo+off)%w)).
{ rewrite<-(n2w_w2n off);apply YdJ;rewrite K;exact Bo. }
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(eval s(Op op xs))as[v|]eqn:V.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _<-;reflexivity. }
destruct(Yxx s _ _ _ V)as[w ->];destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- destruct(YbQ _ _ _ _ _ _ A V E)as(_&_&Keep);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;rewrite<-(n2w_w2n off),Yo in Eq by(pose proof(w2n_lt a);lia);lia.
Qed.
End QWG.
Module QZ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf QeL QJ SiteTracker QG QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qav Qam QbF QaP QbY Qak QxV Qc7 Qgn QaM Qab QXc QSH QagY QaW QcC Qc9 QvY QagX.
Definition YfCZ mark parent:=YAU mark parent Ymt/\ excludes_site(Yip mark parent)(fun _=>true)Yum=true/\mark Yum=false.
Lemma YfCa {F} mark parent(s u:state 64 F)q:YfCZ mark parent ->code s=Yi ->reached Yum s q u ->mark q=true ->exists p v,reached Yum s p v/\child_run p v q u/\parent p=true.
Proof.
intros((D&P) &Root&Off)C At Mark.
destruct(Ygi mark parent Ymt D P Yum s u q C Root Off At Mark)as(p&v&Seen&Edge& [Ok|(f&args&ls&rt&Bad&_)]);[eauto|discriminate Bad].
Qed.
Example suffix_push_origins:forall stable,YfCZ(YdTj stable)(YdTk stable) /\ YfCZ(YdTk stable)YdTl/\ map YdTm(YeM(Yjw(YdTk stable))Yum)= [YdTn stable;YdTn stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition YfCb {F}(s:state 64 F)frame:=forall stable tail u l,reached Yum s(DecCall(YJl stable)One(strlit "lst_push")(Y2p stable)tail)u ->eval u(Ybb(strlit "bo")(YSZ stable))=Some(ValWord l) ->YcNG u l(cells frame).
Theorem YfCc {F}stable(s u:state 64 F)frame dst:code s=Yi ->YfCb s frame ->reached Yum s(YdTi stable)u ->eval u(Var Local(YJl stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(suffix_push_origins stable)as(First&Second&Shapes).
assert(Mark:YdTj stable(YdTi stable)=true)by(destruct stable;reflexivity).
destruct(YfCa _ _ _ _ _ First C At Mark)as(q&y&Seen&Edge&Q).
destruct q;try discriminate Q.
cbn[YdTk]in Q;apply andb_true_iff in Q as(L&R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:YdTk stable(Seq(YdTi stable)q2)=true)by(cbn[YdTk];rewrite Mark,R;reflexivity).
destruct(YfCa _ _ _ _ _ Second C Seen SeqMark)as(p&x&Prev&Link&B).
destruct p;try discriminate B;cbn[YdTl]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(YJ _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>pose proof(Yc3(Yjw(YdTk stable))_ _ _ cmd C Prev SeqMark)as Mem;pose proof(in_map YdTm _ _ Mem)as Sig;rewrite Shapes in Sig;assert(Eq:YdTm cmd=YdTn stable)by(destruct Sig as[<-|[<-|[]]];reflexivity)end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct(YdTq stable _ _ _ _ Cx H)as(l0&Operand&Body&State);subst;rewrite State in*end.
rewrite Eshape in Prev.
match goal with H:evaluate(Yh guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _=>destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr&Value&Keep)end.
rewrite Value in Addr.
cbn[eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as<-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
Import QA4 Qhf QbL.
Example suffix_payload_sites:YfCZ(YdTX receipt_log_pointer)(YdTY receipt_log_pointer) /\ forallb(YaF(YdTY receipt_log_pointer)YyO)(functions guestAst)=true/\ checked_spine(YdTY receipt_log_pointer)YyO Yum=true/\ shape_spine(YdTY receipt_log_pointer)(YdTV receipt_log_pointer)(YdTZ receipt_log_pointer)false Yum=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfCd {F}(s u:state 64 F)a e v:code s=Yi ->reached Yum s(Store a e)u ->YdTX receipt_log_pointer(Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct suffix_payload_sites as(Origin&Closed&Check&Shape).
destruct(YfCa _ _ _ _ _ Origin C At Mark)as(p&x&Parent&Edge&Seen).
pose proof(YWj _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(YdTP _ _ _ _ _ _ _ _(YdTa receipt_log_pointer)Way false Shape ltac:(discriminate))as(raw&Var&Sh).
destruct p;try discriminate Seen;cbn[YdTY]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
cbn[YdTX]in Mark.
repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
apply andb_true_iff in Mark as(_&Mark);apply bool_decide_spec in Mark;subst.
cbn[YdTV]in Var;destruct(YfD raw Sh)as(w& ->);cbn[eval]in V;rewrite Var in V;injection V as<-;eauto.
Qed.
End QZ1.
Module QXq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf QeL QnM QJ Qaq SiteTracker QQ QN QT Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaP QbY QeX QTQ QxV Qc7 Qgn QaM Qab QdP QXc QJt.
Import QZ1 QSH QagY QaW QbBC QbBE Qcs Qdb.
Definition YfCe f:=YfCD f&&negb(bool_decide(f=strlit "lst_push")).
Local Example actual_push_signatures:map YdTm(collect_sites YdTo Yum)= [YdTn false;YdTn true].
Proof. reflexivity. Qed.
Local Example actual_slot_stores:collect_sites YfCM Yum=[YdTi false;YdTi true].
Proof. reflexivity. Qed.
Local Lemma YfCf {F}(s:state 64 F)frame stable:code s=Yi ->YfCb s frame ->YGP Yum s(fun st=>holds frame(memory st))(YdTi stable).
Proof.
intros C Slots u z r At E Good Held.
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own.
unfold YdTi in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u(Var Local(YJl stable)))as[[[dst]| | ]|]eqn:A;try solve[injection E as _<-;reflexivity].
destruct(eval u(Y8I stable))as[val|]eqn:V;[|injection E as _<-;reflexivity].
assert(Scalar:exists w,val=ValWord w).
{ destruct stable;[exact(YfCd s u _ _ val C At eq_refl V)|exact(Yg4 _ _ _ V)]. }
destruct Scalar as[w ->].
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection E as _<-;[|reflexivity].
refine(YDz _ _ _ _ _ _ _ W);split;[exact(YfCc stable s u frame dst C Slots At A a Own)|exact Logic.I].
Qed.
Local Lemma YfCg {F}(s:state 64 F)frame:code s=Yi ->YfCb s frame ->YlE Yum s(fun st=>holds frame(memory st))(fun f=>bool_decide(f=strlit "lst_push")).
Proof.
intros C Slots site u f args pc ls rt At Here Allowed Enter z rv Run Held;apply bool_decide_spec in Allowed;subst f.
assert(Push:YdTo site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(ProofBatch0073.QJt.selected_lexical_site _ _ _ _ _ At Push)as Member.
pose proof(in_map YdTm _ _ Member)as Sig;rewrite actual_push_signatures in Sig.
assert(Bind:exists stable tail,site=DecCall(YJl stable)One(strlit "lst_push")(Y2p stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply YdTr;symmetry;exact E. }
destruct Bind as(stable&tail& ->);destruct Here as(_& <-).
destruct(YdTq stable u pc ls rt(Ydb _ _ _ _ C At)Enter)as(l&Operand& -> &State).
rewrite State in Run;destruct(Slots stable tail u l(Yaa _ _ _ _ At)Operand z rv Run)as(ptr&_&Keep).
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;exact(proj2(Keep a Own)).
Qed.
Theorem YfCh {F}(rows s t:state 64 F)top ret frame:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached YjN rows Yum s -> (forall a,cells frame a ->w2n a+8<=w2n top) ->YfCb s frame ->YlE Yum s(fun st=>holds frame(memory st))YfCe ->holds frame(memory s) ->evaluate(Yum,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros M H Cap Path Cells Slots Writers Held Run;pose proof(YJ _ _(proj1 M)_ _ Path)as C.
refine(Y1a Yum s(fun st=>holds frame(memory st))C QbBC.YfCF QbBC.log_calls _ _ Yum QbBC.receipt_suffix_checked s t _(lr0 _ _)Run Logic.I Held).
- intros site u f args pc ls rt At Here Allowed Enter;unfold QbBC.log_calls in Allowed.
apply Bool.orb_true_iff in Allowed as[Both|Reader].
+apply Bool.orb_true_iff in Both as[W|New].
*destruct(bool_decide(f=strlit "lst_push"))eqn:Push.
-- exact(YfCg s frame C Slots site u f args pc ls rt At Here Push Enter).
-- apply(Writers site u f args pc ls rt At Here);[unfold YfCe;rewrite W,Push;reflexivity|exact Enter].
*apply bool_decide_spec in New;subst f.
exact(Ydrc _ _ _ _ _ _ _ _ _ _ _ C(YfCU rows s _ top frame M H Cap Path Cells)At Here eq_refl Enter).
+exact(Ydrc _ _ _ _ _ _ _ _ _ _ _ C(YdW1 _ _ frame 8 C)At Here Reader Enter).
- intros p Check;apply Bool.orb_true_iff in Check as[Log|Prim];[|apply Ydrb;exact(YdW0 _ _ frame p Prim)].
destruct(YfCM p)eqn:Push.
+intros u z r At;pose proof(ProofBatch0073.QJt.selected_lexical_site _ _ _ _ _ At Push)as Member;rewrite actual_slot_stores in Member.
destruct Member as[<-|[<-|[]]];eapply YfCf;[exact C|exact Slots|exact(Yaa _ _ _ _ At)|exact C|exact Slots|exact(Yaa _ _ _ _ At)].
+apply Ydrb;apply(YfCO rows s top frame p M H Cap Path Cells);unfold YfCN;rewrite Log,Push;reflexivity.
Qed.
End QXq.
Module QY0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QnM QJ SiteTracker QQ QN QT QY Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QMB Qam Qaa QaP QbY Qak Qac Qdo QxV QWo Qc7 Qgn QVK QaM Qab QdP QWF QXc QVC.
Import QZ1 QXq QSH Qwy QQV Qgi.
Definition YfCi {F}(s:state 64 F)(top l:word 64):=exists data count cap,Yfa s l data count cap/\count<=cap/\w2n top<=w2n l/\w2n l+24<=w2n Yy/\ w2n top<=w2n data/\w2n data+8*cap<=w2n Yy.
Definition YfCj {F}(s:state 64 F)top:=forall stable tail u l,reached Yum s(DecCall(YJl stable)One(strlit "lst_push")(Y2p stable)tail)u ->eval u(Ybb(strlit "bo")(YSZ stable))=Some(ValWord l) ->YfCi u top l.
Theorem YfCk {F}(rows s:state 64 F)top frame:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached YjN rows Yum s -> (forall a,cells frame a ->w2n a+8<=w2n top) ->YfCj s top ->YfCb s frame.
Proof.
intros M H Cap Path Cells Layout stable tail u l Site Operand.
destruct(Layout stable tail u l Site Operand)as(data&n&cap& (Base&Count&Capacity) &Size&Header&HeaderEnd&Data&End).
pose proof(reached_trans _ _ _ _ _ _ Path Site)as To.
destruct(YpP YdTl YjN rows u _(w2n top)push_excludes_heap_writers(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)ltac:(exists top;split;[exact H|lia])To eq_refl)as(hp&Heap&Old&Limit).
change(w2n Yy)with 2952790016 in*.
assert(Fit:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
refine(YdUR u l data hp n cap _(path_mapped _ _ _ _ M To)Heap Limit Fit Size Base Count Capacity _ _).
- intros Spare a Own[->| ->];specialize(Cells _ Own).
+rewrite Yo in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite word_mul_n2w,Yo in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros Full Span a Own[(off&In& ->)|(High&_)];specialize(Cells _ Own);[|lia].
destruct In as[<-|[<-|[<-|[]]]];rewrite Yo in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition YfCl {F}(en:state 64 F)tx rc mark top i:=forall s,reached Yaf en Yum s ->YfCj s top/\YlE Yum s(fun st=>holds(YfCC tx rc mark(i+1))(memory st))YfCe.
Theorem YfCm {F}(rows en:state 64 F)tx rc mark top n i:mapped rows ->Yn rows top ->w2n top<=w2n mark<=w2n Yy ->reached YjN rows Yaf en ->w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->i<n ->YfCP en tx rc mark i ->YfCl en tx rc mark top i ->YdXS en tx rc mark i.
Proof.
intros M H Cap Path Left Right I Middle Effects;split;[exact Middle|].
intros s t ret Visit Run Pair;destruct(Effects s Visit)as(Layout&Writers).
set(frame:=YfCC tx rc mark(i+1)).
assert(T:=fun a C=>YdXF tx mark(i+1)a C ltac:(lia)).
assert(R:=fun a C=>YdXF rc mark(i+1)a C ltac:(lia)).
assert(Cells:forall a,cells frame a ->w2n a+8<=w2n top)by(intros a[A|A];[destruct(T a A)|destruct(R a A)];lia).
pose proof(reached_trans _ _ _ _ _ _ Path Visit)as To.
enough(Final:holds frame(memory t))by exact(proj2 Final).
apply(YfCh rows s t top ret frame M H ltac:(lia)To Cells(YfCk rows s top frame M H ltac:(lia)To Cells Layout)Writers);[|exact Run].
split;[intros a A B;destruct(T a A);destruct(R a B);lia|exact Pair].
Qed.
End QY0.
Module QbBF.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaA Qam QQ QbH QaX QG Qae Qad.
Import SourceSemantics.
Import Qac QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qac Qhf QaA QbY QhF Qab Qau Qfw.
Import Qas QcE Qb7 Qa8 QeB QiI Qid Qjg QahJ QahM QaY3 QbL QMB Qre QP0 QnM Qaa QaP QGu QaM Qam QaX QbH QeE Qax Qae Qbe.
Local Definition way {F}(last:state 64 F):=(caller_path YJK Ylt last).
Lemma YfCn {F} k key args q(s last:state 64 F)bo limit fields:mapped s ->Yph s bo limit fields ->way last(DecCall key One(YPn k)args q)s ->exists pc ls rt v z,QJ.entry_call s(YPn k)args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord v)),z) /\ let bound:=set_var key(ValWord v)(set_locals(locals s)z)in mapped bound/\Yph bound bo limit fields/\way last q bound.
Proof.
intros M Live Path;inversion Path;subst.
match goal with Shape:shape_of ?v=One|- _=>destruct(YfD v Shape)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|]].
lazymatch goal with Ent:QJ.entry_call s _ args ?pc ?ls ?rt,E:evaluate(?pc,?en)=(Some(panSem.Return ?rv),?fin) |- _=>split;[exact(YI _ en fin _ E M)|split;[exact(Ycvq k s fin args pc ls rt rv bo limit fields M Live Ent E)|eassumption]]end.
Qed.
Lemma YfCo {F} q(s last:state 64 F)bo limit fields name off value:mapped s ->Yph s bo limit fields ->Ya s name value ->off+8<=88 -> (forall j v,List.In(j,v)fields ->j<>off) ->YJK(Ycvu name off q)=false ->way last(Ycvu name off q)s ->exists next,mapped next/\Yph next bo limit((off,value)::fields) /\way last q next.
Proof.
intros M Live NameWord Bound Apart Off Path;unfold Ycvu in Path;inversion Path;subst;try congruence.
lazymatch goal with E:evaluate(Store _ _,_)=(None,?mid) |- _=>destruct(Ycvr s mid bo limit fields off(Var Local name)value Live NameWord ltac:(lia)Apart E)as((B&L&Floor&Kept) &Slot);exists mid;split;[exact(YI _ s mid None E M)|split;[|assumption]]end.
split;[exact B|split;[exact L|split;[exact Floor|]]];intros j x[Eq|Old];[injection Eq as<- <-;exact(conj Bound Slot)|exact(Kept j x Old)].
Qed.
Lemma YfCp {F}(s z:state 64 F)key args pc ls rt value bytes bo limit fields:mapped s ->Yph s bo limit fields ->extra.OPT_MMAP(eval s)args=Some[ValWord bytes] ->QJ.entry_call s(strlit "alloc")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),z) ->let bound:=set_var key(ValWord value)(set_locals(locals s)z)in Yph bound bo limit fields ->limit<=w2n value/\Yph bound bo(w2n value+w2n bytes)fields.
Proof.
intros M Live A(vs&V&L&_)E bound Kept;rewrite A in V;injection V as<-.
unfold lookup_code in L;rewrite(proj1 M),Yez in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?en)=_=>destruct(YdX en z bytes(ValWord value)(proj1 M)eq_refl E)as(hp&H&Grow&Hi&Eq&_&G)end;injection Eq as<-.
destruct Live as(_&Base& (h&Old&Low&Cap) &_);change(Yn s value)in H;unfold Yn in H;rewrite H in Old;injection Old as<-.
specialize(Grow Cap);destruct Kept as(B&_&_&Fields).
split;[exact Low|split;[exact B|split;[lia|split;[|exact Fields]]]].
exists(Yab value bytes);split;[change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab value bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity|auto].
Qed.
Local Lemma YfCq {F} key args q(s last:state 64 F)bo limit fields off:mapped s ->Yph s bo limit fields ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->YJK(Ycvu key off q)=false ->way last(DecCall key One(strlit "lst_new")args(Ycvu key off q))s ->exists next,mapped next/\Yph next bo limit fields/\way last q next.
Proof.
intros M L Small Apart Unmarked P.
destruct(YfCn BlockList key args _ s last bo limit fields M L P)as(pc&ls&rt&val&z&_&_&Mb&Live&Path).
destruct(YfCo q _ last bo limit fields key off val Mb Live(YaT _ _ _)Small Apart Unmarked Path)as(v&Mv& (B&Bound&Floor&Entries) &Tail).
exists v;split;[exact Mv|split;[|exact Tail]];split;[exact B|split;[exact Bound|split;[exact Floor|]]];intros j x Old;apply Entries;right;exact Old.
Qed.
Local Lemma YfCr {F} key args q(s last:state 64 F)bo limit fields off bytes:mapped s ->Yph s bo limit fields ->extra.OPT_MMAP(eval s)args=Some[ValWord bytes] ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->YJK(Ycvu key off q)=false ->way last(DecCall key One(strlit "alloc")args(Ycvu key off q))s ->exists next value,limit<=w2n value/\mapped next/\Yph next bo(w2n value+w2n bytes)((off,value)::fields) /\way last q next.
Proof.
intros M L Args Small Apart Unmarked P.
destruct(YfCn BlockAllocate key args _ s last bo limit fields M L P)as(pc&ls&rt&val&z&Ent&Run&Mb&Live&Path).
destruct(YfCp s z key args pc ls rt val bytes bo limit fields M L Args Ent Run Live)as(Low&New).
destruct(YfCo q _ last bo _ fields key off val Mb New(YaT _ _ _)Small Apart Unmarked Path)as(v&Mv&Lv&Tail).
exists v,val;auto.
Qed.
Local Lemma YfCs {F}(s t:state 64 F)bo limit fields:mapped s ->Yph s bo limit fields ->way t Yv1 s ->Yph t bo limit fields.
Proof.
intros M L Path.
change(way t(Seq YdWl(Seq Skip Ylt))s)in Path.
inversion Path;subst;try discriminate;match goal with E:evaluate(YdWl,s)=(None,?mid),R:caller_path _ _ _(Seq Skip _)_|- _=>rename E into Call;assert(Lm:Yph mid bo limit fields);[clear R Path|inversion R;subst;try discriminate;match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as<- end;match goal with Q:caller_path _ _ _ Ylt _|- _=>rewrite<-(YdX0 _ _ _ _ _ Q eq_refl);exact Lm end]end.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&mid' &_&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct L as(B&Gap&Floor&Entries);set(fr:=YctN limit(memory s)).
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YdWr F en mid' bo limit fr rv(fun _ x=>x)M(conj B(conj Floor(fun a _=>eq_refl)))Run)as(Bf&H&Cells)end.
split;[exact Bf|split;[exact Gap|split;[exact H|]]];intros j x In;destruct(Entries j x In)as(Small&Dom&Slot).
split;[exact Small|split;[change(memaddrs mid' (bo+n2w j)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yl in*;change(memory mid' (bo+n2w j)%w=panSem.Word x);rewrite Cells;[exact Slot|].
destruct Floor as(h&_&Fits&_);rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
Local Ltac different_offsets:=intros j x;cbn;let H:=fresh in intro H;repeat match goal with K:_ \/_|- _=>destruct K|K:False|- _=>contradiction|K:(_,_) = (_,_) |- _=>injection K;clear K;intros;subst end;lia.
Theorem YfCt {F}(start b:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start Ylt b ->exists pub bo tx rc req n,reached QG.entry_call start Yul pub/\ Ya pub(strlit "ntx")n/\Ya b(strlit "ntx")n/\ w2n bo+88<=w2n tx/\w2n tx+w2n(YHN n)<=w2n rc/\w2n rc+w2n(YHN n)<=w2n req/\ Yph b bo(w2n req+128)[(56,req);(32,rc);(24,tx)].
Proof.
intros M B Sites At;destruct array_to_beacon_checked as(Route&Scan).
destruct(YeW _ _ _ _ start b Route(proj1 M)At)as(pub&Pub&Trace).
pose proof(path_mapped _ _ _ _ M Pub)as Mp.
pose proof(YtA _ _ _ _ _ pub b Route Scan(proj1 Mp)Trace)as Trail.
destruct(Yf6 _ M B(Yf7 _(proj1 M)Sites))as(Prior&Saved).
destruct(YdWV start pub 0 M B Prior Saved Pub(N.le_0_l _))as(bo&tx&n&hp&Ntx&Bo&Dom&Slot&Gap&Size&H&Cap&_).
assert(Fields:Yph pub bo(w2n hp)[(24,tx)]).
{ split;[exact Bo|split;[lia|split;[exists hp;split;[exact H|lia]|]]].
intros j x[Eq|[]];injection Eq as<- <-;split;[lia|exact(conj Dom Slot)]. }
assert(Args:extra.OPT_MMAP(eval pub)[YcpA]=Some[ValWord(YHN n)]).
{ cbn[YcpA extra.OPT_MMAP eval Qdc.loc];rewrite Ntx;change(Some[ValWord((n*n2w 16)+(n2w 16+n2w 0))%w]=Some[ValWord(YHN n)]);unfold YHN;rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YfCr(strlit "rcs")[YcpA]Y46 pub b bo(w2n hp)_ 32(YHN n)Mp Fields Args ltac:(lia)ltac:(different_offsets)eq_refl Trail)as(v&rc&RcLow&Mv&Fv&Pv).
destruct(YfCq(strlit "logs")_ Ycvw v b bo _ _ 40 Mv Fv ltac:(lia)ltac:(different_offsets)eq_refl Pv)as(w&Mw&Fw&Pw).
destruct(YfCr(strlit "reqs")req_args Ycvy w b bo _ _ 56(n2w 128)Mw Fw eq_refl ltac:(lia)ltac:(different_offsets)eq_refl Pw)as(z&req&ReqLow&Mz&Fz&Pz).
set(next:=Seq(Store(YfH(strlit "bo")80)(Var Local(strlit "ntx")))Yv1).
destruct(YfCq(strlit "rls")_ next z b bo _ _ 72 Mz Fz ltac:(lia)ltac:(different_offsets)eq_refl Pz)as(y&My&Fy&Py).
assert(Final:Yph b bo(w2n req+128)[(56,req);(32,rc);(24,tx)]).
{ unfold next in Py;inversion Py;subst;try discriminate.
match goal with W:evaluate(Store _ _,_)=(None,?mid) |- _=>apply(YfCs mid b bo _ _(YI _ y mid None W My)); [apply(Ycvs y mid bo _ _ 80 _ My Fy ltac:(lia)ltac:(different_offsets)W)|assumption]end. }
assert(Name:Ya b(strlit "ntx")n).
{ unfold Ya;rewrite(Ym5 _ _ _ _(strlit "ntx")pub b Route eq_refl(proj1 Mp)Trace);exact Ntx. }
exists pub,bo,tx,rc,req,n;split;[exact Pub|split;[exact Ntx|split;[exact Name|split;[exact Gap|split;[lia|exact(conj ReqLow Final)]]]]].
Qed.
End QbBF.
Module QbBG.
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
Import QT QN QJ QbY QgF Qav QQ Qc7 Qcb Qbg QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcE Qb7 QnM QUv QaM QaX Qdy QoW.
Definition YfCu:=spine_route YlA YjN.
Example publication_loop_checked:unique_route YfCu YlA YjN(Seq Yet YfC).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example publication_after_block_record:forallb(cut_entry Yim ProofBatch0061.QUv.pending_publication Yv3)(functions guestAst)=true/\ Yfu Yim ProofBatch0061.QUv.pending_publication Yv3 QG.entry_call=true/\ Yfu Yim ProofBatch0061.QUv.pending_publication Yv3 YjN=false/\ forallb(YaF ProofBatch0061.QUv.pending_publication Qc7.writer_family)(functions guestAst)=true/\ excludes_site ProofBatch0061.QUv.pending_publication Qc7.writer_family YtK=true/\ forallb(YaF ProofBatch0061.QUv.pending_publication YQm)(functions guestAst)=true/\excludes_site ProofBatch0061.QUv.pending_publication YQm Yqv=true/\ ProofBatch0061.QUv.pending_publication Yas=false/\ProofBatch0061.QUv.pending_publication(Seq Yqv YsO)=false/\ProofBatch0061.QUv.pending_publication YjN=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qae Qad Qbx.
Theorem YfCv {F}(start initial:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start(Seq Yet YfC)initial ->exists rows bo top,reached QG.entry_call start YjN rows/\reached YjN rows(Seq Yet YfC)initial/\ FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\Yn rows top/\w2n bo+88<=w2n top<=w2n Yy.
Proof.
intros M B Sites I.
destruct(YeW _ _ _ _ start initial publication_loop_checked(proj1 M)I)as(rows&R&Path).
destruct(Yf6 start M B(Yf7 _(proj1 M)Sites))as[Pr Sv].
destruct(YdIj ProofBatch0061.QUv.pending_publication YjN start rows 0 publication_after_block_record M B Pr Sv R(N.le_0_l _))as(bo&top&Name&Hp&Range).
exists rows,bo,top;split;[exact R|split;[exact(YdH _ _ _ _ _ Path)|exact(conj Name(conj Hp Range))]].
Qed.
End QbBG.
Module QbBH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QaW Qdy QaX QG Qae Qad.
Import SourceSemantics.
Import Qac QaT QaL QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QaW Qac Qhf QbY Qab Qau Qfw.
Import Qas Qa8 QeB QiI Qid Qjg QaY3 QbL QMB Qre QP0 QnM QaP QaS QaM Qam QaX QeE Qae Qbe QbBF QUv QUW QB0 QJk QIS QR3 QaN QaL.
Local Abbreviation way:=QbBF.way.
Local Example published_rows_unique:forallb(YaF ProofBatch0061.QUv.pending_publication YZ7)(functions guestAst)=true/\ YeM(fun p=>negb(separated ProofBatch0061.QUv.pending_publication YZ7 p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Local Example rows_to_beacon_checked:let route:=spine_route YJK YjN in unique_route route YJK YjN Ylt/\spine_check route YJK YJK YjN=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Local Lemma YfCw {F} key q(s b:state 64 F)bo limit fields off:mapped s ->Yph s bo limit fields ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->YJK(Ycvu key off q)=false ->way b(DecCall key One(strlit "lst_new")YdVa(Ycvu key off q))s ->exists next l,limit<=w2n l/\w2n l+24<=w2n(Yab l(n2w 24)) /\mapped next/\Yph next bo(w2n(Yab l(n2w 24))+128)((off,l)::fields) /\way b q next.
Proof.
intros M Live Small Apart No Path.
destruct(YfCn BlockList key YdVa _ s b bo limit fields M Live Path)as(pc&ls&rt&l&z&Ent&Run&Mb&Kept&After).
destruct(YdVg s pc ls rt(proj1 M)Ent)as(-> &Eq);rewrite Eq in Run.
destruct Live as(_&_& (h&Ptr&Low&Cap) &_).
destruct(YdJZ(YdVf s)z h _(proj1 M)Ptr Cap Run)as(esz&n&Width&Count&Stop&Bound&Same&Header&_);injection Same as<-.
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Width;injection Width as<-.
change(Some(ValWord(n2w 16:word 64))=Some(ValWord n))in Count;injection Count as<-.
destruct Kept as(Name&Gap&Old&Slots).
assert(Later:Yph(set_var key(ValWord l)(set_locals(locals s)z))bo(w2n(Yab l(n2w 24))+128)fields).
{ split;[exact Name|split;[lia|split;[eexists;split;[exact Stop|exact Bound]|exact Slots]]]. }
destruct(YfCo q _ b bo _ fields key off l Mb Later(YaT _ _ _)Small Apart No After)as(next&Mn&Fn&Way).
exists next,l;split;[exact Low|split;[exact(proj1 Header)|auto]].
Qed.
Local Ltac different_offsets:=intros j x;cbn;let H:=fresh in intro H;repeat match goal with K:_ \/_|- _=>destruct K|K:False|- _=>contradiction|K:(_,_) = (_,_) |- _=>injection K;clear K;intros;subst end;lia.
Theorem YfCx {F}(start rows b:state 64 F)bo top:mapped start ->reached QG.entry_call start YjN rows ->Yn rows top ->FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n Yy ->reached QG.entry_call start Ylt b ->exists logs rls,FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) /\w2n top<=w2n logs/\w2n logs+24<=w2n(Yab logs(n2w 24)) /\w2n(Yab logs(n2w 24))+128<=w2n rls/\YaK(w2n(Yab rls(n2w 24))+128)(globals b) /\Yao b bo 40 logs/\Yao b bo 72 rls.
Proof.
intros M Rows Hp Name Range First.
destruct rows_to_beacon_checked as(Route&Scan).
destruct(YeW _ _ _ _ start b Route(proj1 M)First)as(other&Other&Path).
destruct published_rows_unique as(Closed&Static).
assert(other=rows)by(exact(YdZK _ _ Closed QG.entry_call start YjN other rows(proj1 M)Static eq_refl Other Rows));subst other.
pose proof(path_mapped _ _ _ _ M Rows)as Mr.
pose proof(YtA _ _ _ _ _ rows b Route Scan(proj1 Mr)Path)as Way.
destruct(YwL YJK Ylt b rows(Store(YfH(strlit "bo")32)(Var Local(strlit "rcs")))Y46 eq_refl Way)as(first&Wrote&Rest).
pose proof(proj2(Ybm _ _ _ _ Wrote))as G.
assert(Fields:Yph first bo(w2n top)[])by(split;[now rewrite G|split;[lia|split;[exists top;split;[unfold Yn;rewrite G;exact Hp|lia]|intros j x[]]]]).
destruct(YfCw(strlit "logs")Ycvw first b bo _[]40(YI _ rows first None Wrote Mr)Fields ltac:(lia)ltac:(different_offsets)eq_refl Rest)as(w&logs&Low&LogHeader&Mw&Fw&Pw).
destruct(QbBF.YfCr(strlit "reqs")req_args Ycvy w b bo _ _ 56(n2w 128)Mw Fw eq_refl ltac:(lia)ltac:(different_offsets)eq_refl Pw)as(z&req&Req&Mz&Fz&Pz).
set(next:=Seq(Store(YfH(strlit "bo")80)(Var Local(strlit "ntx")))Yv1).
destruct(YfCw(strlit "rls")next z b bo _ _ 72 Mz Fz ltac:(lia)ltac:(different_offsets)eq_refl Pz)as(y&rls&High&StableHeader&My&Fy&Py).
assert(Final:Yph b bo(w2n(Yab rls(n2w 24))+128)[(72,rls);(56,req);(40,logs)]).
{ destruct(YwL YJK Ylt b y(Store(YfH(strlit "bo")80)(Var Local(strlit "ntx")))Yv1 eq_refl Py)as(mid&W&PathEnd).
apply(QbBF.YfCs mid b bo _ _(YI _ y mid None W My)).
- apply(Ycvs y mid bo _ _ 80 _ My Fy ltac:(lia)ltac:(different_offsets)W).
- exact PathEnd. }
destruct Final as(Owner&_&Credit&Slots).
exists logs,rls;split;[exact Owner|];split;[exact Low|split;[exact LogHeader|split;[lia|split;[exact Credit|split;[exact(proj2(Slots 40 logs ltac:(cbn;auto)))|exact(proj2(Slots 72 rls ltac:(cbn;auto)))]]]]].
Qed.
Theorem YfCy {F}(start rows b:state 64 F)bo top:mapped start ->reached QG.entry_call start YjN rows ->Yn rows top ->FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n Yy ->reached QG.entry_call start Ylt b ->exists logs rls,FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) /\w2n top<=w2n logs/\w2n top<=w2n rls/\Yao b bo 40 logs/\Yao b bo 72 rls.
Proof.
intros M Rows Hp Name R First.
destruct(YfCx start rows b bo top M Rows Hp Name R First)as(logs&rls&B&L&H&Order&Credit&LS&RS).
exists logs,rls;split;[exact B|split;[exact L|split;[lia|exact(conj LS RS)]]].
Qed.
End QbBH.
Module QbBI.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG.
Import words.
Import Qc7 Qbv QQ QbH QiP QU.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QnM Qam QaY3 QaP.
Local Opaque guestAst Yi Ybe.
Import QahL Qdy QaX QbH QnM QahK.
Definition YfCz:prog 64:=Store(YfH(strlit "bo")80)(Var Local(strlit "ntx")).
Definition YfD0:=Seq YfCz YdWc.
Definition YfD1(p:prog 64):=match p with|Seq(Store(Op asm.Add[Var Global k;Const off])(Var Local n))_=>bool_decide(k=strlit "bo") &&bool_decide(off=n2w 80) &&bool_decide(n=strlit "ntx") |_=>false end.
Definition YfD2:=spine_route YfD1 Yul.
Example block_count_binding:unique_route YfD2 YfD1 Yul YfD0/\ slot_route(strlit "ntx")YfD2 Yul=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfD3 {F}(start s:state 64 F):mapped start ->reached QG.entry_call start YfD0 s ->exists n,Ya s(strlit "ntx")n.
Proof.
intros M R;destruct block_count_binding as(Route&Slot).
destruct(YeW _ _ _ _ start s Route(proj1 M)R)as(pub&P&Path).
pose proof(YJ _ _(proj1 M)_ _ P)as C.
pose proof(Ym5 _ _ _ _ _ _ _ Route Slot C Path)as Loc.
cbn[YfD2 spine_route Yul]in Path;destruct Path as(q&a& [= <-] &Edge&_).
change(child_run(DecCall(strlit "rcs")One(strlit "alloc")[YcpA]YjN)pub YjN a)in Edge;inversion Edge;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&_);destruct(YcpC _ _ A)as(n&Ntx&_);exists n;unfold Ya;rewrite Loc;exact Ntx end.
Qed.
End QbBI.
Module QbBJ.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qav.
Import words.
Import Qc7 Qbv QgF QQ Qav Qac QbH Qbp QiP.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QUW QaI Qam Qag Qbe QaY3 QaP QaN.
Local Opaque guestAst Yi Ybe.
Import QahL Qre QbBI QahK QbL.
Definition YfD4 receipt p:=forall F(start s en:state 64 F)bo low frame,mapped start ->reached QG.entry_call start p s ->reached p s Ybe en ->YdWm s bo low frame -> (forall x,cells frame x ->w2n x+8<=low) -> (forall off,YdWW receipt<off<=80 ->~cells frame(bo+n2w off)%w) ->exists t,reached QG.entry_call start YdWc t/\reached YdWc t Ybe en/\YdWm t bo low frame.
Lemma YfD5 {F}(s t:state 64 F)bo low frame off e value:YdWm s bo low frame ->~cells frame(bo+n2w off)%w ->eval s e=Some(ValWord value) ->evaluate(Store(YfH(strlit "bo")off)e,s)=(None,t) ->YdWm t bo low frame.
Proof.
intros(Bo&Floor&Held)Away V Run;destruct(YbQ _ _ _ _ _ _(YdJ _ _ _ _ Bo)V Run)as(_&_&Keep).
pose proof(proj2(Ybm _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]];apply(holds_local frame(memory s)(memory t));[|exact Held].
intros x X;apply Keep;intro Eq;subst x;contradiction.
Qed.
Lemma YfD6 {F}(s en:state 64 F)a e q:code s=Yi ->reached(Seq(Store a e)q)s Ybe en ->exists t,evaluate(Store a e,s)=(None,t) /\child_run(Seq(Store a e)q)s q t/\reached q t Ybe en.
Proof.
intros C Path;destruct block_output_dominates_messages as(_&_&_&_&Ex&_&Mark).
destruct(Ya5 _ _ _ _ Path)as[(E&_)|(p&t&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|];inversion Edge;subst.
- pose proof(YaU _ _ Ex _ _ _ _ C(eq_refl:excludes_site Y32 Qc7.writer_family(Store a e)=true)Tail);congruence.
- eauto.
Qed.
Lemma YfD7 receipt:YfD4 receipt YfD0.
Proof.
intros F start s en bo low frame M Root Path Ready Owned Away.
destruct(YfD3 start s M Root)as(n&Ntx).
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
destruct(YfD6 s en _ _ _ C Path)as(t&Write&Edge&Tail).
exists t;split;[eapply reached_child;eassumption|split;[exact Tail|]].
apply(YfD5 s t bo low frame 80(Var Local(strlit "ntx"))n Ready);[apply Away;destruct receipt;cbn;lia|exact Ntx|exact Write].
Qed.
Definition YfD8 key off q:prog 64:=Seq(Store(YfH(strlit "bo")off)(Var Local key))q.
Lemma YfD9 receipt k key args off q:YdVd(YPn k)=true ->YdWW receipt<off<=80 ->YfD4 receipt q ->YfD4 receipt(DecCall key One(YPn k)args(YfD8 key off q)).
Proof.
intros A O Next F start s en bo low frame M Root Path(Bo&Floor&Held)Owned Away.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(block_list_cuts false)as(_&_&_&_&Ex&_).
destruct block_output_dominates_messages as(_&_&_&_&_&_&Mark).
destruct(Ya5 _ _ _ _ Path)as[(E&_)|(p&st&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ Ex _ _ _ _ _ _(proj1 Ms)H A)as No end.
pose proof(YaU _ _ Ex _ _ _ _(YfB _ _ _ _(proj1 Ms)Edge)No Tail);congruence.
- match goal with H:shape_of ?v=One|-_=>destruct(YfD v H)as[w ->]end.
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st0)=(Some(panSem.Return _),_)|-_=>destruct(YctM k _ _ _ _ _ _ _ low frame Ms H Floor Owned Held W)as(Floor' &Post);pose proof(YBv _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 Ms)H ltac:(destruct k;reflexivity))as Ok;pose proof(Yap _ _(proj1 block_output_name_checked)(pr,st0)(proj1 Ms)Ok _ _ W)as G end.
lazymatch type of Tail with reached _ ?c _ _=>set(caller:=c)in*end.
assert(Croot:reached QG.entry_call start(YfD8 key off q)caller)by(eapply reached_child;[exact Root|exact Edge]).
assert(Ready:YdWm caller bo low frame)by(split;[unfold caller;cbn[set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Post)]).
destruct(YfD6 caller en _ _ _(YJ _ _(proj1 M)_ _ Croot)Tail)as(t&Write&Put&Rest).
apply(Next F start t en bo low frame M(reached_child _ _ _ _ _ _ Croot Put)Rest(YfD5 caller t bo low frame off(Var Local key)w Ready(Away off O)(YaT _ _ _)Write)Owned Away).
Qed.
Theorem YfDA:forall receipt,YfD4 receipt(YdWa receipt).
Proof.
intros[];first[apply YfD7|apply(YfD9 false BlockAllocate(strlit "reqs")_ 56);[reflexivity|cbn;lia|]];first[apply YfD7|apply(YfD9 false BlockList(strlit "rls")_ 72);[reflexivity|cbn;lia|apply YfD7]].
Qed.
End QbBJ.
Module QbBK.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QG.
Import words.
Import Qc7 Qbv Qai Qad QQ QiP Qgi Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QZ QaY3 QaS QaP Qaa.
Local Opaque guestAst Yi Ybe.
Import Qre QahK QbBJ.
Definition YfDB(l data:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=(l+n2w 0)%w \/a=(l+n2w 8)%w \/a=(l+n2w 16)%w;holds:=fun m=>m(l+n2w 0)%w=panSem.Word data/\m(l+n2w 8)%w=panSem.Word(n2w 0) /\m(l+n2w 16)%w=panSem.Word(n2w 16)|}.
intros m m' Same(D&N&C);repeat split;rewrite Same;auto.
Defined.
Definition YfDC receipt(bo l data:word 64):=YbCH(Yja(bo+n2w(YdWW receipt))%w(panSem.Word l))(YfDB l data).
Lemma YfDD receipt(bo l data:word 64):w2n bo+88<=w2n l ->w2n l+24<=w2n data ->w2n data+128<=w2n Yy -> (forall x,cells(YfDC receipt bo l data)x ->w2n x+8<=w2n data+128) /\ (forall off,YdWW receipt<off<=80 ->~cells(YfDC receipt bo l data)(bo+n2w off)%w) /\ YiA(cells(Yja(bo+n2w(YdWW receipt))%w(panSem.Word l)))(cells(YfDB l data)).
Proof.
intros Bo Header Fit;change(w2n data+128<=2952790016)in Fit.
assert(Off:YdWW receipt<=72)by(destruct receipt;cbn;lia).
split;[|split].
- intros x[->|[->|[->| ->]]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros off O[E|[E|[E|E]]];apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x -> [E|[E|E]];apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YfDE {F} receipt(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybe en ->lower<=clock en ->exists t bo l data hp,reached QG.entry_call start Ylt t/\reached Ylt t Ybe en/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yl t bo(YdWW receipt)=panSem.Word l/\ Yfa t l data 0 16/\YaK(w2n data+128)(globals t) /\ w2n bo+88<=w2n l/\w2n l+24<=w2n data/\w2n data+128<=w2n hp<=w2n Yy/\Yn en hp/\data=Yab l(n2w 24).
Proof.
intros M B P S Enter Time.
destruct(YdWb receipt start en lower M B P S Enter Time)as(q&u&bo&l&data&hp& -> &Root&Path&Name&Floor&Ptr&Words&Bo&Header&Room&Heap&Canonical).
destruct(YfDD receipt bo l data Bo Header ltac:(lia))as(Owned&Away&Sep).
set(frame:=YfDC receipt bo l data)in*.
assert(Ready:YdWm u bo(w2n data+128)frame)by(exact(conj Name(conj Floor(conj Sep(conj Ptr Words))))).
destruct(YfDA receipt F start u en bo _ frame M Root Path Ready Owned Away)as(builder&At&To&Init).
destruct(YdWs start builder en bo _ frame Owned M At To Init)as(t&Seen&Rest&Global&Limit&_&Field&HeaderWords).
exists t,bo,l,data,hp;exact(conj Seen(conj Rest(conj Global(conj Field(conj HeaderWords(conj Limit(conj Bo(conj Header(conj Room(conj Heap Canonical)))))))))).
Qed.
Theorem YfDF {F} receipt(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybe en ->lower<=clock en ->exists t bo l data hp,reached QG.entry_call start Ylt t/\reached Ylt t Ybe en/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yl t bo(YdWW receipt)=panSem.Word l/\ Yfa t l data 0 16/\YaK(w2n data+128)(globals t) /\ w2n bo+88<=w2n l/\w2n l+24<=w2n data/\w2n data+128<=w2n hp<=w2n Yy/\Yn en hp.
Proof.
intros M B P S At Time.
destruct(YfDE receipt start en lower M B P S At Time)as(t&bo&l&data&hp&H).
exists t,bo,l,data,hp;tauto.
Qed.
End QbBK.
Module QZN.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QU QQ QN QT Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaI QZ Qaa QaP QbY Qc7 Qgn QaM Qab QXc Qbe.
Import Qgi QvY.
Import QY0.
Definition YfDG {F}(s:state 64 F)(top l:word 64):=exists data n cap,Yfa s l data n cap/\0<cap/\n<=cap/\w2n top<=w2n l/\ w2n l+24<=w2n data/\w2n data+8*cap<=w2n Yy.
Lemma YfDH {F}(s:state 64 F)top l:YfDG s top l ->YfCi s top l.
Proof. intros(data&n&cap&W&P&Size&Old&H&B);exists data,n,cap;split;[exact W|repeat split;lia]. Qed.
Theorem YfDI {F}(s z t:state 64 F)top l hp key e value rv:mapped s ->Yn s hp ->w2n l+24<=w2n hp<=w2n Yy ->YfDG s top l ->evaluate(Yh guestFn_lst_push,YMK s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->YfDG t top l.
Proof.
intros M H(Low&Limit)(data&n&cap&Words&Pos&Size&Floor&Head&Top)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Top;change(dimword 64)with 18446744073709551616;lia).
destruct(YdUS s z l data hp n cap rv M H Limit Fit Size Words Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
assert(Layout:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n Yy).
{ unfold base,capacity;destruct(n<?cap)eqn:Guard; [apply N.ltb_lt in Guard|apply N.ltb_ge in Guard;specialize(Span eq_refl)];repeat split;lia. }
destruct Layout as(P&N&Header&Bound);intros writer Val Write.
set(slot:=(base+n2w n*n2w 8)%w)in*.
assert(Slot:Ya writer key slot)by(apply YaT).
destruct(YbQ writer t(Var Local key)e slot value Slot Val Write)as(_&_&Other).
assert(Index:w2n slot=w2n base+n*8)by(unfold slot;rewrite word_mul_n2w,Yo by(pose proof(w2n_lt Yy);lia);reflexivity).
exists base,(n+1),capacity;split;[|repeat split;assumption].
destruct New as(B&Len&K);unfold Yfa,Yl in*.
split;[|split];rewrite Other;try assumption.
all:intro E;apply(f_equal w2n)in E;rewrite Index,Yo in E by(pose proof(w2n_lt Yy);lia);lia.
Qed.
End QZN.
Module QZz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 Qbv QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QaL QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw.
Import Qas QcE Qb7 Qa8 QaY3 QbL Qre QnM QaP QaS QaM QaX Qae QbBF QJk QIS QaL QbBH QbBK Qk7 QZN QahK QSH.
Definition YfDJ {F}(stable:bool)(s:state 64 F)bo top:=exists l,Yao s bo(YSZ stable)l/\YaK(w2n l+24)(globals s) /\YfDG s top l.
Theorem YfDK {F}(start rows b wrapper:state 64 F)bo top:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start YjN rows ->Yn rows top ->FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n Yy ->reached QG.entry_call start Ylt b ->reached QG.entry_call start Ybe wrapper ->forall stable,YfDJ stable b bo top.
Proof.
intros M B Sites Rows Hp Name Range First W stable.
destruct(YfCy start rows b bo top M Rows Hp Name Range First)as(logs&rls&Owner&L&R&LS&RS).
destruct(Yf6 start M B(Yf7 _(proj1 M)Sites))as[Pr Sv].
destruct(YfDF stable start wrapper 0 M B Pr Sv W(N.le_0_l _))as(first&block&l&data&limit&Fst&_&G&Ptr&Words&Credit&Old&Head&Room&_).
assert(first=b)by(exact(Yfo start first b(proj1 M)Fst First));subst first.
rewrite Owner in G;injection G as<-.
assert(Order:w2n top<=w2n l/\Yao b bo(YSZ stable)l).
{ destruct stable;cbn[YSZ YdWW]in*.
- rewrite(proj2 RS)in Ptr;injection Ptr as<-;auto.
- rewrite(proj2 LS)in Ptr;injection Ptr as<-;auto. }
exists l;split;[exact(proj2 Order)|split].
- destruct Credit as(h&H&Rng);exists h;split;[exact H|lia].
- exists data,0,16;split;[exact Words|];repeat split;lia.
Qed.
End QZz.
Module Q0k.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QG QQ QN QT Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaN QaI Qam Qaa QaP QbY Qc7 QaS Qgn QaM Qab QXc Qbe.
Import QSH QQV QvY.
Import QZz QZN QSl QcR.
Theorem YfDL {F}stable(s z t:state 64 F)bo top pc ls rt rv value:mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YfDJ stable s bo top ->QJ.entry_call s(strlit "lst_push")(Y2p stable)pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->let writer:=set_var(YJl stable)rv(set_locals(locals s)z)in eval writer(Y8I stable)=Some(ValWord value) ->evaluate(YdTi stable,writer)=(None,t) ->YfDJ stable t bo top.
Proof.
intros M Bound Bo(l& (Dom&Ptr) & (hp&Heap&Low&Limit) &Live)Call Run writer Val Write.
destruct(YdTq stable s pc ls rt(proj1 M)Call)as(actual&Operand& -> &E);rewrite E in Run.
pose proof(YMX s _ _ _(YdJ s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ybb(strlit "bo")(YSZ stable))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
pose proof(YfDI s z t top l hp _ _ value rv M Heap(conj Low Limit)Live Run Val Write)as New.
destruct Live as(data&n&cap& (Base&Count&Capacity) &Pos&Size&Header&Head&End).
assert(Fit:16*cap<dimword 64)by(change(w2n data+8*cap<=2952790016)in End;change(dimword 64)with 18446744073709551616;lia).
set(cell:=(bo+n2w(YSZ stable))%w).
assert(Small:YSZ stable+8<=88)by(destruct stable;cbn;lia).
assert(Old:w2n cell+8<=w2n top)by(unfold cell;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
assert(Protected:YcNG s l(fun a=>a=cell)).
{ apply(YdUR s l data hp n cap _ M Heap Limit Fit Size Base Count Capacity).
- intros Spare a -> [Eq|Eq];apply(f_equal w2n)in Eq.
+rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yo in Eq by(change(w2n data+8*cap<=2952790016)in End;change(dimword 64)with 18446744073709551616;lia);lia.
- intros Full Span a -> [(off&In&Eq)|(High&_)];[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot& -> &Other).
destruct(Other cell eq_refl)as(Away&Before).
destruct(YbQ writer t(Var Local(YJl stable))(Y8I stable)slot value(YaT _ _ _)Val Write)as(_&_&Kept).
destruct(Ye8v(YMK s l)z l hp n cap 8 _ M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Count Capacity Run)as(Hend&Gain).
exists l;split;[split|split].
- rewrite(proj1(evaluate_invariants _ _ _ _ Write));change(memaddrs z cell);rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom.
- change(memory t cell=panSem.Word l);rewrite(Kept cell Away);change(memory z cell=panSem.Word l);rewrite Before;exact Ptr.
- destruct(Ybm _ _ _ _ Write)as(_&G);rewrite G;change(YaK(w2n l+24)(globals z));eexists;split;[exact Hend|lia].
- exact New.
Qed.
End Q0k.
Module QQz.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QG QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QaP QbY Qc7 QUo Qgn QaM Qab QXc.
Import QSH.
Import QZz Q0k QaB Qtj QaZ Qdb QbB.
Definition YwE:prog 64:=DecCall(YJl false)One(strlit "lst_push")(Y2p false) (Seq(YdTi false)YdJq).
Definition YtC:=While(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl")))YwE.
Theorem YfDM {F}(s t:state 64 F)bo top:mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YfDJ false s bo top ->evaluate(YwE,s)=(None,t) ->YfDJ false t bo top.
Proof.
intros M Bound Bo Live Run.
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y2p false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YH1 _ _ _ _ _ _ _ Run)]]. }
destruct(Ya2 _ _ _ _ Tail)as(mid&Store&Step).
destruct(Yuq _ _ _ _ Store)as(v&Val).
destruct(Yg4 _ _ _ Val)as[w ->].
pose proof(YfDL false s z mid bo top pc ls rt rv w M Bound Bo Live Enter Call Val Store)as After.
destruct(YcZ _ _ _ _ Step)as(value&_& ->);exact After.
Qed.
End QQz.
Module Q0z.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QG QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QZ QgF Qag QaP QbY Qc7 Qgn QaM Qab QXc.
Import QSH.
Import QaL QcR QaB Qtj QzO QaZ Qdb QbB QQz QMl.
Theorem YfDN {F}(s t:state 64 F)bo l(P:footprint):mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo 40 l ->YDe s l P ->evaluate(YwE,s)=(None,t) ->YDe t l P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo(Dom&Ptr)Live Run.
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y2p false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YH1 _ _ _ _ _ _ _ Run)]]. }
destruct(Ya2 _ _ _ _ Tail)as(mid&Store&Step).
destruct(Yuq _ _ _ _ Store)as(v&Val).
destruct(Yg4 _ _ _ Val)as[w ->].
destruct(YdTq false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YMX s _ _ _(YdJ s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ybb(strlit "bo")(YSZ false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(Yf8M s z mid l P(YJl false)(Y8I false)rv w M Live Call Val Store)as After.
destruct(YcZ _ _ _ _ Step)as(value&_& ->);exact After.
Qed.
Theorem YfDO {F}(s t:state 64 F)bo l(P:footprint):mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yao s bo 40 l ->YDe s l P ->evaluate(YtC,s)=(None,t) ->YDe t l P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo Cell Slot Live Run.
set(I:=fun u:state 64 F=>mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yao u bo 40 l/\YDe u l P/\forall a,P a ->memory u a=memory s a).
assert(Init:I s)by(exact(conj M(conj Bo(conj Slot(conj Live(fun _ _=>eq_refl)))))).
enough(Final:I t)by exact(proj2(proj2(proj2 Final))).
refine(YbnV I _ YwE eq_refl _ _ s t Init Run).
- intros u Inv;exact Inv.
- intros u z(Mu&Bu&S&V&Old)E;destruct(YfDN u z bo l P Mu Bu S V E)as(New&Kept).
split;[exact(YI _ _ _ _ E Mu)|split].
+rewrite(Yap _ _(proj1 block_output_name_checked) (_,u) (proj1 Mu) (eq_refl:keeps_key(strlit "bo")Yn6 YwE=true)_ _ E);exact Bu.
+split;[split|split].
*rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
*unfold Yl;rewrite Kept by exact Cell;exact(proj2 S).
*exact New.
*intros a A;rewrite Kept by exact A;exact(Old a A).
Qed.
End Q0z.
Module Q2g.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QQ QN QT Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QZ Qaa QaP QbY Qc7 Qgn QaM Qab QXc.
Import Qgi.
Import QZz QZN QaL QaZ QQz QMl Q0z.
Definition YfDP(bo stable:word 64):footprint:=fun a=>a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/exists off,List.In off[0;8;16] /\a=(stable+n2w off)%w.
Definition YfDQ {F}(s:state 64 F)bo top:=exists raw stable,Yao s bo 40 raw/\Yao s bo 72 stable/\YfDG s top stable/\ YDe s raw(YfDP bo stable).
Theorem YfDR {F}(s t:state 64 F)bo top:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YfDQ s bo top ->evaluate(YtC,s)=(None,t) ->YfDQ t bo top/\YfDJ true t bo top.
Proof.
intros M Bo(raw&stable&L&R&Live&Sep)Run.
set(P:=YfDP bo stable)in*.
assert(A:P(bo+n2w 40)%w)by(left;reflexivity).
assert(B:P(bo+n2w 72)%w)by(right;left;reflexivity).
assert(H:forall off,List.In off[0;8;16] ->P(stable+n2w off)%w)by(intros off Mem;right;right;exists off;auto).
destruct(YfDO s t bo raw P M Bo A L Sep Run)as(New&Kept).
assert(L':Yao t bo 40 raw)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 L)|unfold Yl;rewrite(Kept _ A);exact(proj2 L)]).
assert(R':Yao t bo 72 stable)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 R)|unfold Yl;rewrite(Kept _ B);exact(proj2 R)]).
destruct Live as(data&n&cap& (Base&Count&Capacity) &Pos&Size&Old&Head&End).
assert(After:YfDG t top stable).
{ exists data,n,cap;split;[|repeat split;assumption].
unfold Yfa,Yl;split;[|split];rewrite Kept by(apply H;cbn;auto);assumption. }
split;[exists raw,stable;exact(conj L'(conj R'(conj After New)))|].
exists stable;split;[exact R'|split;[|exact After]].
destruct New as(hp&buf&k&c&Heap&Words&Positive&Fits&Header& (Space&Limit) &Safe).
exists hp;split;[exact Heap|].
destruct(Safe _(H 16 ltac:(cbn;auto)))as(Last&_).
rewrite Yo in Last by(pose proof(w2n_lt data);lia);lia.
Qed.
End Q2g.
Module Q2J.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QN QT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QZ QaP QbY Qc7 QaS Qgn QaM Qab QXc.
Import Qgi.
Import QaZ QMl.
Lemma YfDS {F}(s t:state 64 F)l P hp:YDe s l P ->Yn s hp ->YaK(w2n hp)(globals t) -> (forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->YDe t l P.
Proof.
intros(old&data&n&cap&H& (B&N&C) &Pos&Size&Head&End&Sep)Heap(last&Hp&Gain&Limit)Keep.
unfold Yn in H,Heap;rewrite H in Heap;injection Heap as<-.
exists last,data,n,cap;split;[exact Hp|split].
- unfold Yfa,Yl;split;[|split];rewrite Keep by(cbn;auto);assumption.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&Disj);split;[lia|exact Disj].
Qed.
End Q2J.
Module Q00.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qbp QgF Qag QaP QbY QxV Qc7 Qgn QaM Qab QXc.
Import QTb.
Import QZz QaZ QbB QQz QdO Qav QbH.
Definition YRZ(p:prog 64):=match p with|DecCall k _ f[panLang.Load One(Op asm.Add[Var Global name;Const off]);Const _]_=>bool_decide(k=strlit "slot") &&bool_decide(f=strlit "lst_push") &&bool_decide(name=strlit "bo") &&bool_decide(off=n2w 40) |_=>false end.
Definition YfDT:=match Yum with|Dec _ _ _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>Skip end.
Example raw_push_closed:forallb(YaF YRZ outside_transaction)(functions guestAst)=true/\ excludes_site YRZ outside_transaction YfDT=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YfDU {F}(s u:state 64 F)q:code s=Yi ->reached YwE s q u ->YRZ q=true ->u=s.
Proof.
intros C At Mark;destruct(Ya5 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site YRZ outside_transaction child=true).
{ pose proof(YaU _ _(proj1 raw_push_closed)child v q u(YfB _ _ _ _ C E)Off Next);congruence. }
unfold YwE in E;inversion E;subst;[eapply YeP;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem YfDV {F}(s u:state 64 F)q bo top:mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YfDJ false s bo top ->reached YtC s q u ->YRZ q=true ->YfDJ false u bo top.
Proof.
intros M Bound Bo Live At Mark;remember(clock s)as fuel;revert s M Bo Live At Heqfuel.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s M Bo Live At ->.
destruct(Ya5 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold YtC in E;inversion E;subst.
- rewrite(YfDU(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+match goal with Run:evaluate(YwE,dec_clock s)=(None,?z) |- _=>pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;refine(IH(clock z)ltac:(lia)z(YI _ _ _ _ Run M)_(YfDM(dec_clock s)z bo top M Bound Bo Live Run)Next eq_refl);rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")Yn6 YwE=true)_ _ Run);exact Bo end.
+exfalso;match goal with H:evaluate(YwE,_)=(Some panSem.Continue,_) |- _=>exact(YfF YwE eq_refl _ _ _ H)end.
Qed.
Definition YfDW:=Dec(strlit "nl")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 8)])) (Dec(strlit "lp")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 0)]))(Seq YdTR(Seq YtC YfDT))).
Local Example raw_prefix_shape:Yum=YfDW. Proof. reflexivity. Qed.
Local Opaque YfDT.
Theorem YfDX {F}(s u:state 64 F)q bo top:mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YfDJ false s bo top ->reached Yum s q u ->YRZ q=true ->YfDJ false u bo top.
Proof.
intros M Bound Bo Live At Mark;rewrite raw_prefix_shape in At.
unfold YfDW in At.
do 2(destruct(Ya5 _ _ _ _ At)as[(Eq&_)|(p&st&E&Next)];[subst q;discriminate Mark|];inversion E;subst;clear E At;rename Next into At).
destruct(Ya5 _ _ _ _ At)as[(Eq&_)|(p&st&E&Next)];[subst q;discriminate Mark|];inversion E;subst.
- exfalso;lazymatch type of Next with reached _ ?x _ _=>pose proof(YaU _ _(proj1 raw_push_closed)YdTR x q u(proj1 M)eq_refl Next);congruence end.
- lazymatch goal with W:evaluate(YdTR,_)=(None,_) |- _=>destruct(YcZ _ _ _ _ W)as(newval&_&Eq);subst end.
destruct(Ya5 _ _ _ _ Next)as[(Eq&_)|(p&st&Edge&More)];[subst q;discriminate Mark|];inversion Edge;subst.
+lazymatch type of More with reached _ ?x _ _=>exact(YfDV x u q bo top M Bound Bo Live More Mark)end.
+exfalso;lazymatch type of Edge with child_run ?p ?x _ ?z=>pose proof(YaU _ _(proj1 raw_push_closed)YfDT z q u(YfB p x _ z(proj1 M)Edge) (proj2 raw_push_closed)More);congruence end.
Qed.
End Q00.
Module Q2p.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QU QQ QN QT Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaN QZ Qaa QaP QbY Qyy Qc7 QaS QUo QTl Qgn QaM Qab QXc Qdz Qbe.
Import QTb QWz.
Import QB0 QzO QaZ QbB.
Theorem YfDY {F}(s t:state 64 F)data:mapped s ->YdJt s data ->evaluate(YdJs,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n data ->memory t a=memory s a.
Proof.
intros M Cursor Run.
set(P:=fun u:state 64 F=>mapped u/\YdJt u data/\globals u=globals s/\ forall a,w2n a+8<=w2n data ->memory u a=memory s a).
assert(Init:P s)by(exact(conj M(conj Cursor(conj eq_refl(fun _ _=>eq_refl))))).
enough(Final:P t)by exact(proj2(proj2 Final)).
refine(YbnV P _ YdJr eq_refl _ _ s t Init Run).
- intros u I;exact I.
- intros u z(Mu&C&G&Old)E;split;[exact(YI _ _ _ _ E Mu)|split;[exact(YdJw u z data Mu C E)|]].
destruct(Ya2 _ _ _ _ E)as(mid&Put&Step);destruct(YcZ _ _ _ _ Step)as(v&_& ->).
split;[change(globals mid=globals s);rewrite(proj2(Ybm _ _ _ _ Put));exact G|].
intros a A;change(memory mid a=memory s a);rewrite<-(Old a A).
destruct C as(i&Ptr&Ix&Bound).
refine(Ys6 u mid _ _(data+n2w(i*8))%w(w2n data)Mu(YdJu u _ data i Ptr Ix)_ Put a ltac:(lia)).
rewrite Yo by exact Bound;lia.
Qed.
Import QTl QWz Qnc.
Theorem YfDZ {F}(s z len zero t:state 64 F)hp ls rv read:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_lst_new,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->let writer:=set_var(strlit "stable_logs")rv(set_locals(locals s)z)in evaluate(YdJb,writer)=(None,len) ->eval len YdJm=Some read ->evaluate(YdTR,set_var(strlit "stable_lp")read len)=(None,zero) ->evaluate(YdJs,zero)=(None,t) ->YaK(w2n hp)(globals t) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Limit Run.
destruct(YdJZ(set_locals ls(dec_clock s))z hp rv(proj1 M)H Limit Run)as(esz&cap&Width&Count&Stop&Span& -> &Header&Base&Eight&Sixteen).
set(data:=Yab hp(n2w 24))in*;intros writer Put Read Zero Loop.
assert(Mz:mapped z)by(exact(YI _ _ _ _ Run M)).
assert(Ml:mapped len)by(exact(YI _ _ _ _ Put Mz)).
assert(Addr:eval writer(increment(strlit "stable_logs")(n2w 8))=Some(ValWord(hp+n2w 8)%w))by(apply Ybg;apply YaT).
assert(Off:w2n(hp+n2w 8)%w=w2n hp+8)by(rewrite Yo by(pose proof(w2n_lt data);lia);reflexivity).
assert(Away:=Ys6 writer len _ _ _(w2n hp+8)Mz Addr ltac:(lia)Put).
assert(L:Ya len(strlit "stable_logs")hp)by(unfold Ya;rewrite(proj1(Ybm _ _ _ _ Put));apply YaT).
assert(B:Yl len hp 0=panSem.Word data).
{ unfold Yl;rewrite Away;[exact Base|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YtB len _ hp 0 data read L B Read)as ->.
destruct(YcZ _ _ _ _ Zero)as(v& [= <-] & ->).
set(en:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "stable_lp")(ValWord data)len))in*.
assert(Cursor:YdJt en data)by(exists 0;split;[apply Yat;[discriminate|apply YaT]|split;[apply YaT|pose proof(w2n_lt data);lia]]).
destruct(YfDY en t data Ml Cursor Loop)as(G&Old).
split.
- rewrite G;change(YaK(w2n hp)(globals len));rewrite(proj2(Ybm _ _ _ _ Put)).
exists(Yab data(esz*cap)%w);split;[exact Stop|lia].
- intros a A;rewrite Old by lia;change(memory len a=memory s a);rewrite Away by lia.
exact(YdJY(set_locals ls(dec_clock s))z hp _ a M H Limit A Run).
Qed.
End Q2p.
Module QY1.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QG QQ QN QT Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qbp QaP QbY Qak Qc7 QaS QUo QTl Qgn QaM Qab QXc.
Import QSH QTb QWz.
Import Qav.
Import Q2p Q00 Qaj QbH.
Definition Yrs(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "rl") &&bool_decide(f=strlit "lst_push") |_=>false end.
Definition YfDa:=match YfDT with|Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _ tail)))))))=>tail|_=>Skip end.
Definition YfDb:prog 64:=If(Cmp asm.Equal(Var Local(strlit "stable_log_cap"))(Const(n2w 0))) (Assign Local(strlit "stable_log_cap")(Const(n2w 1)))Skip.
Definition stable_site:=DecCall(YJl true)One(strlit "lst_push")(Y2p true)YfDa.
Definition YfDc:=Seq YdJb(Dec(strlit "stable_lp")One YdJm(Seq YdTR(Seq YdJs stable_site))).
Definition YfDd:list(exp 64):=[Const(n2w 8);Var Local(strlit "stable_log_cap")].
Definition YfDe:=DecCall(strlit "stable_logs")One(strlit "lst_new")YfDd YfDc.
Definition YfDf:=Dec(strlit "stable_log_cap")One(Var Local(strlit "nl"))(Seq YfDb YfDe).
Local Example tail_shape:YfDT=YfDf.
Proof. reflexivity. Qed.
Local Example exclude_stable_push:forallb(YaF Yrs outside_transaction)(functions guestAst)=true/\ excludes_site Yrs outside_transaction YfDa=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque YfDa.
Local Lemma inside_stable_site {F}(s t:state 64 F)q:code s=Yi ->reached stable_site s q t ->Yrs q=true ->t=s.
Proof.
intros C At Mark;destruct(Ya5 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site Yrs outside_transaction child=true).
{ pose proof(YaU _ _(proj1 exclude_stable_push)child v q t(YfB _ _ _ _ C E)Off Next);congruence. }
unfold stable_site in E;inversion E;subst;[eapply YeP;[exact(proj1 exclude_stable_push)|exact C|eassumption|reflexivity]|exact(proj2 exclude_stable_push)].
Qed.
Local Ltac YdOt Path Edge Tail Mark:=let Eq:=fresh "Eq" in let p:=fresh "child" in let v:=fresh "state" in destruct(Ya5 _ _ _ _ Path)as[(Eq&_)|(p&v&Edge&Tail)];[rewrite<-Eq in Mark;discriminate Mark|];inversion Edge;subst.
Local Ltac dead_stable Path C Mark:=lazymatch type of Path with reached ?p ?s ?q ?t=>exfalso;let Off:=fresh in assert(Off:excludes_site Yrs outside_transaction p=true)by reflexivity;pose proof(YaU _ _(proj1 exclude_stable_push)p s q t C Off Path);congruence end.
Theorem YfDg {F}(s u:state 64 F)q hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->reached YfDT s q u ->Yrs q=true ->YaK(w2n hp)(globals u) /\forall a,w2n a+8<=w2n hp ->memory u a=memory s a.
Proof.
intros M H Limit At Mark;rewrite tail_shape in At;unfold YfDf in At.
YdOt At E1 P1 Mark.
YdOt P1 E2 P2 Mark;[dead_stable P2(proj1 M)Mark|].
match goal with Run:evaluate(YfDb,?x)=(None,?y) |- _=>pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)YfDb eq_refl x y None(proj1 M)Run)as Keep;change((memory y,globals y)=(memory s,globals s))in Keep;injection Keep as Mem G;assert(My:mapped y)by(exact(YI _ _ _ _ Run M));assert(Hy:Yn y hp)by(unfold Yn;rewrite G;exact H)end.
unfold YfDe in P2;YdOt P2 E3 P3 Mark.
- exfalso;lazymatch type of P3 with reached ?body ?x q u=>assert(Off:excludes_site Yrs outside_transaction body=true)by(eapply YeP;[exact(proj1 exclude_stable_push)|exact(proj1 My)|eassumption|reflexivity]);pose proof(YaU _ _(proj1 exclude_stable_push)body x q u(YfB _ _ _ _(proj1 My)E3)Off P3);congruence end.
- match goal with Ent:QJ.entry_call ?y(strlit "lst_new")_ ?body _ _|- _=>destruct Ent as(vs&_&L&_);assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity);pose proof(Yak y _ _ _ _ _ _ _ _(proj1 My)Fn L)as ->end.
assert(C3:=YfB _ _ _ _(proj1 My)E3).
unfold YfDc in P3;YdOt P3 E4 P4 Mark;[dead_stable P4 C3 Mark|].
assert(C4:=YfB _ _ _ _ C3 E4).
YdOt P4 E5 P5 Mark.
assert(C5:=YfB _ _ _ _ C4 E5).
YdOt P5 E6 P6 Mark;[dead_stable P6 C4 Mark|].
assert(C6:=YfB _ _ _ _ C5 E6).
YdOt P6 E7 P7 Mark;[dead_stable P7 C6 Mark|].
rewrite(inside_stable_site _ _ _(YfB _ _ _ _ C6 E7)P7 Mark).
match goal with R:evaluate(Yh guestFn_lst_new,set_locals ?ls(dec_clock ?y))=(Some(panSem.Return ?rv),?z),S:evaluate(YdJb,_)=(None,?st),V:eval ?st YdJm=Some ?read,Z:evaluate(YdTR,_)=(None,?zero),Loop:evaluate(YdJs,?zero)=(None,?last) |- _=>destruct(YfDZ y z st zero last hp ls rv read My Hy Limit R S V Z Loop)as(Credit&W);split;[exact Credit|intros a A;rewrite(W a A),Mem;reflexivity]end.
Qed.
End QY1.
Module QbBL.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QN QT Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QZ Qaa QaP QbY Qc7 QaS Qgn QaM Qab QXc.
Import Qgi.
Import QZz QaL QaZ QMl Q2g.
Definition YfDh {F}(s:state 64 F)bo top:=YfDJ false s bo top/\YfDQ s bo top.
Definition YfDi(bo raw stable:word 64):footprint:=fun a=>YfDP bo stable a \/exists off,List.In off[0;8;16] /\a=(raw+n2w off)%w.
Lemma YfDj {F}(s:state 64 F)bo top raw P:Yao s bo 40 raw ->w2n top<=w2n raw ->YDe s raw P ->YfDJ false s bo top.
Proof.
intros LS Old(hp&data&n&cap&Heap&Words&Pos&Size&Head&End&Sep).
exists raw;split;[exact LS|split;[exists hp;split;[exact Heap|lia]|]].
exists data,n,cap;split;[exact Words|repeat split;lia].
Qed.
Theorem YfDk {F}(s t:state 64 F)bo top hp:YfDh s bo top ->Yn s hp ->YaK(w2n hp)(globals t) ->memaddrs t=memaddrs s -> (forall raw stable,Yao s bo 40 raw ->Yao s bo 72 stable ->forall a,YfDi bo raw stable a ->memory t a=memory s a) ->YfDh t bo top.
Proof.
intros((p&PSlot&_&d&k&c&_&_&_&Floor&_) & (raw&stable&L&R&Live& (old&data&n&cap&Heap&Words&Pos&Size&Head&End&Sep)))H(last&Hp&Gain&Limit)Domain Frame.
assert(raw=p)by(pose proof(proj2 PSlot)as A;change(Yl s bo 40=panSem.Word p)in A;rewrite(proj2 L)in A;now injection A);subst p.
unfold Yn in H,Heap;rewrite H in Heap;injection Heap as<-.
specialize(Frame raw stable L R).
assert(B40:YfDi bo raw stable(bo+n2w 40)%w)by(left;left;reflexivity).
assert(B72:YfDi bo raw stable(bo+n2w 72)%w)by(left;right;left;reflexivity).
assert(L':Yao t bo 40 raw)by(split;[rewrite Domain;exact(proj1 L)|unfold Yl;rewrite(Frame _ B40);exact(proj2 L)]).
assert(R':Yao t bo 72 stable)by(split;[rewrite Domain;exact(proj1 R)|unfold Yl;rewrite(Frame _ B72);exact(proj2 R)]).
assert(Headers:forall l buf num capacity,(l=raw \/l=stable) ->Yfa s l buf num capacity ->Yfa t l buf num capacity).
{ intros l buf num capacity Which(B&N&C).
assert(Keep:forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w).
{ intros off Mem;apply Frame;destruct Which as[->| ->];[right|left;right;right];exists off;auto. }
unfold Yfa,Yl;split;[|split];rewrite Keep by(cbn;auto);assumption. }
assert(Raw:YDe t raw(YfDP bo stable)).
{ exists last,data,n,cap;split;[exact Hp|split;[apply Headers;auto|]].
split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&D);split;[lia|exact D]. }
split;[exact(YfDj t bo top raw _ L' Floor Raw)|].
exists raw,stable;split;[exact L'|split;[exact R'|split;[|exact Raw]]].
destruct Live as(buf&num&capacity&W&Rest);exists buf,num,capacity;split;[apply Headers;auto|exact Rest].
Qed.
Lemma YfDl {F}(s:state 64 F)bo top hp raw stable:YfDh s bo top ->Yn s hp ->Yao s bo 40 raw ->Yao s bo 72 stable ->forall a,YfDi bo raw stable a -> (exists off,List.In off[40;72] /\a=(bo+n2w off)%w) \/ (w2n top<=w2n a/\w2n a+8<=w2n hp).
Proof.
intros((pub&Ptr&_&d&k&c&_&_&_&Floor&_) & (r&l&RR&RL&Live& (old&data&n&cap&H&Words&Pos&Size&Head&End&Sep)))Heap L R.
assert(E1:r=raw)by(pose proof(proj2 RR)as A;rewrite(proj2 L)in A;now injection A);subst r.
assert(E2:l=stable)by(pose proof(proj2 RL)as A;rewrite(proj2 R)in A;now injection A);subst l.
assert(E3:pub=raw)by(pose proof(proj2 Ptr)as A;change(Yl s bo 40=panSem.Word pub)in A;rewrite(proj2 L)in A;now injection A);subst pub.
unfold Yn in H,Heap;rewrite H in Heap;injection Heap as<-.
destruct Live as(sd&sn&sc&SW&SP&SS&StableOld&SH&SE).
assert(Member:YfDP bo stable(stable+n2w 16)%w)by(right;right;exists 16;split;[cbn;auto|reflexivity]).
destruct(Sep _ Member)as(StableEnd&_);rewrite Yo in StableEnd by(pose proof(w2n_lt sd);lia).
intros a[[->|[->|(off&In& ->)]]|(off&In& ->)].
- left;exists 40;split;[cbn;auto|reflexivity].
- left;exists 72;split;[cbn;auto|reflexivity].
- right;destruct In as[<-|[<-|[<-|[]]]];rewrite Yo by(pose proof(w2n_lt old);lia);lia.
- right;destruct In as[<-|[<-|[<-|[]]]];rewrite Yo by(pose proof(w2n_lt old);lia);lia.
Qed.
End QbBL.
Module QbBM.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaP QbY Qc7 Qgn QaM Qab QXc.
Import QY1 Qafd QdO QaA QBz.
Lemma YfDm {F} mark p target:returned_tail mark p=Some target ->forall root(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\ evaluate(target,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
induction p;intros Check root start st fin ret Path Run;cbn[returned_tail]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;try solve[injection Check as<-;exists st,fin;auto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v&last&_&_&R&E& ->).
exact(IHp Check _ _ _ _ _ R E).
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(QaA.YdA p1 p2 st fin ret(fun x y v E=>YfF p1 Fall x y _ E)Run)as(mid&A&B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&b&ls&rt&val&z&last&_&_&_&_&R&E& ->).
exact(IHp Check _ _ _ _ _ R E).
Qed.
End QbBM.
Module QbBN.
Import Qaq Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAw QbB1 QiS Qjz QdC QG Qaf QJ SiteTracker QJt QaW QjX Qag QY QqD QQ QT QN Qao.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Definition mark(q:prog 64):=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Example site_list:collect_sites mark emitter= [Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")]].
Proof. reflexivity. Qed.
Local Example decl:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Qje QbB0 QbAz.
Lemma YfDn input ctxt s0 k en x q args ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in code start=Yi ->reached QG.entry_call start emitter en ->YH ev ->Yhw en ev a ->scratchStart<=w2n a ->reached emitter en q x ->YN q(strlit "log_append")args ->Yhw x ev a.
Proof.
intros D start C Entered Fr Fresh Low At Here;pose proof(YJ _ _ C _ _ Entered)as Ce.
destruct(YfAx en x q args Ce At Here)as(test&Before&MarkTest).
apply(Yuy en x ev a Fr Fresh);intros cell Above.
destruct(YfB6 input ctxt s0 k en test x cell D C Entered ltac:(lia)Before MarkTest)as(st&log&Start&Path&Named&Fits&Prefix).
pose proof(YJ _ _ C _ _ Start)as Code.
pose proof(YfB9 st x test Code Path MarkTest)as Append.
rewrite(QbB1.YfBR input ctxt s0 k QG.entry_call start st log cell test x D(reached_root _ _)Start Code Named Fits ltac:(lia)Path Append),Prefix;reflexivity.
Qed.
Theorem YfDo input ctxt s0 k p en ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in code start=Yi ->reached QG.entry_call start prologue p ->reached prologue p emitter en ->FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->YH ev ->Yhw en ev a ->scratchStart<=w2n a ->YfAP en.
Proof.
intros D start C Root To Ev Fr Fresh Low q x args b ls rt At Here Enter.
pose proof(reached_trans _ _ _ _ _ _ To(Yaa _ _ _ _ At))as Site.
pose proof(YJ _ _ C _ _ Root)as Cp;pose proof(YJ _ _ Cp _ _ Site)as Cx.
assert(AtEmitter:=Yaa _ _ _ _ At).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Entered.
pose proof(YJ _ _ C _ _ Entered)as Ce.
pose proof(YfDn input ctxt s0 k en x q args ev a D C Entered Fr Fresh Low AtEmitter Here)as Live.
destruct Live as(l&data&Old&Gap&Span&Field&Data&Count&Cap).
pose proof(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)Site))as Key.
assert(Mark:mark q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(ProofBatch0073.QJt.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite site_list in Places;destruct Places as[<-|[]].
destruct Here as(_&Args);subst args.
destruct(Ydv x _ _ _ _ _ _ _ _ 0%nat _ _ Cx Enter decl eq_refl eq_refl)as(w& -> &Read&E).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as<-.
destruct(Ydv x _ _ _ _ _ _ _ _ 1%nat _ _ Cx Enter decl eq_refl eq_refl)as(log&_&_&Log).
exists ev,log,l,data;repeat split;try assumption;lia.
Qed.
Import QbJ QcB Qah.
Local Example system_word:declared_word(strlit "vm_system_address")false guestAst=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfDp input ctxt s0 k p en t ev a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word64->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in reached QG.entry_call start prologue p ->reached prologue p emitter en ->FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->YH ev ->Yhw en ev a ->scratchStart<=w2n a ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall w,watch w ->w2n w+8<=w2n packet) ->evaluate(emitter,en)=(Some(panSem.Return ret),t) ->reg t/\forall w,watch w ->memory t w=memory en w.
Proof.
intros D start reg Root To Ev Fr Fresh Low Init Own Room Before Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as At.
refine(YfAR en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch ret(path_mapped _ _ _ _ M At)Init Own Room Before _ _ Run).
- apply(YrR _ _ _ _ _ At);change(Yiq s0(strlit "vm_system_address")).
exact(Y3K _ guestAst _ s0 false ltac:(discriminate)D system_word).
- exact(YfDo input ctxt s0 k p en ev a D(proj1 M)Root To Ev Fr Fresh Low).
Qed.
End QbBN.
Module QbBO.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QJ QiP QT.
Open Scope N_scope.
Definition YfDq(p:prog 64):=match p with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "log_append") |_=>false end.
End QbBO.
Module QbBP.
Import Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbB1 QiS Qjz QG Qaf QJ SiteTracker QaW QT QN Qao.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Definition mark(q:prog 64):=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Example site_list:collect_sites mark emitter= [Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")]].
Proof. reflexivity. Qed.
Local Example decl:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Qje QbB0 QbAz QbBN.
  Lemma YfDr input ctxt s0 k en x q args a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in code start=Yi ->reached QG.entry_call start emitter en ->scratchStart<=w2n a ->reached emitter en q x ->YN q(strlit "log_append")args ->memory x a=memory en a.
Proof.
intros D start C Entered Low At Here;pose proof(YJ _ _ C _ _ Entered)as Ce.
destruct(YfAx en x q args Ce At Here)as(test&Before&MarkTest).
destruct(YfB6 input ctxt s0 k en test x a D C Entered Low Before MarkTest)as(st&log&Start&Path&Named&Fits&Prefix).
pose proof(YJ _ _ C _ _ Start)as Code.
pose proof(YfB9 st x test Code Path MarkTest)as Append.
rewrite(QbB1.YfBR input ctxt s0 k QG.entry_call start st log a test x D(reached_root _ _)Start Code Named Fits ltac:(lia)Path Append),Prefix;reflexivity.
Qed.
End QbBP.
Module QbBQ.
Import Qaq Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbB1 QiS Qjz QG Qaf QJ SiteTracker Qag QqD QQ QT QN Qao.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import QBz QbBM Qafd QfI Qaj QnA Qab QaA QaD Qlk Qap Qaz QaG QiS QbBN Qav Qpa Qc7 Qch QbI Qfe Qfj QaS QbBO.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma YfDs {F}(en t:state 64 F)rv:mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->Yx t=Yx en \/exists x body ls rt v z,reached emitter en log_site x/\ QJ.entry_call x(strlit "log_append")log_args body ls rt/\ evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\Yx t=Yx z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root emitter en)Run)as(vs&b&ls&sh&w&z&last&Args&Look&_&Reader&At&Tail& ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@YtZ F 2(strlit "u256_is_zero")eq_refl vs b ls sh Look(set_locals ls(dec_clock en))z _(proj1 M)Reader)as Read.
destruct(YM5 _ _ _ _ _ Tail)as[Zero|(u&Gate&Rest)].
- left;unfold test in Zero;cbn[Yh guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as<- <- ||discriminate Zero.
exact Read.
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(YfDm _ _ _ tail_checked _ en u last rv Ru Rest)as(x&fin&Rx&Split&Back).
destruct(YaE log_site _ _ _ _ eq_refl Split)as(done_&Call&End);apply Yp4 in End;subst fin.
destruct(YaC YE log_site x)as(cost&Work).
destruct(YBE _ _ _ _ _ Call Work)as(lvs&lb&ll&lr&v&z' &_&A&L&B&_& -> &_).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|change(Yx last=Yx z');exact(f_equal Yx Back)]].
Qed.
Import Qaa QZ QU Qae Qad Qck.
Local Example heap_checks:forallb(YaF YfDq writer_family)(functions guestAst)=true/\ check_marks[]emitter=true/\Yg5 emitter=true/\excludes_site YmH YmR emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")Ynj emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Import QbBP QfB Q29 QwD QQ QbBN QaS.
  Theorem YfDt input ctxt s0 k en t ev rec hp rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Yn en hp ->w2n hp<=w2n Yy ->YcF en ev rec ->(forall a,Yev en ev a ->scratchStart<=w2n a) ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->YcF t ev rec.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfDs en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
apply(Yop en t ev rec Pk(YBf en t Me(YI _ _ _ _ Run Me))).
+intros low L;unfold YaK in*;rewrite Gl;exact L.
+intros a _;rewrite Mem;reflexivity.
- pose proof(YJ _ _(proj1 Me)_ _ At)as Cx.
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(YnQ emitter en(w2n hp)(proj1 Me)NoReset YfDq Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:YcF x ev rec).
{ apply(Yop en x ev rec Pk(YBf en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yn in H;rewrite H in H0;injection H0 as<-;lia.
- intros a A;exact(YfDr input ctxt s0 k en x log_site log_args a D(proj1 M)Enter(Scr a A)At(conj eq_refl eq_refl)). }
destruct(Ydv x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydv x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
pose proof(Yf8U(set_locals ls(dec_clock x))z ev rec entry h v Px Mx Fr Ptr(proj2 Bound)Name Log Ex)as Pz.
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
apply(Yop z t ev rec Pz(YBf z t(YI _ _ _ _ Ex Mx)(YI _ _ _ _ Run Me))).
+intros low L;unfold YaK in*;rewrite Gl;exact L.
+intros a _;rewrite Mem;reflexivity.
Qed.
Import QbAV QB6 QaP Qaa QZ QG3.
  Lemma YfDu {F}(s t:state 64 F)ev rec entry cursor rv i:YcF s ev rec ->mapped s ->YH ev ->Yn s cursor ->w2n cursor<=w2n Yy ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->(i=8 \/i=88 \/i=232) ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)M Fr Hp Lim E Log I Run.
set(P:=fun a=>Yy1 s tab ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[->| ->]];try(right;rewrite Off by lia;lia).
destruct(Y7G s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
assert(OwnP:Yjl s ev P).
{ destruct Own as(l&data&count&c&L88&Words&Sl&Lp&Pos&Fit&Span&Disj).
exists l,data,count,c;repeat(split;[assumption|]).
intros x[D|[->| ->]]W;[exact(Disj x D W)| |];destruct W as[(j&J&E2)|(Lo&Hi)];try(apply(f_equal(@w2n 64))in E2;destruct J as[<-|[<-|[<-|[]]]];rewrite Off in E2 by lia;rewrite Yo in E2 by(change(dimword 64)with 18446744073709551616;lia);lia);rewrite Off in Lo,Hi by lia;lia. }
destruct(Yf83 s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;left;reflexivity)OwnP E Log Run)as(_&Keep).
destruct I as[->|[->| ->]];apply Keep;[right;left;reflexivity|left;left;reflexivity|right;right;reflexivity].
Qed.
Theorem YfDv input ctxt s0 k en t ev rec hp rv i:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Yn en hp ->w2n hp<=w2n Yy ->YcF en ev rec ->(forall a,Yev en ev a ->scratchStart<=w2n a) ->(i=8 \/i=88 \/i=232) ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t(ev+n2w i)%w=memory en(ev+n2w i)%w.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr I Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lo:scratchStart<=w2n(ev+n2w i)%w)by(rewrite Yo by(destruct I as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia).
destruct(YfDs en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(YJ _ _(proj1 Me)_ _ At)as Cx.
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(YnQ emitter en(w2n hp)(proj1 Me)NoReset YfDq Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:YcF x ev rec).
{ apply(Yop en x ev rec Pk(YBf en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yn in H;rewrite H in H0;injection H0 as<-;lia.
- intros a A;exact(YfDr input ctxt s0 k en x log_site log_args a D(proj1 M)Enter(Scr a A)At(conj eq_refl eq_refl)). }
destruct(Ydv x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydv x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(YfDu(set_locals ls(dec_clock x))z ev rec entry h v i Px Mx Fr Ptr(proj2 Bound)Name Log I Ex).
exact(YfDr input ctxt s0 k en x log_site log_args _ D(proj1 M)Enter Lo At(conj eq_refl eq_refl)).
Qed.
Import QwD.
  Lemma YfDw {F}(s t:state 64 F)ev rec entry cursor rv tab a:YcF s ev rec ->Yl s ev 136=panSem.Word tab ->mapped s ->YH ev ->Yn s cursor ->w2n cursor<=w2n Yy ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Yy1 s tab ev a ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros(tab0&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)T M Fr Hp Lim E Log A Run.
rewrite T in P136;injection P136 as<-.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall b,Yy1 s tab ev b ->w2n b+8<=w2n cursor \/scratchStart<=w2n b).
{ intros b[->|[->|B]];try(right;rewrite Off by lia;lia).
destruct(Y7G s ev cursor tab keys nodes ord cap size stride Hp R Order b B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf83 s t ev entry cursor rv(Yy1 s tab ev)M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(_&Keep).
exact(Keep a A).
Qed.
Theorem YfDx input ctxt s0 k en t ev rec hp rv tab a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Yn en hp ->w2n hp<=w2n Yy ->YcF en ev rec ->(forall a,Yev en ev a ->scratchStart<=w2n a) ->Yl en ev 136=panSem.Word tab ->Yy1 en tab ev a ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr T A Run.
assert(Own:forall b,Yy1 en tab ev b ->Yev en ev b)by(intros b B;left;exists tab;split;[exact T|exact B]).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfDs en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(YJ _ _(proj1 Me)_ _ At)as Cx.
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(YnQ emitter en(w2n hp)(proj1 Me)NoReset YfDq Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Pre:forall c,Yev en ev c ->memory x c=memory en c)by(intros c C;exact(YfDr input ctxt s0 k en x log_site log_args c D(proj1 M)Enter(Scr c C)At(conj eq_refl eq_refl))).
assert(Px:YcF x ev rec).
{ apply(Yop en x ev rec Pk(YBf en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yn in H;rewrite H in H0;injection H0 as<-;lia.
- exact Pre. }
assert(Tx:Yl x ev 136=panSem.Word tab)by(unfold Yl in*;rewrite(Pre _(Own _(or_intror(or_introl eq_refl))));exact T).
assert(Room:w2n tab+88<=dimword 64).
{ destruct Pk as(tab0&keys&nodes&ord&cap&size&stride&P136&_&Order&_).
rewrite T in P136;injection P136 as<-;pose proof Order as(_&_&_&_&Top);pose proof(w2n_lt ev);lia. }
pose proof(proj2(Yf88 en x tab ev Room(fun c B=>Pre c(Own c(or_intror(or_intror B))))a)A)as Ax.
destruct(Ydv x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydv x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(YfDw(set_locals ls(dec_clock x))z ev rec entry h v tab a Px Tx Mx Fr Ptr(proj2 Bound)Name Log Ax Ex).
exact(Pre a(Own a A)).
Qed.
End QbBQ.
Module QVs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qni Qch QbI Qfe Qfj QJ Qav Qcf QaS QaU.
Open Scope N_scope.
Local Opaque evaluate.
Local Example writer_heap_checks: (check_marks[] (bodyof(strlit "move_ether"))=true/\Yg5(bodyof(strlit "move_ether"))=true/\ excludes_site YmH YmR(bodyof(strlit "move_ether"))=true) /\ (check_marks[] (bodyof(strlit "run_precompile"))=true/\Yg5(bodyof(strlit "run_precompile"))=true/\ excludes_site YmH YmR(bodyof(strlit "run_precompile"))=true) /\ (check_marks[] (bodyof(strlit "emit_transfer_log"))=true/\Yg5(bodyof(strlit "emit_transfer_log"))=true/\ excludes_site YmH YmR(bodyof(strlit "emit_transfer_log"))=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Y1w(r:option(result 64)):Yah r ->Yb2a r.
Proof. destruct r as[[| | | | |tag ex|evt]|];cbn;tauto. Qed.
  Theorem Y0c {F}(u t:state 64 F)f args body ls rt r low:code u=Yi ->(f=strlit "move_ether" \/f=strlit "run_precompile" \/f=strlit "emit_transfer_log") ->QJ.entry_call u f args body ls rt ->YaK low(globals u) ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yah r ->YaK low(globals t).
Proof.
intros C Name Entry Init Run Flow.
rewrite(entry_body u f args body ls rt C Entry)in Run.
destruct writer_heap_checks as((M1&W1&X1) & (M2&W2&X2) & (M3&W3&X3)).
destruct Name as[->|[->| ->]]; [exact(YNV _(set_locals ls(dec_clock u))t low r C M1 W1 X1 Init Run(Y1w r Flow)) |exact(YNV _(set_locals ls(dec_clock u))t low r C M2 W2 X2 Init Run(Y1w r Flow)) |exact(YNV _(set_locals ls(dec_clock u))t low r C M3 W3 X3 Init Run(Y1w r Flow))].
Qed.
End QVs.
Module QJg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QaF Qaz Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcp QbT Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qe0 Qbq QaR Qar Qa4.
Import SourceSemantics.
Import Ql9.
Definition YfDy {F}(s t:state 64 F)k:=YbH s t k \/exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\Yq0(w2n b)=false.
Lemma YfDz {F}(s t:state 64 F)ev rec k:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->YfDy s t k \/(YaB t ev rec/\Yei s t ev rec).
Proof.
intros M Fr Gap Live(hp&fp&sp& (Hp&_) &_&Hi&_)Run Work.
destruct(YlZ s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)];[left;now left|].
destruct(Yq0(w2n b))eqn:C;[|left;right;exists pc,b;auto].
set(en:=Ybj(YaX s)pc)in*.
destruct(Ye1v en u ev rec hp(w2n b)C Fetch M Fr(YcS s ev rec Live)Gap Hp Hi Live Call)as(Next&Keep).
right;split;[exact(YeA u t ev rec(f_equal(@Yx _)End)Next)|].
intros a W;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Keep a W).
Qed.
End QJg.
Module QDb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QQT Qbu Quv QCf Qbz Qej QtN Qao Qaa QZ Qa3 Qab.
Open Scope N_scope.
Definition YfE0(m:YED)(ev rec:word 64)tail:=YcNn m ev rec tail&& (scratchStart<=?w2n(Y8 m ev 8)).
Fixpoint parked_banks(m:YED)(fs:list(word 64*word 64)):bool:=match fs with[]=>true|(ev,rec)::tail=>YfE0 m ev rec tail&&parked_banks m tail end.
Lemma YfE1 root stack fs:nested_frames root stack fs ->match fs with[]=>False|(ev,rec)::tail=>forall p r,List.In(p,r)tail ->w2n ev+280<=w2n p/\YH p end.
Proof.
intros N;induction N as[ev rec F G|root stack p r tail ev rec N IH Fr Below Gap];[intros q u[]|].
destruct(YaL _ _ _ N)as((Fp&Sep&_) &_).
intros q u[Eq|In];[injection Eq as<- <-;split;[lia|exact Fp]|].
destruct(IH q u In)as(High&Fq);split;[lia|exact Fq].
Qed.
Lemma YfE2 m m' fs: (forall p r,List.In(p,r)fs ->forall i,List.In i[8;16;232] ->Y8 m' p i=Y8 m p i) ->parked_banks m' fs=parked_banks m fs.
Proof.
induction fs as[|[p r]tail IH];[reflexivity|intros Same;cbn[parked_banks]].
assert(H:forall i,List.In i[8;16;232] ->Y8 m' p i=Y8 m p i)by(intros;apply(Same p r);cbn;auto).
unfold YfE0,YcNn;rewrite !H by(cbn;auto);rewrite IH;[reflexivity|].
intros u v In;apply(Same u v);now right.
Qed.
Lemma YfE3 {F}(s t:state 64 F)root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->parked_banks(memory t)tail=parked_banks(memory s)tail.
Proof.
intros Nest Keep;apply YfE2;intros p r In i I.
destruct(YfE1 _ _ _ Nest p r In)as(High&_&End&_).
change(w2n p+280<=2965299200)in End;assert(i<=232)by(cbn[List.In]in I;intuition lia).
assert(A:w2n(p+n2w i)%w=w2n p+i)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
unfold Y8;rewrite Keep;[reflexivity|lia].
Qed.
Import QNt.
Lemma YfE4 {F}(s:state 64 F)root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->Yg8 s ev ->Yvi s ev rec ->Yi5 s ev ->YfE0(memory s)ev rec tail=true.
Proof.
intros Nest(b&h&c&fp&top&B&H&C&Size&Lim&Floor&Gap&Stack) (base&cap&top' &B' &C' &T&Order&Side)Space.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-.
unfold Yi5,Ybn in Space;rewrite H,C in Space;cbn in Space.
destruct(YdzB s root stack ev rec tail b h c top' Nest B H C Gap Side Size Lim Order)as(_&_&Paid).
unfold YfE0;apply Bool.andb_true_iff;split;[exact(Paid(proj1 Space))|].
apply N.leb_le;change(scratchStart<=w2n(theWord(Yl s ev 8)));rewrite B;exact Floor.
Qed.
Lemma YfE5 {F}(s t:state 64 F)root stack ev rec tail floor:nested_frames root stack((ev,rec)::tail) ->floor<=w2n ev ->(forall a,floor<=w2n a ->memory t a=memory s a) ->parked_banks(memory t)((ev,rec)::tail)=parked_banks(memory s)((ev,rec)::tail).
Proof.
intros Nest Low Keep;apply YfE2;intros p r In i I.
assert(High:floor<=w2n p/\YH p).
{ destruct In as[Eq|In];[injection Eq as<- <-;split;[exact Low|exact(proj1(proj1(YaL _ _ _ Nest)))]|].
destruct(YfE1 _ _ _ Nest p r In);split;[lia|assumption]. }
destruct High as(High&_&End&_);change(w2n p+280<=2965299200)in End;assert(i<=232)by(cbn[List.In]in I;intuition lia).
unfold Y8;rewrite Keep;[reflexivity|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QDb.
Module QkL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaa Qaz Qap.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDC Qhw Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qai Qbq QG QaR Qar Qa4.
Import SourceSemantics.
Import QJg QDb Qb1 QbN.
Definition YU9 {F}(start s:state 64 F):=exists ev rec tail root stack,YaB s ev rec/\nested_frames root stack((ev,rec)::tail) /\ spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack/\parked_banks(memory s)tail=true.
Lemma YfE6 {F}(start s:state 64 F):YU9 start s ->YdzH start s.
Proof. intros(ev&rec&tail&root&stack&S&N&C&L&_);exists ev,rec,tail,root,stack;auto. Qed.
Lemma YfE7 {F}(start s:state 64 F):Yoe s ->YdzH start s ->YU9 start s.
Proof.
intros(p&r&E&R&Tag)(ev&rec&tail&root&stack&S&Nest&Ch&Launch).
destruct(proj1 S)as(Ev&Cur&_);unfold YF in Ev;rewrite E in Ev;injection Ev as<-;rewrite R in Cur;injection Cur as<-.
pose proof(Ymx s p r _ Ch _(spill_root s p r Tag))as Eq;injection Eq as ->.
exists p,r,[],root,stack;auto 7.
Qed.
Lemma YfE8 {F}(start s:state 64 F):YU9 start s ->YU9 start(dec_clock s).
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&L&Banks).
destruct(YXf start s(dec_clock s)root stack ev rec tail Nest Spill L ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(Sp&La).
exists ev,rec,tail,root,stack;split;[exact Live|auto].
Qed.
Theorem YfE9 {F}(start s t:state 64 F)k:mapped s ->YU9 start s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k -> (YfDy s t k ->YU9 start t) ->YU9 start t.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks)Arena Run Work Rest.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfDz s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(Rest Other)|].
destruct(YXf start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfE3 s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yo in A by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec,tail,root,stack;auto 7.
Qed.
Lemma YfEA {F}(start s:state 64 F)child rec parent prev tail:YU9 start s ->YaH s child rec((parent,prev)::tail) ->YfE0(memory s)parent prev tail=true.
Proof.
intros(ev&r&older&root&stack&Live&Nest&Spill&Launch&Banks)(E&R&C).
destruct(proj1 Live)as(V&Cur&_);unfold YF in V;rewrite E in V;injection V as<-;rewrite R in Cur;injection Cur as<-.
pose proof(Ymx s child rec _ Spill _ C)as Eq;injection Eq as ->;apply Bool.andb_true_iff in Banks;exact(proj1 Banks).
Qed.
Definition YOd {F}(start:state 64 F):=forall lower,YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->forall head x,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->lower+1<=clock x ->YU9 start x.
Lemma YfEB {F}(start:state 64 F):YOd start ->YdzJ start.
Proof. intros All lower U P head pre At Prefix On Cut;exact(YfE6 start pre(All lower U P head pre At Prefix On Cut)). Qed.
End QkL.
Module Q0l.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QKQ QcE QJ Qa4 FrameIterationWork Qbq Qcu Qoz Qkt Qab QQ QN QT QaX QaH QFC QZ QaG QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaK8 Qao Qbu Qgv QKQ Qvi Qbz.
  Lemma YfEC {F}(start s:state 64 F)lower rec:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->lower<=clock s ->YbMO start s rec ->Y0C(Y8(memory s)rec 48)(Y8(memory s)rec 56)=true.
Proof.
intros M Base U P Cut(sp&fp&S&Fm&Site).
destruct(YcDK QG.entry_call start(lower+1)(clock s+1)ltac:(lia)U P)as(U' &P').
destruct(YcLl start s sp fp M Base U' P' Site)as(End&Al&Order).
unfold Y8;change(Y0C(theWord(Yl s rec 48))(theWord(Yl s rec 56))=true).
rewrite S,Fm;change(Y0C sp fp=true);unfold Y0C;rewrite !andb_true_iff,N.leb_le,YcDD;auto.
Qed.
Theorem YfED {F}(start s t:state 64 F)lower root stack child rec parent prev tail:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->lower<=clock s ->nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) ->launch_chain start s root prev stack ->YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) -> (forall i,List.In i[16;48;56] ->Yl t prev i=Yl s prev i) ->Y3y t.
Proof.
intros M Base U P Cut Nest Launch E R Keep.
inversion Nest;subst.
match goal with H:nested_frames _ _((parent,prev)::tail) |- _=>destruct(YaL _ _ _ H)as((Fr&Gap&Rest) &_)end.
assert(Floor:scratchStart<=w2n prev).
{ match goal with H:YH child|- _=>destruct H as(Low&_)end;lia. }
exists parent,prev;split;[exact E|split;[exact R|split;[exact Fr|split;[exact Floor|split;[exact Gap|]]]]].
inversion Launch;subst.
- left;rewrite Keep by(cbn;auto);assumption.
- right;unfold Y8;change(Y0C(theWord(Yl t prev 48))(theWord(Yl t prev 56))=true).
rewrite !Keep by(cbn;auto).
apply(YfEC start s lower prev M Base U P Cut);assumption.
Qed.
End Q0l.
Module QbBR.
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
Import QT QN QU Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qc5 Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qhh Qaj QQ.
Import Qm4 QcU Qfn Qak QbM QaJ QY QJ Qab QFC QRQ.
  Theorem YfEE {F} root(start s t:state 64 F)rec parent prev kind msg sp fp ret:reached root start Ynz s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjk s rec parent prev kind msg ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->YiW s(strlit "csnap"::YfT) ->YbMK start s sp fp ->evaluate(Ynz,s)=(Some(panSem.Return ret),t) ->exists entry final out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\ clock t<=clock final/\clock final<=clock entry<=clock s/\globals entry=globals s/\Yjk entry rec parent prev kind msg/\YbMO start entry rec/\ (forall a,~YKi rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path M Cur(Parent&Prev&Kind&Msg)Mark Mem Keys Launch Run.
assert(Path0:reached Ynz s YaxP s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]. }
pose proof Run as Bound;unfold Ynz in Bound;do 2(rewrite(evaluate_eqn(Seq _ _))in Bound;cbn[evaluate_body]in Bound;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Bound;cbn[evaluate_body]in Bound).
destruct(Yff Ynz s s t _ _ _ _ _ ret Path0 Bound)as(vs&b&ls&sh&v&mid&last&Args&Lookup&_&Call&Here&Tail&End&_).
pose proof(YpG _ _ _ _ s t ret vs b ls sh v mid Bound Args Lookup Call)as Shape.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 M)Fn Lookup)as ->.
destruct v as[[w]|fs|ty fs];try discriminate Shape.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval]in Call;destruct(FLOOKUP _ _)in Call;try discriminate Call;destruct(_<=? 32)in Call;try discriminate Call;injection Call as _<-.
set(u:=set_var(strlit "snapshot")(ValWord w)(set_locals(locals s)(empty_locals(set_locals ls(dec_clock s)))))in*.
assert(Ks:forall off key,List.In(off,key)YKh ->off<104/\exists x,Ya u key x).
{ intros off key I;cbn[YKh List.In]in I.
repeat destruct I as[Eq|I];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|-exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfT List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
destruct(YdA9 Ynz s YKh u last rec ret Here M Cur Ks Tail)as(entry&final&out&Site&Me&Ge&Fields&Keep&Body&Last).
assert(Cells:forall i,i=0 \/i=8 \/i=16 \/i=40 ->Yl entry rec i=Yl s rec i).
{ intros i[->|[->|[->| ->]]];lazymatch goal with|-Yl _ _ ?i=_=>exact(Fields i ltac:(lia))end. }
assert(Time:clock entry<=clock s).
{ exact(Yay _ _ _ _ Site). }
exists entry,final,out;split;[exact(reached_trans _ _ _ _ _ _ Path Site)|split;[exact Me|split;[exact(Ya8 _ _ _ _ _ _ _ _ Site Run Body)|split;[|split;[exact Ge|]]]]].
{ pose proof(Ya8 _ _ _ _ _ _ _ _ Site Run Body);pose proof(evaluate_clock _ _ _ _ Body);lia. }
assert(Zero:memory entry rec=memory s rec).
{ pose proof(Cells 0 ltac:(auto))as Z;unfold Yl in Z;now rewrite(proj1 WORD_ADD_0)in Z. }
split;[unfold Yjk;rewrite Zero,!Cells by tauto;auto|split].
- exists sp,fp;split;[apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mark|split;[apply(Fields 56 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mem|]].
destruct Launch as(p&site&args&Visit&Called&Cut&Words).
exists p,site,args;split;[exact Visit|split;[exact Called|split;[lia|exact Words]]].
- exact(conj Keep(conj Body(eq_trans(f_equal(@Yx F)End)Last))).
Qed.
End QbBR.
Module QbBS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4.
Import SourceSemantics.
Import Qo6 Ql7 Qav QmR Qd2.
Local Example child_start_cap:excludes_site YEi neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\Yq8(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbBS.
Module Q6X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QbD Qaq QaU Qaf Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QG Qaf QaR Qa4.
Import SourceSemantics.
Import QbM Qaj QzE Qdu Qbc Qaq QbD QdC.
Lemma YfEF {F}(en z:state 64 F)a lower rr:code en=Yi ->evaluate(prologue,en)=(rr,z) ->Yah rr ->lower<=clock z -> (forall site f args u body ls rt r t,YHv f=true ->YN site f args ->reached prologue en site u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yah r ->lower<=clock t ->memory t a=memory u a) ->memory z a=memory en a.
Proof.
intros Code Run Flow Cut Writers;set(P:=fun s:state 64 F=>memory s a=memory en a).
assert(Frame:forall u t,Yx t=Yx u ->P u ->P t).
{ intros u t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory u);auto. }
assert(Plan:Yej prologue en P prologue).
{ refine(YzA prologue en P Frame(arithmetic_read_only prologue_reads) (fun f=>prologue_reads f||YHv f)_ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(YdD prologue_reads(@YbNF F)p Q u t r(YJ _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+destruct Enter as(vs&_&L&_);pose proof(YJ _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(YbNF _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(Ya8 _ _ _ _ _ _ _ _ Sub Run E)as T.
unfold P;rewrite(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia));exact Prev.
}
apply(Plan en rr z(reached_root _ _)eq_refl Run);destruct rr;[exact Flow|contradiction].
Qed.
End Q6X.
Module QbBT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QbD Qaq QaU Qaf Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QG Qaf QaR Qa4.
Import SourceSemantics.
Import QbM Qaj QzE Qdu Qbc Qaq QbD QdC QQ.
  Lemma YfEG {F}(en z:state 64 F)(P:state 64 F->Prop)lower rr:code en=Yi ->evaluate(prologue,en)=(rr,z) ->Yah rr ->lower<=clock z -> (forall u t,Yx t=Yx u ->P u ->P t) ->P en -> (forall site f args u body ls rt r t,YHv f=true ->YN site f args ->reached prologue en site u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yah r ->lower<=clock t ->P u ->P t) ->P z.
Proof.
intros Code Run Flow Cut Frame Init Writers.
assert(Plan:Yej prologue en P prologue).
{ refine(YzA prologue en P Frame(arithmetic_read_only prologue_reads) (fun f=>prologue_reads f||YHv f)_ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(YdD prologue_reads(@YbNF F)p Q u t r(YJ _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+destruct Enter as(vs&_&L&_);pose proof(YJ _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(YbNF _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(Ya8 _ _ _ _ _ _ _ _ Sub Run E)as T.
exact(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia)Prev).
}
apply(Plan en rr z(reached_root _ _)Init Run);destruct rr;[exact Flow|contradiction].
Qed.
  Definition YfEH {F}(Q:state 64 F->Prop)(x:state 64 F):=forall y,Yx y=Yx x ->mapped y ->Q y.
Lemma YfEI {F}(Q:state 64 F->Prop)u t:Yx t=Yx u ->YfEH Q u ->YfEH Q t.
Proof. intros E L y Ey My;exact(L y(eq_trans Ey E)My). Qed.
Lemma YfEJ {F}(Q:state 64 F->Prop)x:mapped x ->YfEH Q x ->Q x.
Proof. intros M L;exact(L x eq_refl M). Qed.
End QbBT.
Module Q8B.
Import Base.
Import list.
Import panLang.
Import panSem.
Import QfZ QrX QaP Qys QbD QDJ Qbc QcZ Qaj QpC SiteEm QaU QJ Qaf QN QT Qcf Qaq.
Local Opaque evaluate.
Local Example dispatch_routes_portable:forallb(fun p=>forallb YpT(callees p)) (invariant_sites Yme YhR)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfEK {F}(en t:state 64 F)r(frame:heap_assertion):code en=Yi -> (forall site s f args body ls rt,In site(invariant_sites Yme YhR) ->reached YhR en site s ->YN site f args ->YpT f=true ->QJ.entry_call s f args body ls rt ->forall a,cells frame a ->Ypf a s body ls) ->evaluate(YhR,en)=(r,t) ->Yah r ->holds frame(memory en) ->holds frame(memory t).
Proof.
intros Code Calls Run Flow Own.
set(P:=fun s:state 64 F=>holds frame(memory s)).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s u Eq;pose proof(f_equal fst Eq)as Mem.
change(memory u=memory s)in Mem;unfold P;rewrite Mem;exact(fun OwnS=>OwnS). }
assert(Keep:Yej YhR en P YhR).
{ refine(YbQM YhR en P Same Yme YbQR YhR complete_precompile_funding_plan _ _).
- intros p _ Pure s o u At Prior Eval _.
exact(Same s u(YdD _(@YhH F)p Pure s u o(YJ _ _ Code _ _ At)Eval)Prior).
- intros site f args Member _ Here s body ls rt o u At Prior Entry Eval Out.
assert(Portable:YpT f=true).
{ pose proof(proj1(forallb_forall _ _)dispatch_routes_portable site Member)as Listed.
apply(proj1(forallb_forall _ _)Listed).
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[callees];left;reflexivity. }
apply(holds_local frame(memory s)(memory u));[|exact Prior].
intros a InFrame;exact(Calls site s f args body ls rt Member At Here Portable Entry a InFrame o u Eval Out). }
exact(Keep en r t(reached_root _ _)Own Run ltac:(destruct r;[exact Flow|contradiction])).
Qed.
End Q8B.
Module QZj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko Qvk Qf2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qym QD6.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition b2R:=strlit "pre_blake2f".
Definition b2S:=rootS3 b2R.
Definition b2T:=iter3 30 b2S[].
Definition b2sp(f:funname):list(nat*N):=if bool_decide(f=strlit "blake2b_f")then[(1%nat,64)]else tlook b2T f.
Definition b2isp(f:funname):list(nat*(N*N)):=if bool_decide(f=strlit "blake2_g")then[(0%nat,(0,15));(1%nat,(0,15));(2%nat,(0,15));(3%nat,(0,15))]else[].
Definition inB g:=memb g b2S.
Example b2_ok:chkI isW3 wreq3 b2sp inB statT b2isp[] [] [] [] (bodyof b2R)=true/\forallb(fcheckI isW3 wreq3 b2sp inB statT b2isp)b2S=true/\ root_keeps(bodyof b2R)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Strategy opaque[b2S b2T b2sp b2isp inB].
Section Closed4.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof b2R)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Lemma YfEL f:inB f=true ->fcheckI isW3 wreq3 b2sp inB statT b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 b2_ok))as A;rewrite forallb_forall in A;exact(A f(Yso f _ M)). Qed.
Lemma b4_HG q(u:state 64 F):reached(bodyof b2R)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof b2R)start C(proj2(proj2 b2_ok))Start q u). Qed.
Lemma okH4:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok4:sok[]start.
Proof. intros x sh G;discriminate G. Qed.
Theorem YfEM b0 e0 de dv(s:state 64 F)dst:act isW3(bodyof b2R)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actI_byte isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start[] []C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 YfEL b0 e0 de dv s dst). Qed.
Theorem YfEN b0 e0 q(s:state 64 F)f args:act isW3(bodyof b2R)start b0 e0 q s ->YN q f args ->isW3 f=true ->exists rs,wreq3 f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(actI_wcall isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start[] []C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 YfEL b0 e0 q s f args). Qed.
End Closed4.
End QZj.
Module Q8p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiP Qd2 PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko Qvk Qf2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qym QxX QGS.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition isWB f:=isW3 f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Definition wreqB f args:=if bool_decide(f=strlit "bn254_init")then Some[]else if bool_decide(f=strlit "fq12_inv")then match args with[d;_]=>Some[(d,384)] |_=>None end else wreq3 f args.
Definition statB:renv:=statT++[(strlit "bn_gamma",384);(strlit "bn_expw",352)].
Fixpoint reachB(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>match todo with[]=>seen|f::rest=>if memb f seen then reachB n seen rest else if isWB f then reachB n seen rest else reachB n(f::seen)(callees(bodyof f)++rest)end end.
Definition rootSB r:=filter(fun f=>negb(isWB f))(reachB 5000[] [r]).
Definition closed5:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_alt_bn128_pairing_check"].
Definition nSB:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootSB r))closed5[].
Definition nTB:=iter3 30 nSB[].
Definition hasfld f:=match Qko.params f with(k,_)::_=>bool_decide(k=strlit "fld") |_=>false end.
Fixpoint pidx(ps:list(varname*shape))(x:varname)(n:nat):option nat:=match ps with[]=>None|(y,_)::r=>if bool_decide(y=x)then Some n else pidx r x(S n)end.
Definition pnames f:=map fst(Qko.params f).
Definition wrooms(f:funname):list(varname*N):=if memb(strlit "out")(pnames f)then[(strlit "out",3)]else if memb(strlit "pt")(pnames f)then[(strlit "pt",3)]else filter(fun p=>memb(fst p)(pnames f))[(strlit "d",1);(strlit "num",1);(strlit "den",1)].
Definition falt(f:funname)(c:N):list(nat*N)*list(nat*(N*N)):= (flat_map(fun p=>match pidx(Qko.params f)(fst p)0 with Some j=>[(j,32*c*snd p)] |None=>[]end)(wrooms f),[(0%nat,(c,c))]).
Definition nspB(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce")then[(0%nat,544)]else if bool_decide(f=strlit "fq12_frob")then[(0%nat,384)]else tlook nTB f.
Definition nalts(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12]else[(nspB f,[])].
Example b5_ok:forallb(fun r=>chkA isWB wreqB nalts(fun g=>memb g nSB)statB[] [] [] [] (bodyof r))closed5=true/\ forallb(fcheckA isWB wreqB nalts(fun g=>memb g nSB)statB)nSB=true.
Proof. vm_compute;split;reflexivity. Qed.
Strategy opaque[nSB nTB nalts nspB rootSB].
Section Closed5.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed5.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
  Hypothesis HGB:forall q(u:state 64 F),reached(bodyof r)start q u ->okG H statB u.
Lemma YfEO:chkA isWB wreqB nalts(fun g=>memb g nSB)statB[] [] [] [] (bodyof r)=true.
Proof. pose proof(proj1 b5_ok)as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma YfEP f:memb f nSB=true ->fcheckA isWB wreqB nalts(fun g=>memb g nSB)statB f=true.
Proof. intro M;pose proof(proj2 b5_ok)as A;rewrite forallb_forall in A;exact(A f(Yso f _ M)). Qed.
Lemma okH5:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok5:sok[]start.
Proof. intros x sh G;discriminate G. Qed.
Theorem YfEQ b0 e0 de dv(s:state 64 F)dst:act isWB(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actA_byte isWB wreqB nalts(fun g=>memb g nSB)statB H(bodyof r)start[] []C Hd HS HAall YfEO HGB okH5 sok5 YfEP b0 e0 de dv s dst). Qed.
Theorem YfER b0 e0 q(s:state 64 F)f args:act isWB(bodyof r)start b0 e0 q s ->YN q f args ->isWB f=true ->exists ie rs,iok ie s/\wreqB f(map(csub ie)args)=Some rs/\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H) /\ forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof. exact(actA_wcall isWB wreqB nalts(fun g=>memb g nSB)statB H(bodyof r)start[] []C Hd HS HAall YfEO HGB okH5 sok5 YfEP b0 e0 q s f args). Qed.
End Closed5.
End Q8p.
Module QbBU.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qym Qf2 QAy Qko QLR QrX Qvk ShaEffect RmdEffect QdK QEW QJy QKG QLd Qys Qao QG QJ Qaq Qaf QN QT QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition omitted3:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked:forallb(fun f=>YzJ f||memb f omitted3)g1W=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch3_omits:forallb(fun r=>forallb(fun f=>YeRB isW3(Qf2.bodyof r)(rootS3 r)f(fun _=>false))omitted3)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.
Local Lemma batch3_helper_cases f:isW3 f=true ->YzJ f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply Yso in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply Yso;exact Other.
- apply Yso in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable r:In r closed3 ->YpT r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Yqp:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YfES input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed3 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeR7 ev a ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YeR9 isW3 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Ydhh isW3 wreq3 spT3 _ statT scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)Yqp(N.le_refl _)Heap(c3_chk r Batch) (c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _) (YeQD r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeQF r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeQG r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YeRA s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcN s t(strlit "sha256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeRi r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcN s t(strlit "ripemd160")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeRj r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits r Batch)as Check.
exact(Bool.diff_false_true(YeRD isW3(Qf2.bodyof r)en(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map) (proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbBU.
Module QbBV.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qf2 Qym QZj QAy Qko QD6 QLR QrX Qvk QEW QKG QLd Qys Qao QG QJ Qaq Qaf QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Example batch1_call_check:forallb(fun r=>YTS isW1(Qf2.bodyof r)(rootS r)YzJ)closed=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch4_call_check:YTS isW3(Qf2.bodyof b2R)b2S YzJ=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch1_portable r:In r closed ->YpT r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.
Local Example Yqp:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[b2S rootS].
Theorem YfET input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeR7 ev a ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YeR9 isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydhh isW1 wreq1 spT _[]scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)Yqp(N.le_refl _)Heap(YdxI r Batch) (okG0 r scratchStart en)(okH0 _ _)(sok0 _)(YdxH r Batch)).
- exact(YdxJ r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isW1(Qf2.bodyof r)en(rootS r)YzJ b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)batch1_call_check r Batch)At Called Summary)as Standard.
pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YdxK r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YeRA s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
Theorem YfEU input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site b2R args ->QJ.entry_call caller b2R args(Qf2.bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeR7 ev a ->Ypf a caller(Qf2.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:YpT b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller b2R args(Qf2.bodyof b2R)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YeR9 isW3 caller b2R args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qf2.bodyof b2R)en[] [] (proj1 Map)Yqp(N.le_refl _)Heap(proj1 b2_ok) (b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfEL).
- exact(YfEM scratchStart en(proj1 Map)Yqp(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isW3(Qf2.bodyof b2R)en b2S YzJ b be p s f actual(proj1 Map)batch4_call_check At Called Summary)as Standard.
pose proof(YDE caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEN scratchStart en(proj1 Map)Yqp(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YeRA s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End QbBV.
Module QbBW.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qf2 QCy QAy Qko QLR QMG QrX QLd QqD Qan QlY Qv1 Qgc Qag QJ Qaf Qaq QG QN QT QaP.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition YfEV(args:list(exp 64)):bool:=match nth_error args 1 with|Some(Const size)=>bool_decide(size=n2w 64) |_=>false end.
Local Example signature_keccak_arguments:forallb(fun r=>YeRB isW1(Qf2.bodyof r)(rootS r) (strlit "keccak256")YfEV)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Example signature_keccak_keys:forallb(fun r=>keeps_key(strlit "keccak_st")YU6(Qf2.bodyof r) &&keeps_key(strlit "keccak_pad")YU6(Qf2.bodyof r))closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Example observed_keccak_decl:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)], (Yh guestFn_keccak256,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch2_portable r:In r closed2 ->YpT r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YfEW input ctxt initial k site caller r args ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->let en:=set_locals ls(dec_clock caller)in forall b entry p s actual bd actual_ls actual_rt ret t,act isW1(Qf2.bodyof r)en b entry p s ->YN p(strlit "keccak256")actual ->QJ.entry_call s(strlit "keccak256")actual bd actual_ls actual_rt ->evaluate(bd,set_locals actual_ls(dec_clock s))=(Some(panSem.Return ret),t) ->forall frame, (forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Decls Visit Batch Here Enter en b entry p s actual bd als art ret t At Call EnterHash Return frame Above Own.
pose proof(batch2_portable r Batch)as Name.
assert(Mark:YNR site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Enter)as(Map&Rooms&_&_&Alloc).
assert(Code:code en=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
pose proof(YkG isW1 _ _ _ _ _ _ At)as Path.
pose proof(YJ _ _ Code _ _ Path)as SiteCode.
destruct(Ydxj r scratchStart en Batch Code Hd(N.le_refl _)Alloc Rooms b entry p s(strlit "keccak256")actual At Call eq_refl)as(rs&Need&Room).
pose proof(proj1(forallb_forall _ _)signature_keccak_arguments r Batch)as Checked.
pose proof(YeRD isW1(Qf2.bodyof r)en(rootS r) (strlit "keccak256")YfEV b entry p s actual Code Checked At Call)as ExactLength.
destruct actual as[|source[|length[|dest[|extra more]]]];try discriminate Need.
change(Some[(dest,32)]=Some rs)in Need;injection Need as<-.
change((match length with Const w=>bool_decide(w=n2w 64)|_=>false end)=true)in ExactLength.
destruct length;try discriminate ExactLength.
apply bool_decide_spec in ExactLength;subst.
destruct(Ydv s(strlit "keccak256")[source;Const(n2w 64);dest]bd als art _ _ _ 2%nat(strlit "out")dest SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)as(out& -> &EvalOut&Out).
destruct(Ydv s(strlit "keccak256")[source;Const(n2w 64);dest]_ als art _ _ _ 1%nat(strlit "n")(Const(n2w 64))SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)as(n&_&EvalLen&Len).
change(Some(ValWord(n2w 64:word 64))=Some(ValWord n))in EvalLen;injection EvalLen as<-.
pose proof(Room dest 32 out(or_introl eq_refl)EvalOut)as OutRoom.
destruct(YeOk input ctxt initial k site caller Decls Visit Mark)as(_&StatePtr&PadPtr&AlignState&AlignPad&StateRoom&PadRoom).
pose proof(proj1(forallb_forall _ _)signature_keccak_keys r Batch)as Keeps.
apply andb_true_iff in Keeps as(KeepState&KeepPad).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(ClosedState&ClosedPad).
pose proof(proj2(Yai _ _ ClosedState _ en _ _ Code KeepState Path))as StateAt.
pose proof(proj2(Yai _ _ ClosedPad _ en _ _ Code KeepPad Path))as PadAt.
change(FLOOKUP(globals s)(strlit "keccak_st")=FLOOKUP(globals caller)(strlit "keccak_st"))in StateAt.
change(FLOOKUP(globals s)(strlit "keccak_pad")=FLOOKUP(globals caller)(strlit "keccak_pad"))in PadAt.
rewrite StatePtr in StateAt;rewrite PadPtr in PadAt.
assert(Front:w2n YG<=scratchStart)by(vm_compute;discriminate).
assert(Fits:Yy6 frame Yc1 Yc0 out).
{ repeat split;intros a Cell[Hit _];specialize(Above a Cell);lia. }
exact(YbJB(set_locals als(dec_clock s))t Yc1 Yc0 out 64 ret SiteCode StateAt PadAt Out Len ltac:(vm_compute;reflexivity)AlignState AlignPad ltac:(lia)ltac:(lia)ltac:(lia)Return frame Fits Own).
Qed.
End QbBW.
Module QbBX.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCy Qf2 QAy Qko QLR QrX Qvk QEW QKG QLd Qys Qao QbBW QyK Qcf Qav QY QdK QG QJ Qaq Qaf QN QT QaP Qp8 QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition division_callers f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes:forallb(YaF byte_store division_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition signature_helper f:=YzJ f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked:forallb(fun r=>YTS isW1(Qf2.bodyof r)(rootS r)signature_helper)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch2_portable r:In r closed2 ->YpT r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example Yqp:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS].
Local Opaque Yi.
Theorem YfEX input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeR7 ev a ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YeR9 isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydhh isW1 wreq1 spT _ statT scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)Yqp(N.le_refl _)Heap(c2_chk r Batch) (c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydxg r Batch)).
- exact(Ydxi r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isW1(Qf2.bodyof r)en(rootS r)signature_helper b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)signature_helpers_checked r Batch)At Called Summary)as Checked.
unfold signature_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydxj r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YeRA s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YGI s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Yj6 de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qf2.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(YeR8 caller u r args _ ls rt de dv offset dst v ev a Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YZ3.
pose proof(Ydy3 r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store division_callers bd=true).
{ exact(YeP _ _ division_without_bytes _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaU _ _ division_without_bytes bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcN s t(strlit "keccak256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(Yja a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yja a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfEW input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run(Yja a(memory s a))Fits Own).
Qed.
End QbBX.
Module QbBY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QB5 QaN Qam QaD Qcr Qad Qko Qag ProtectedGlobal QtC QN QT QJ Qvw.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YfEY(g:fmap mlstring(panSem.v 64)):Prop:=exists gamma exponents,FLOOKUP g(strlit "bn_gamma")=Some(ValWord gamma) /\ FLOOKUP g(strlit "bn_expw")=Some(ValWord exponents) /\ gamma<>n2w 0/\w2n gamma+384<=scratchStart/\w2n exponents+352<=scratchStart.
Definition YfEZ {F}(s:state 64 F):Prop:=YfEY(globals s).
Definition YfEa:=[strlit "bn_gamma";strlit "bn_expw"].
Definition YfEb:renv:=[(strlit "bn_gamma",384);(strlit "bn_expw",352)].
Local Abbreviation bn_initializer:=(Yh guestFn_bn254_init).
Local Definition YfEc:exp 64:=Cmp NotEqual(Var Global(strlit "bn_gamma")) (Const(n2w 0)).
Local Definition YfEd:prog 64:=If YfEc(panLang.Return(Const(n2w 0)))panLang.Skip.
Local Definition YfEe key left right:prog 64:=Call(Some(Some(Global,key),None))(strlit "alloc")[Panop Mul[Const(n2w left);Const(n2w right)]].
Local Definition YfEf:=YfEe(strlit "bn_gamma")6 64.
Local Definition YfEg:=YfEe(strlit "bn_expw")44 8.
Local Definition YfEh:prog 64:=match bn_initializer with Seq _(Seq _ tail)=>tail|_=>panLang.Skip end.
Local Definition YfEi:=after_stores 12 YfEh.
Local Definition YfEj:prog 64:=match YfEi with Seq _ tail=>tail|_=>panLang.Skip end.
Local Example bn_initializer_shape:bn_initializer=Seq YfEd(Seq YfEf YfEh) /\ YfEi=Seq YfEg YfEj.
Proof. split;reflexivity. Qed.
Local Lemma YfEk {F}(s:state 64 F)gamma:FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->eval s YfEc=Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro Pointer;unfold YfEc;cbn[eval];rewrite Pointer.
change(Some(ValWord((if negb(bool_decide(gamma=n2w 0))then n2w 1 else n2w 0):word 64))=Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1))).
destruct(bool_decide(gamma=n2w 0));reflexivity.
Qed.
Local Lemma YfEl {F}(s:state 64 F)gamma:FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->evaluate(YfEd,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(evaluate_eqn YfEd);cbn[YfEd evaluate_body].
rewrite(YfEk s gamma Pointer).
destruct(bool_decide(gamma=n2w 0))eqn:Test; [apply bool_decide_spec in Test;contradiction|].
cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true.
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];reflexivity.
Qed.
Theorem YfEm {F}(s:state 64 F)gamma:FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->evaluate(bn_initializer,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(proj1 bn_initializer_shape),evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(YfEl s gamma Pointer Nonzero);reflexivity.
Qed.
Local Lemma YfEn {F}(s:state 64 F)key e n:eval s e=Some(ValWord(n2w n)) ->evaluate(Call(Some(Some(Global,key),None))(strlit "alloc")[e],s)=evaluate(Ymg key n,s).
Proof.
intro Exact;unfold Ymg.
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[e])).
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w n)])).
cbn[evaluate_body OPT_MMAP];rewrite Exact;reflexivity.
Qed.
Local Lemma YfEo {F} n p(s t:state 64 F)ret:evaluate(p,s)=(Some(panSem.Return ret),t) ->exists en,globals en=globals s/\code en=code s/\ evaluate(after_stores n p,en)=(Some(panSem.Return ret),t).
Proof.
revert p s;induction n as[|n IH];intros p s Run;[exists s;auto|].
destruct p;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct p1;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct(YcV _ _ _ _ _ _ Run)as(u&Write&Tail).
destruct(IH _ _ Tail)as(en&Globals&Code&Rest).
exists en;split;[rewrite Globals;exact(proj2(Ybm _ _ _ _ Write))|].
split;[rewrite Code;exact(evaluate_code_invariant _ _ _ _ Write)|exact Rest].
Qed.
Theorem YfEp {F}(s t:state 64 F)hp ret:code s=Yi ->FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->sourceBase<=w2n hp<=w2n Yy ->evaluate(bn_initializer,s)=(Some(panSem.Return ret),t) ->YfEZ t.
Proof.
intros Code Zero Heap(Low&High)Run.
rewrite(proj1 bn_initializer_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn YfEd)in Run;cbn[YfEd evaluate_body]in Run.
rewrite(YfEk s(n2w 0)Zero)in Run.
cbn[ValWord]in Run.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run.
rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
destruct(YaE YfEf YfEh s t ret eq_refl Run)as(u&GAllocate&Gamma).
unfold YfEf,YfEe in GAllocate;rewrite(YfEn s(strlit "bn_gamma") (Panop Mul[Const(n2w 6);Const(n2w 64)])384 eq_refl)in GAllocate.
destruct(Ytr s u(strlit "bn_gamma")384 hp Code Heap High ltac:(vm_compute;reflexivity)GAllocate)as(Grow&NextLimit&_&GGlobals).
set(next:=Yab hp(n2w 384))in*.
destruct(YfEo 12 YfEh u t ret Gamma)as(v&Before&CodeBefore&Exp).
change(evaluate(YfEi,v)=(Some(panSem.Return ret),t))in Exp.
rewrite(proj2 bn_initializer_shape)in Exp.
destruct(YaE YfEg YfEj v t ret eq_refl Exp)as(w&EAllocate&End).
unfold YfEg,YfEe in EAllocate;rewrite(YfEn v(strlit "bn_expw") (Panop Mul[Const(n2w 44);Const(n2w 8)])352 eq_refl)in EAllocate.
assert(Cv:code v=Yi).
{ rewrite CodeBefore,(evaluate_code_invariant _ _ _ _ GAllocate);exact Code. }
assert(NextHeap:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next)).
{ rewrite Before,GGlobals,!FLOOKUP_UPDATE;reflexivity. }
destruct(Ytr v w(strlit "bn_expw")352 next Cv NextHeap NextLimit ltac:(vm_compute;reflexivity)EAllocate)as(ExpRoom&ExpLimit&_&ExpGlobals).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ EAllocate);exact Cv).
assert(GammaAfter:FLOOKUP(globals t)(strlit "bn_gamma")=FLOOKUP(globals w)(strlit "bn_gamma")).
{ exact(Yap _ _(Yb2h _) (YfEj,w)Cw ltac:(vm_compute;reflexivity)_ _ End). }
assert(ExpAfter:FLOOKUP(globals t)(strlit "bn_expw")=FLOOKUP(globals w)(strlit "bn_expw")).
{ exact(Yap _ _(Yb2h _) (YfEj,w)Cw ltac:(vm_compute;reflexivity)_ _ End). }
exists hp,next;split.
- rewrite GammaAfter,ExpGlobals,Before,GGlobals,!FLOOKUP_UPDATE;reflexivity.
- split;[rewrite ExpAfter,ExpGlobals,!FLOOKUP_UPDATE;reflexivity|].
change(w2n Yy)with scratchStart in*.
split.
+intro Empty;rewrite Empty in Low.
exact(Low eq_refl).
+exact(conj(N.le_trans _ _ _ Grow NextLimit)(N.le_trans _ _ _ ExpRoom ExpLimit)).
Qed.
Lemma YfEq {F}(s:state 64 F)p t:YfEZ s ->child_run bn_initializer s p t ->YbLb YfEa p/\YfEZ t.
Proof.
intros Live Step;pose proof Live as(gamma&exponents&G&E&NZ&B&C).
rewrite(proj1 bn_initializer_shape)in Step;inversion Step;subst.
- split;[|exact Live].
intros key Member;reflexivity.
- match goal with Run:evaluate(YfEd,s)=(None,_)|-_=>rewrite(YfEl s gamma G NZ)in Run;discriminate Run end.
Qed.
End QbBY.
Module QbBZ.
Import Base.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qag Qvw QbA QJ Qaf QN SiteTracker.
Open Scope N_scope.
Section GuardedGlobals.
Context {F:Type} (keys:list mlstring) (valid:fmap mlstring(panSem.v 64) ->Prop).
Hypothesis agrees:forall g h, (forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Variable guarded:prog 64 ->Prop.
Hypothesis Yb97:forall p(s:state 64 F),guarded p ->YZO valid 0 p s.
Hypothesis guarded_child:forall p(s:state 64 F)q u,guarded p ->valid(globals s) ->child_run p s q u ->YbLb keys q/\ valid(globals u).
Hypothesis checked_entry:forall(s:state 64 F)f args body ls rt,code s=Yi ->QJ.entry_call s f args body ls rt ->guarded body \/YbLb keys body.
Local Definition screened p:=guarded p \/YbLb keys p.
Local Opaque evaluate Yi.
Local Lemma YfEr p(s:state 64 F)q u:YbLb keys p ->lchild p s q u ->YbLb keys q.
Proof.
intros Checked Step key Member.
specialize(Checked key Member).
destruct Step;try exact Checked;cbn[keeps_key]in Checked.
all:try(apply Bool.andb_true_iff in Checked as[A B];try assumption).
- destruct(negb _);assumption.
- apply Bool.andb_true_iff in B;tauto.
Qed.
Local Lemma checked_child p(s:state 64 F)q u:code s=Yi ->YbLb keys p ->child_run p s q u ->screened q.
Proof.
intros Code Check Step.
destruct(YdMv p s q u Step)as[Local|(f&args&ls&rt&_&Entry& ->)].
- right;exact(YfEr p s q u Check Local).
- exact(checked_entry s f args q ls rt Code Entry).
Qed.
Local Lemma YfEs(x:prog 64*state 64 F) :code(snd x)=Yi ->screened(fst x) ->YZO valid 0(fst x) (snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros Code[Guard|Check];[exact(Yb97 p s Guard)|].
refine(YbLg keys valid agrees 0 p s Code Check _).
intros q u Step.
assert(Cu:code u=Yi).
{ exact(YJ p s Code q u(reached_child _ _ _ _ _ _(reached_root p s)Step)). }
exact(IH(q,u)(YOf _ _ _ _ Step)Cu(checked_child p s q u Code Check Step)).
Qed.
Theorem YfEt root(start:state 64 F) :code start=Yi ->YbLb keys root ->valid(globals start) ->forall p s,reached root start p s ->valid(globals s).
Proof.
intros Code Check First p s Route.
assert(Each:screened p/\ valid(globals s)).
{ induction Route as[|a en b out Route[Safe Live]Step].
- exact(conj(or_intror Check)First).
- destruct Safe as[Guard|Safe].
+destruct(guarded_child a en b out Guard Live Step)as[CheckB LiveB].
exact(conj(or_intror CheckB)LiveB).
+assert(Ce:code en=Yi)by exact(YJ _ _ Code _ _ Route).
split;[exact(checked_child a en b out Ce Safe Step)|].
assert(Post:forall q u,child_run a en q u ->YZO valid 0 q u).
{ intros q u Edge.
pose proof(YJ _ _ Code _ _(reached_child _ _ _ _ _ _ Route Edge))as Cu.
exact(YfEs(q,u)Cu(checked_child a en q u Ce Safe Edge)). }
destruct Step;try exact Live.
*exact(Post _ _(seq_left_run _ _ _)_ _ H Logic.I(N.le_0_l _)Live).
*exact(Post _ _(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I) (N.le_0_l _)Live).
*exact(Post _ _(called_run _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)Live).
*exact(Post _ _(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)Live). }
exact(proj2 Each).
Qed.
End GuardedGlobals.
End QbBZ.
Module QbBa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbBY QbBZ Qvw Qag Qr0 QN QT QJ QuP QrX QlG Qx6 QlJ Qbr Qar QQ Qbp QcT Qt1 QaA Qak Qaw QG Qah QY Qko.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation init_body:= (Yh guestFn_bn254_init).
Local Definition YfEu:=strlit "bn254_init".
Local Definition YfEv p:=keeps_key(strlit "bn_gamma") (fun _=>true)p&&keeps_key(strlit "bn_expw") (fun _=>true)p.
Local Definition YfEw(e:funname*(list(varname*shape)*(prog 64*shape))) :=bool_decide(fst e=YfEu) ||YfEv(fst(snd(snd e))).
Local Example bn_entries_checked:forallb YfEw(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example bn_init_decl:FLOOKUP Yi YfEu=Some([],(init_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma YfEx p:YfEv p=true ->YbLb YfEa p.
Proof.
unfold YfEv,YfEa;rewrite andb_true_iff;intros[A B]k[<-|[<-|[]]];assumption.
Qed.
Local Lemma YfEy {F}(s:state 64 F)f args body ls rt:code s=Yi ->QJ.entry_call s f args body ls rt ->body=init_body \/YbLb YfEa body.
Proof.
intros Code(vs&Args&Lookup&Tick).
destruct(bool_decide(f=YfEu))eqn:IsInit.
- left;apply bool_decide_spec in IsInit;subst f.
exact(Yak _ _ _ _ _ _ _ _ _ Code bn_init_decl Lookup).
- right;unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[params[pc result_shape]]|]eqn:Decl;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)bn_entries_checked _(Qr0.guest_table_in _ _ Decl))as Check.
unfold YfEw in Check;cbn[fst snd]in Check;rewrite IsInit in Check.
exact(YfEx _ Check).
Qed.
Local Lemma YfEz g h: (forall k,In k YfEa ->FLOOKUP h k=FLOOKUP g k) ->YfEY g ->YfEY h.
Proof.
intros Same(gamma&exponents&G&E&NZ&B&C).
exists gamma,exponents;rewrite(Same(strlit "bn_gamma")),(Same(strlit "bn_expw"))by(cbn[YfEa In];auto).
exact(conj G(conj E(conj NZ(conj B C)))).
Qed.
Lemma YfF0 {F}(s:state 64 F):YfEZ s ->evaluate(init_body,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros(gamma&exponents&G&E&NZ&B&C).
exact(YfEm s gamma G NZ).
Qed.
Theorem YfF1 {F} p(s:state 64 F):code s=Yi ->YfEv p=true ->YfEZ s ->forall q t,reached p s q t ->YfEZ t.
Proof.
intros Code Check First.
refine(YfEt YfEa YfEY YfEz(fun body=>body=init_body)_ _ YfEy p s Code(YfEx _ Check)First).
- intros body en ->r out Run _ _ Live.
rewrite(YfF0 en Live)in Run;injection Run as<- <-;exact Live.
- intros body en q out ->Live Step;exact(YfEq en q out Live Step).
Qed.
Local Definition YfF2:=fst(split_sequence 7 Yqc).
Local Definition YfF3:=fst(split_sequence 6 YoO).
Local Definition YfF4:prog 64:=panLang.Call(Some(None,None))YfEu[].
Local Definition YfF5:=snd(split_sequence 8 Yqc).
Local Definition YfF6 f:=YRE f&&negb(bool_decide(f=YfEu)).
Local Example bn_cold_closed:forallb(Qag.entry_ok(strlit "bn_gamma")YfF6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example bn_startup_checked:init_spine YNR YRE 8 Yqc=true/\ arena_check YAd YfF3=true/\ keeps_key(strlit "bn_gamma")YfF6 YfF2=true/\ YfEv YfF5=true/\ declared_literal(strlit "bn_gamma")(n2w 0)false guestAst=true.
Proof.
vm_compute;repeat split;reflexivity.
Qed.
Local Opaque YfF2 YfF3 YfF5.
Local Lemma YfF7 {F} a b(s t:state 64 F):evaluate(Seq a b,s)=(None,t) ->exists en,evaluate(a,s)=(None,en) /\evaluate(b,en)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(a,s))as[[flow|]en]eqn:A;[discriminate|].
intro B;exists en;exact(conj eq_refl B).
Qed.
Local Transparent YfF2 YfF3.
Local Lemma YfF8 {F}(s t:state 64 F):mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->evaluate(fst(split_sequence 8 Yqc),s)=(None,t) ->YfEZ t.
Proof.
intros Map Base Zero Boot.
pose proof(Ya0i 7(fst(split_sequence 8 Yqc))s)as Split.
change(evaluate(fst(split_sequence 8 Yqc),s)=evaluate(Seq YfF2(Seq YfF4 panLang.Skip),s))in Split.
rewrite Split in Boot.
destruct(YfF7 _ _ _ _ Boot)as(en&Prefix&Rest).
destruct(YfF7 _ _ _ _ Rest)as(done&Init&End).
rewrite(evaluate_eqn panLang.Skip)in End;injection End as<-.
pose proof(YI _ _ _ _ Prefix Map)as At.
destruct bn_startup_checked as(_&ArenaCheck&KeepGamma&_&_).
assert(Gamma:FLOOKUP(globals en)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ rewrite(Yap _ _ bn_cold_closed(YfF2,s) (proj1 Map)KeepGamma _ _ Prefix).
exact Zero. }
assert(Arenas:YZ en).
{ change(evaluate(Seq YgB YfF3,s)=(None,en))in Prefix.
destruct(YfF7 _ _ _ _ Prefix)as(mid&Mem&Tail).
exact(Yv0 YAd YJO _ ArenaCheck mid en None(YI _ _ _ _ Mem Map)(Yy4 s mid Map Base Mem)Tail Logic.I). }
destruct Arenas as(hp&fp&sp& (Heap&_&_) & (Low&High&_)).
destruct(YbM _ _ _ _ _ Init Logic.I)as(vs&body&ls&sh&value&out&Args&Lookup&Return&_& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 At)bn_init_decl Lookup)as ->.
exact(YfEp(set_locals ls(dec_clock en))out hp value(proj1 At)Gamma Heap(conj Low High)Return).
Qed.
Local Transparent Yi YfF5.
Theorem YfF9 input ctxt initial k site caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YNR site=true ->forall p t,reached site caller p t ->YfEZ t.
Proof.
intros Decls Visit Mark p t Tail.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ Decls).
destruct bn_startup_checked as(Spine&_&_&Safe&CheckZero).
assert(Zero:FLOOKUP(globals start)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ exact(YbfA(strlit "bn_gamma")(n2w 0)guestAst _ initial false(fun Bad=>False_rect _(Bool.diff_false_true Bad))Decls CheckZero). }
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body&used&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Lookup&Tick);unfold lookup_code in Lookup;rewrite(proj1 Map),entry_declaration in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup]end.
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in*end.
destruct(YbdV YNR YRE 8 Yqc main site caller(proj1 portable_precompiles_after_startup)(proj1 Map)Spine Mark Within)as(ready&Boot&At).
change(reached YfF5 ready site caller)in At.
pose proof(YfF8 main ready Map Base Zero Boot)as Rooms.
pose proof(YI _ _ _ _ Boot(Map:mapped main))as Ready.
exact(YfF1 YfF5 ready(proj1 Ready)Safe Rooms p t(reached_trans _ _ _ _ _ _ At Tail)).
Qed.
Lemma bn_workspace_okG {F}(s:state 64 F):YfEZ s ->okG scratchStart YfEb s.
Proof.
intros(gamma&exponents&G&E&NZ&B&C)key size ptr Member Bind.
cbn[YfEb In]in Member;destruct Member as[Eq|[Eq|[]]];injection Eq as<- <-.
- rewrite G in Bind;injection Bind as<-;exact B.
- rewrite E in Bind;injection Bind as<-;exact C.
Qed.
End QbBa.
Module QbBb.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QbBY QbBa Q8p QLR QrX Qvk Qko Qf2 QG QJ Qaq QN QT QY QQ Qae Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma batch5_portable r:In r closed5 ->YpT r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example batch5_keeps_statics:forallb(fun r=>root_keeps(Qf2.bodyof r))closed5=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfFA input ctxt initial k site caller r args ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->let en:=set_locals ls(dec_clock caller)in mapped en/\ (forall y sh args0 tail s,reached(Qf2.bodyof r)en(DecCall y sh(strlit "alloc")args0 tail)s ->exists hp,Yn s hp/\w2n hp<=scratchStart) /\ (forall p s,reached(Qf2.bodyof r)en p s ->YfEZ s/\okG scratchStart statB s).
Proof.
intros Decls Visit Batch Here Entry en.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:YNR site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
refine(conj Map(conj Heap _)).
intros p s Route.
assert(FromCaller:reached site caller p s).
{ eapply reached_trans;[|exact Route].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
pose proof(YfF9 input ctxt initial k site caller Decls Visit Mark p s FromCaller)as Bn.
split;[exact Bn|].
pose proof(okG_reached scratchStart(Qf2.bodyof r)en(proj1 Map) (proj1(forallb_forall _ _)batch5_keeps_statics r Batch)Room p s Route)as Static.
pose proof(bn_workspace_okG s Bn)as Pairing.
change(okG scratchStart(statT++YfEb)s).
intros key span base Member Value;apply in_app_or in Member as[InStatic|InPairing].
- exact(Static key span base InStatic Value).
- exact(Pairing key span base InPairing Value).
Qed.
Theorem YfFB input ctxt initial k site caller p s args body ls rt r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YNR site=true ->reached site caller p s ->YN p(strlit "bn254_init")args ->code s=Yi ->QJ.entry_call s(strlit "bn254_init")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->memory t=memory s.
Proof.
intros Decls Visit Mark At Here Code Entry Run.
pose proof(reached_child _ _ _ _ _ _ At(call_child p s _ args body ls rt Here Entry))as Entered.
pose proof(YfF9 input ctxt initial k site caller Decls Visit Mark body(set_locals ls(dec_clock s))Entered)as Warm.
pose proof(Qcf.entry_body s _ args body ls rt Code Entry)as ->.
change(evaluate(Yh guestFn_bn254_init,set_locals ls(dec_clock s))=(r,t))in Run.
rewrite(YfF0 _ Warm)in Run;injection Run as<- <-;reflexivity.
Qed.
End QbBb.
Module Q93.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Q8p Qf2 Qym Qko QGS QbBb QrX QEW QJy QKG QLd QqD Qys Qao QG QJ Qaq Qaf QN QT QY QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition pairing_helper f:=YzJ f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked:forallb(fun r=>YTS isWB(Qf2.bodyof r)nSB pairing_helper)closed5=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch5_portable r:In r closed5 ->YpT r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Yqp:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.
Local Lemma entered_equivalent_operands {F}(s:state 64 F)f args body ls rt rewrite_arg:QJ.entry_call s f args body ls rt -> (forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.
Definition inverse_summary {F}(s:state 64 F)args body ls rt a:Prop:=code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->Ypf a s body ls.
Theorem YfFC input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeR7 ev a ->let en:=set_locals ls(dec_clock caller)in(forall p s actual body als art,reached(Qf2.bodyof r)en p s ->YN p(strlit "fq12_inv")actual ->inverse_summary s actual body als art a) ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:YNR site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfFA input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qf2.bodyof r)en p s ->okG scratchStart statB s)by(intros p s At;exact(proj2(Statics p s At))).
refine(YeR9 isWB caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)Yqp(N.le_refl _)Heap(YfEO r Batch)Room(okH5 _ _)(sok5 _)(YfEP)).
- exact(YfEQ r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isWB(Qf2.bodyof r)en nSB pairing_helper b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)pairing_helpers_checked r Batch)At Called Summary)as Checked.
unfold pairing_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfER r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)), (Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)), (Ordinary(strlit "sha256")ltac:(cbn[map In];auto)), (Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YeRA s f _ bd als art ev a rs Cs Standard(entered_equivalent_operands s _ _ _ _ _ _ Enter Same)Current Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfFB input ctxt initial k site caller p s actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfER r scratchStart en Batch(proj1 Map)Yqp(N.le_refl _)Heap Room b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydv s(strlit "fq12_inv")[dst;src]bd als art _ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Q93.
Module QbBc.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa6S QGg QU QN QT Qa3X Qa2b Qd5.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfFD {F}(s:state 64 F)key:Prop:=exists base,Ya s key base/\Yb3L base.
Theorem YfFE {F}(s t:state 64 F)dst shift degree ret a:code s=Yi ->Ya s(strlit "a")dst ->Ya s(strlit "s")(n2w shift) ->Ya s(strlit "db")(n2w degree) ->shift+degree<13 ->w2n dst+416<=scratchStart ->scratchStart<=w2n a ->evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Code A S D Fits Room Above Run.
refine(Yaiz s t dst shift degree ret a Code A S D Fits _ Run).
intros i Index;unfold YaUM;intros j Lane Eq.
apply(f_equal w2n)in Eq.
rewrite YwQ in Eq by(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia).
lia.
Qed.
Import Qa3b Qa3W QaZ QaO Qh4 Qbc QcZ Qbb QaB.
Local Ltac array_name:=cbn[YSo map In];auto 8.
Theorem YfFF {F}(s t:state 64 F):code s=Yi -> (forall key,In key YSo ->YfFD s key) ->evaluate(YajJ,s)=(None,t) ->forall key,In key YSo ->YfFD t key.
Proof.
intros Code Rooms Run.
destruct(Rooms(strlit "r0")ltac:(array_name))as(a&R0&A).
destruct(Rooms(strlit "r1")ltac:(array_name))as(b&R1&B).
destruct(Rooms(strlit "s0")ltac:(array_name))as(x&S0&X).
destruct(Rooms(strlit "s1")ltac:(array_name))as(y&S1&Y).
destruct(Rooms(strlit "tmp")ltac:(array_name))as(tmp&Tmp&T).
destruct(Rooms(strlit "q")ltac:(array_name))as(q&Q&Qroom).
assert(Narrow:w2n tmp+416<dimword 64).
{ destruct T as(_&Bound&_);unfold scratchStart in Bound.
change(dimword 64)with 18446744073709551616;lia. }
destruct(YajN s t a b x y tmp Code R0 R1 S0 S1 Tmp Narrow Run)as(R0' &R1' &S0' &S1' &Tmp' &_).
assert(Q':Ya t(strlit "q")q).
{ unfold Ya;rewrite(Ybf(strlit "q")YajJ eq_refl _ _ _ Run Logic.I).
exact Q. }
cbn[YSo map In];intros key InArray.
destruct InArray as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exists b;exact(conj R0' B).
- exists a;exact(conj R1' A).
- exists y;exact(conj S0' Y).
- exists tmp;exact(conj S1' T).
- exists q;exact(conj Q' Qroom).
- exists x;exact(conj Tmp' X).
Qed.
Theorem YfFG {F}(s t:state 64 F)tmp a:code s=Yi ->Ya s(strlit "tmp")tmp ->w2n tmp+416<=scratchStart ->scratchStart<=w2n a ->evaluate(YajJ,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Code Tmp Room Above Run.
destruct(Ya2 _ _ _ _ Run)as(v&Copy&Decl).
destruct(YdW _ _ _ _ _ _ Decl)as(j&z& [= <-] &Tail& ->).
set(entry:=set_var(strlit "j")(ValWord(n2w 0))v)in Tail.
destruct(Ya2 _ _ _ _ Tail)as(u&Loop&Swap).
destruct(Qh4.copy_call_range s v(Var Local(strlit "tmp"))(Var Local(strlit "s0"))(Const(n2w 416))tmp 416 Code Tmp eq_refl ltac:(vm_compute;reflexivity)ltac:(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia)Copy)as(Locals&Copied).
assert(TmpStart:Ya entry(strlit "tmp")tmp).
{ unfold entry,Ya;cbn[set_var upd_locals set_locals locals].
rewrite FLOOKUP_UPDATE,Locals;exact Tmp. }
assert(Cv:code v=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Code). }
assert(Cu:code u=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)Cv). }
pose proof(YdD _(@YhH F)Yair eq_refl u z None Cu Swap)as Clean.
pose proof(f_equal fst Clean)as Memory;change(memory z=memory u)in Memory.
change(memory z a=memory s a);rewrite Memory.
assert(Apart:forall i,i<13 ->YaUM tmp a i).
{ intros i Index j Lane Eq;apply(f_equal w2n)in Eq.
rewrite YwQ in Eq by(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia).
lia. }
rewrite(Yaj6 entry u tmp a Cv TmpStart Apart Loop).
exact(Copied a(or_intror(N.le_trans _ _ _ Room Above))).
Qed.
End QbBc.
Module QbBd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qa6S Qt1 Qko QAy QU QT QN Qcf QbBc Qys QKG QfI QqD QFT QJ QpC SiteEm Qp8 QbA.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfFH:=fst(split_sequence 9 Yb3S).
Definition YfFI:=match snd(split_sequence 9 Yb3S)with Seq p _=>p|_=>panLang.Skip end.
Definition YfFJ:=match snd(split_sequence 9 Yb3S)with Seq _ p=>p|_=>panLang.Skip end.
Lemma YfFK {F}(s:state 64 F):evaluate(Yb3S,s)=evaluate(Seq YfFH(Seq YfFI YfFJ),s).
Proof. exact(Ya0i 9 Yb3S s). Qed.
Local Definition YfFL:renv:=(strlit "d",384)::map(fun x=>(x,416))YSo.
Local Definition summarized(_:funname):bool:=true.
Local Definition ordinary(_:funname):bool:=false.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition YfFM f args:=if arithmetic_function 20 f then Some[]else wreq1 f args.
Local Definition YfFN f:bool:=arithmetic_function 20 f||memb f(map strlit["memzero";"memcpy";"heap_release"]).
Local Definition YfFO f:=negb(bool_decide(f=strlit "alloc")).
Local Definition YfFP p:bool:=match p with Store dst _=>match Yj6 dst with Some _=>false|None=>true end|_=>true end.
Local Definition YfFQ p:bool:=chk summarized YfFM no_span ordinary[] []YfFL[]p&&forallb YfFN(Qcf.callees p) &&forallb YfFO(Qcf.callees p) &&forallb(fun q=>YeQb q&&YfFP q)(Qcf.subs p) &&Yqn p.
Local Example inverse_prefix_checked:YfFQ YfFH=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_post_checked:YfFQ YfFJ=true.
Proof. vm_compute;reflexivity. Qed.
Import SiteTracker QJy.
Local Opaque Yi YfFH YfFJ.
Local Lemma YfFR {F}(s:state 64 F)out: (forall key,In key YSo ->YfFD s key) ->Ya s(strlit "d")out ->w2n out+384<=scratchStart ->okH scratchStart YfFL s.
Proof.
intros Rooms D Output key size ptr[Item|Item]Read.
- injection Item as<- <-;unfold Ya in D;rewrite D in Read;injection Read as<-;exact Output.
- apply in_map_iff in Item as(name&Eq&Member).
injection Eq as<- <-.
destruct(Rooms name Member)as(base&Has&_&Fits&_).
unfold Ya in Has;rewrite Has in Read;injection Read as<-;exact Fits.
Qed.
Local Example Yqp:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YfFS {F} root(start:state 64 F)a:code start=Yi ->YfFQ root=true ->okH scratchStart YfFL start ->scratchStart<=w2n a ->YeQc a root start.
Proof.
intros Code Check Input Above.
unfold YfFQ in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((Body&Calls) &NoAlloc) &Sites) &Writes).
assert(Hd:scratchStart<dimword 64)by(pose proof Yqp;lia).
assert(Alloc:forall y sh args tail s,lreach root start(DecCall y sh(strlit "alloc")args tail)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tail s At.
pose proof(YKG root(DecCall y sh(strlit "alloc")args tail) (strlit "alloc")args(lreach_sub _ _ _ _ At)(conj eq_refl eq_refl))as Has.
pose proof(proj1(forallb_forall _ _)NoAlloc _ Has)as Bad;discriminate Bad. }
assert(Globals:forall p s,lreach root start p s ->okG scratchStart[]s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Shape:sok[]start)by(intros key shape Eq;discriminate Eq).
assert(ReachedCheck:forall p s,lreach root start p s ->exists se env ix,chk summarized YfFM no_span ordinary[]se env ix p=true/\ okH scratchStart env s/\okIx ix s/\sok se s).
{ intros p s At.
exact(YdhU summarized YfFM no_span ordinary[]scratchStart root start Code Hd(N.le_refl _)Alloc Globals[]YfFL[]p s Body Input(okIx_nil start)Shape At). }
assert(Run:forall x:prog 64*state 64 F,lreach root start(fst x)(snd x) ->YeQc a(fst x)(snd x)).
{ induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intro At.
assert(Cs:code s=Yi)by exact(Ydb root start p s Code At).
pose proof(lreach_sub _ _ _ _ At)as Member.
pose proof(proj1(forallb_forall _ _)Sites p Member)as CheckedSite.
apply andb_true_iff in CheckedSite as(Handlers&Ordinary).
destruct(ReachedCheck p s At)as(se&env&ix&Valid&Room&Indices&Shapes).
refine(YeQd a p s(Y4r _ _ _ _ Code Writes(Yaa _ _ _ _ At))Handlers _ _ _).
- destruct p;try exact Logic.I.
+intros dst v Address Value.
cbn[YfFP]in Ordinary;destruct(Yj6 e)as[offset|]eqn:Place;[discriminate Ordinary|].
apply YZ3.
exact(N.le_trans _ _ _(YdhV summarized YfFM no_span ordinary[]scratchStart se env ix e e0 s dst v Hd Valid Place Room Indices(Globals _ _ At)Shapes Address Value)Above).
+intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(YdhW summarized YfFM no_span ordinary[]scratchStart se env ix e e0 s dst Hd Valid Room Indices(Globals _ _ At)Address);lia.
- intros q t Step.
exact(IH(q,t)(YOf _ _ _ _(Ytz _ _ _ _ Step)) (lrs _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
pose proof(proj1(forallb_forall _ _)Calls f(YKG _ _ _ _ Member Here))as Known.
unfold YfFN in Known;destruct(arithmetic_function 20 f)eqn:Arithmetic.
+intros r t Eval _.
destruct Entry as(vs&Args&Lookup&Tick);rewrite Cs in Lookup.
pose proof(@YtZ F 20 f Arithmetic vs body ls rt Lookup(set_locals ls(dec_clock s))t r Cs Eval)as Same.
exact(f_equal(fun x=>fst x a)Same).
+change(memb f(map strlit["memzero";"memcpy";"heap_release"])=true)in Known;apply Yso in Known.
destruct(YdhY summarized YfFM no_span ordinary[]scratchStart env ix f args s Hd(YdhX summarized YfFM no_span ordinary[]se env ix p f args Valid Here)eq_refl Room Indices(Globals _ _ At))as(rs&Need&Fits).
unfold YfFM in Need;rewrite Arithmetic in Need.
destruct Known as[<-|[<-|[<-|[]]]].
*apply(YGI s _ args body ls rt a Cs Entry).
exact(YdiV s args body ls rt scratchStart rs Cs Entry Need Fits Yqp a Above).
*apply(YGI s _ args body ls rt a Cs Entry).
exact(YdiW s args body ls rt scratchStart rs Cs Entry Need Fits Yqp a Above).
*intros r t Eval _.
exact(YeQv s t(strlit "heap_release")args body ls rt r Cs eq_refl Entry Eval a). }
exact(Run(root,start)(lr0 _ _)).
Qed.
Theorem YfFT {F} p(s:state 64 F)out a:p=YfFH \/p=YfFJ ->code s=Yi -> (forall key,In key YSo ->YfFD s key) ->Ya s(strlit "d")out ->w2n out+384<=scratchStart ->scratchStart<=w2n a ->YeQc a p s.
Proof.
intros Phase Code Rooms D Out Above.
assert(Check:YfFQ p=true).
{ destruct Phase as[->| ->];[exact inverse_prefix_checked|exact inverse_post_checked]. }
exact(YfFS p s a Code Check(YfFR s out Rooms D Out)Above).
Qed.
End QbBd.
Module QbBe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import QPf Qa2v QPe QaB QaZ Qft Qa21 QfI QvT QaN QU QT QN Qd5 QbBc Qa6S QGg QQ QaO QPd Qa2b QcG Qa6 Qa3a.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YfFU {F} name sh f es p(s t:state 64 F)r:resumes r ->evaluate(DecCall name sh f es p,s)=(r,t) ->exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=sh/\ evaluate(p,set_var name val(set_locals(locals s)z))=(r,u) /\ t=YcU s u name.
Proof.
intro Flow;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|intros[= <- _];contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|intros[= <- _];contradiction].
destruct(clock s=?0);[intros[= <- _];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[res|]z]eqn:B;[destruct res|];try solve[intros[= <- _];contradiction].
destruct(_&&_)%bool eqn:Typed;[|intros[= <- _];contradiction].
apply andb_true_iff in Typed as[Value Result];apply bool_decide_spec in Value.
destruct(evaluate(p,_))as[outcome u]eqn:U.
intros[= <- <-];exists vs,b,ls,rt,v,z,u;auto 8.
Qed.
Local Lemma YfFV v:shape_of v=Yht ->exists n,number v n.
Proof.
destruct v as[w|xs|nm xs];try discriminate.
destruct xs as[|a[|b[|c[|d[|q tl]]]]];try discriminate.
intros Eq;change(Comb(map shape_of[a;b;c;d])=Yht)in Eq.
injection Eq as A B C D.
destruct a,b,c,d;try discriminate.
destruct w,w0,w1,w2;eexists;do 4 eexists;split;reflexivity.
Qed.
Local Lemma YfFW {F}(s t:state 64 F)q d n cf x a:Ya s(strlit "q")q ->Ya s(strlit "d0")(n2w d) ->Ya s(strlit "d1")(n2w n) ->n<=d<13 ->FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf x ->w2n q+416<=scratchStart ->scratchStart<=w2n a ->evaluate(Store YaVV(Var Local(strlit "cf")),s)=(None,t) ->memory t a=memory s a.
Proof.
intros Q D Nn Bound V(w0&w1&w2&w3& -> &Num)Room Above StoreRun.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s YaVV=Some(ValWord(q+n2w(32*(d-n)))%w)).
{ cbn[YaVV YaVU eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(q+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(q+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
rewrite(YaSt s t YaVV(Var Local(strlit "cf"))q(32*(d-n))w0 w1 w2 w3 At V StoreRun a).
assert(Apart:YaUM q a(d-n)).
{ intros j J Eq;apply(f_equal w2n)in Eq.
rewrite YwQ in Eq by(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia).
lia. }
cbn[limb_writes written_value].
assert(A0:=Apart 0 ltac:(lia));rewrite N.add_0_r in A0.
assert(A1:=Apart 1 ltac:(lia));assert(A2:=Apart 2 ltac:(lia));assert(A3:=Apart 3 ltac:(lia)).
change(8*1)with 8 in A1;change(8*2)with 16 in A2;change(8*3)with 24 in A3.
repeat rewrite<-N.add_assoc.
repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end.
reflexivity.
Qed.
Local Lemma YfFX {F}(s t:state 64 F)base:code s=Yi ->Ya s(strlit "r0")base ->YzM s base ->evaluate(YaVM(strlit "r0"),s)=(None,t) ->exists fuel,YaX7 t base fuel.
Proof.
intros Code Base Access Run.
destruct(YaVO s t _ base Code Base Access Run)as(v&Locals&Mem&Known).
assert(Val:FLOOKUP(locals t)(strlit "d0")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Known as[(-> &_)|(d&D& -> &_&Above)].
- exists 0;left;auto.
- exists(d+1);right;exists d;repeat split;try assumption.
unfold YXQ,Yuv in*;rewrite Mem;exact Above.
Qed.
Theorem YfFY {F}(s t:state 64 F)dst src qb d n a:mapped s ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "q")qb ->Ya s(strlit "d0")(n2w d) ->Ya s(strlit "d1")(n2w n) ->n<=d<13 ->Yb3L dst ->w2n qb+416<=scratchStart ->scratchStart<=w2n a ->evaluate(division_iteration,s)=(None,t) ->memory t a=memory s a/\exists fuel,YaX7 t dst fuel.
Proof.
intros Map R0 R1 Q D0 D1 Degree Room Qroom Above Run.
pose proof(proj1 Map)as Code.
destruct(YdW _ _ _ _ _ _ Run)as(top&lead&_&Bind& ->).
set(st:=set_var(strlit "top")top s)in*.
destruct(YfFU _ _ _ _ _ _ _ None Logic.I Bind)as(vs&body&ls&rt&cf&z&finish&Args&Lookup&Mul&Shape&Tail& ->).
destruct(YfFV cf Shape)as(x&Number).
assert(MulMemory:memory z=memory s).
{ change(code st)with(code s)in Lookup;rewrite Code in Lookup.
exact(f_equal fst((proj1(@YaSw F))_ _ _ _ Lookup(set_locals ls(dec_clock st))z _ Code Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in*.
destruct(Ya2 _ _ _ _ Tail)as(mid&StoreRun&Rest).
assert(Locals:Ya sc(strlit "q")qb/\Ya sc(strlit "d0")(n2w d) /\ Ya sc(strlit "d1")(n2w n) /\FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locals as(Qc&Dc&Nc&Cf).
pose proof(YfFW sc mid qb d n cf x a Qc Dc Nc Degree Cf Number Qroom Above StoreRun)as StoreMemory.
destruct(QaN.Ybm _ _ _ _ StoreRun)as(Lm&_).
assert(Cm:code mid=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)Code)). }
assert(Slots:Ya mid(strlit "r0")dst/\Ya mid(strlit "r1")src/\ Ya mid(strlit "d0")(n2w d) /\Ya mid(strlit "d1")(n2w n) /\ YpA mid(strlit "cf")x).
{ unfold Ya,YpA;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals].
rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(M0&M1&Md&Mn&Mx).
destruct(Ya2 _ _ _ _ Rest)as(u&Reduce&Scan).
destruct(YaVQ mid u dst src d n x Cm M0 M1 Md Mn(proj1 Degree)Mx Reduce)as(en&last&ret&SubArgs&Db&EnMem&Sub&UMem&UL).
destruct SubArgs as(EnCode&EnDst&_&Sh&_).
pose proof(YfFE en last dst(d-n)n ret a EnCode EnDst Sh Db ltac:(lia)(proj1(proj2 Room))Above Sub)as Reduced.
assert(U0:Ya u(strlit "r0")dst)by(unfold Ya;rewrite UL;exact M0).
assert(Um:mapped u).
{ exact(YI _ _ _ _ Reduce(YI _ _ _ _ StoreRun(YI _ _ _ _ Mul Map))). }
pose proof(Yb3M u dst Um Room)as Access.
destruct(YfFX u finish dst(proj1 Um)U0 Access Scan)as(fuel&Index).
destruct(YaVO u finish _ dst(proj1 Um)U0 Access Scan)as(_&_&Scanned&_).
split.
- change(memory finish a=memory s a).
rewrite Scanned,UMem,Reduced,EnMem,StoreMemory.
change(memory z a=memory s a);rewrite MulMemory;reflexivity.
- exists fuel;destruct Index as[Neg|(degree&Cap&Rank&Word&TailZero)].
+left;destruct Neg as(-> &Word);split;[reflexivity|].
apply Ycy;[discriminate|apply Ycy;[discriminate|exact Word]].
+right;exists degree;repeat split;try assumption.
apply Ycy;[discriminate|apply Ycy;[discriminate|exact Word]].
Qed.
Import QpC.
Lemma YfFZ {F} g body P(s t:state 64 F)a: (forall(u v:state 64 F)flag r,P u ->eval u g=Some(ValWord flag) ->flag<>n2w 0 ->evaluate(body,dec_clock u)=(r,v) ->resumes r ->P v/\memory v a=memory u a) ->P s ->evaluate(While g body,s)=(None,t) ->P t/\memory t a=memory s a.
Proof.
intros Step;remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel Start Run;subst fuel;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[flag]|xs|nm xs]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(flag=n2w 0)))eqn:Active;[|injection Run as<-;auto].
apply Bool.negb_true_iff in Active.
assert(Nonzero:flag<>n2w 0).
{ intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(clock s=?0)eqn:Live;[discriminate Run|apply N.eqb_neq in Live].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,dec_clock s))as[[res|]u]eqn:Body;[destruct res|];try discriminate Run.
all:try solve[injection Run as<-;exact(Step s u flag _ Start Guard Nonzero Body Logic.I)].
all:destruct(Step s u flag _ Start Guard Nonzero Body Logic.I)as(Next&Mem).
all:rewrite<-Mem;apply(IH(clock u));try exact eq_refl;try exact Run;try exact Next.
all:pose proof(evaluate_clock _ _ _ _ Body)as Spent;cbn[clock dec_clock set_clock]in Spent;lia.
Qed.
Lemma YfFa {F}(s t:state 64 F): (forall key,In key YSo ->YfFD s key) ->evaluate(While YSE division_iteration,s)=(None,t) ->forall key,In key YSo ->YfFD t key.
Proof.
intros Rooms Run key Member;destruct(Rooms key Member)as(base&Bound&Span).
assert(Check:framed key(While YSE division_iteration)=true).
{ cbn[YSo map In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity. }
exists base;split;[|exact Span].
unfold Ya in*;rewrite(Ybf key _ Check _ _ _ Run Logic.I);exact Bound.
Qed.
Definition YfFb {F}(s:state 64 F):Prop:=Ya s(strlit "d0")(n2w 0-n2w 1)%w \/exists d,d<13/\Ya s(strlit "d0")(n2w d).
Local Lemma YfFc {F}(s:state 64 F)n flag:n<13 ->YfFb s ->Ya s(strlit "d1")(n2w n) ->eval s YSE=Some(ValWord flag) ->flag<>n2w 0 ->exists d,n<=d<13/\Ya s(strlit "d0")(n2w d).
Proof.
intros N[Neg|(d&D&Word)]Nn Guard Nonzero.
- rewrite(YajG s n N Neg Nn)in Guard;injection Guard as Same;subst flag;contradiction.
- rewrite(YajF s d n D N Word Nn)in Guard.
destruct(N.leb_spec n d)as[L|H];[exists d;auto|injection Guard as Same;subst flag;contradiction].
Qed.
Local Lemma YfFd {F}(s:state 64 F)dst fuel:YaX7 s dst fuel ->YfFb s.
Proof. intros[(_&Word)|(d&D&_&Word&_)];[left;exact Word|right;exists d;auto]. Qed.
Theorem YfFe {F}(s t:state 64 F)dst src qb n a:mapped s ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "q")qb ->Ya s(strlit "d1")(n2w n) ->n<13 ->YfFb s ->Yb3L dst ->w2n qb+416<=scratchStart ->scratchStart<=w2n a ->evaluate(While YSE division_iteration,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Map R0 R1 Q D1 N Index Span Room Above Run.
set(P:=fun(u:state 64 F)=>mapped u/\Ya u(strlit "r0")dst/\ Ya u(strlit "r1")src/\Ya u(strlit "q")qb/\ Ya u(strlit "d1")(n2w n) /\YfFb u).
refine(proj2(YfFZ _ _ P s t a _(conj Map(conj R0(conj R1(conj Q(conj D1 Index)))))Run)).
intros u v flag r(M&Dr&Sr&Qr&Nr&I)G Active Body Res.
assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction;exact(False_rect _(YiD division_iteration eq_refl(dec_clock u)v _ Body)). }
subst r.
destruct(YfFc u n flag N I Nr G Active)as(d&Degree&D).
destruct(YfFY(dec_clock u)v dst src qb d n a M Dr Sr Qr D Nr Degree Span Room Above Body)as(Mem& (fuel&New)).
refine(conj(conj(YI _ _ _ _ Body M)_)Mem).
unfold Ya in*;repeat split;try exact(YfFd v dst fuel New);match goal with|-FLOOKUP _ ?key=_=>rewrite(Ybf key division_iteration eq_refl _ _ _ Body Logic.I);assumption end.
Qed.
End QbBe.
Module QbBf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6W Qa6C Qa3d Qa68 Qa6U Qa6V Qa3b QbBe QbBc Qa6S QGg QPf QTL QaO QU QN QT QQ QPe QaB QaZ Qj4 Qft QfI QaCy QO9 QaA.
Import extra.
Open Scope N_scope.
Local Opaque evaluate.
Definition Y76 {F}(s:state 64 F)out:Prop:=Ya s(strlit "d")out/\forall key,In key YSo ->YfFD s key.
Local Definition YfFf key:=key=strlit "d" \/In key YSo.
Local Ltac array_name:=cbn[YSo map In];auto 8.
Local Definition YfFg key:bool:=existsb(fun candidate=>bool_decide(key=candidate))(strlit "d"::YSo).
Local Lemma YfFh key:YfFg key=false ->~YfFf key.
Proof.
intros Absent Member.
assert(Yes:YfFg key=true).
{ unfold YfFg;apply existsb_exists;exists key;split.
- destruct Member as[->|InArray];[left;reflexivity|right;exact InArray].
- apply bool_decide_spec;reflexivity. }
congruence.
Qed.
Local Ltac missing_inverse_key:=apply YfFh;vm_compute;reflexivity.
Local Lemma YfFi {F}(s t:state 64 F)out:Y76 s out -> (forall key,YfFf key ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->Y76 t out.
Proof.
intros(D&Rooms)Same;split.
- unfold Ya in*;rewrite Same by(left;reflexivity);exact D.
- intros key Member;destruct(Rooms key Member)as(base&Word&Room).
exists base;split;[|exact Room];unfold Ya in*;rewrite Same by(right;exact Member);exact Word.
Qed.
Local Lemma YfFj {F}(s u:state 64 F)out key value: ~YfFf key ->Y76 s out ->Y76(set_var key value(set_locals(locals s)u))out.
Proof.
intros Temp Slots;apply(YfFi s _ out Slots);intros k K.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.
Local Lemma YfFk {F}(s t:state 64 F)out key: ~YfFf key ->Y76 t out ->Y76(YcU s t key)out.
Proof.
intros Temp Slots;apply(YfFi t _ out Slots);intros k K.
cbn[YcU set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.
Local Example degree_decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma YfFl {F} key src tail(s t:state 64 F)base r:mapped s ->Ya s src base ->Yb3L base ->resumes r ->evaluate(Yb3n key src tail,s)=(r,t) ->exists v en finish,YaVN s base v/\memory en=memory s/\mapped en/\ locals en=locals s|+ (key,v) /\evaluate(tail,en)=(r,finish) /\t=YcU s finish key/\ (forall out,~YfFf key ->Y76 s out ->Y76 en out).
Proof.
intros Map Ptr Room Flow Run.
destruct(YfFU _ _ _ _ _ _ _ r Flow Run)as(vs&body&ls&rt&val&z&finish&Args&Lookup&Read&_&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
pose proof(proj1 Map)as Code.
unfold lookup_code in Lookup;rewrite Code,degree_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(Yb3M s base Map Room)as Access.
pose proof(YaVK callee z base val Code eq_refl eq_refl Access Read)as Degree.
pose proof(f_equal fst(@YTH F _(YtZ 2) (Yh guestFn_fq_poly_deg)eq_refl callee z _ Code Read))as Mem.
exists val,(set_var key val(set_locals(locals s)z)),finish.
split;[exact Degree|split;[exact Mem|split]].
- exact(YI _ _ _ _ Read Map).
- refine(conj eq_refl(conj Tail(conj eq_refl _))).
intros out Temp Locals;exact(YfFj s z out key val Temp Locals).
Qed.
Local Lemma YfFm {F}(s t:state 64 F)r:evaluate(Yb3p,s)=(r,t) ->r=None/\t=s \/r=Some panSem.Break/\t=s \/~resumes r.
Proof.
unfold Yb3p;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[= <- _];right;right;exact(fun H=>H)].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];intros[= <- <-];auto.
Qed.
Local Lemma YfFn {F}(s t:state 64 F)q a:code s=Yi ->Ya s(strlit "q")q ->Yb3L q ->scratchStart<=w2n a ->evaluate(Yb3h,s)=(None,t) ->locals t=locals s/\memory t a=memory s a.
Proof.
intros Code Q(_&Room&Align)Above Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&body&ls&rt&val&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Q in Args;injection Args as<-.
destruct(Y7s s z 416 q body ls rt val ltac:(vm_compute;reflexivity)eq_refl Code Look Align ltac:(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
split;[reflexivity|apply Mem;right;exact(N.le_trans _ _ _ Room Above)].
Qed.
Local Lemma YfFo {F}(s t:state 64 F)out n a:mapped s ->Y76 s out ->Ya s(strlit "d1")(n2w n) ->n<13 ->YfFb s ->scratchStart<=w2n a ->evaluate(YL5,s)=(None,t) ->Y76 t out/\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Index Above Run.
destruct(Ya2 _ _ _ _ Run)as(u&Div&Rot).
destruct Slots as(D&Rooms).
destruct(Rooms(strlit "r0")ltac:(array_name))as(dst&R0&Dst).
destruct(Rooms(strlit "r1")ltac:(array_name))as(src&R1&Src).
destruct(Rooms(strlit "q")ltac:(array_name))as(q&Q&Qroom).
pose proof(YfFe s u dst src q n a Map R0 R1 Q D1 Cap Index Dst(proj1(proj2 Qroom))Above Div)as Division.
pose proof(YfFa s u Rooms Div)as U.
destruct(U(strlit "tmp")ltac:(array_name))as(tmp&Tmp&TmpRoom).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map))as Cu.
pose proof(YfFG u t tmp a Cu Tmp(proj1(proj2 TmpRoom))Above Rot)as Rotation.
refine(conj(conj _(YfFF u t Cu U Rot))(eq_trans Rotation Division)).
unfold Ya in*.
rewrite(Ybf(strlit "d")YajJ eq_refl _ _ _ Rot Logic.I).
rewrite(Ybf(strlit "d") (While YSE division_iteration)eq_refl _ _ _ Div Logic.I).
exact D.
Qed.
Local Lemma YfFp {F}(s t:state 64 F)out n a:mapped s ->Y76 s out ->Ya s(strlit "d1")(n2w n) ->n<13 ->YfFb s ->scratchStart<=w2n a ->evaluate(Yb3d,s)=(None,t) ->Y76 t out/\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Counter Above Run.
destruct(YdW _ _ _ _ _ _ Run)as(lead&v&_&Bind& ->).
set(with_lead:=set_var(strlit "lead")lead s)in*.
destruct(Yhp _ _ _ _ _ _ _ Bind)as(vs&body&ls&rt&inv&z&finish&_&Lookup&Read&Tail& ->).
pose proof(proj1 Map)as Code.
assert(Decl:FLOOKUP Yi(strlit "fq_inv")=Some([(strlit "a",Yht)],(Yh guestFn_fq_inv,Yht))).
{ vm_compute;reflexivity. }
unfold lookup_code in Lookup;change(code with_lead)with(code s)in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(f_equal fst(@YTH F _(YtZ 9) (Yh guestFn_fq_inv)inverse_data callee z _ Code Read))as Mem.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(MapE:mapped en)by exact(YI _ _ _ _ Read Map).
assert(SlotsE:Y76 en out).
{ refine(YfFj with_lead z out(strlit "linv")inv _ _).
- missing_inverse_key.
- exact(YfFj s s out(strlit "lead")lead ltac:(missing_inverse_key)Slots). }
assert(D1E:Ya en(strlit "d1")(n2w n)).
{ unfold en,with_lead,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D1. }
assert(IndexE:YfFb en).
{ unfold YfFb,Ya in*;unfold en,with_lead;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Counter. }
destruct(YfFo en finish out n a MapE SlotsE D1E Cap IndexE Above Tail)as(Final&Rotate).
split.
- apply YfFk;[missing_inverse_key|].
apply YfFk;[missing_inverse_key|exact Final].
- change(memory finish a=memory s a);rewrite Rotate.
change(memory z=memory s)in Mem.
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Local Lemma YfFq {F}(s t:state 64 F)out n a:mapped s ->Y76 s out ->Ya s(strlit "d1")(n2w n) ->n<13 ->scratchStart<=w2n a ->evaluate(Yb3q,s)=(None,t) ->Y76 t out/\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Above Run.
destruct((proj2 Slots)(strlit "r0")ltac:(array_name))as(dst&Dst&Room).
destruct(YfFl _ _ _ s t dst None Map Dst Room Logic.I Run)as(v&en&final&Degree&Mem&MapE&Locals&Tail& -> &SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
destruct(Ya2 _ _ _ _ Tail)as(u&Clear&Lead).
destruct((proj2 SlotsE)(strlit "q")ltac:(array_name))as(q&Q&Qroom).
destruct(YfFn en u q a(proj1 MapE)Q Qroom Above Clear)as(Lu&Low).
assert(Counter:YfFb u).
{ unfold YfFb,Ya;rewrite Lu,Locals,FLOOKUP_UPDATE.
destruct Degree as[(-> &_)|(d&D& -> &_)];[left;reflexivity|right;exists d;auto]. }
assert(D1U:Ya u(strlit "d1")(n2w n)).
{ unfold Ya in*;rewrite Lu,Locals,FLOOKUP_UPDATE;exact D1. }
assert(SlotsU:Y76 u out).
{ apply(YfFi en u out SlotsE);intro key;rewrite Lu;auto. }
destruct(YfFp u final out n a(YI _ _ _ _ Clear MapE)SlotsU D1U Cap Counter Above Lead)as(Done&Rest).
split;[apply YfFk;[missing_inverse_key|exact Done]|].
change(memory final a=memory s a);rewrite Rest,Low,Mem;reflexivity.
Qed.
Theorem YfFr {F}(s t:state 64 F)r out a:mapped s ->Y76 s out ->scratchStart<=w2n a ->evaluate(YFm,s)=(r,t) ->resumes r ->Y76 t out/\memory t a=memory s a.
Proof.
intros Map Slots Above Run Flow.
destruct((proj2 Slots)(strlit "r1")ltac:(array_name))as(base&Ptr&Room).
rewrite pass_scan_shape in Run.
destruct(YfFl _ _ _ s t base r Map Ptr Room Flow Run)as(v&en&finish&Degree&Mem&MapE&Locals&Tail& -> &SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
assert(TailProof:Y76 finish out/\memory finish a=memory en a).
{ rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(Yb3p,en))as[guard u]eqn:Guard.
destruct(YfFm en u guard Guard)as[(-> & ->)|[(-> & ->)|Bad]].
- assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction.
- exact(False_rect _(Ybgb Yb3q eq_refl _ _ Tail)).
- exact(False_rect _(Yb0W _ _ _ Run)). }
subst r.
assert(Word:FLOOKUP(locals en)(strlit "d1")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Degree as[(-> &_)|(n&Cap& -> &_)].
+exact(False_rect _(Yb3r en en Word Guard)).
+exact(YfFq en finish out n a MapE SlotsE Word Cap Above Tail).
- injection Tail as<- <-;auto.
- destruct guard;[injection Tail as<- _;contradiction|exact(False_rect _(Bad Logic.I))]. }
destruct TailProof as(Final&Kept).
split;[apply YfFk;[missing_inverse_key|exact Final]|].
change(memory finish a=memory s a);rewrite Kept,Mem;reflexivity.
Qed.
Theorem YfFs {F}(s t:state 64 F)out a:mapped s ->Y76 s out ->scratchStart<=w2n a ->evaluate(YOr,s)=(None,t) ->Y76 t out/\memory t a=memory s a.
Proof.
intros Map Locals Above Run.
assert(Step:forall(u v:state 64 F)flag r,mapped u/\Y76 u out ->eval u Yazn=Some(ValWord flag) ->flag<>n2w 0 ->evaluate(YFm,dec_clock u)=(r,v) ->resumes r -> (mapped v/\Y76 v out) /\memory v a=memory u a).
{ intros u v flag r(M&Slots)_ _ Body Flow.
destruct(YfFr(dec_clock u)v r out a M Slots Above Body Flow)as(Next&Mem).
exact(conj(conj(YI _ _ _ _ Body M)Next)Mem). }
destruct(YfFZ Yazn YFm(fun u=>mapped u/\Y76 u out)s t a Step(conj Map Locals)Run)as((_&Slots) &Keep);exact(conj Slots Keep).
Qed.
End QbBf.
Module QbBg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6S QGg QbBc Qeb Qcj Qad Qbw QQ QU QN QT QaB.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma YfFt {F} key sh f args tail(s t:state 64 F)ret:evaluate(DecCall key sh f args tail,s)=(Some(panSem.Return ret),t) ->exists vs body ls rt v z finish,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(body,(ls,rt)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ evaluate(tail,set_var key v(set_locals(locals s)z))=(Some(panSem.Return ret),finish) /\ t=YcU s finish key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(body,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(tail,_))as[r finish]eqn:T.
intros[= -> <-];exists vs,body,ls,rt,v,z,finish;auto.
Qed.
Local Example alloc_decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Definition YfFu {F}(s:state 64 F)hp i:Prop:=mapped s/\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord(Y3a hp i)) /\ Yus(Y3a hp i) /\w2n(Y3a hp i)=w2n hp+416*i.
Local Lemma YfFv {F}(s t:state 64 F)hp i body ls rt val key:YfFu s hp i ->lookup_code(code s)(strlit "alloc")[ValWord(n2w 416)]=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) ->let en:=set_var key val(set_locals(locals s)t)in val=ValWord(Y3a hp i) /\YfFu en hp(i+1) /\memory en=memory s.
Proof.
intros(Map&Ptr& (Low&High&Align) &Offset)Lookup Run en.
pose proof(proj1 Map)as Code;rewrite Code in Lookup.
destruct(Yeb _ _ _ _ _ _ _ _ alloc_decl Lookup)as(n&Eq&Arg& ->).
injection Eq as<-.
destruct(YdX(set_locals ls(dec_clock s))t(n2w 416)val Code Arg Run)as(old&Old&Room&Fit&Value&Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Old.
rewrite Ptr in Old;injection Old as<-.
pose proof(Yb3N(Y3a hp i)Align High)as Next.
change(w2n(Yab(Y3a hp i)(n2w 416))<=scratchStart)in Fit.
assert(Add:Yab(Y3a hp i)(n2w 416)=Y3a hp(i+1)).
{ apply word_eq_w2n;rewrite Next,Offset,Yb3O;[lia|].
rewrite Next,Offset in Fit;unfold scratchStart in Fit.
change(dimword 64)with 18446744073709551616;lia. }
split;[exact Value|split;[|exact Mem]].
split;[exact(YI _ _ _ _ Run Map)|].
split.
- change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Y3a hp(i+1)))).
rewrite G,FLOOKUP_UPDATE,Add;reflexivity.
- split.
+split;[rewrite<-Add,Next;lia|split;[rewrite<-Add;exact Fit|]].
rewrite<-Add;unfold Yab;apply aligned_align.
+rewrite<-Add,Next,Offset;lia.
Qed.
Local Lemma YfFw {F} names tail hp i(s t:state 64 F)ret:YfFu s hp i ->evaluate(Yb3R names tail,s)=(Some(panSem.Return ret),t) ->exists en finish:state 64 F,YfFu en hp(i+N.of_nat(length names)) /\ locals en=bind_arrays hp i names(locals s) /\memory en=memory s/\ evaluate(tail,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
revert i s t;induction names as[|key names IH];intros i s t Entry Run.
- exists s,t;rewrite N.add_0_r;auto.
- destruct(YfFt _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&last&Args&Lookup&Alloc&Tail& ->).
injection Args as<-.
destruct(YfFv s z hp i body ls rt val key Entry Lookup Alloc)as(-> &New&Same).
destruct(IH _ _ _ New Tail)as(en&finish&Cursor&Locals&Before&End&After).
exists en,finish;split.
+change(length(key::names))with(S(length names));rewrite Nat2N.inj_succ.
replace(i+N.succ(N.of_nat(length names)))with(i+1+N.of_nat(length names))by lia;exact Cursor.
+exact(conj Locals(conj(eq_trans Before Same)(conj End After))).
Qed.
Theorem YfFx {F}(s t:state 64 F)ret out:mapped s ->YgH s ->Ya s(strlit "d")out ->evaluate(Yh guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->exists en finish:state 64 F,mapped en/\(forall key,In key YSo ->YfFD en key) /\ Ya en(strlit "d")out/\memory en=memory s/\ evaluate(Yb3S,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
intros Map(hp&Ptr&Bounds)Out Run;rewrite checked_allocation_prefix in Run.
destruct(YfFt _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&mark&z&last&Args&Lookup&Mark&Tail& ->).
injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 Map),YOv in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
unfold Yh in Mark;cbn[guestFn_heap_mark body]in Mark.
rewrite evaluate_eqn in Mark;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in Mark.
rewrite Ptr in Mark;destruct(_<=?_)in Mark;[injection Mark as<- <-|discriminate Mark].
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Entry:YfFu start hp 0).
{ unfold YfFu,Y3a;change(416*0)with 0;rewrite(proj1 WORD_ADD_0),N.add_0_r;auto. }
destruct(YfFw YSo Yb3S hp 0 start last ret Entry Tail)as(en&finish& (MapE&_& (_&Upper&_) &Offset) &Locals&Before&End&After).
assert(Space:Yb3P hp).
{ destruct Bounds as(Low&_&Align);split;[exact Low|split;[|exact Align]].
rewrite Offset in Upper;exact Upper. }
exists en,finish;refine(conj MapE(conj _(conj _(conj Before(conj End After))))).
- intros key Member;apply In_nth_error in Member as(idx&Item).
exists(Y3a hp(N.of_nat idx));split.
+exact(Yb3U en hp _ Locals key idx Item).
+assert(I:(idx<length YSo)%nat)by(apply nth_error_Some;rewrite Item;discriminate).
change((idx<6)%nat)in I;exact(Yb3Q hp(N.of_nat idx)Space ltac:(lia)).
- unfold Ya in*;rewrite Locals.
unfold start;cbn[YSo map bind_arrays set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Out.
Qed.
End QbBg.
Module QbBh.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qac Qa6S QbBc QbBd QbBf Qa68 QbBg Qcj QQ Qg0 QkC QG Qaw Qah Qaq Qko QaO QU QN QT QcV QaA QfO QdK Qys QqD QJ.
Open Scope N_scope.
Local Opaque evaluate.
Local Example outer_is_euclid:YfFI=YOr.
Proof. reflexivity. Qed.
Local Example inverse_prefix_preserves_slots:forallb(fun k=>framed k YfFH)(strlit "d"::YSo)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_prefix_no_ret:no_return YfFH=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_outer_no_ret:no_return YOr=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_quiet:YeY(strlit "fq12_inv")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_decl:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma YfFy input ctxt initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code initial=Yi.
Proof. intro D;exact(evaluate_decls_functions _ guestAst initial D). Qed.
Local Opaque Yi YfFH YfFJ YOr.
Local Lemma YfFz {F}(s t:state 64 F)key:In key(strlit "d"::YSo) ->evaluate(YfFH,s)=(None,t) ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Member Run.
exact(Ybf key YfFH(proj1(forallb_forall _ _)inverse_prefix_preserves_slots key Member)_ _ _ Run Logic.I).
Qed.
Theorem YfG0 {F}(s t:state 64 F)ret out a:mapped s ->YgH s ->Ya s(strlit "d")out ->w2n out+384<=scratchStart ->scratchStart<=w2n a ->evaluate(Yh guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Map Arena D Dest Above Run.
destruct(YfFx s t ret out Map Arena D Run)as(en&last&MapE&Rooms&Dx&Before&Tail&Mem).
rewrite YfFK,outer_is_euclid in Tail.
destruct(YdA _ _ _ _ _(fun u v w E=>no_return_sound(YfFH,u)inverse_prefix_no_ret _ _ E w eq_refl)Tail)as(mid&Prefix&LoopPost).
destruct(YdA _ _ _ _ _(fun u v w E=>no_return_sound(YOr,u)inverse_outer_no_ret _ _ E w eq_refl)LoopPost)as(after&Loop&Post).
assert(Slots:Y76 mid out).
{ split.
- unfold Ya in*;rewrite(YfFz en mid(strlit "d") (or_introl eq_refl)Prefix);exact Dx.
- intros key Member;destruct(Rooms key Member)as(base&Bound&Span).
exists base;split;[|exact Span].
unfold Ya in*;rewrite(YfFz en mid key(or_intror Member)Prefix);exact Bound. }
assert(MapM:mapped mid)by exact(YI _ _ _ _ Prefix MapE).
destruct(YfFs mid after out a MapM Slots Above Loop)as((Da&Ra) &Kept).
assert(MapA:mapped after)by exact(YI _ _ _ _ Loop MapM).
pose proof(YfFT YfFH en out a(or_introl eq_refl) (proj1 MapE)Rooms Dx Dest Above None mid Prefix Logic.I)as Init.
pose proof(YfFT YfFJ after out a(or_intror eq_refl) (proj1 MapA)Ra Da Dest Above(Some(panSem.Return ret))last Post Logic.I)as Final.
rewrite Mem,Final,Kept,Init,Before;reflexivity.
Qed.
Theorem YfG1 {F}(s:state 64 F)args body ls rt a:mapped s ->YgH s ->scratchStart<=w2n a ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->Ypf a s body ls.
Proof.
intros Map Arena Above Entry(dst&src&addr& -> &Addr&Fit)r t Run Flow.
pose proof(proj1 Map)as Code.
destruct(YcN s t(strlit "fq12_inv")_ body ls rt r Code inverse_quiet Entry Run Flow)as(ret& ->).
destruct(Ydv s(strlit "fq12_inv")[dst;src]body ls rt _ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w& -> &Actual&Dest).
rewrite Addr in Actual;injection Actual as<-.
exact(YfG0(set_locals ls(dec_clock s))t ret addr a Map Arena Dest Fit Above Run).
Qed.
Local Example inverse_heap_mark:QkC.heap_observer(Yh guestFn_fq12_inv)=true.
Proof. reflexivity. Qed.
Theorem YfG2 input ctxt initial k p s args body ls rt a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)p s ->YN p(strlit "fq12_inv")args ->scratchStart<=w2n a ->code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->Ypf a s body ls.
Proof.
intros Decls Visit Called Above Code Entry Dest.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);exact(YfFy input ctxt initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
pose proof(Qaw.Yac _ _ _ Decls)as Base.
assert(Body:body=Yh guestFn_fq12_inv).
{ destruct(Dest)as(dst&src&addr& -> &_&_).
destruct(Ydv s(strlit "fq12_inv")[dst;src]body ls rt _ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w&Exact&_).
exact Exact. }
subst body.
assert(Entered:reached QG.entry_call start(Yh guestFn_fq12_inv)(set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child p s _ args _ ls rt Called Entry)). }
pose proof(YbLZ start _ _ Map Base inverse_heap_mark Entered)as Cursor.
exact(YfG1 s args _ ls rt a(path_mapped _ _ _ _ Map Visit)Cursor Above Entry Dest).
Qed.
End QbBh.
Module QU1.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8B QfZ Qf2 QCy Qym QZj Q8p QbBU QbBV QbBX Q93 QbBh QAT QrX Qck Qag Qao QG QJ Qaq Qaf QN QT QY Qko Qcf QaP QaU QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition dispatch_cases:=closed++closed2++closed3++[b2R]++closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked:forallb(fun f=>memb f dispatch_cases)YeOd=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma portable_cases f:YpT f=true ->In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold YpT;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(Yso _ _(proj1(forallb_forall _ _)portable_cases_checked f In))as Cases.
unfold dispatch_cases in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.
Local Example dispatch_keeps_ev:Ynj(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma declared_code input ctxt initial k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.
Theorem YfG3 input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args YhR ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeR7 ev a ->let en:=set_locals ls(dec_clock caller)in @modular_division_memory_frame HostMemory.HostMemory a ->evaluate(YhR,en)=(r,t) ->Yah r ->memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code input ctxt initial k Decls)as C0.
pose proof(YJ _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)YhR en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(YBv _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev)as Preserve.
pose proof(YfEK en t r(Yja a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yai _ _(proj1 active_writer_table)YhR en p s Code Preserve At));exact Active. }
pose proof(YJ YhR en Code p s At)as Cs.
pose proof(Qcf.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YfET input ctxt initial k p s f actual als art ev a Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YfEX input ctxt initial k p s f actual als art ev a Decls Actual B2 Called Enter Current Record Above Outside).
- exact(YfES input ctxt initial k p s f actual als art ev a Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(YfEU input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside).
- refine(YfFC input ctxt initial k p s f actual als art ev a Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfG2 input ctxt initial k q u inverse_args inv ils irt a Decls InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(YeRk input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
Theorem YfG4 input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args YhR ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a -> (w2n a<w2n ev \/w2n ev+280<=w2n a) ->let en:=set_locals ls(dec_clock caller)in @modular_division_memory_frame HostMemory.HostMemory a ->evaluate(YhR,en)=(r,t) ->Yah r ->memory t a=memory caller a.
Proof.
intros D At Call Entry Active Fr Above Outside.
exact(YfG3 input ctxt initial k site caller args ls rt ev a r t D At Call Entry Active Fr Above(or_introl Outside)).
Qed.
End QU1.
Module QbBi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaa Qrw QcV QJy QrX Qao Qp8 QJ Qaf QN QT Qko QyK SiteTracker Qcs Qr0 QrI.
Open Scope N_scope.
  Fixpoint ev_stores_avoid_handles_log(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid_handles_log se a&&ev_stores_avoid_handles_log se b|While _ b=>ev_stores_avoid_handles_log se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_log((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_log(srem key se)b|Store dst value=>match Yj6 dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?8) || ((24<=?w2n offset) && (w2n offset+8*count<=?88)) || ((96<=?w2n offset) && (w2n offset+8*count<=?112)) || ((120<=?w2n offset) && (w2n offset+8*count<=?136)) || ((144<=?w2n offset) && (w2n offset+8*count<=?168)) || ((184<=?w2n offset) && (w2n offset+8*count<=?232)) || ((240<=?w2n offset) && (w2n offset+8*count<=?280)) |None=>false end end|_=>true end.
Local Lemma YfG5 {F} p(s:state 64 F)q u se:ev_stores_avoid_handles_log se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid_handles_log se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_log]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YFP _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YGn(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YGn(p,dec_clock s)r u H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(YdhR se s _ key Shape);intros x Apart.
rewrite Yhf by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YFP se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma YfG6 {F} root(start s:state 64 F)se p:ev_stores_avoid_handles_log se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid_handles_log se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YfG5 a u b t se' Ok Exact Edge).
Qed.
Theorem YfG7 {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid_handles_log se root=true ->sok se start ->lreach root start(Store dst value)s ->Yj6 dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=8 \/ (24<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=88) \/ (96<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=112) \/ (120<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=136) \/ (144<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YfG6 root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_handles_log]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(YdhK se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_log:forallb(fun item=>negb(Y2i(fst item)) ||ev_stores_avoid_handles_log(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[Y2i].
Local Lemma YfG8 {F}(s:state 64 F)f args body ls rt:code s=Yi ->Y2i f=true ->QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_log(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_log _(Qr0.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.
Import QEW Q8a.
Theorem YfG9 {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:code caller=Yi ->YpT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->(off=88 \/off=136 \/off=112) ->Yj6 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YDE caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(Yd9H u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=8 \/ (24<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=88) \/ (96<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=112) \/ (120<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=136) \/ (144<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YPj body(set_locals ls(dec_clock caller))_ _ Visit)as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(YfG7 body(set_locals ls(dec_clock caller))u(params f)e value offset v(YfG8 caller f args body ls rt Code(YeQh f Name)Entry) (entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YJ body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeQi caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(YfG7 b(set_locals als(dec_clock s))u(params g)e value offset v(YfG8 s g actual b als art Cs Reach Call) (entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdHu;rewrite !Yo by(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QbBi.
Module QbBj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QJy QrX Qao Qp8 QJ QN QT Qko SiteTracker Qcs Qr0 Qys QbA Qaq.
Open Scope N_scope.
Import Qayd QEW.
  Import QQa QbBi.
  Definition YfGA(ev a:word 64) :=YeR7 ev a \/(exists off, (off=88 \/off=136 \/off=112) /\ a=(ev+n2w off)%w).
Theorem YfGB {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:code caller=Yi ->YpT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->YfGA ev a ->Yj6 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Old|(i&Off& ->)]Offset Address Value.
- exact(YeR8 caller u f args body ls rt e value offset dst v ev a C Family Entry Active Reach Fr Old Offset Address Value).
- exact(YfG9 caller u f args body ls rt e value offset dst v ev i C Family Entry Active Reach Fr Off Offset Address Value).
Qed.
Theorem YfGC {F}
summary(caller:state 64 F)f args body ls rt ev a:code caller=Yi ->YpT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGA ev a ->let en:=set_locals ls(dec_clock caller)in(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->Yj6 dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->w2n ptr+8*LENGTH(flatten v)<=scratchStart) -> (forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) -> (forall b entry site s g actual pc ls0 sh0,act summary body en b entry site s ->YN site g actual ->summary g=true ->QJ.entry_call s g actual pc ls0 sh0 ->Ypf a s pc ls0) ->Ypf a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeQf summary body en a Code(checked_callee _ _ _ _ _ _ Code Entry) (YeQj caller f args body ls rt Code Name Entry)_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Yj6 e)as[offset|]eqn:Place.
*exact(YfGB caller s f args body ls rt e e0 offset dst v ev a Code Name Entry Active(YkG _ _ _ _ _ _ _ At)Record Outside Place Address Value).
*apply YZ3.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import Qys QFT QAy Qaye QqD QdK QfO Qd5 Qao QbA Qcs QpC SiteEm QJ QN QT.
Import QKG.
Local Example buffer_read_quiet:YeY(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YfGD {F}(s:state 64 F)f args body ls rt ev a rs:code s=Yi ->YzJ f=true ->QJ.entry_call s f args body ls rt ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGA ev a ->wreq1 f args=Some rs -> (forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->Ypf a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Old|(off&Handle& ->)].
{ exact(YeRA s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set(a:= (ev+n2w off)%w)in*.
unfold YzJ in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeQv s t f args body ls rt r Code Heap Entry Run a).
- apply(YGI s f args body ls rt a Code Entry).
exact(YeR5 s f args body ls rt scratchStart rs(Yso _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply Yso in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YGI s _ args body ls rt a Code Entry).
exact(YdiV s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YGI s _ args body ls rt a Code Entry).
exact(YdiW s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcN s t(strlit "buffer_read")args body ls rt r Code buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(YdiY s t args body ls rt ret scratchStart rs Code Entry Need Fits scratch_narrow Run)a Above).
+intros r t Run Flow.
refine(YeQw s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YwQ in Eq by(destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbBj.
Module QbBk.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qf2 Qym QZj QAy Qko QD6 QLR QrX Qvk QEW QKG QLd Qys Qao QG QJ Qaq Qaf QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBV QbBj.
Local Example batch1_call_check_lh:forallb(fun r=>YTS isW1(Qf2.bodyof r)(rootS r)YzJ)closed=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch4_call_check_lh:YTS isW3(Qf2.bodyof b2R)b2S YzJ=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch1_portable_lh r:In r closed ->YpT r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[b2S rootS].
Theorem YfGE input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGA ev a ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfGC isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydhh isW1 wreq1 spT _[]scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(YdxI r Batch) (okG0 r scratchStart en)(okH0 _ _)(sok0 _)(YdxH r Batch)).
- exact(YdxJ r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isW1(Qf2.bodyof r)en(rootS r)YzJ b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)batch1_call_check_lh r Batch)At Called Summary)as Standard.
pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YdxK r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YfGD s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
Theorem YfGF input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site b2R args ->QJ.entry_call caller b2R args(Qf2.bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGA ev a ->Ypf a caller(Qf2.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:YpT b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller b2R args(Qf2.bodyof b2R)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfGC isW3 caller b2R args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qf2.bodyof b2R)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(proj1 b2_ok) (b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfEL).
- exact(YfEM scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isW3(Qf2.bodyof b2R)en b2S YzJ b be p s f actual(proj1 Map)batch4_call_check_lh At Called Summary)as Standard.
pose proof(YDE caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEN scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YfGD s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End QbBk.
Module QbBl.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCy Qf2 QAy Qko QLR QrX Qvk QEW QKG QLd Qys Qao QbBW QyK Qcf Qav QY QdK QG QJ Qaq Qaf QN QT QaP Qp8 QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBX QbBj QbBk.
Local Definition division_callers_lh f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_lh(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_lh:forallb(YaF byte_store_lh division_callers_lh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition signature_helper_lh f:=YzJ f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_lh:forallb(fun r=>YTS isW1(Qf2.bodyof r)(rootS r)signature_helper_lh)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch2_portable_lh r:In r closed2 ->YpT r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS].
Local Opaque Yi.
Theorem YfGG input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGA ev a ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfGC isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydhh isW1 wreq1 spT _ statT scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(c2_chk r Batch) (c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydxg r Batch)).
- exact(Ydxi r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isW1(Qf2.bodyof r)en(rootS r)signature_helper_lh b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)signature_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold signature_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydxj r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YfGD s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YGI s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Yj6 de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qf2.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(YfGB caller u r args _ ls rt de dv offset dst v ev a Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YZ3.
pose proof(Ydy3 r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(YeP _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaU _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcN s t(strlit "keccak256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(Yja a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yja a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfEW input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run(Yja a(memory s a))Fits Own).
Qed.
End QbBl.
Module QbBm.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qym Qf2 QAy Qko QLR QrX Qvk ShaEffect RmdEffect QdK QEW QJy QKG QLd Qys Qao QG QJ Qaq Qaf QN QT QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBU QbBj QbBk QbBl.
Local Definition omitted3_lh:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_lh:forallb(fun f=>YzJ f||memb f omitted3_lh)g1W=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch3_omits_lh:forallb(fun r=>forallb(fun f=>YeRB isW3(Qf2.bodyof r)(rootS3 r)f(fun _=>false))omitted3_lh)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.
Local Lemma batch3_helper_cases_lh f:isW3 f=true ->YzJ f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3_lh.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply Yso in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_lh f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply Yso;exact Other.
- apply Yso in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable_lh r:In r closed3 ->YpT r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YfGH input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed3 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGA ev a ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfGC isW3 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Ydhh isW3 wreq3 spT3 _ statT scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(c3_chk r Batch) (c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _) (YeQD r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeQF r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases_lh f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeQG r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YfGD s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcN s t(strlit "sha256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeRi r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcN s t(strlit "ripemd160")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeRj r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_lh r Batch)as Check.
exact(Bool.diff_false_true(YeRD isW3(Qf2.bodyof r)en(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map) (proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbBm.
Module QbBn.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Q8p Qf2 Qym Qko QGS QbBb QrX QEW QJy QKG QLd QqD Qys Qao QG QJ Qaq Qaf QN QT QY QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import Q93 QbBj QbBk QbBl QbBm.
Local Definition pairing_helper_lh f:=YzJ f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_lh:forallb(fun r=>YTS isWB(Qf2.bodyof r)nSB pairing_helper_lh)closed5=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch5_portable_lh r:In r closed5 ->YpT r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.
Local Lemma entered_equivalent_operands_lh {F}(s:state 64 F)f args body ls rt rewrite_arg:QJ.entry_call s f args body ls rt -> (forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.
Definition YfGI {F}(s:state 64 F)args body ls rt a:Prop:=code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->Ypf a s body ls.
Theorem YfGJ input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGA ev a ->let en:=set_locals ls(dec_clock caller)in(forall p s actual body als art,reached(Qf2.bodyof r)en p s ->YN p(strlit "fq12_inv")actual ->YfGI s actual body als art a) ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_lh r Batch)as Name.
assert(Mark:YNR site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfFA input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qf2.bodyof r)en p s ->okG scratchStart statB s)by(intros p s At;exact(proj2(Statics p s At))).
refine(YfGC isWB caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(YfEO r Batch)Room(okH5 _ _)(sok5 _)(YfEP)).
- exact(YfEQ r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isWB(Qf2.bodyof r)en nSB pairing_helper_lh b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)pairing_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold pairing_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfER r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)), (Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)), (Ordinary(strlit "sha256")ltac:(cbn[map In];auto)), (Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YfGD s f _ bd als art ev a rs Cs Standard(entered_equivalent_operands_lh s _ _ _ _ _ _ Enter Same)Current Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfFB input ctxt initial k site caller p s actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfER r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydv s(strlit "fq12_inv")[dst;src]bd als art _ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End QbBn.
Module QbBo.
Import QQa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QEw QIB Qf2 Qko QHc LinRel QEW QJy QKG QLd QqD Qys Qao QFT QdK QfO QuE QLR QyT QDK QJ Qaq Qaf QN QT QG QpC SiteEm QrX QU Qvk.
Open Scope N_scope.
Local Opaque evaluate.
Import QAT QbBj QbBk QbBl QbBm QbBn.
Local Definition modular_helpers_lh f:=YeQs f||memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_lh:YTS isWR(Qf2.bodyof mR)rS modular_helpers_lh=true.
Proof. vm_compute;reflexivity. Qed.
Local Example modular_portable_lh:YpT mR=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example memcpy_decl_lh:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_lh:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_lh:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One); (strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_lh:YeY(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_lh:FLOOKUP Yi(strlit "bn_divmnu")=Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"], (Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rS].
Local Opaque Yi.
Local Lemma evaluated_nth_lh {A B}(f:A->option B)xs ys i x y:extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.
Local Lemma relative_argument_room_lh {F}(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->YUy scratchStart(i,(0%Z,[(j,1%Z)]))vs ->w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeQW vs j 1%Z[]len AtL),YeQV in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma mapped_argument_length_lh {A B}(f:A->option B)xs ys:extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.
Local Lemma entered_values_length_lh {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YQ2 _ _ Shape).
Qed.
Local Lemma entered_arguments_length_lh {F}(s:state 64 F)f args body ls rt params rt0:code s=Yi ->QJ.entry_call s f args body ls rt -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(mapped_argument_length_lh _ _ _ Args).
exact(entered_values_length_lh s f params vs body ls rt rt0 Code Lookup Decl).
Qed.
Local Lemma modular_copy_frame_lh {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_lh))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydv s(strlit "memcpy")[dst;src;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_lh eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydv s(strlit "memcpy")[dst;src;size]_ ls rt _ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_lh eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(relative_argument_room_lh s _ vs 0%nat 2%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YGI s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(Ybet(set_locals ls(dec_clock s))base(w2n len)a Base Length ltac:(pose proof scratch_word_lh;lia)ltac:(lia)).
Qed.
Local Lemma modular_zero_frame_lh {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_lh))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydv s(strlit "memzero")[dst;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_lh eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydv s(strlit "memzero")[dst;size]_ ls rt _ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_lh eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(relative_argument_room_lh s _ vs 0%nat 1%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YGI s _ _ _ ls rt a Code Enter).
refine(YcOO(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_lh;lia.
- lia.
Qed.
Local Lemma modular_buffer_frame_lh {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_lh))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]body ls rt _ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_lh eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_lh eq_refl eq_refl)as(n&_&EvalL&Size).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_lh eq_refl eq_refl)as(total&_&_&Length).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_lh eq_refl eq_refl)as(off&_&_&Offset).
pose proof(relative_argument_room_lh s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcN s t(strlit "buffer_read")_ _ ls rt r Code buffer_quiet_lh Enter Run Flow)as(ret& ->).
pose proof scratch_word_lh as Narrow.
destruct(YbVm(set_locals ls(dec_clock s))t dst n total off ret Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.
Definition YfGK(vs:list(panSem.v 64))(H:N):Prop:=exists q r u m v n un vn,vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\ w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\ (forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\ (forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\ (forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\ (forall p,vn=ValWord p ->w2n p+8*w2n n<=H).
Definition YfGL {F}(a:word 64):Prop:=forall(s:state 64 F)args vs body ls rt,code s=Yi ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YfGK vs scratchStart ->Ypf a s body ls.
Theorem YfGM input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site mR args ->QJ.entry_call caller mR args(Qf2.bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGA ev a -> @YfGL HostMemory.HostMemory a ->Ypf a caller(Qf2.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller mR args _ ls rt Decls Visit modular_portable_lh Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_lh;lia).
refine(YfGC isWR caller mR args _ ls rt ev a Code modular_portable_lh Entry Active Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart(Qf2.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok) (b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeQS)retsR_sound rrelR_sound).
- exact(YeQT scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ en Code _ _ AtSite)as Cs.
pose proof(YU4 isWR(Qf2.bodyof mR)en rS modular_helpers_lh b be p s f actual Code modular_helpers_checked_lh At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeQU scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold modular_helpers_lh in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeQv s out f actual bd als art r Cs Heap Enter Run a).
+apply Yso in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YDE caller mR args _ ls rt ev Code modular_portable_lh Entry Active _ _ AtSite)as Current.
exact(YfGD s(strlit "charge_gas")actual bd als art ev a[]Cs eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
*exact(modular_buffer_frame_lh s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(modular_copy_frame_lh s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(modular_zero_frame_lh s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length_lh s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_lh))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(YeQX scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbBo.
Module QbBp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP QrB Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QrB.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qko QxX LinDom LinRel QHc.
Import QNW Qcf QNN QOb QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Lemma YfGN:FLOOKUP Yi(strlit "bn_divmnu")=Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma division_lookup(q r u m v n un vn:panSem.v 64)body ls rt:lookup_code Yi(strlit "bn_divmnu")[q;r;u;m;v;n;un;vn]=Some(body,(ls,rt)) ->body=YZo/\ ls=(FEMPTY|+ (strlit "q",q) |+ (strlit "r",r) |+ (strlit "u",u) |+ (strlit "m",m) |+ (strlit "v",v) |+ (strlit "n",n) |+ (strlit "un",un) |+ (strlit "vn",vn)).
Proof. unfold lookup_code;rewrite YfGN;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
  Theorem YfGO {F}(en:state 64 F)(H:N)q r m n un vn:code en=Yi ->H<dimword 64 ->FLOOKUP(locals en)vq=Some q ->FLOOKUP(locals en)vr=Some r ->FLOOKUP(locals en)vm=Some(ValWord m) ->FLOOKUP(locals en)vn'=Some(ValWord n) ->FLOOKUP(locals en)vun=Some un ->FLOOKUP(locals en)vvn=Some vn ->w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 -> (forall p,q=ValWord p ->w2n p+8*w2n m<=H) ->(forall p,r=ValWord p ->w2n p+8*w2n n<=H) -> (forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) ->(forall p,vn=ValWord p ->w2n p+8*w2n n<=H) ->YeQ6 en H.
Proof.
intros C Hd Lq Lr Lm Ln Lun Lvn Nm N1 M4 Bq Br Bun Bvn de dv s dst v R D V.
destruct dv_ok as(Ck&Na&No).
assert(HA:forall y sh args tl(s0:state 64 F),lreach YZo en(DecCall y sh(strlit "alloc")args tl)s0 ->scratchStart<=H/\exists hp,FLOOKUP(globals s0)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tl s0 R0;exfalso;pose proof(proj1(forallb_forall _ _)Na _(lreach_sub _ _ _ _ R0))as X.
unfold YeQ8 in X;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X. }
assert(HG:forall p(s0:state 64 F),lreach YZo en p s0 ->okG H[]s0)by(intros p s0 _ g c p0[]).
assert(OR:okR H dv_lr en).
{ split.
- intros x L px I Lx;cbn[dv_lr fst In]in I.
destruct I as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as<- <-.
+rewrite Lq in Lx;injection Lx as Eq;pose proof(Bq _ Eq);exists(8*Z.of_N(w2n m))%Z;split;[exact(YePC en 8(lx vm)_(YePM en vm m Lm))|lia].
+rewrite Lr in Lx;injection Lx as Eq;pose proof(Br _ Eq);exists(8*Z.of_N(w2n n))%Z;split;[exact(YePC en 8(lx vn')_(YePM en vn' n Ln))|lia].
+rewrite Lun in Lx;injection Lx as Eq;pose proof(Bun _ Eq);exists(8+8*Z.of_N(w2n m))%Z;split; [exact(YePB en(lconst 8)(lscale 8(lx vm))_ _(YePL en 8)(YePC en 8(lx vm)_(YePM en vm m Lm)))|lia].
+rewrite Lvn in Lx;injection Lx as Eq;pose proof(Bvn _ Eq);exists(8*Z.of_N(w2n n))%Z;split;[exact(YePC en 8(lx vn')_(YePM en vn' n Ln))|lia].
- intros L I;cbn[dv_lr snd In]in I;destruct I as[<-|[<-|[]]].
+exists(Z.of_N(w2n n)-Z.of_N(w2n m))%Z;split;[exact(YZX en(lx vn')(lx vm)_ _(YePM en vn' n Ln)(YePM en vm m Lm))|lia].
+exists(1-Z.of_N(w2n n))%Z;split;[exact(YZX en(lconst 1)(lx vn')_ _(YePL en 1)(YePM en vn' n Ln))|lia]. }
assert(Ii:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists m|exists n];split;try assumption;lia. }
destruct(chkL_sound(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H YZo en C Hd HA HG(fun s0 f args body ls rt val u ie lo hi _ _ Rt=>ltac:(discriminate Rt))(fun s0 f args vs body ls rt val u _ _ _ _ pb I=>ltac:(destruct I)) [] []dv_lr[]dv_ie _ _ Ck(fun x c p I=>ltac:(destruct I))OR(okIx_nil _)Ii(fun x sh G=>ltac:(discriminate G))R)as(se&env&lr&ix&ie&A&O&ORs&Oi&Is&So).
assert(K:Yj6 de=None).
{ pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ R))as X;cbn[YeQ9]in X;destruct(Yj6 de);[discriminate X|reflexivity]. }
exact(storeL_site(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H se env lr ix ie de dv s dst v Hd A K O ORs Oi Is(HG _ _ R)So D V).
Qed.
  Theorem YfGP {F} a(s:state 64 F)args body ls rt q r u m v n un vn(H:N):code s=Yi ->H<=w2n a ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some[q;r;u;ValWord m;v;ValWord n;un;vn] ->w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 -> (forall p,q=ValWord p ->w2n p+8*w2n m<=H) ->(forall p,r=ValWord p ->w2n p+8*w2n n<=H) -> (forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) ->(forall p,vn=ValWord p ->w2n p+8*w2n n<=H) ->forall res t,evaluate(body,set_locals ls(dec_clock s))=(res,t) ->memory t a=memory s a.
Proof.
intros Code Ha(vs&Args&Look&_)Ops Nm N1 M4 Bq Br Bun Bvn res t Run.
rewrite Ops in Args;injection Args as<-;rewrite Code in Look.
destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ Look)as(-> & ->).
set(en:=set_locals _(dec_clock s))in Run.
assert(Ce:code en=Yi)by exact Code.
assert(Bd:YeQ6 en(w2n a)).
{ apply(YfGO en(w2n a)q r m n un vn Ce(w2n_lt a));try reflexivity;try assumption;intros p E;[pose proof(Bq p E)|pose proof(Br p E)|pose proof(Bun p E)|pose proof(Bvn p E)];lia. }
exact(YeQ7 en t a res Ce Bd Run).
Qed.
End QbBp.
Module Ql2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QAT QbBp QEw QIB Qko LinRel QEW QJy QKG Qao QDK QJ QT QpC SiteEm.
Open Scope N_scope.
  Theorem Y33 {F}(a:word 64):scratchStart<=w2n a ->@modular_division_memory_frame F a.
Proof.
intros Above s args vs body ls rt Code Entry Ops Room.
destruct Room as(q&r&u&m&v&n&un&vn& -> &Nm&N1&M4&Bq&Br&Bun&Bvn).
intros res t Run _.
exact(YfGP a s args body ls rt q r u m v n un vn scratchStart Code Above Entry Ops Nm N1 M4 Bq Br Bun Bvn res t Run).
Qed.
  End Ql2.
Module QbBq.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8B QfZ Qf2 QCy Qym QZj Q8p QbBU QbBV QbBX Q93 QbBh QAT QrX Qck Qag Qao QG QJ Qaq Qaf QN QT QY Qko Qcf QaP QaU QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QU1 QbBj QbBk QbBl QbBm QbBn QbBo.
Local Definition dispatch_cases_lh:=closed++closed2++closed3++[b2R]++closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_lh:forallb(fun f=>memb f dispatch_cases_lh)YeOd=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma portable_cases_lh f:YpT f=true ->In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold YpT;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(Yso _ _(proj1(forallb_forall _ _)portable_cases_checked_lh f In))as Cases.
unfold dispatch_cases_lh in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.
Local Example dispatch_keeps_ev_lh:Ynj(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma declared_code_lh input ctxt initial k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.
Theorem YfGQ input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args YhR ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGA ev a ->let en:=set_locals ls(dec_clock caller)in @YfGL HostMemory.HostMemory a ->evaluate(YhR,en)=(r,t) ->Yah r ->memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code_lh input ctxt initial k Decls)as C0.
pose proof(YJ _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)YhR en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(YBv _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_lh)as Preserve.
pose proof(YfEK en t r(Yja a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yai _ _(proj1 active_writer_table)YhR en p s Code Preserve At));exact Active. }
pose proof(YJ YhR en Code p s At)as Cs.
pose proof(Qcf.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases_lh f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YfGE input ctxt initial k p s f actual als art ev a Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YfGG input ctxt initial k p s f actual als art ev a Decls Actual B2 Called Enter Current Record Above Outside).
- exact(YfGH input ctxt initial k p s f actual als art ev a Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(YfGF input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside).
- refine(YfGJ input ctxt initial k p s f actual als art ev a Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfG2 input ctxt initial k q u inverse_args inv ils irt a Decls InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(YfGM input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
Import Ql2 Qaa.
  Theorem YfGR input ctxt initial k site caller args ls rt ev off r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args YhR ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->(off=88 \/off=136) ->let en:=set_locals ls(dec_clock caller)in evaluate(YhR,en)=(r,t) ->Yah r ->memory t(ev+n2w off)%w=memory caller(ev+n2w off)%w.
Proof.
intros D Visit Here Entry Active Record Off en Run Flow.
assert(Above:scratchStart<=w2n(ev+n2w off)%w).
{ pose proof Record as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Lo.
rewrite Yo by(destruct Off as[->| ->];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Wide:off=88 \/off=136 \/off=112)by tauto.
exact(YfGQ input ctxt initial k site caller args ls rt ev _ r t D Visit Here Entry Active Record Above(or_intror(ex_intro _ off(conj Wide eq_refl))) (Y33 _ Above)Run Flow).
Qed.
End QbBq.
Module QbBr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaa Qrw QcV QJy QrX Qao Qp8 QJ Qaf QN QT Qko QyK SiteTracker Qcs Qr0 QrI.
Open Scope N_scope.
  Fixpoint ev_stores_avoid_buffers(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid_buffers se a&&ev_stores_avoid_buffers se b|While _ b=>ev_stores_avoid_buffers se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_buffers((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_buffers(srem key se)b|Store dst value=>match Yj6 dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?8) || ((48<=?w2n offset) && (w2n offset+8*count<=?168)) || ((184<=?w2n offset) && (w2n offset+8*count<=?232)) || ((240<=?w2n offset) && (w2n offset+8*count<=?280)) |None=>false end end|_=>true end.
Local Lemma YfGS {F} p(s:state 64 F)q u se:ev_stores_avoid_buffers se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid_buffers se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_buffers]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YFP _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YGn(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YGn(p,dec_clock s)r u H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(YdhR se s _ key Shape);intros x Apart.
rewrite Yhf by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YFP se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma YfGT {F} root(start s:state 64 F)se p:ev_stores_avoid_buffers se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid_buffers se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YfGS a u b t se' Ok Exact Edge).
Qed.
Theorem YfGU {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid_buffers se root=true ->sok se start ->lreach root start(Store dst value)s ->Yj6 dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=8 \/ (48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YfGT root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_buffers]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(YdhK se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_buffer_table:forallb(fun item=>negb(Y2i(fst item)) ||ev_stores_avoid_buffers(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[Y2i].
Local Lemma YfGV {F}(s:state 64 F)f args body ls rt:code s=Yi ->Y2i f=true ->QJ.entry_call s f args body ls rt ->ev_stores_avoid_buffers(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_buffer_table _(Qr0.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.
Import QEW Q8a.
Theorem YfGW {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:code caller=Yi ->YpT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->(off=24 \/off=32 \/off=40) ->Yj6 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YDE caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(Yd9H u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=8 \/ (48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YPj body(set_locals ls(dec_clock caller))_ _ Visit)as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(YfGU body(set_locals ls(dec_clock caller))u(params f)e value offset v(YfGV caller f args body ls rt Code(YeQh f Name)Entry) (entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YJ body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeQi caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(YfGU b(set_locals als(dec_clock s))u(params g)e value offset v(YfGV s g actual b als art Cs Reach Call) (entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdHu;rewrite !Yo by(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QbBr.
Module QbBs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QJy QrX Qao Qp8 QJ QN QT Qko SiteTracker Qcs Qr0 Qys QbA Qaq.
Open Scope N_scope.
Import QbBr QEW.
  Definition YfGX(ev a:word 64) := (w2n a<w2n ev \/w2n ev+280<=w2n a) \/ (exists off, (off=24 \/off=32 \/off=40) /\ a=(ev+n2w off)%w).
Theorem YfGY {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:code caller=Yi ->YpT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->YfGX ev a ->Yj6 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Away|(i&Off& ->)]Offset Address Value.
- exact(YeQl caller u f args body ls rt e value offset dst v ev a C Family Entry Active Reach Fr Away Offset Address Value).
- exact(YfGW caller u f args body ls rt e value offset dst v ev i C Family Entry Active Reach Fr Off Offset Address Value).
Qed.
Theorem YfGZ {F}
summary(caller:state 64 F)f args body ls rt ev a:code caller=Yi ->YpT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGX ev a ->let en:=set_locals ls(dec_clock caller)in(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->Yj6 dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->w2n ptr+8*LENGTH(flatten v)<=scratchStart) -> (forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) -> (forall b entry site s g actual pc ls0 sh0,act summary body en b entry site s ->YN site g actual ->summary g=true ->QJ.entry_call s g actual pc ls0 sh0 ->Ypf a s pc ls0) ->Ypf a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeQf summary body en a Code(checked_callee _ _ _ _ _ _ Code Entry) (YeQj caller f args body ls rt Code Name Entry)_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Yj6 e)as[offset|]eqn:Place.
*exact(YfGY caller s f args body ls rt e e0 offset dst v ev a Code Name Entry Active(YkG _ _ _ _ _ _ _ At)Record Outside Place Address Value).
*apply YZ3.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import Qys QFT QAy Qaye QqD QdK QfO Qd5 Qao QbA Qcs QpC SiteEm QJ QN QT.
Import QKG.
Local Example buffer_read_quiet:YeY(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YfGa {F}(s:state 64 F)f args body ls rt ev a rs:code s=Yi ->YzJ f=true ->QJ.entry_call s f args body ls rt ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGX ev a ->wreq1 f args=Some rs -> (forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->Ypf a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Beyond|(off&Handle& ->)].
{ exact(YeR6 s f args body ls rt ev a rs Code Standard Entry Active Record Above Beyond Need Fits). }
set(a:= (ev+n2w off)%w)in*.
unfold YzJ in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeQv s t f args body ls rt r Code Heap Entry Run a).
- apply(YGI s f args body ls rt a Code Entry).
exact(YeR5 s f args body ls rt scratchStart rs(Yso _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply Yso in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YGI s _ args body ls rt a Code Entry).
exact(YdiV s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YGI s _ args body ls rt a Code Entry).
exact(YdiW s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcN s t(strlit "buffer_read")args body ls rt r Code buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(YdiY s t args body ls rt ret scratchStart rs Code Entry Need Fits scratch_narrow Run)a Above).
+intros r t Run Flow.
refine(YeQw s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YwQ in Eq by(destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbBs.
Module QbBt.
Import QbBs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QEw QIB Qf2 Qko QHc LinRel QEW QJy QKG QLd QqD Qys Qao QFT QdK QfO QuE QLR QyT QDK QJ Qaq Qaf QN QT QG QpC SiteEm QrX QU Qvk.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition modular_helpers f:=YeQs f||memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked:YTS isWR(Qf2.bodyof mR)rS modular_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Local Example modular_portable:YpT mR=true.
Proof. vm_compute;reflexivity. Qed.
Local Example Yqp:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example memcpy_decl:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One); (strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet:YeY(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl:FLOOKUP Yi(strlit "bn_divmnu")=Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"], (Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rS].
Local Opaque Yi.
Local Lemma evaluated_nth {A B}(f:A->option B)xs ys i x y:extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.
Local Lemma relative_argument_room {F}(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->YUy scratchStart(i,(0%Z,[(j,1%Z)]))vs ->w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeQW vs j 1%Z[]len AtL),YeQV in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma mapped_argument_length {A B}(f:A->option B)xs ys:extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.
Local Lemma entered_values_length {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YQ2 _ _ Shape).
Qed.
Local Lemma entered_arguments_length {F}(s:state 64 F)f args body ls rt params rt0:code s=Yi ->QJ.entry_call s f args body ls rt -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(mapped_argument_length _ _ _ Args).
exact(entered_values_length s f params vs body ls rt rt0 Code Lookup Decl).
Qed.
Local Lemma modular_copy_frame {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydv s(strlit "memcpy")[dst;src;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydv s(strlit "memcpy")[dst;src;size]_ ls rt _ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(relative_argument_room s _ vs 0%nat 2%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YGI s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(Ybet(set_locals ls(dec_clock s))base(w2n len)a Base Length ltac:(pose proof Yqp;lia)ltac:(lia)).
Qed.
Local Lemma modular_zero_frame {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydv s(strlit "memzero")[dst;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydv s(strlit "memzero")[dst;size]_ ls rt _ _ _ 1%nat(strlit "n")size Code Enter memzero_decl eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(relative_argument_room s _ vs 0%nat 1%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YGI s _ _ _ ls rt a Code Enter).
refine(YcOO(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof Yqp;lia.
- lia.
Qed.
Local Lemma modular_buffer_frame {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]body ls rt _ _ _ 4%nat(strlit "out")out Code Enter buffer_decl eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 3%nat(strlit "size")size Code Enter buffer_decl eq_refl eq_refl)as(n&_&EvalL&Size).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl eq_refl eq_refl)as(total&_&_&Length).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 2%nat(strlit "start")start Code Enter buffer_decl eq_refl eq_refl)as(off&_&_&Offset).
pose proof(relative_argument_room s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcN s t(strlit "buffer_read")_ _ ls rt r Code buffer_quiet Enter Run Flow)as(ret& ->).
pose proof Yqp as Narrow.
destruct(YbVm(set_locals ls(dec_clock s))t dst n total off ret Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.
Definition modexp_division_room(vs:list(panSem.v 64))(H:N):Prop:=exists q r u m v n un vn,vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\ w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\ (forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\ (forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\ (forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\ (forall p,vn=ValWord p ->w2n p+8*w2n n<=H).
Definition modular_division_memory_frame {F}(a:word 64):Prop:=forall(s:state 64 F)args vs body ls rt,code s=Yi ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->modexp_division_room vs scratchStart ->Ypf a s body ls.
Theorem YfGb input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site mR args ->QJ.entry_call caller mR args(Qf2.bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGX ev a -> @modular_division_memory_frame HostMemory.HostMemory a ->Ypf a caller(Qf2.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller mR args _ ls rt Decls Visit modular_portable Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof Yqp;lia).
refine(YfGZ isWR caller mR args _ ls rt ev a Code modular_portable Entry Active Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart(Qf2.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok) (b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeQS)retsR_sound rrelR_sound).
- exact(YeQT scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ en Code _ _ AtSite)as Cs.
pose proof(YU4 isWR(Qf2.bodyof mR)en rS modular_helpers b be p s f actual Code modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeQU scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeQv s out f actual bd als art r Cs Heap Enter Run a).
+apply Yso in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YDE caller mR args _ ls rt ev Code modular_portable Entry Active _ _ AtSite)as Current.
exact(YfGa s(strlit "charge_gas")actual bd als art ev a[]Cs eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
*exact(modular_buffer_frame s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(modular_copy_frame s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(modular_zero_frame s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(YeQX scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbBt.
Module QbBu.
Import Qaq Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbB1 QiS Qjz QdC QG Qaf QJ SiteTracker QjX Qag QY QQ QT QN Qao.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import Qafd Qaj Qab QaG QiS QbBN Qc7 QaS.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Import QbBQ QbBP QfB Q29 QwD QQ QG3 QIr QVs QbBT QU1 QbBq QZ Qaa.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Y8z {F}(s t:state 64 F)p r a:YcF s p r ->(forall b,Yev s p b ->memory t b=memory s b) ->Yev t p a ->Yev s p a.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)Keep A.
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(K136:Yl t p 136=Yl s p 136)by(unfold Yl;apply Keep;left;exists tab;split;[exact P136|right;left;reflexivity]).
assert(Bd:forall b,YSq s tab b ->memory t b=memory s b)by(intros b B;apply Keep;left;exists tab;split;[exact P136|right;right;exact B]).
destruct A as[(t' &T' &D)|(l&L&i&I& ->)].
- rewrite K136,P136 in T';injection T' as<-.
left;exists tab;split;[exact P136|exact(proj1(Yf88 s t tab p Room Bd a)D)].
- destruct Own as(l' &data&count&c&L88&_).
assert(K88:Yl t p 88=Yl s p 88)by(unfold Yl;apply Keep;left;exists tab;split;[exact P136|left;reflexivity]).
rewrite K88,L88 in L;injection L as<-.
right;exists l';split;[exact L88|exists i;split;[exact I|reflexivity]].
Qed.
  Lemma YfGc {F}(s t:state 64 F)p r a:YcF s p r ->(forall tab,Yl s p 136=panSem.Word tab ->forall b,Yy1 s tab p b ->memory t b=memory s b) ->Yev t p a ->Yev s p a.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)Keep A.
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
specialize(Keep tab P136).
assert(K136:Yl t p 136=Yl s p 136)by(unfold Yl;apply Keep;right;left;reflexivity).
assert(Bd:forall b,YSq s tab b ->memory t b=memory s b)by(intros b B;apply Keep;right;right;exact B).
destruct A as[(t' &T' &D)|(l&L&i&I& ->)].
- rewrite K136,P136 in T';injection T' as<-.
left;exists tab;split;[exact P136|exact(proj1(Yf88 s t tab p Room Bd a)D)].
- destruct Own as(l' &data&count&c&L88&_).
assert(K88:Yl t p 88=Yl s p 88)by(unfold Yl;apply Keep;left;reflexivity).
rewrite K88,L88 in L;injection L as<-.
right;exists l';split;[exact L88|exists i;split;[exact I|reflexivity]].
Qed.
Import QJ QY Qag QjX QdC QzE Qjz Qac Qaf QfO QfZ QbBt QOz QaG QG Ql2 Qcf QaU QQ Qaa Qae Qad.
  Definition YfGd {F}(p:state 64 F)ev rec(x:state 64 F):=YcF x ev rec/\(forall a,Yev x ev a ->Yev p ev a) /\ memory x(ev+n2w 8)%w=memory p(ev+n2w 8)%w/\memory x(ev+n2w 232)%w=memory p(ev+n2w 232)%w/\ memory x(ev+n2w 88)%w=memory p(ev+n2w 88)%w.
Lemma YfGe {F}(p x y:state 64 F)ev rec:Yx y=Yx x ->mapped x ->mapped y ->YfGd p ev rec x ->YfGd p ev rec y.
Proof.
intros E Mx My(Pk&Ow&K8&K232&K88).
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
split;[|split;[|split;[|split]]].
- apply(Yop x y ev rec Pk(YBf x y Mx My));[intros low L;unfold YaK in*;rewrite Gl;exact L|intros a _;rewrite Mem;reflexivity].
- intros a A;apply Ow;exact(Y8z x y ev rec a Pk ltac:(intros b _;rewrite Mem;reflexivity)A).
- rewrite Mem;exact K8.
- rewrite Mem;exact K232.
- rewrite Mem;exact K88.
Qed.
Lemma q_step {F}(p u t:state 64 F)ev rec:YfGd p ev rec u ->mapped u ->mapped t -> (forall low,YaK low(globals u) ->YaK low(globals t)) -> (forall a,Yev u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->memory t a=memory u a) ->YfGd p ev rec t.
Proof.
intros(Pk&Ow&K8&K232&K88)Mu Mt Mono Keep.
assert(O88:Yev u ev(ev+n2w 88)%w)by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[|split;[|split]]].
- exact(Yop u t ev rec Pk(YBf u t Mu Mt)Mono(fun b B=>Keep b(or_introl B))).
- intros a A;apply Ow;exact(Y8z u t ev rec a Pk(fun b B=>Keep b(or_introl B))A).
- rewrite(Keep _(or_intror(or_introl eq_refl)));exact K8.
- rewrite(Keep _(or_intror(or_intror eq_refl)));exact K232.
- rewrite(Keep _(or_introl O88));exact K88.
Qed.
Lemma Y50 f:YHv f=true ->f=strlit "move_ether" \/f=strlit "run_precompile" \/f=strlit "emit_transfer_log".
Proof.
unfold YHv,YbNE;cbn[existsb];intros H;rewrite !orb_true_iff in H.
destruct H as[H|[H|[H|H]]];try discriminate H;apply bool_decide_spec in H;tauto.
Qed.
Local Example writer_bodies:bodyof(strlit "run_precompile")=YhR/\ bodyof(strlit "emit_transfer_log")=Yh guestFn_emit_transfer_log/\YeY(strlit "emit_transfer_log")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.
  Theorem YfGf input ctxt s0 k p z rr ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->YcF p ev rec -> (forall a,Yev p ev a ->scratchStart<=w2n a) -> (forall a,Yev p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) -> (forall a,Yev p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YxF p a) ->evaluate(prologue,p)=(rr,z) ->Yah rr ->YfGd p ev rec z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yo;change(dimword 64)with 18446744073709551616;lia).
apply(YfEJ _ z(YI _ _ _ _ Run Mp)).
apply(YfEG p z _ 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t E L;exact(YfEI _ u t E L).
- intros y E My;apply(YfGe p p y ev rec E Mp My);split;[exact Pk0|split;[auto|split;[reflexivity|split;reflexivity]]].
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ Pu y E My.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(YJ _ _ Cp _ _ At)as Cu.
pose proof(YfEJ _ u Mu Pu)as Qu.
set(en:=set_locals ls(dec_clock u))in*.
assert(Child:child_run site u body en).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(YI _ _ _ _ Ex Men)as Mt.
apply(YfGe p t y ev rec E Mt My).
pose proof(eq_trans(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At))Act)as EvU.
assert(Mono:forall low,YaK low(globals u) ->YaK low(globals t))by(intros low L;exact(Y0c u t f args body ls rt r low Cu(Y50 f Wr)Enter L Ex Fl)).
destruct Qu as(Pk&Ow&K8&K232&K88).
assert(Sub:forall a,Yev u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Yev p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w)by(intros a[O|R];[left;exact(Ow a O)|right;exact R]).
destruct(Y50 f Wr)as[->|[->| ->]].
+apply(q_step p u t ev rec(conj Pk(conj Ow(conj K8(conj K232 K88))))Mu Mt Mono).
intros a A;exact(Move a(Sub a A)site u args body ls rt At Here Enter r t Ex Fl).
+apply(q_step p u t ev rec(conj Pk(conj Ow(conj K8(conj K232 K88))))Mu Mt Mono).
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 writer_bodies)in Eb;subst body.
intros a A;assert(High:scratchStart<=w2n a)by(destruct(Sub a A)as[B|[->| ->]];[exact(Scr a B)|rewrite Off by lia;lia|rewrite Off by lia;lia]).
pose proof(@Ql2.Y33 HostMemory.HostMemory a High)as Ma.
destruct A as[O|[->| ->]].
*destruct(Out a(Ow a O))as[->|[->|Outside]].
-- exact(YfGR input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl).
-- exact(YfGR input ctxt s0 k site u args ls rt ev 136 r t D Ru Here Enter EvU Fr(or_intror eq_refl)Ex Fl).
-- exact(YfG3 input ctxt s0 k site u args ls rt ev a r t D Ru Here Enter EvU Fr(Scr a(Ow a O))(or_introl Outside)Ma Ex Fl).
*refine(YfG3 input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl); [rewrite Off by lia;lia|right;exists 8;split;[right;left;reflexivity|reflexivity]].
*refine(YfG3 input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl); [rewrite Off by lia;lia|right;exists 232;split;[right;right;right;reflexivity|reflexivity]].
+pose proof(Ysy u _ args body ls rt Cu Enter(proj2(proj2 writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 writer_bodies))in Eb;subst body.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(Yj1(_,en)(YJ _ _(proj1 M)_ _ Ren)Quiet _ _ Ex _ eq_refl). }
assert(Hp:exists hp,Yn u hp/\w2n hp<=w2n Yy)by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&_&R&_);exact(ready_heap u _ _ _ _ _ _ _ R)).
destruct Hp as(hp&H&Hi).
assert(Pen:YcF en ev rec)by(apply(Yop u en ev rec Pk eq_refl);[intros low L;exact L|intros;reflexivity]).
assert(Sen:forall a,Yev en ev a ->scratchStart<=w2n a)by(intros a A;exact(Scr a(Ow a(Y8z u en ev rec a Pk ltac:(intros;reflexivity)A)))).
split;[|split;[|split;[|split]]].
*exact(YfDt input ctxt s0 k en t ev rec hp _ D M Ren Fr EvU H Hi Pen Sen Ex).
*intros a A;apply Ow;apply(YfGc u t ev rec a Pk);[|exact A].
intros tab T b B;exact(YfDx input ctxt s0 k en t ev rec hp _ tab b D M Ren Fr EvU H Hi Pen Sen T B Ex).
*rewrite(YfDv input ctxt s0 k en t ev rec hp _ 8 D M Ren Fr EvU H Hi Pen Sen(or_introl eq_refl)Ex);exact K8.
*rewrite(YfDv input ctxt s0 k en t ev rec hp _ 232 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_intror eq_refl))Ex);exact K232.
*rewrite(YfDv input ctxt s0 k en t ev rec hp _ 88 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_introl eq_refl))Ex);exact K88.
Qed.
End QbBu.
Module QbBv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaj Qdg Qdu QWM Qao QJ QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import QbM.
Import QaH QfG QxB QJ Qacu Qaj Qje QfB QwD Q29 Qch QbI Qfe Qfj Qav Qdg QiS QbBu QaS.
Local Example prepare_heap_checks:check_marks[]Ya1=true/\Yg5 Ya1=true/\ excludes_site YmH YmR Ya1=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YfGg {F}(x y:state 64 F)ev rec:Yx y=Yx x ->mapped x ->mapped y ->YcF x ev rec ->YcF y ev rec/\(forall a,Yev y ev a ->Yev x ev a).
Proof.
intros E Mx My Pk.
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
assert(Keep:forall a,Yev x ev a ->memory y a=memory x a)by(intros a _;rewrite Mem;reflexivity).
split;[|intros a A;exact(Y8z x y ev rec a Pk Keep A)].
apply(Yop x y ev rec Pk(YBf x y Mx My));[intros low L;unfold YaK in*;rewrite Gl;exact L|exact Keep].
Qed.
  End QbBv.
Module QeC.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QU Qaa Qit QeG QQ Qab QJ QaK Qat Qae Qad.
Open Scope N_scope.
Import Qbh Qbl Qa0 Qa8 QaQ QaT Qqv QeG Qat QaK.
Open Scope N_scope.
  Theorem YfGh {F}(s:state 64 F)bs tx msg fence first owns p len:Y7 s bs tx msg fence first owns ->owns p len ->w2n msg+176<=w2n p ->exists hp old fresh warm,Yn s hp/\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\List.Forall2(YaV s tx)tx_rows fresh/\ List.Forall2(YaV s msg)message_access_rows warm/\ (forall r,List.In r((old++fresh)++warm) ->Ybi s hp r) /\ forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n p \/w2n p+len<=w2n a.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Own Above.
exists h,old,fresh,warm;split;[exact H|split;[exact Block|split;[exact Tx|split;[exact Warm|split;[intros r I;exact(proj1(proj1 Gr r I))|]]]]].
intros a[B|[T|[Msg|(r&b&n&I&Seg&Cell)]]];unfold YC in*;try(left;lia).
pose proof(proj2(proj1 Gr r I)p len b n Own Seg)as Ext;unfold YU in Ext;destruct Ext;[right|left];lia.
Qed.
Import Qma QbAg QUD QD7 Q4D.
Import Parameters.
  Definition Ycx {F}(s:state 64 F)bs tx msg fence first(frames:list(word 64*word 64)):=exists owns,Y7 s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YeO s p b len ->owns b len/\w2n msg+176<=w2n b.
  Theorem YfGi {F}(u:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YYq u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall tab,Yl u parent 136=panSem.Word tab ->forall keys nodes ord cap size stride,Ynq u tab keys nodes ord cap size stride ->forall ns,Yl u tab 40=panSem.Word ns ->w2n ns<scratchStart ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->YNz u tab stride a.
Proof.
intros(owns&Rt&Res)In Lay tab P136 keys nodes ord cap size stride R ns N40 Heap a A.
refine(Yf90 u tab keys nodes ord cap size stride a R _ ns N40 Heap).
intros k o c K O C Small KO.
assert(Seg:YeO u parent k(w2n o+(c+1)*8-w2n k)).
{ exists tab,k,ns,o,c;split;[exact P136|split;[exact K|split;[exact N40|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[reflexivity|lia]]]]]]]]. }
destruct(Res parent previous In _ _ Seg)as(Own&Above).
destruct(YfGh u bs tx msg fence first owns k _ Rt Own Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
destruct Lay as((Hp&Al&Hi&F1&F2&F3&F4&F5&Bs&Ts&L1&L2&L3&Gr&Nd&Bd) &_).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybi u hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(YhX u hp h bs _ _ _ L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(YhX u hp h tx _ _ _ L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(YhX u hp h msg _ _ _ L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
destruct(Apart a A);[left|right];lia.
Qed.
Import QsL FrameIterationWork QfB Qbu Qae Qad.
  Import QwD.
  Lemma YfGj {F}(s:state 64 F)p b len: (forall a,Yev s p a ->scratchStart<=w2n a) ->YeO s p b len ->False.
Proof.
intros Scr(tab&keys&nodes&ord&cap&P136&K&N&O&C&Small&Heap&_).
assert(Own:Yev s p nodes).
{ left;exists tab;split;[exact P136|right;right;right;exists nodes,cap;repeat split;auto;lia]. }
pose proof(Scr nodes Own);lia.
Qed.
  Lemma YfGk {F}(s:state 64 F)bs tx msg fence first owns ev rec:Y7 s bs tx msg fence first owns ->(forall a,Yev s ev a ->scratchStart<=w2n a) ->Ycx s bs tx msg fence first[(ev,rec)].
Proof.
intros Rt Scr;exists owns;split;[exact Rt|].
intros p r[E|[]]b len Seg;injection E as E1 E2;subst p r;exfalso;exact(YfGj s ev b len Scr Seg).
Qed.
Import QaC Qos.
  Import Qnl QfB Qpz Qaa.
  Theorem YfGl {F}(s t:state 64 F)bs tx msg fence first frames:Ycx s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->YcF s p r) ->memaddrs t=memaddrs s ->be t=be s ->(forall k,List.In k Yzf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) -> (forall p r,List.In(p,r)frames ->forall a,Yev s p a ->memory t a=memory s a) ->Ycx t bs tx msg fence first frames.
Proof.
intros(owns&Rt&Res)Full Dom Be Keys Low Keep.
exists owns;split;[exact(Yje s t bs tx msg fence first owns Rt Dom Be Keys Low)|].
intros p r I b len(tab&keys&nodes&ord&cap&T136&K&N&O&C&Small&Heap&Eb&L).
apply(Res p r I).
destruct(Full p r I)as(tab0&keys0&nodes0&ord0&cap0&size0&stride0&P136&_&Order&_).
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab0+88<=dimword 64)by(pose proof(w2n_lt p);lia).
pose proof(Keep p r I)as Kp.
assert(A136:Yev s p(p+n2w 136)%w)by(left;exists tab0;split;[exact P136|right;left;reflexivity]).
assert(E136:Yl t p 136=Yl s p 136)by(unfold Yl;exact(Kp _ A136)).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hd:forall i,i<88 ->Yl t tab0 i=Yl s tab0 i).
{ intros i Li;unfold Yl;apply Kp;left;exists tab0;split;[exact P136|right;right;left].
rewrite Yo by lia;lia. }
exists tab0,keys,nodes,ord,cap;rewrite<-!Hd by lia.
split;[exact P136|split;[exact K|split;[exact N|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[exact Eb|exact L]]]]]]]].
Qed.
Import QgC Qae Qad Qao.
  Lemma YfGm {F}(s t:state 64 F)(hp sp:word 64)(frames:list(word 64*word 64)):Yn s hp ->w2n hp<=w2n Yy -> (forall p r,List.In(p,r)frames ->YcF s p r/\YH p/\w2n sp<=w2n r+104) -> (forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->forall p r,List.In(p,r)frames ->forall a,Yev s p a ->memory t a=memory s a.
Proof.
intros Hp Lim Frames Low High p r I a A.
destruct(Frames p r I)as(Pk&Fr&Sp).
change(w2n Yy)with scratchStart in Lim.
destruct(Yf8H s p r hp(Yfh s p r Pk)Hp Fr a A)as[B|B];[apply Low;lia|apply High;lia].
Qed.
  Theorem YfGn {F}(s t:state 64 F)bs tx msg fence first(hp sp:word 64)frames:Ycx s bs tx msg fence first frames ->Yn s hp ->w2n hp<=w2n Yy -> (forall p r,List.In(p,r)frames ->YcF s p r/\YH p/\w2n sp<=w2n r+104) ->memaddrs t=memaddrs s ->be t=be s ->(forall k,List.In k Yzf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->Ycx t bs tx msg fence first frames.
Proof.
intros C Hp Lim Frames Dom Be Keys Low High.
apply(YfGl s t bs tx msg fence first frames C(fun p r I=>proj1(Frames p r I))Dom Be Keys);[intros a A;apply Low;lia|].
exact(YfGm s t hp sp frames Hp Lim Frames Low High).
Qed.
Import Qjv QgM Qar Qa2 Qbu QbK QU QT Qc5.
Local Example open_registered_keys:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_open))Yzf=true.
Proof. vm_compute;reflexivity. Qed.
  Import Qm4 Qhh Quz Q29 Qaj QJ.
  Import QbAj QfN Qf6 Qhy QAb QdZ QdC QaU QQ QbBv Qk2 Qag Qck QbJ.
Local Example handler_registered_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Yns)Yzf=true.
Proof. vm_compute;reflexivity. Qed.
Definition YEE {F}(x:state 64 F)bs tx msg fence first frames:=Ycx x bs tx msg fence first frames/\forall p r,List.In(p,r)frames ->YcF x p r.
    Lemma YfGo {F}(s:state 64 F)bs tx msg fence first frames child rec:Ycx s bs tx msg fence first frames ->(forall a,Yev s child a ->scratchStart<=w2n a) ->Ycx s bs tx msg fence first((child,rec)::frames).
Proof.
intros(owns&Rt&Res)Scr;exists owns;split;[exact Rt|].
intros p r[E|I]b len Seg;[injection E as E1 E2;subst p r;exfalso;exact(YfGj s child b len Scr Seg)|exact(Res p r I b len Seg)].
Qed.
Import QxP Qbs.
  Lemma YfGp {F}(s t:state 64 F)p r b len:YcF s p r ->(forall a,Yev s p a ->memory t a=memory s a) ->YeO t p b len ->YeO s p b len.
Proof.
intros Pk Kp(tab&keys&nodes&ord&cap&T136&K&N&O&C&Small&Heap&Eb&L).
destruct Pk as(tab0&keys0&nodes0&ord0&cap0&size0&stride0&P136&_&Order&_).
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab0+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(A136:Yev s p(p+n2w 136)%w)by(left;exists tab0;split;[exact P136|right;left;reflexivity]).
assert(E136:Yl t p 136=Yl s p 136)by(unfold Yl;exact(Kp _ A136)).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hd:forall i,i<88 ->Yl t tab0 i=Yl s tab0 i).
{ intros i Li;unfold Yl;apply Kp;left;exists tab0;split;[exact P136|right;right;left].
rewrite Yo by lia;lia. }
exists tab0,keys,nodes,ord,cap;rewrite<-!Hd by lia.
split;[exact P136|split;[exact K|split;[exact N|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[exact Eb|exact L]]]]]]]].
Qed.
  Theorem YfGq {F}(s t:state 64 F)bs tx msg fence first hp top frames:Ycx s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->YcF s p r) ->table_heap_frame s t hp top -> (forall p r,List.In(p,r)frames ->forall a,Yev s p a ->memory t a=memory s a) ->Ycx t bs tx msg fence first frames.
Proof.
intros(owns&Rt&Res)Full[H Top Al Size BG TG Dom Byte Older]Keep.
exists owns;split;[exact(YGk s t bs tx msg fence first hp top owns Rt H Top Al Size BG TG Dom Byte Older)|].
intros p r I b len Seg;exact(Res p r I b len(YfGp s t p r b len(Full p r I)(Keep p r I)Seg)).
Qed.
Import QbAw QbAv QbJ.
  Theorem YfGr {F}(en t:state 64 F)hp ret bs tx msg fence first frames:mapped en ->Yiq en(strlit "vm_system_address") ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YfAP en ->evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->YEE en bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->YH p) -> (forall p r,List.In(p,r)frames ->forall a,Yev en p a ->w2n r+104<=w2n a ->memory t a=memory en a) ->YEE t bs tx msg fence first frames.
Proof.
intros M Sys H Al Max Layout Run(C&Full)Frs High.
pose proof(YfAQ en t hp ret M Sys H Max Layout Run)as Older.
destruct(YfAO en t _ hp ret ltac:(left;reflexivity)M H Al Max Run Older)as(top&Th&_&_).
assert(Keep:forall p r,List.In(p,r)frames ->forall a,Yev en p a ->memory t a=memory en a).
{ intros p r I a A;destruct(Yf8H en p r hp(Yfh en p r(Full p r I))H(Frs p r I)a A)as[B|B]; [exact(Older a B)|exact(High p r I a A B)]. }
split;[exact(YfGq en t bs tx msg fence first hp top frames C Full Th Keep)|].
destruct Th as[H0 Top Al2 Size BG TG Dom Byte Ow].
pose proof(YI _ _ _ _ Run M)as Mt.
intros p r I;apply(Yop en t p r(Full p r I)(YBf en t M Mt));[|exact(Keep p r I)].
intros low(h&Hh&L);exists top;unfold Yn in H,H0;rewrite H in Hh;injection Hh as<-;split;[exact Top|lia].
Qed.
  Theorem YfGs {F}(s t:state 64 F)bs tx msg fence first(hp sp:word 64)frames:YEE s bs tx msg fence first frames ->mapped s ->mapped t ->Yn s hp ->w2n hp<=w2n Yy -> (forall p r,List.In(p,r)frames ->YH p/\w2n sp<=w2n r+104) ->be t=be s ->(forall k,List.In k Yzf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->YEE t bs tx msg fence first frames.
Proof.
intros(C&Full)Ms Mt Hp Lim Frs Be Keys Low High.
assert(Frames:forall p r,List.In(p,r)frames ->YcF s p r/\YH p/\w2n sp<=w2n r+104)by(intros p r I;exact(conj(Full p r I)(Frs p r I))).
pose proof(YfGm s t hp sp frames Hp Lim Frames Low High)as Keep.
split;[exact(YfGn s t bs tx msg fence first hp sp frames C Hp Lim Frames(YBf s t Ms Mt)Be Keys Low High)|].
intros p r I;apply(Yop s t p r(Full p r I)(YBf s t Ms Mt));[|exact(Keep p r I)].
intros low(h&H&L);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(left;reflexivity));exact(conj H L).
Qed.
  Theorem YfGt {F}(s t:state 64 F)parent kind msg hp fp sp len gas bank ret bs tx msgR fence first frames:mapped s ->empty_word s ->YaI s hp fp sp ->YbA hp fp sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yl s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->Yl s msg 40=panSem.Word gas ->Yl s msg 48=panSem.Word bank ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yq6 s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->YEE s bs tx msgR fence first frames -> (forall p r,List.In(p,r)frames ->YH p/\w2n sp<=w2n r+104) ->YEE t bs tx msgR fence first frames.
Proof.
intros M Em Ar Ord Place Room L120 Lr L40 L48 Ev Cont K Ms Run C Frames.
assert(Lt:w2n(Y8(memory s)msg 120)+63<dimword 64)by(unfold Y8;unfold Yl in L120;rewrite L120;exact Lr).
destruct(YXc s t parent kind msg hp fp sp ret M Em Ar Ord Place Room Lt Ev Cont K Ms Run)as(_&Low&_).
pose proof Ar as(Hp&Fp&Sp).
pose proof Ord as(_&HpLim&_&FS&_).
destruct(YVs s t parent kind msg fp sp len gas bank ret M Ev Cont K Ms Fp Sp FS Place Room L120 Lr L40 L48 Run)as(child&Far&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Keys:forall k,List.In k Yzf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k H;pose proof open_registered_keys as Checked;rewrite forallb_forall in Checked.
exact(YbN k _(YbK k 5)_(Checked k H)s t _(proj1 M)Run). }
exact(YfGs s t bs tx msgR fence first hp sp frames C M(YI _ _ _ _ Run M)Hp ltac:(change(w2n Yy)with scratchStart;lia)Frames Be Keys Low(Far Em)).
Qed.
Theorem YfGu {F} root(start s t:state 64 F)rec ret bs tx msg fence first(hp:word 64)frames:reached root start Ynz s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiW s(strlit "csnap"::YfT) ->evaluate(Ynz,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n rec ->w2n rec+104<dimword 64 ->YEE s bs tx msg fence first frames ->Yn s hp ->w2n hp<=w2n Yy -> (forall p r,List.In(p,r)frames ->YH p/\w2n rec+104<=w2n r+104) ->exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\ globals entry=globals s/\(forall a,~YKi rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final/\ YEE entry bs tx msg fence first frames.
Proof.
intros Path Map Rec Keys Run Lo Room C Hp Lim Frames.
destruct(YdAA root start s t rec ret Path Map Rec Keys Run)as(entry&final&out&Re&Me&G&_&_&Keep&Body&End).
exists entry,final,out;split;[exact Re|split;[exact Me|split;[exact G|split;[exact Keep|split;[exact Body|split;[exact End|]]]]]].
assert(Out:forall a,(w2n a<scratchStart \/w2n rec+104<=w2n a) ->~YKi rec a).
{ intros a Ra(off&Off& ->);rewrite Yo in Ra by lia;lia. }
apply(YfGs s entry bs tx msg fence first hp(rec+n2w 104)%w frames C Map Me Hp Lim).
- intros p r I;destruct(Frames p r I)as(Fr&B);rewrite Yo by lia;auto.
- rewrite(reached_byte_order _ _ _ _ Re),(reached_byte_order _ _ _ _ Path);reflexivity.
- intros k _;rewrite G;reflexivity.
- intros a A;apply Keep,Out;left;exact A.
- intros a A;apply Keep,Out;right;rewrite Yo in A by lia;exact A.
Qed.
Theorem YfGv {F}(s t:state 64 F)ev rec ret bs tx msg fence first frames:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall en z rr,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(rr,z) ->Yah rr ->YEE en bs tx msg fence first frames ->YEE z bs tx msg fence first frames) ->YEE s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->YH p/\w2n ev+280<=w2n r+104) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YEE t bs tx msg fence first frames.
Proof.
intros M Empty Ev Cur Fr Gap Rlow Pro Cs Frames Run.
destruct(YVt _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Cen:YEE en bs tx msg fence first frames).
{ destruct Cs as(Cc&Pk);split.
- apply(YfGl s en bs tx msg fence first frames Cc Pk); [exact(f_equal memaddrs Entry)|exact(f_equal be Entry)|intros k _;rewrite Glo;reflexivity|intros a _;rewrite Mem;reflexivity|intros p r _ a _;rewrite Mem;reflexivity].
- intros p r I;exact(proj1(YfGg s en p r ltac:(unfold Yx;rewrite Mem,Glo;reflexivity)M Men(Pk p r I))). }
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|rewrite Glo;exact Ev].
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|rewrite Glo;exact Cur]. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yah rr/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ (forall k,List.In k Yzf ->FLOOKUP(globals before)k=FLOOKUP(globals z)k) /\ memaddrs before=memaddrs z/\be before=be z/\ forall a,Ye9 ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|split;[exact(f_equal memaddrs S)|split;[exact(f_equal be S)|intros a _;reflexivity]]]]]].
- destruct(Yie handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(Yiq z(strlit "evm_empty")).
refine(YtR _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YoY st u ev rec err rv Yzf handler_registered_keys Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YME st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
destruct(evaluate_invariants _ _ _ _ Hand)as(Du&_&Bu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u), (f_equal memaddrs Res:memaddrs before=memaddrs u),(f_equal be Res:be before=be u).
split;[exact B|split;[reflexivity|split;[exact Cu|split;[|split;[|split]]]]].
+intros k H;rewrite(Keys k H);exact(f_equal(fun g=>FLOOKUP g k)Gs).
+rewrite Du;exact(f_equal memaddrs Hst).
+rewrite Bu;exact(f_equal be Hst).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Kb&Db&Bb&Mb).
destruct(YLn _ _ _ _ Rb Tail)as(G&W).
destruct(evaluate_invariants _ _ _ _ Tail)as(Dt&_&Bt&_).
pose proof(Pro en z rr Site Entry B Flow Cen)as(Cz&Pz).
pose proof Cz as(owns&Rt&_).
pose proof Rt as(hz&_&_&_&Hz&_&HzLim&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall a,(w2n a<scratchStart \/w2n ev+280<=w2n a) ->Ye9 ev rec a).
{ intros a A;split;[intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in A by lia;lia|intro E;subst a;rewrite R32 in A;lia]. }
assert(Kt:forall a,(w2n a<scratchStart \/w2n ev+280<=w2n a) ->memory t a=memory z a).
{ intros a A;rewrite(f_equal memory End:memory t=memory last),<-(Mb a(Away a A)).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2(Away a A)))]. }
pose proof(YI _ _ _ _ B Men)as Mz.
apply(YfGs z t bs tx msg fence first hz(ev+n2w 280)%w frames(conj Cz Pz)Mz(YI _ _ _ _ Run M)Hz HzLim).
- intros p r I;destruct(Frames p r I)as(Fp&Lp);rewrite Off by lia;exact(conj Fp Lp).
- rewrite(f_equal be End:be t=be last),Bt;exact Bb.
- intros k H;rewrite(f_equal globals End:globals t=globals last),G;exact(Kb k H).
- intros a A;apply Kt;left;exact A.
- intros a A;apply Kt;right;rewrite Off in A by lia;exact A.
Qed.
    Lemma YfGw {F}(s:state 64 F)bs tx msg fence first frames frames':Ycx s bs tx msg fence first frames ->(forall x,List.In x frames' ->List.In x frames) ->Ycx s bs tx msg fence first frames'.
Proof. intros(owns&Rt&Res)Sub;exists owns;split;[exact Rt|intros p r I;exact(Res p r(Sub _ I))]. Qed.
  Lemma YCb {F}(s t:state 64 F)p tab b len:Yl s p 136=panSem.Word tab ->memory t(p+n2w 136)%w=memory s(p+n2w 136)%w -> (forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w) ->YeO t p b len ->YeO s p b len.
Proof.
intros P136 K136 Kh(tab' &keys&nodes&ord&cap&T136&K&N&O&C&Small&Heap&Eb&L).
unfold Yl in*;rewrite K136,P136 in T136;injection T136 as<-.
rewrite(Kh 32 ltac:(cbn;auto))in K;rewrite(Kh 40 ltac:(cbn;auto))in N;rewrite(Kh 48 ltac:(cbn;auto))in O;rewrite(Kh 80 ltac:(cbn;auto))in C.
exists tab,keys,nodes,ord,cap;unfold Yl;auto 10.
Qed.
  End QeC.
Module QU2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qao Qab QdL QZ.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import Qae Qad Qbb QU Qao Qat QZ Qa6 Qaa QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f QaS QPr.
Import SourceAllocation.
Import QD7 Qma QfB Qbz Qat QUg Qa3 QwD QLZ QdM QbW.
Import QT QU QaP Qao Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qhy QZ Qff QfX QbK Qbn QDC Qa3 Qub Qwi QLm QsB Qds Qmr QeU Qaa QYz QUg QfB Qbz QwD Qat QaS Qae Qad QdM QbW QfN QdZ Qgz QAt Qkj QbAf QeC Qma.
Open Scope N_scope.
Definition segQ {F}(Q:word 64->N->Prop)(x:state 64 F)(ev:word 64):=forall b len,YeO x ev b len ->Q b len.
  Theorem packet_state_preciseQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->Yu1 s ev rec tail ->Yn s hp ->memaddrs t=memaddrs s ->(forall low,YaK low(globals s) ->YaK low(globals t)) -> (forall a,Yev s ev a ->memory t a=memory s a) -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) -> (forall p r b len,List.In(p,r)tail ->YeO s p b len ->forall a,YC b len a ->memory t a=memory s a) ->segQ Q s ev ->Yu1 t ev rec tail/\segQ Q t ev.
Proof.
intros N Ps Hp Dom Mono Own High Seg Sq;split;[exact(YUt s t root stack ev rec tail hp N Ps Hp Dom Mono Own High Seg)|].
intros b len R;apply Sq;exact(YfGp s t ev rec b len(proj1 Ps)Own R).
Qed.
Theorem swap_keeps_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail i j sp hp rv:nested_frames root stack((ev,rec)::tail) ->Yu1 s ev rec tail ->Yn s hp ->mapped s ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaB s ev rec -> (forall base cap,Yl s ev 8=panSem.Word base ->Yl s ev 232=panSem.Word cap -> (forall l,Yl s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->segQ Q s ev ->Yu1 t ev rec tail/\segQ Q t ev.
Proof.
intros N Ps Hp M I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Place Run.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye0Y s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
pose proof Ps as(Act&Tl&_).
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold YaK in*;rewrite G;exact A.
- intros a A;apply Keep;unfold YmA.
destruct(YTI s ev rec b(w2n c)hp(Yfh s ev rec Act)Fe Hp Floor Fit(Place b c B C)a A)as[X|X];lia.
- intros a A;apply Keep;unfold YmA;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold YmA.
destruct(YIc s p r b0 len a(Yfh s p r(Tl p r In))Rs Cw)as(h2&H2&Lo2&Hi2).
change(w2n Yy)with scratchStart in Hi2;left;lia.
Qed.
Theorem stack_phrase_packetQ {F}(Q:word 64->N->Prop)stmt(s t:state 64 F)root stack ev rec tail l hp fuel r:Yeh(effect_function YcP fuel)stmt=true ->mapped s ->nested_frames root stack((ev,rec)::tail) ->Yu1 s ev rec tail ->Yn s hp ->Y3z s ev rec ->Yl s ev 88=panSem.Word l ->YDP s ev rec l ->evaluate(stmt,s)=(r,t) ->YaZ r ->segQ Q s ev ->Yu1 t ev rec tail/\segQ Q t ev.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
pose proof Live as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(Yub stmt s t ev rec fuel r Check M Fe(proj1 Live)Run Flow)as(_&Keys&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YuS s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,YmS ev rec a ->YuS s ev a ->memory t a=memory s a)by(intros a K A;exact(Yf8w stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->YmS ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YSs Yd8t Yjb YmU];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YTI s ev rec base(w2n cap)hp(Yfh s ev rec Act)Fe Hp Low Fit ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(Yf8x s ev rec hp a(Yfh s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(YIc s p q b len a(Yfh s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.
Theorem exception_keeps_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail hp err rv:nested_frames root stack((ev,rec)::tail) ->Yu1 s ev rec tail ->Yn s hp ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->Ya s(strlit "err")err ->evaluate(Yns,s)=(Some(panSem.Return rv),t) ->segQ Q s ev ->Yu1 t ev rec tail/\segQ Q t ev.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
destruct(YoY s t ev rec err rv[strlit "heap_ptr"]ltac:(vm_compute;reflexivity)M Em Ev Cur Fe Gap Err Run)as(Keys&Keep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->Ye9 ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys _(or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(Yf8u s ev rec hp a(Yfh s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(YIc s p q b len a(Yfh s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb;lia.
Qed.
End QU2.
Module Q3O.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab QdL.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import Qae Qad Qbb Qao Qa6 Qaa QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f QPr.
Import SourceAllocation.
Import QD7 QfB Qsf Qbz QUg Qa3 QwD.
Import QT QN QaP Qao Qaa Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QbD Qaq QDC Qa3 Qub Qwi QLm QsB Qds Qmr QeU Qaa QUg QfB Qsf Qbz QwD Qae Qad Qgz QAt Qkj QeC.
Open Scope N_scope.
Import QU2 QLm Qkj QAt QVr QdU QbD.
Local Opaque Yi guestAst evaluate.
  Lemma YfGx {F} root(start:state 64 F)rootf stack ev rec tail l:mapped start ->nested_frames rootf stack((ev,rec)::tail) ->forall site f args,YcP f=true ->YN site f args ->YcR root start(fun x=>xinv ev rec tail l x)site f args.
Proof.
intros M N site f args Se Here x p ls rt r t At Lx Enter Body Fl.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Lx as(Sx&Px&Plx&L88).
destruct(Y6h root start ev rec l M Fe Gap site f args Se Here x p ls rt r t At(conj Sx(conj Plx L88))Enter Body Fl)as(St&Plt&L88t).
split;[exact St|split;[|exact(conj Plt L88t)]].
destruct(YTb x ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&Stk) &Bank&Rx).
pose proof Stk as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(YEH root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_&Keys&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YuS x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,YmS ev rec a ->YuS x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(YDC root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->YmS ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
apply(YUt x t rootf stack ev rec tail hp N Px Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Body)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YSs Yd8t Yjb YmU];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YTI x ev rec base(w2n cap)hp(Yfh x ev rec Act)Fe Hp Low Fit ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(Yf8x x ev rec hp a(Yfh x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros pp q b len In Rs a Cw.
destruct(YIc x pp q b len a(Yfh x pp q(Tl pp q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.
Import QxP QeC Qsf.
  Lemma YfGy {F} root(start:state 64 F)rootf stack ev rec tail l bs tx msg fence first:mapped start ->nested_frames rootf stack((ev,rec)::tail) ->forall site f args,YcP f=true ->YN site f args ->YcR root start(fun x=>xinv ev rec tail l x/\Ycx x bs tx msg fence first((ev,rec)::tail))site f args.
Proof.
intros M N site f args Se Here x p ls rt r t At(Lx& (owns&Rt&Res))Enter Body Fl.
split;[exact(YfGx root start rootf stack ev rec tail l M N site f args Se Here x p ls rt r t At Lx Enter Body Fl)|].
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YTb x ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&Stk) &Bank&Rx).
pose proof Stk as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(YEH root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_&Keys&Words).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YuS x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,YmS ev rec a ->YuS x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(YDC root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->YmS ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
assert(Owned:forall a,Yev x ev a ->memory t a=memory x a).
{ intros a A.
pose proof(YTI x ev rec base(w2n cap)hp(Yfh x ev rec Act)Fe Hp Low Fit ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(Yf8x x ev rec hp a(Yfh x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia]).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
pose proof Rt as(h&old&fresh&warm&H&Ah&Hi&_).
assert(Kin:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YSs)by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];cbv[YSs Yd8t Yjb YmU];cbn;auto 12).
exists owns;split.
- apply(YGk x t bs tx msg fence first h h owns Rt H); [unfold Yn in*;rewrite(Keys _(Kin _(or_introl eq_refl)));exact H|exact Ah|lia|exact(Keys _(Kin _(or_intror(or_introl eq_refl))))|exact(Keys _(Kin _(or_intror(or_intror(or_introl eq_refl)))))|exact Dom|exact Be|].
intros a A;apply Words;change(w2n Yy)with scratchStart in Hi;lia.
- intros pp q[E|I]b len Seg.
+injection E as E1 E2;subst pp q.
pose proof Act as(tab&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
pose proof Order as(O1&O2&O3&O4&O5).
apply(Res ev rec(or_introl eq_refl)b len);apply(YCb x t ev tab b len P136);[|intros i Ii|exact Seg].
*apply Owned;left;exists tab;split;[exact P136|right;left;reflexivity].
*apply Owned;left;exists tab;split;[exact P136|right;right;left].
rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+destruct(Ymd _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(Yfh x pp q(Tl pp q I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
apply(Res pp q(or_intror I)b len);apply(YCb x t pp tab' b len Q136);[|intros i Ii|exact Seg].
*apply KH;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*apply KH;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
End Q3O.
Module QbBw.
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
Import QJ QG Qab QaM QaX QaP Qw8 Qau.
Import QbP QazV Qng.
Definition YfGz(p:prog 64):=match p with Assign Global k(Op asm.Sub _) =>bool_decide(k=journal_key)|_=>false end.
Definition YfH0(p:prog 64):=match p with Seq a _=>YfGz a|_=>false end.
Example decrement_origins:YqB YfGz journal_body/\YqB YfH0 YEF.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfH1 {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YeZU s ->exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\0<w2n n.
Proof.
intros C At;destruct decrement_origins as(A&B).
destruct(YkS _ _ _ _ _ A C At eq_refl)as(body&AtBody&Step).
destruct(YkS _ _ _ _ _ B C AtBody eq_refl)as(head&AtHead&Enter).
change(child_run(Seq YeZU journal_tail)body YeZU s)in Step;inversion Step;subst.
change(child_run(While Qng.journal_guard journal_body)head journal_body s)in Enter;inversion Enter;subst.
match goal with G:eval _ Qng.journal_guard=Some(ValWord _),Nz:_<>n2w 0|- _=>destruct(Yaps _ _ G Nz)as(snap&n&S&N&Less);exists n;split;[exact N|lia]end.
Qed.
End QbBw.
Module QbBx.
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
Import Qaf QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab QaM QaX QaE QaP Qw8 Qau.
Import Qng QaCn ProtectedGlobal Qag QaW.
Import Qaxg QazW.
Definition YfH2(p:prog 64):=match p with Assign Global k(Op asm.Add _)=>bool_decide(k=journal_key)|_=>false end.
Definition YfH3(p:prog 64):=match p with If(Cmp asm.NotLower(Var Global k)(Var Global c))_ _=>bool_decide(k=journal_key)&&bool_decide(c=cap_key)|_=>false end.
Definition YfH4(f:funname):=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "memcpy")||bool_decide(f=strlit "trap_with").
Definition YfH5 live p:=YfH3 p||(live&&keeps_key journal_key YfH4 p).
Fixpoint checks_room(live:bool)(p:prog 64):bool:= (negb(YfH2 p)||live) &&match p with|Seq a b=>checks_room live a&&checks_room(YfH5 live a)b|If _ a b=>checks_room live a&&checks_room live b|Dec _ _ _ a=>checks_room live a|DecCall _ _ f _ a=>checks_room(live&&YfH4 f)a|While _ a=>checks_room false a|Call(Some(_,Some(_,(_,a))))_ _=>checks_room false a|_=>true end.
Definition YfH6(d:funname*(list(varname*shape)*(prog 64*shape))):=checks_room false(fst(snd(snd d))).
Example room_checks:forallb YfH6(functions guestAst)=true/\ forallb(entry_ok journal_key YfH4)(functions guestAst)=true/\ YeM YfH3 QG.entry_call=[Qw8.journal_guard;YeK0].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst checks_room YfH6.
Lemma YfH7 {F}(s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->checks_room false b=true.
Proof.
intros C(vs&A&L&Tick);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
assert(Table:forall fs,forallb YfH6 fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(q,rt)) ->checks_room false q=true).
{ intros fs T Found;rewrite FLOOKUP_FUPDATE_LIST in Found;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate Found];injection Found as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;apply forallb_forall with(x:=(f,(ps,(q,rt))))in T;assumption. }
apply(Table(functions guestAst));[exact(proj1 room_checks)|unfold Yi in D;exact D].
Qed.
Local Opaque Yi guestAst.
Definition has_room {F}(s:state 64 F):=exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbO.
Lemma YfH8 {F}(start s t:state 64 F)live a:code start=Yi ->YeZa(globals start) ->reached QG.entry_call start a s ->evaluate(a,s)=(None,t) ->(live=true ->has_room s) ->YfH5 live a=true ->has_room t.
Proof.
intros C Seed At E Was H;unfold YfH5 in H;apply orb_true_iff in H as[G|Old].
- pose proof(Yc3 YfH3 _ _ _ _ C At G)as Sites;rewrite(proj2(proj2 room_checks))in Sites.
destruct(YeZb start C Seed _ _ At)as(cap&V&Size);pose proof(YJ _ _ C _ _ At)as Cs.
destruct Sites as[<-|[<-|[]]];[destruct(Yd2q s t cap Cs V E)as(-> &n&N&L)|destruct(YeK1 s t cap Cs V E)as(-> &n&N&L)];exists n;split;[exact N|lia|exact N|lia].
- apply andb_true_iff in Old as[On Keep];destruct(Was On)as(n&N&Size);exists n;split;[|exact Size].
rewrite(Yap _ _(proj1(proj2 room_checks))(a,s)(YJ _ _ C _ _ At)Keep _ _ E);exact N.
Qed.
End QbBx.
Module QbBy.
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
Import Qaf QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab QaM QaX QaP Qau.
Import Qng QaCn ProtectedGlobal Qag.
Import QbBx QazW.
Local Opaque guestAst Yi.
Lemma YfH9 {F}(start:state 64 F):code start=Yi ->YeZa(globals start) ->forall p s,reached QG.entry_call start p s ->exists live,checks_room live p=true/\(live=true ->has_room s).
Proof.
intros C Seed p s At;induction At as[|p u q z At IH Step].
{ exists false;split;[reflexivity|discriminate]. }
destruct IH as(live&Check&Room);pose proof(YJ _ _ C _ _ At)as Cu.
destruct Step;cbn[checks_room YfH2 negb orb andb]in Check;repeat rewrite andb_true_iff in Check.
- exists live;split;[exact Check|exact Room].
- exists live;split;[tauto|exact Room].
- eexists;split;[exact(proj2 Check)|eapply YfH8;[exact C|exact Seed|eapply reached_child;[exact At|apply seq_left_run]|eassumption|exact Room]].
- exists live;destruct(negb _);split;tauto.
- exists false;split;[eapply YfH7;eassumption|discriminate].
- exists false;split;[eapply YfH7;eassumption|discriminate].
- exists false;split;[exact Check|discriminate].
- exists false;split;[exact Check|discriminate].
- exists false;split;[exact Check|discriminate].
- exists(live&&YfH4 f);split;[exact Check|].
intros Flag;apply andb_true_iff in Flag as[On Allowed];destruct(Room On)as(n&N&Size);exists n;split;[|exact Size].
pose proof(YBv journal_key YfH4(proj1(proj2 room_checks))_ _ _ _ _ _ Cu H Allowed)as K.
lazymatch type of H0 with evaluate(?b,?en)=(_,?fin)=>change(FLOOKUP(globals fin)journal_key=Some(ValWord n));rewrite(Yap _ _(proj1(proj2 room_checks))(b,en)Cu K _ _ H0);exact N end.
Qed.
End QbBy.
Module QbBz.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV QbQ QYI QoB.
Import alignment.
Import Qm7 Qng QaE Q6F.
Definition YfHA driver:=fold_left YRi Ybr5(Ybr4 driver|+(strlit "state_restore",Yapu YbO)).
Local Opaque YavS Ybr2 Ybr3 Yi Yh guestAst YaN.
Definition YfHB:=YaN(YfHA YcLf)(strlit "process_message_call").
End QbBz.
Module QbC0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qr8 Qi2 QbY Qe4 QyM Qm7 QbQ.
Import HostMemory.
Import FrameIterationWork.
Import Qk8 Qyw Qva QyR Qqm QxZ QgV QCD QaR.
Import words.
Import Qa4 QBW Qex Qa3.
Import Parameters.
Import QCD QjU Qm7 QbBz.
Definition YfHC:=Eval vm_compute in match YfHB with Some n=>n|None=>0 end.
Definition YfHD:=Y9g YfHC Ybqy.
Definition YfHE:=Eval vm_compute in match YfHD with Some n=>n|None=>0 end.
Local Opaque YaN Ybr6 YbY Y9g Yany YfHC YfHE Ybqv Ybqy YcD7 Ybt8.
End QbC0.
Module QbC1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qao QZ Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QZ QaU Qbn Qaj QM2 Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QlW QK7 Qc2 Qbm QarB Qbc QbL Qa3D.
Import QarG.
Import QarE QarA QarC QarD QarF QarH QarI QarJ QdD QadJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfHF {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(Yhl u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl);exact(YdBu en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage M Fr eq_refl eq_refl Height FitsI FitsJ(Yhl s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBb(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YfHG {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first account storage:mapped x ->YH ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->YgF x ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye0k key a b,x)=(r,t) ->Yah r ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(H:eval x(Ybb(strlit "ev")16)=Some(ValWord sp))by(apply(Ye4 x ev _ _ V);[apply(Ycn x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(Ye0g key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[Ye0g eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ye0h key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ye0h;change(match eval x(Ybb(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(Ye0g key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ye0k in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(Yhl x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(Ye0i a b,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YfHF x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
*pose proof(YfHF x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(Ytl Ye0j u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first account storage eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem YfHH {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "imm")imm ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye0q,s)=(r,t) ->Yah r ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Ye0q in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdD(arithmetic_reader 1)(Yb3 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:YgF u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(YdBp s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(Ye0o en u imm v eq_refl Body)as(idx& -> &Small).
lazymatch type of E with context[evaluate(Ye0p,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0p,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with|- YgF ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yhl last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YfHG x last ev rec(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(Yhl u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- YgF ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yhl u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YfHI {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye0s,s)=(r,t) ->Yah r ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye0s in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdD(arithmetic_reader 1)(Yb3 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:YgF u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(YdBp s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(YfD v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Ye0q,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0q,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- YgF ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yhl last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YfHH x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval(Yhl u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- YgF ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yhl u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YfHJ {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yah r ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye0s,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ytl _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Flow).
- exact(YfHI x t ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(YI _ _ _ _ Charge M)Fr(Ytl _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
Theorem YfHK {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye11,s)=(r,t) ->Yah r ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ye11 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdD(arithmetic_reader 1)(Yb3 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:YgF u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(YdBp s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
pose proof(Yadh false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ye10,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye10,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "mx")(YTs false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(Yadl false i j)as Bound;cbn iota in Bound.
match goal with|- YgF ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yhl last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YfHG x last ev rec(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YTs false i j)res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(Yhl u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- YgF ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yhl u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YfHL {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->w2n imm<256 ->let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye18,s)=(r,t) ->Yah r ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ye18 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye14,s))as[[err|]x]eqn:Branch in Run.
- injection Run as<- <-;exact(Ytl Ye14 s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage eq_refl M Fr Live Branch Flow).
- pose proof(Ye17 s x _ _ Q R Branch)as Facts.
pose proof(Ye0z imm Small)as Fit;unfold Ye0x in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;destruct Facts as(E&I&J);destruct Fit as(Bi&Bj);exact(YfHK x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first account storage(YI _ _ _ _ Branch M)Fr I J Bi Bj(Yhl s x ev rec bs pl rows n bo arr tx log builder msg fence first account storage E Live)Run Flow).
Qed.
Theorem YfHM {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye1A,s)=(r,t) ->Yah r ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ye1A in Run;destruct(Ye1B _ _ _ _ _ _ _ K Run)as(t1&E1&F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(Ye1B _ _ _ _ _ _ _ Q E1)as(t2&E2&F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(Ye1B _ _ _ _ _ _ _ R E2)as(t3&E3&F3).
destruct(Ye1B _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4&E4&F4).
destruct(Ye1B _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5&E5&F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Yhl t5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage ltac:(congruence)).
exact(YfHL s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage M Fr Small eq_refl eq_refl(Yhl s s5 ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)E5 Flow).
Qed.
Lemma YfHN {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye1E,s)=(r,t) ->Yah r ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Small Live E Good;unfold Ye1E in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye1D,s))as[[err|]x]eqn:G in E.
- injection E as<- <-;exact(Ytl Ye1D s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[Ye1D Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_&&_)%bool in G|];discriminate.
- now injection G. }
exact(YfHM s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage M Fr Imm Small Live E Good).
Qed.
Theorem YfHO {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye1G,s)=(r,t) ->Yah r ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye1G in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdD(arithmetic_reader 1)(Yb3 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:YgF u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(YdBp s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye0w en u v Body)as(imm& -> &Small).
lazymatch type of E with context[evaluate(Ye1E,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1E,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- YgF ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yhl last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YfHN x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval Small(Yhl u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- YgF ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yhl u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YfHP {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yah r ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye1G,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ytl _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Flow).
- exact(YfHO x t ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(YI _ _ _ _ Charge M)Fr(Ytl _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End QbC1.
Module QbC2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdD QadH QadU QbC1 QgR.
Theorem YfHQ {F}(s t:state 64 F)b bs pl rows n bo arr tx log builder msg fence first: (b=231 \/b=232) ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YmQ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Choices Fetch M(ev&rec&a&st&Fr&Low&Gap&Live)Call.
exists ev,rec,a,st;refine(conj Fr(conj Low(conj Gap _))).
apply(YdBr s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first a st Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaY s(n2w b))in*.
pose proof(Yhl s en ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Live)as Le.
destruct Choices as[E|E];subst b.
- apply(YdCM en z(n2w 231)(strlit "op_swapn")(Yh guestFn_op_swapn)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;assert(H:FLOOKUP Yi(strlit "op_swapn")=Some([],(Yh guestFn_op_swapn,One)))by(vm_compute;reflexivity);rewrite H;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;exact(YfHJ entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yhl en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body Good).
- apply(YdCM en z(n2w 232)(strlit "op_exchange")(Yh guestFn_op_exchange)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;assert(H:FLOOKUP Yi(strlit "op_exchange")=Some([],(Yh guestFn_op_exchange,One)))by(vm_compute;reflexivity);rewrite H;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;exact(YfHP entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yhl en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body Good).
Qed.
End QbC2.
Module QbC3.
Import Base Classical.
Import words.
Import QgR QadV.
Import panSem.
Open Scope N_scope.
Definition YfHR:list nat:= [4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.
  Definition YfHS(i:nat):=if List.existsb(Nat.eqb i)YfHR then true else YdCQ(N.of_nat i).
Lemma YfHT:List.forallb YfHS(List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfHU {F}(s:state 64 F)(op:word 8):~Yf6E s op ->List.In(N.to_nat(w2n op))YfHR.
Proof.
intros Other.
pose proof YfHT as Check.
apply List.forallb_forall with(x:=N.to_nat(w2n op))in Check.
2:{ apply List.in_seq;pose proof(w2n_lt op)as Bound;change(w2n op<256)in Bound;lia. }
unfold YfHS in Check;rewrite N2Nat.id in Check.
destruct(List.existsb _ _)eqn:E.
- apply List.existsb_exists in E as(i&Inside&Equal).
apply Nat.eqb_eq in Equal;now rewrite Equal.
- exfalso;apply Other;left;now left.
Qed.
End QbC3.
Module QbC4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq Qa4 QaR QgR Qcu QE6.
Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let live:=@YmQ F bs pl rows n bo arr tx log builder msg fence first.
End Finish.
End QbC4.
Module QbC5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq Qa4 QaR QgR Qcu QE6.
Import extra.
Import QbC4.
Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let live:=@YmQ F bs pl rows n bo arr tx log builder msg fence first.
End Finish.
End QbC5.
Module QbC6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq Qa4 QaR.
Section Initialized.
Context {F:Type}.
Variable start:state 64 F.
End Initialized.
End QbC6.
Module QbC7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq Qa4 QaR QgR QbC3 QbC5 QbC4 Qcu.
Definition YfHV:=List.filter(fun i=>negb(Nat.eqb i 231||Nat.eqb i 232))YfHR.
Section DriverRows.
Context {F:Type}.
Variable head:state 64 F.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let live:=@YmQ F bs pl rows n bo arr tx log builder msg fence first.
End DriverRows.
End QbC7.
Module QbC8.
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
Import QN QT QJ Qaf Qf9 Qw7 Qvn Qeg.
Import alignment.
Import QaP QN1 QrL Qvn Qf9 Qw7 QG QJ Qav QQ QaX QU QN QT Qac Qag Qaf QY.
Import ProtectedGlobal.
Import QM1 QcC QFt QbL.
Import QNy QLD QKg Qaq QaW QIJ Qeq Qaa QI1 QN3 QN2 QJs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Division.
Variable wide:bool.
Let arith_body:=if wide then Yh guestFn_u256_mulmod else Yh guestFn_u256_divmod.
Example arith_writers_checked:effect_body YcTG(fun _ _=>false)(returning_tree YeSQ 12)arith_body=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Definition YfHW {F}(en:state 64 F) (ws:word64):= (forall u,reached arith_body en(Yh guestFn_u256_to_digits)u ->exists p,Ya u(strlit "p")p/\w2n p+64<=w2n ws+640) /\ (forall u,reached arith_body en QFt.scan_body u ->exists buf m,FLOOKUP(globals u)(strlit "u256_ws")=Some(ValWord ws) /\Ya u(strlit "u")buf/\Ya u(strlit "m")m/\ YRx u(strlit "d") /\w2n m<=16).
Theorem YfHX {F}(en z:state 64 F)ws a rv:mapped en ->w2n ws+640<=w2n a ->YfHW en ws ->evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Bound(Pack&Dig)Run.
assert(Front:Ybki arith_body en a YeSQ).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look(Yh guestFn_u256_to_digits).
destruct(Pack _ At)as(p&Ptr&Fit).
apply(Yaek _ _ _ digit_offsets u t p a(Some(panSem.Return v))Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look(Yh guestFn_trap_with);exact(f_equal(fun mem=>mem a)(Yaeg u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look(Yh guestFn_digits_divmod).
destruct(Dig _ At)as(buf&m&W&U&L&N&Cap).
exact(YeSG u t ws buf m a v(path_mapped _ _ _ _ M At)W U L N Cap Bound Body). }
exact(Ybkk _ en a(proj1 M)YcTG(fun _ _=>false) (returning_tree YeSQ 12)(YcTI _ _ en a(proj1 M)Front 12)(YcTH _ en a)ltac:(intros;discriminate)_ arith_writers_checked _ _ _(reached_root _ _)Run Logic.I).
Qed.
Theorem YfHY {F}(en u:state 64 F):code en=Yi ->reached arith_body en QFt.scan_body u ->exists buf m,Ya u(strlit "u")buf/\Ya u(strlit "m")m/\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark&_&Decls&Parents&_).
destruct(Ygi(YctA false)(fun _=>false)(fun f=>bool_decide(f=Y7I false))Decls Parents _ en u _ C(ltac:(destruct wide;reflexivity):excludes_site(Yip(YctA false)(fun _=>false))(fun _=>true)arith_body=true)ltac:(destruct wide;reflexivity)R Mark)as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call& (vs&Args&Lookup&_) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All&Root);pose proof(YaU _ _ All arith_body _ _ _ C ltac:(destruct wide;reflexivity)At)as Good.
assert(Count:YeSp args=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];change(negb(YeSp args)=false)in Good;now apply negb_false_iff in Good. }
destruct(YeSr st args vs Count Args)as(inp&m&d& -> &Cap).
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some(Yb0D,(QFt.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(YJ _ _ C _ _ At)in Lookup.
destruct(YeSs _ _ _ _ _ _ _ _ Fn Lookup)as(buf&U&L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Import Qeq QKg.
Theorem YfHZ {F}(en z:state 64 F)ws a rv:mapped en ->FLOOKUP(globals en)Yib=Some(ValWord ws) ->w2n ws+640<=w2n a -> (forall u,reached arith_body en(Yh guestFn_u256_to_digits)u ->exists p,Ya u(strlit "p")p/\w2n p+64<=w2n ws+640) -> (forall u,reached arith_body en QFt.scan_body u ->YRx u(strlit "d")) ->evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M W Room Pack Nonzero Run;apply(YfHX en z ws a rv M Room);[split;[exact Pack|]|exact Run].
intros u R;destruct(YfHY en u(proj1 M)R)as(buf&m&U&L&Cap).
exists buf,m;split;[|exact(conj U(conj L(conj(Nonzero u R)Cap)))].
change(FLOOKUP(globals u)Yib=Some(ValWord ws)).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(proj1 M) (ltac:(destruct wide;reflexivity):keeps_key Yib YLZ arith_body=true)R));exact W.
Qed.
Theorem YfHa {F}(start en u:state 64 F):code start=Yi ->reached QG.entry_call start arith_body en ->reached arith_body en QFt.scan_body u ->YRx u(strlit "d").
Proof.
intros C Root R;pose proof(YJ _ _ C _ _ Root)as Ce;destruct(digits_body_origin false)as(Mark&_&Decls&Parents&_).
destruct(Ygi(YctA false)(fun _=>false)(fun f=>bool_decide(f=Y7I false))Decls Parents _ en u _ Ce(ltac:(destruct wide;reflexivity):excludes_site(Yip(YctA false)(fun _=>false))(fun _=>true)arith_body=true)ltac:(destruct wide;reflexivity)R Mark)as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct scalar_divisor_catalogue as(All&Safe&Four&Wide);pose proof(YaU _ _ All arith_body _ _ _ Ce ltac:(destruct wide;reflexivity)At)as Good.
assert(Sel:YeSk p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];lazymatch type of Good with YeSl ?q=false=>change(negb(YeSk q)=false)in Good end;now apply negb_false_iff in Good. }
apply orb_true_iff in Sel as[Pk|P].
- pose proof(Yc3 _ _ _ _ _ C Full Pk)as I;rewrite(proj2(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[]].
change(strlit "digits_divmod"=Y7I false/\ Yb0F=args)in Call;destruct Call as[_<-].
exact(YeSn st(strlit "b")8 _ _ _(YJ _ _ C _ _ Full)Entry(Ycs1 _ _ C Full)).
- apply orb_true_iff in P as[P|P];pose proof(Yc3 _ _ _ _ _ C Full P)as I;[rewrite Four in I|rewrite Wide in I];destruct I as[<-|[]];destruct Call as[_<-];[exact(YeSn st(strlit "m")4 _ _ _(YJ _ _ C _ _ Full)Entry(YeSc true _ _ C Full))|exact(YeSn st(strlit "m")16 _ _ _(YJ _ _ C _ _ Full)Entry(YeSc false _ _ C Full))].
Qed.
Theorem YfHb {F}(start en z:state 64 F)ws a rv:mapped start ->reached QG.entry_call start arith_body en ->FLOOKUP(globals en)Yib=Some(ValWord ws) ->w2n ws+640<=w2n a ->evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Room Run;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as Ce.
apply(YfHZ en z ws a rv Me W Room);[|intros u R;exact(YfHa start en u(proj1 M)Root R)|exact Run].
intros u R;destruct(digits_body_origin true)as(Mark&_&Decls&Parents&_).
destruct(Ygi(YctA true)(fun _=>false)(fun f=>bool_decide(f=Y7I true))Decls Parents _ en u _ Ce(ltac:(destruct wide;reflexivity):excludes_site(Yip(YctA true)(fun _=>false))(fun _=>true)arith_body=true)ltac:(destruct wide;reflexivity)R Mark)as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct scalar_pack_catalogue as(All&Safe&Pack);pose proof(YaU _ _ All arith_body _ _ _ Ce ltac:(destruct wide;reflexivity)At)as Good.
assert(Sel:YeSv p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];lazymatch type of Good with YeSw ?q=false=>change(negb(YeSv q)=false)in Good end;now apply negb_false_iff in Good. }
assert(Fit:w2n ws+640<dimword 64)by(pose proof(w2n_lt a);lia).
assert(Wst:FLOOKUP(globals st)Yib=Some(ValWord ws))by(rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _ Ce(ltac:(destruct wide;reflexivity):keeps_key Yib YLZ arith_body=true)At));exact W).
apply orb_true_iff in Sel as[Pk|P].
- pose proof(Yc3 _ _ _ _ _(proj1 M)Full Pk)as I;rewrite(proj1(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[<-|[]]]; [exact(YeSy false start st args ls rt ws(proj1 M)Full Wst Call Entry Fit)|exact(YeSy true start st args ls rt ws(proj1 M)Full Wst Call Entry Fit)].
- apply existsb_exists in P as(k&_&P);pose proof(Yc3 _ _ _ _ _(proj1 M)Full P)as I.
rewrite(Pack k)in I;destruct I as[<-|[]];exact(YeSz k start st args ls rt ws(proj1 M)Full Wst Call Entry Fit).
Qed.
End Division.
End QbC8.
Module QbC9.
Import QaC Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qao Qbu Qbb QaK QadD Qjm QcN Qfk Qb0 QvW.
Lemma YfHc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfs s hp child a b ->Ybh s child msg ->YH child ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->Yfs t hp child a b/\Ybh t child msg.
Proof.
intros G R L Fr Dom Byte Around;pose proof R as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
destruct(YdBa s bs pl rows n bo arr tx log builder msg fence first child hp a b G R(proj1 L)(proj2 L))as(A&B).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(YkW bs pl rows n bo arr tx log builder fence first)as O.
assert(P:forall r,YaR s hp r ->Yav owns r ->YaR t hp r).
{ intros r Row Sep;apply(YeU s t hp r Row Dom Byte);intros base len addr Seg(Start&End);apply Around;specialize(Sep _ _ base len O Seg);pose proof(YerA s hp r bs base len(proj1 Row)Seg Sep);lia. }
pose proof G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_).
assert(KeepC:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply Around;destruct Fr as(Floor&End&_);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory s)msg off).
{ intros off Small;unfold Y8;f_equal;apply Around;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
split;[unfold Yfs;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybh in*;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
Import QdD Qej Qcn QaG QbK.
Theorem YfHd {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:YH ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr Gl Dom Byte W((Ev&Cur&Empty&St) &G& (hp&Rows) &Links).
pose proof(YfHc s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr Dom Byte W)as(Rt&Lt).
pose proof(YerB s t _ _ _ _ _ _ _ _ _ _ _ _ G Gl Dom Byte W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->Yl t ev off=Yl s ev off).
{ intros off Small;unfold Yl;apply W.
destruct G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_);destruct Fr as(Floor&End&_).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ya7,YF,empty_word,Yg8 in*;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End QbC9.
Module QbCA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaf.
Import Qa2 RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 QaU Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko SiteTracker.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QQ.
Import extra.
Import QaM QG.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbC8 QbC9 QdD Qa2 Qq0 Qeq QaU.
Definition arithmetic_kernel(wide:bool):=if wide then Yh guestFn_u256_mulmod else Yh guestFn_u256_divmod.
Theorem YfHe {F} wide(start s t:state 64 F)ev rec ws r bs pl rows n bo arr tx log builder msg fence first a b:mapped start ->reached QG.entry_call start(arithmetic_kernel wide)s ->YH ev ->FLOOKUP(globals s)Yib=Some(ValWord ws) ->w2n ws+640<=w2n bs ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(arithmetic_kernel wide,s)=(r,t) ->Yah r ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M At Fr Ws Fit L Run Flow;pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro key.
exact(YbN key _(YbK key 8)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t r C Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YfHd s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Gl Dom Byte);[|exact L].
intros addr Above;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YfHb wide start s t ws addr rv M At Ws ltac:(lia)Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yk6 _(YkE 14)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t _ C Run).
Qed.
End QbCA.
Module Q9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao QaG Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal QY.
Import Qff QfX Qak QbD Qaq Qac Qaf QeU QaF Qaj Qmn Qnb Qk1.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdH QTZ QVk QdD QbCA Qeq QC7 QgH QadH.
Definition division_boundary(f:mlstring):=YcP f||bool_decide(f=strlit "u256_divmod") ||bool_decide(f=strlit "u256_mulmod").
Definition YfHf op:=Yxy division_boundary 5 op.
Section ArithmeticDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qau.table_instance.
Let P:=fun x:state 64 F=>YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YH ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yib=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.
Lemma YfHg site f args:YcP f=true ->YN site f args ->YcR Yz s P site f args.
Proof.
intros Check Here;pose proof(path_mapped _ _ _ _ M Root)as Ms.
intros x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbK k 7 f((proj1(forallb_forall _ _))Ks f(YCs f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd9D x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd9C(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YEj x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd9B(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdBg x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdBh(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr(YnM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YEj x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdBo(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width(YnM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
Qed.
Lemma YfHh site f args:division_boundary f=true ->YN site f args ->YcR Yz s P site f args.
Proof.
intros B Here;unfold division_boundary in B;repeat rewrite orb_true_iff in B.
destruct B as[[Stack|Div]|Mul];[exact(YfHg _ _ _ Stack Here)|apply bool_decide_spec in Div;subst f|apply bool_decide_spec in Mul;subst f];intros x p ls rt o z Visit L Enter Run Good;pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C;pose proof Enter as(vs&_&Look&_).
- assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(arithmetic_kernel false,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(arithmetic_kernel false)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
apply(YfHe false start _ z ev rec ws o bs pl rows n bo arr tx log builder msg fence first a b M(reached_trans _ _ _ _ _ _ Root Entry)Fr);[|exact Fit|exact(Yhl x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run|exact Good].
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yib YLZ Yz=true)Entry));exact Ws.
- assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(arithmetic_kernel true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(arithmetic_kernel true)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
apply(YfHe true start _ z ev rec ws o bs pl rows n bo arr tx log builder msg fence first a b M(reached_trans _ _ _ _ _ _ Root Entry)Fr);[|exact Fit|exact(Yhl x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run|exact Good].
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yib YLZ Yz=true)Entry));exact Ws.
Qed.
Theorem YfHi(t:state 64 F)op:YfHf op=true ->eval s Yaq=Some(ValWord op) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YdBr s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold YfHf,Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=YaY s op)in*;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YGY _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YlD _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdBp x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(Yvj Yz s P Transport _(YpZ _ _ P Transport division_boundary YfHh Ms 5)Ms leaf Check en r z At _ Body _).
- exact(Yhl s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End ArithmeticDispatch.
Example arithmetic_dispatch_bytes:List.forallb(fun i=>YfHf(n2w i))[4;5;6;7;9]=true.
Proof. vm_compute;reflexivity. Qed.
End Q9c.
Module QbCB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaF Qao FrameIterationWork.
Import Parameters.
Import Qbq Qa4 QaR QgR QbC5 QbC4 Qcu QbC7.
Import SourceSemantics.
Import Q9c QlC Qah.
Definition YfHj:list N:=[4;5;6;7;9].
Definition YfHk:=List.filter(fun i=>negb(existsb(N.eqb(N.of_nat i))YfHj))YfHV.
Theorem YfHl input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->List.In(w2n op)YfHj ->eval s Yaq=Some(ValWord(w2w(op:word 8))) ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YmQ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct(Y73 input ctxt s0 k s D Site)as(block&ws&B&W&Fit).
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ In)as Check.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfHi start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ Check Fetch Lo Gap L Call).
Qed.
End QbCB.
Module QbCC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaj Qdu Qbn Qbj Qaq Qac.
Import QfM SiteTracker.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YhW root start P site f args.
Hypothesis mapped_start:mapped start.
Theorem YfHm:Ye8 Yqd allow root=true ->forall r t,P start ->evaluate(root,start)=(r,t) ->YaZ r ->P t.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YI q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(Calls:forall site f args,allow f=true ->YN site f args ->YhW root start Lift site f args).
{ intros site f args Write Here x b ls rt r t At L Enter E Flow.
pose proof(Yaa _ _ _ _ At)as Reach.
pose proof(path_mapped _ _ _ _ mapped_start Reach)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ Reach)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ Reach)|reflexivity]]. }
intros r t Init E Flow.
destruct(Run root start r t(reached_root _ _)E)as(D&B);apply(Get t D B).
eapply(ProofBatch0063.QfM.YdgS root start Lift Same(proj1 mapped_start)allow Calls root Check start r t).
- constructor.
- exists start;auto.
- exact E.
- exact Flow.
Qed.
End effect_proof.
End QbCC.
Module QbCD.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qby.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa Qhf QbY Qab Qay Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qao Qbb QdD Qej Qcn QaG QbK QIR Qec Qaiq Qa9 Qay.
Theorem YfHn {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b ret:YH ev ->code s=Yi ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr C Key Ord((Ev&Cur&Empty&St) &G& (hp&Rows) &Links)Run.
destruct Ord as(Lo&Hi).
destruct(YjT s t(YD bs)ret C Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Gl&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YdBf s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr(conj Lo Hi)Dom Byte W)as(Rt&Lt).
pose proof(YdZw s t _ _ _ _ _ _ _ _ _ _ _ _ G Lo Hi Gl Dom Byte W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->Yl t ev off=Yl s ev off).
{ intros off Small;unfold Yl;apply W;right.
destruct G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_);destruct Fr as(Floor&End&_).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ya7,YF,empty_word,Yg8 in*;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End QbCD.
Module QbCE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QfX Qak QbD Qa9 Qaf QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdD QbCD Qcg Qq0.
Definition YfHo(f:mlstring):=bool_decide(f=strlit "sk_make").
Section TransientRead.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qau.table_instance.
Let P:=fun x:state 64 F=>YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis Ms:mapped s.
Hypothesis Fr:YH ev.
Hypothesis Order:Yal bs tx.
Hypothesis Keys:forall q u,reached Yz s q u ->installed_key_address u.
Lemma YfHp:Yej Yz s P(Yh guestFn_get_transient_storage).
Proof.
refine(Yvj Yz s P(fun x y=>YdBp x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)YfHo _ Ms _ _).
2:vm_compute;reflexivity.
intros site f args Check Here x p ls rt r z At L En Run Flow;apply bool_decide_spec in Check;subst f.
pose proof(YJ _ _(proj1 Ms)_ _ At)as C.
assert(D:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C D Look)as ->.
destruct(Keys _ _ At)as(bs' &B&K).
pose proof L as(_& (hp&old&fresh&warm&Ptr&Al&Limit&BsF&TxF&Mf&Top&First&Bs&_) &_).
rewrite Bs in B;injection B as<-.
destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- apply(YfHn(set_locals ls(dec_clock x))z ev rec bs pl rows n bo arr tx log builder msg fence first a b ret Fr C K Order);[exact(Yhl x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yk6 _(YkE 6) (Yh guestFn_sk_make)ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x))z _ C Run).
Qed.
End TransientRead.
End QbCE.
Module QbCF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq.
Import Qa2 RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QaU SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL Qq1 Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Fixpoint nocall(f:mlstring)(p:prog 64):bool:=match p with|Dec _ _ _ b|While _ b=>nocall f b|Seq a b|If _ a b=>nocall f a&&nocall f b|DecCall _ _ g _ b=>negb(bool_decide(g=f)) &&nocall f b|panLang.Call k g _=>negb(bool_decide(g=f)) &&match k with Some(_,Some(_,(_,h)))=>nocall f h|_=>true end|_=>true end.
Lemma nocall_child {F} f p(s:state 64 F)q u:lchild p s q u ->nocall f p=true ->nocall f q=true.
Proof.
destruct 1;cbn[nocall];intro N;try(apply andb_true_iff in N as[N1 N2]);try assumption.
destruct(negb _);assumption.
Qed.
Lemma nocall_reach {F} f p(s:state 64 F)q u:lreach p s q u ->nocall f p=true ->nocall f q=true.
Proof. induction 1 as[|p0 s0 q0 u0 R IH L];intro N;[exact N|exact(nocall_child f _ _ _ _ L(IH N))]. Qed.
Lemma nocall_site f q args:nocall f q=true ->~YN q f args.
Proof.
destruct q;cbn[nocall YN];intros N H;try exact H;destruct H as[->_];apply andb_true_iff in N as[N _];rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N.
Qed.
Lemma lreach_dec {F} x sh e p(s:state 64 F)q u:lreach(Dec x sh e p)s q u -> (q=Dec x sh e p/\u=s) \/exists v,eval s e=Some v/\lreach p(set_var x v s)q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
inversion L;subst;exists val;split;assumption.
Qed.
  Lemma dc_gkeep {F} key d f args body ls rt r(z s:state 64 F)k v:code s=Yi ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->preserves_key key d f=true ->FLOOKUP(globals(set_var k v(set_locals(locals s)z)))key=FLOOKUP(globals s)key/\code(set_var k v(set_locals(locals s)z))=Yi.
Proof.
intros C(vs&_&L&_)E P;rewrite C in L;cbn[globals code set_var set_locals].
split;[exact(YbK key d f P vs body ls rt L(set_locals ls(dec_clock s))z r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Import QrD QbC9 QdD Qq0 QaU.
Theorem YfHq {F} fn(e u z:state 64 F)q args body ls rt r(ev rec kb:word 64)bs pl rows n bo arr tx log builder msg fence first a b:List.In fn YGL ->code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n bs ->YH ev ->lreach(Yh fn)e q u ->YN q(strlit "u256_to_be32")args ->entry_call u(strlit "u256_to_be32")args body ls rt ->let en:=set_locals ls(dec_clock u)in YgF en ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(body,en)=(r,z) ->Yah r ->YgF z ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros In C Kb Bound Fr R Here En en Live Run Flow;unfold en in*.
assert(Cu:code u=Yi)by exact(Ydb _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs&A&L&_);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YdNj fn e u q args kb In C Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock u))=Yi)by exact Cu.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Out:Ya entry YQP kb)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdNg entry z kb rv Ce Out ltac:(pose proof(w2n_lt bs);lia)Run)as(Gl&W).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YfHd entry z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte);[intros;apply W;right;lia|exact Live].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yk6 _(YkE 6) (Yh guestFn_u256_to_be32)ltac:(vm_compute;reflexivity)_ z _ Ce Run).
Qed.
End QbCF.
Module QbCG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import Qak Qaq Qa9 Qac Qaf QeU QaF Qbn.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdD.
Import Q9c QbCC QbCE Qdu QfM SiteTracker QrD QbCF Qcg.
Definition YfHr f:=YcP f||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "get_transient_storage").
Example tload_callees_checked:Ye8 Yqd YfHr(Yh guestFn_op_tload)=true.
Proof. vm_compute;reflexivity. Qed.
Section Tload.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qau.table_instance.
Let P:=fun x:state 64 F=>YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YH ev.
Hypothesis Order:Yal bs tx.
Hypothesis Keys:forall q u,reached Yz s q u ->installed_key_address u.
Theorem YfHs e kb:reached Yz s(Yh guestFn_op_tload)e ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n bs ->forall r z,P e ->evaluate(Yh guestFn_op_tload,e)=(r,z) ->YaZ r ->P z.
Proof.
intros At Kb Fit;pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(path_mapped _ _ _ _ Ms At)as Me.
refine(YfHm _ e P(fun x y=>YdBp x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)YfHr _ Me tload_callees_checked).
Unshelve.
intros site f args Check Here x p ls rt o z Reach L En Run Flow.
pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Reach))as Visit.
unfold YfHr in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Stack|Emit]|Get].
- exact(YfHg start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Stack Here x p ls rt o z Visit L En Run Flow).
- apply bool_decide_spec in Emit;subst f.
exact(YfHq guestFn_op_tload e x z site args p ls rt o ev rec kb bs pl rows n bo arr tx log builder msg fence first a b(or_intror(or_intror(or_introl eq_refl))) (proj1 Me)Kb Fit Fr Reach Here En(Yhl x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)Run Flow).
- apply bool_decide_spec in Get;subst f.
assert(D:FLOOKUP Yi(strlit "get_transient_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_transient_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 Ms)_ _ Visit)D Look)as ->.
eapply(YfHp s ev rec bs pl rows n bo arr tx log builder msg fence first a b Ms Fr Order Keys).
+eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact En].
+exact(Yhl x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L).
+exact Run.
+destruct o;exact Flow||exact Logic.I.
Qed.
End Tload.
End QbCG.
Module QbCH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal.
Import Qff QfX Qak QbD Qaq Qa9 Qac Qaf QaF Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdD QC7 QgH QadH Q9c QbCG Qcg QaxM QYJ.
Definition YfHt(f:mlstring):=bool_decide(f=strlit "op_tload").
Definition YfHu op:=Yxy YfHt 1 op.
Example tload_dispatch_checked:YfHu(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.
Section TloadDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qau.table_instance.
Let P:=fun x:state 64 F=>YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YH ev.
Hypothesis Order:Yal bs tx.
Hypothesis Keys:forall q u,reached Yz s q u ->installed_key_address u.
Variable kb:word 64.
Hypothesis Kb:FLOOKUP(globals s)Yeu=Some(ValWord kb).
Hypothesis Fit:w2n kb+32<=w2n bs.
Lemma YfHv site f args:YfHt f=true ->YN site f args ->YcR Yz s P site f args.
Proof.
intros Check Here x p ls rt o z Visit L En Run Flow;apply bool_decide_spec in Check;subst f.
pose proof(YJ _ _(proj1 M)_ _ Root)as Cs.
assert(D:FLOOKUP Yi(strlit "op_tload")=Some([],(Yh guestFn_op_tload,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ Cs _ _ Visit)D Look)as ->.
set(e:=set_locals ls(dec_clock x))in*.
assert(At:reached Yz s(Yh guestFn_op_tload)e)by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact En]).
refine(YfHs start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr Order Keys e kb At _ Fit o z(Yhl x e ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)Run _).
- change(FLOOKUP(globals e)Yeu=Some(ValWord kb));rewrite(proj2(Yai _ _(proj1(proj2(proj2 evm_startup_checks)))_ _ _ _ Cs(eq_refl:keeps_key Yeu YeIw Yz=true)At));exact Kb.
- destruct o;exact Flow||exact Logic.I.
Qed.
Theorem YfHw(t:state 64 F)op:YfHu op=true ->eval s Yaq=Some(ValWord op) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YdBr s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold YfHu,Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=YaY s op)in*;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YGY _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YlD _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdBp x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(Yvj Yz s P Transport _(YpZ _ _ P Transport YfHt YfHv Ms 1)Ms leaf Check en r z At _ Body _).
- exact(Yhl s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End TloadDispatch.
End QbCH.
Module QbCI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav QkC.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qav Qad.
Import alignment.
Import Qax.
Import panLang.
Import QaCn Qvw QhQ QbL Qdr QaEg Qa7 Qdo Qc7 Qea.
Local Abbreviation txkey:=(strlit "ts").
Definition YfHx:=YboE txkey 72.
Definition YfHy:=YboG txkey 72.
Example tx_attempt_checks:forallb(YaF YfHy Ydx)(functions guestAst)=true/\ excludes_site YfHy Ydx YeH=true/\ forallb(YaF YfHx Qc7.writer_family)(functions guestAst)=true/\ forallb(entry_ok txkey Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YfHz(low:N)(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g txkey=Some(ValWord w) /\(w=n2w 0 \/low<=w2n w).
Lemma YfI0 {F}(s:state 64 F)low:code s=Yi ->Ykf(Ylf low)s ->YZO(YfHz low)0(YboD txkey 72)s.
Proof.
intros C(hp&Hp&Floor)r t Run Ok Low(old&Old&OldRange).
unfold YboD in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in Run.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72)])as[[p[ls rt]]|]eqn:L;[|injection Run as<- <-;contradiction].
destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res fin]eqn:Body.
unfold lookup_code in L;rewrite C,Yez in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(proj2(proj2(proj2 tx_attempt_checks)))as Callees.
assert(G:FLOOKUP(globals fin)txkey=Some(ValWord old)).
{ lazymatch type of Body with evaluate(?body,?entry)=_=>rewrite(Yap _ _ Callees(body,entry)C ltac:(apply(YazV _ _ _ _ _ _ Callees Yez);reflexivity)_ _ Body);exact Old end. }
destruct res as[[| | | |v|tag ex|event]|];try solve[injection Run as<- <-;contradiction|| (exists old;split;assumption)].
destruct(negb _)in Run;[injection Run as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<- <-|injection Run as<- <-;contradiction].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(YdX entry fin(n2w 72)v C eq_refl Body)as(ptr&Start&Space&End& -> &_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Start;rewrite Hp in Start;injection Start as<-.
exists hp;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|right;exact(proj1 Floor)].
Qed.
Theorem YfI1 {F}(st:state 64 F)low:code st=Yi ->Ykf(Ylf low)st ->FLOOKUP(globals st)txkey=Some(ValWord(n2w 0)) ->forall p s,reached YeH st p s ->YfHz low(globals s).
Proof.
intros C Floor Zero;destruct tx_attempt_checks as(Closed&Safe&Obs&Callees).
apply(YbfF[txkey] (YfHz low)).
- intros g h Same(w&W&Bound);exists w;rewrite(Same _(or_introl eq_refl));auto.
- exact C.
- intros p s At Simple;pose proof(YaU _ _ Closed _ _ _ _ C Safe At)as Good.
unfold YfHy,YboG in Good;rewrite Simple in Good;cbn[negb andb]in Good.
destruct(keeps_key txkey(fun _=>true)p)eqn:Keeps;[left;intros k[<-|[]];exact Keeps|right].
assert(Mark:YfHx p=true)by(unfold YfHx;destruct(YboE txkey 72 p);[reflexivity|discriminate Good]).
pose proof(YboH _ _ _ Mark)as E;subst p.
apply YfI0;[exact(YJ _ _ C _ _ At)|].
exact(YpP YfHx YeH st s _ low Obs C(proj1(proj2 initialized_tail_checked))Floor At Mark).
- exists(n2w 0);auto.
Qed.
End QbCI.
Module QbCJ.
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
Import QN QT QQ QaP Qh5 Qeg QJ Qaf QmM QbF QG Qhl Qgv Qj7 Qab.
Import alignment.
Import Qh7 QaT QaD QfA.
Import QN QT QJ Qaf QaM Qc7 ProtectedGlobal.
Import Qa7 QbP QbF QgN QaA Qak QQ Qdm QaX QG.
Import SourceSemantics.
Import Qah QaT QG QbP QaD.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YfI2:prog 64:=Seq(Assign Global(strlit "ts")(Const(n2w 0)))(panLang.Return(Const(n2w 0))).
Definition YfI3(p:prog 64):=match p with Seq(Assign Global k _)_=>bool_decide(k=strlit "ts")|_=>false end.
Example tx_zero_reached:prefix_target YfI3[] (Yh guestFn_state_init)=Some YfI2.
Proof. vm_compute;reflexivity. Qed.
Lemma YfI4 {F}(s t:state 64 F)ret:evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord(n2w 0)).
Proof.
intro Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhc _ _ _ _ tx_zero_reached root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(Ysl _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl;rewrite Gl.
destruct(YaE(Assign Global(strlit "ts")(Const(n2w 0)))_ u last ret eq_refl Whole)as(e&T&Done).
change(evaluate(panLang.Return(Const(n2w 0)),e)=(Some(panSem.Return ret),last))in Done;rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;injection Done as _<-.
rewrite evaluate_eqn in T;cbn[evaluate_body eval]in T;destruct(is_valid_value _ _ _ _)in T;[injection T as<-|discriminate T].
cbn[empty_locals set_locals set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YfI5 input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->FLOOKUP(globals st)(strlit "ts")=Some(ValWord(n2w 0)).
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkS _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeH<>Call(Some(None,None))(strlit "state_init")YFR)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykz _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YfI4 _ _ _ Run).
Qed.
End QbCJ.
Module Qzy.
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
Import QN QT QQ QaP Qad Qh5 Qeg QJ Qaf QmM QG Qhl Qgv Qj7 Qab.
Import alignment.
Import Qh7 QaT Qdh.
Import QN QT QJ Qaf QaM Qag Qc7 Qea Qdr ProtectedGlobal Qby.
Import Qbg QQ QaW QaX QG Qad.
Import SourceSemantics.
Import Qah QaT QG Qaw Qdh Qbg QaW.
Import alignment.
Import QlC QaF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbCI QbCJ Qcg Qez Qay Qf7 Qa9.
Theorem YfP input ctxt s0 k s bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n Yy ->Yal bs tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(Yzz start st M(Yac _ _ _ D)Visit)as(buf&log&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
assert(Floor:Ykf(Ylf(w2n(YD block)+64))st).
{ exists stop;split;[exact Pt|unfold Ylf;lia]. }
destruct(YfI1 st _ Cs Floor(YfI5 input ctxt s0 k st D Visit)_ _ From)as(w&W&Bound).
rewrite Ts in W;injection W as<-;split;[exact(YlH _ Limit)|].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.
End Qzy.
Module Qzm.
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
Import QN QT QaP Qh5 Qeg QJ Qaf QmM QG Qhl Qgv QY Qj7 Qab.
Import alignment.
Import Qh7 QaT Qdh.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Import Qa7 Qbg QY QaW QaX QG.
Import SourceSemantics.
Import QaT QG Qdh Qbg QaW.
Import alignment.
Import QlC QaF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qcg.
Theorem Yk1 input ctxt s0 k s p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s p u ->installed_key_address u.
Proof.
intros D start Site Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
exists bs;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yai _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qzm.
Module QbCK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaF Qao FrameIterationWork.
Import Parameters.
Import Qbq Qa4 QaR QgR QbC5 QbC4 Qcu QbC7.
Import SourceSemantics.
Import Q9c Qah QbCB QbCH Qzy Qayy Qzm.
Definition YfI6:=List.filter(fun i=>negb(N.eqb(N.of_nat i)92))YfHk.
Theorem YfI7 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->w2n op=92 ->eval s Yaq=Some(ValWord(w2w(op:word 8))) ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YmQ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct(YLM input ctxt s0 k s D Site)as(block&key&Al&B&K&Space).
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&Ptr&A&Limit&BsF&TxF&Mf&Top&First&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BsF ltac:(lia))as Ord.
assert(Op:w2w op=(n2w 92:word 64))by(unfold w2w;now rewrite In).
rewrite Op in Fetch.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfHw start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr Ord(fun q u=>Yk1 input ctxt s0 k s q u D Site)key K ltac:(lia)t _ tload_dispatch_checked Fetch Lo Gap L Call).
Qed.
End QbCK.
